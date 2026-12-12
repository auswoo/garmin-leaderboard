"""Fetch Austin's, Jordan Hemus's, and Ethan's Garmin Personal API data and
Jadon Sun's and Jacob Woo's Whoop data, and rebuild data.js for the public
leaderboard
(auswoo.github.io/garmin-leaderboard/).

Runs on GitHub Actions, where the API keys live as repository secrets
(GARMIN_API_KEY_AUSTIN, GARMIN_API_KEY_JORDAN, GARMIN_API_KEY_ETHAN) and
the Whoop OAuth credentials live as WHOOP_CLIENT_ID, WHOOP_CLIENT_SECRET,
WHOOP_REFRESH_TOKEN (Jadon) and WHOOP_REFRESH_TOKEN_JACOB (Jacob), plus
GH_PAT (a fine-grained PAT with Secrets read/write, used only to write the
rotated Whoop refresh tokens back). No key, token, or JWT is ever printed
or written to any file. Logs carry only statuses and counts.

Auth flow (Garmin Personal API):
  - POST the API key to the token endpoint with header `Authorization: ApiKey <key>`
    to get a 24h JWT, then call data endpoints with `Authorization: Bearer <jwt>`.
  - A fresh JWT is exchanged on every run; nothing is cached.

Auth flow (Whoop, Jadon Sun and Jacob Woo):
  - OAuth 2.0. Each run refreshes each user's access token with that
    user's stored refresh token (grant_type=refresh_token), then
    IMMEDIATELY writes the rotated refresh token back to that user's own
    repo secret (WHOOP_REFRESH_TOKEN for Jadon, WHOOP_REFRESH_TOKEN_JACOB
    for Jacob) via the GitHub API (repo public key + sealed-box
    encryption, PyNaCl) using GH_PAT. The write-back is retried; if it
    still fails the run exits non-zero WITHOUT publishing, because the
    old refresh token is already consumed and a lost new token means
    manual re-authorization.
  - Whoop has no Body Battery and no minute-level heart rate, so both
    Whoop users' recovery and strain are recomputed from Whoop summaries
    (see Board math). Only data dated on/after 2026-12-11 is used:
    Jadon started wearing the Whoop that day, and older records on his
    account are from a previous wearer; Jacob's history is cut to the
    same fresh start by Austin's choice. The cutoff applies to the HRV
    baseline too.

Data window: the last 30 days ending today, America/Los_Angeles (Nov 6,
2026: widened from 7 days for the Monthly tab). The output always has
exactly 30 day entries (nulls for missing days); Daily uses the last two
entries, Weekly aggregates the last 7, Monthly aggregates all 30. Recovery's
HRV baseline is the mean of lastNightAvg HRV over the same 30-day window.

Board math (must match the board's info sheet):
  - Recovery (Est.) = 50% sleep score + 30% HRV component + 20% Body
    Battery charged, rounded to the nearest whole number (half up).
    HRV component = 50 + (last night's HRV - person's own 30-day mean HRV,
    rounded to 1 decimal) * 2, clamped to 0-100. Null if sleep, HRV, or
    Body Battery charged is missing. The baseline is the mean over the
    30-day display window, so no separate baseline fetch is needed.
    Whoop (Jadon and Jacob) has no Body Battery: their recovery is the
    same sleep score and HRV component rescaled to 62.5% sleep + 37.5%
    HRV, which preserves the 50:30 ratio. Each baseline is the mean of
    that user's HRV values dated on/after 2026-12-11 (cold start: one
    day means the component is 50). Null if sleep or HRV is missing.
  - Strain (Est., v3b) = min(21, HR load + min(5, steps/2000)),
    rounded to the nearest whole number (half up). HR load =
    min(15, sum(max(0, HR - restingHR) x minutes) / 3000) over that
    day's dailyHeartRate samples, minutes between successive samples
    capped at 30. Whoop (Jadon and Jacob) has no minute-level heart rate,
    so their HR load is min(15, max(0, cycle average HR - resting HR) x
    cycle minutes / 3000) from the cycle's average heart rate and
    step_count.
    Whoop's own strain score is never used (it runs ~1-2 pts high). A
    cycle with average HR 0 or no steps recorded is a missing day, not 0.
  - Charts: hrSeries is the 30-minute average heart rate per day (48
    buckets, local time, null when no samples); batterySeries is the
    30-minute Body Battery level per day (48 buckets, linearly
    interpolated between the sparse recorded points, null outside the
    recorded range); sleepStart/sleepEnd are bed/wake minutes-of-day
    for that night, for the Daily charts.
  - Weekly aggregates use recorded days only. Weekly strain is the average
    of daily Strain (Est.) over recorded days, with the week's total also
    reported.

Steps, distance, and sleep stages are extracted best-effort: the exact field
names in these endpoints were never confirmed against a live response, so
several candidate paths are tried and the raw record keys are logged (keys
only, no values) on each run. If a field is absent, the board shows "-" for it.

Atomicity: if any account's token exchange or any data call fails, the
script exits non-zero WITHOUT touching data.js, so a partial board is never
published. An endpoint that succeeds but returns no rows is fine (nulls).
The Whoop refresh-token write-back is part of this: if it fails after
retries, the run exits non-zero even though no data was fetched yet.

Season: after data.js is written, the rollup appends any newly-closed
Monday-Sunday week to seasons.js (one record per week: winners per category
and overall, points, who played that week, and per-person values). A week
counts as played for a person only if they had at least one recorded day
in it, so the Lifetime tally can show weeks competed and a newcomer who
joined mid-season is visibly short of the full count. It is idempotent (a
recorded week is never added twice, and a week whose Sunday has not passed
yet is never recorded) and guarded so a seasons failure can never break
the data.js publish. The workflow commits seasons.js alongside data.js.
"""

import base64
import datetime
import json
import math
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from zoneinfo import ZoneInfo

BASE = "https://personal.connectapi.garmin.com"
PT = ZoneInfo("America/Los_Angeles")
MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun",
          "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

PEOPLE = [
    ("Austin", "GARMIN_API_KEY_AUSTIN"),
    ("Jordan", "GARMIN_API_KEY_JORDAN"),
    ("Ethan", "GARMIN_API_KEY_ETHAN"),
]

WHOOP_BASE = "https://api.prod.whoop.com/developer/v2"
WHOOP_TOKEN_URL = "https://api.prod.whoop.com/oauth/oauth2/token"
WHOOP_REPO = "auswoo/garmin-leaderboard"
# Each Whoop user has their own refresh-token secret (the same string
# is both the env var the workflow passes and the secret name the
# write-back updates). The client ID/secret are shared: one Whoop app.
WHOOP_PEOPLE = [
    ("Jadon", "WHOOP_REFRESH_TOKEN"),
    ("Jacob", "WHOOP_REFRESH_TOKEN_JACOB"),
]
# Whoop sits behind Cloudflare, which blocks Python's default urllib
# User-Agent (HTTP 403, Cloudflare error 1010). Send an app User-Agent
# instead, or every Whoop request is rejected before auth is even checked.
WHOOP_UA = "DescendantsLeaderboard/1.0"
# Both Whoop users start from 2026-12-11. Jadon started wearing the
# Whoop that day; older records on his account are from a previous
# wearer. Jacob has worn his longer, but Austin chose the same fresh
# start for him. Never use older records, including for the HRV baseline.
WHOOP_CUTOFF = datetime.date(2026, 12, 11)


def local_minute(ts):
    """Minute-of-day from a Garmin *Local timestamp. *Local timestamps
    carry the timezone offset, so UTC conversion yields local wall time.
    Handles ms, seconds, or minutes magnitudes."""
    if not isinstance(ts, (int, float)):
        return None
    sec = ts / 1000.0 if ts > 1e12 else (ts if ts > 1e9 else ts * 60.0)
    dt = datetime.datetime.fromtimestamp(sec, tz=datetime.timezone.utc)
    return dt.hour * 60 + dt.minute


def round_half_up(x, ndigits=0):
    """Round half up (matches JS Math.round for non-negative values)."""
    factor = 10 ** ndigits
    return math.floor(x * factor + 0.5) / factor


def interp_value(pts, minute):
    """Linear interpolation of a sparse [(minute, value)] timeline at
    `minute`; None outside the recorded range, so the chart ends at the
    last logged point instead of holding it flat to midnight (Body
    Battery is logged only at change points, ~6/day, so most buckets
    are interpolated)."""
    if not pts:
        return None
    if minute < pts[0][0] or minute > pts[-1][0]:
        return None
    for (m0, v0), (m1, v1) in zip(pts, pts[1:]):
        if m0 <= minute <= m1:
            if m1 == m0:
                return v0
            return v0 + (v1 - v0) * (minute - m0) / (m1 - m0)
    return pts[-1][1]


def day_label(date):
    return "%s %d" % (MONTHS[date.month - 1], date.day)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        raise RuntimeError("redirect refused, verify the endpoint")


def call(req, timeout=90):
    try:
        with urllib.request.build_opener(NoRedirect()).open(req, timeout=timeout) as r:
            return r.status, r.read().decode()
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode()[:200]
    except Exception as e:
        return 0, "%s: %s" % (type(e).__name__, str(e)[:200])


def fetch_person(api_key, start, end):
    """Return (ok, day_rows_dict). ok=False on any transport/auth failure."""
    req = urllib.request.Request(
        BASE + "/personalapitoken-service/personal-api/personal-api-key/token",
        data=b"",
        method="POST",
        headers={"Authorization": "ApiKey " + api_key, "Accept": "*/*"},
    )
    status, body = call(req)
    if status != 200 or not body or not body.startswith("eyJ"):
        print("token_exchange_failed status=%s" % status, file=sys.stderr)
        return False, {}
    token = body.strip()
    headers = {"Authorization": "Bearer " + token, "Accept": "application/json"}

    def get(path):
        req = urllib.request.Request(BASE + path, headers=headers)
        status, body = call(req)
        if status != 200:
            print("GET_FAILED %s status=%s" % (path.split("?")[0], status),
                  file=sys.stderr)
            return None
        try:
            return json.loads(body)
        except json.JSONDecodeError:
            print("GET_BAD_JSON %s" % path.split("?")[0], file=sys.stderr)
            return None

    summaries = get("/usersummary-service/v2/dailysummaries?startDate=%s&endDate=%s"
                    % (start, end))
    hrv = get("/hrv-service/hrv/daily/%s/%s" % (start, end))
    sleep = get("/sleep-service/sleep/dailySleepSummariesByDate"
                "?startDate=%s&endDate=%s" % (start, end))
    if summaries is None or hrv is None or sleep is None:
        return False, {}
    # Log raw record keys only (schema, no values) to aid extraction fixes.
    def first_record_keys(payload, *keys):
        rows = payload
        if isinstance(payload, dict):
            for k in keys:
                rows = payload.get(k, [])
                if isinstance(rows, list):
                    break
            else:
                rows = []
        if isinstance(rows, list) and rows and isinstance(rows[0], dict):
            return sorted(rows[0].keys())
        return []

    print("keys dailySummary: %s" % first_record_keys(summaries, "data"),
          file=sys.stderr)
    print("keys hrv: %s" % first_record_keys(hrv, "hrvSummaries"),
          file=sys.stderr)
    print("keys sleep: %s" % first_record_keys(sleep, "data", "sleepSummaries"),
          file=sys.stderr)
    # Steps are not a top-level summary field, so they must live inside
    # movement. Log movement's own keys (schema only) to pin down the shape.
    srows = summaries.get("data", []) if isinstance(summaries, dict) else summaries
    if isinstance(srows, list) and srows and isinstance(srows[0], dict):
        mv = srows[0].get("movement")
        if isinstance(mv, dict):
            print("keys movement: %s" % sorted(mv.keys()), file=sys.stderr)
        elif isinstance(mv, list):
            print("movement type: list of %d items" % len(mv), file=sys.stderr)
            if mv and isinstance(mv[0], dict):
                print("keys movement[0]: %s" % sorted(mv[0].keys()),
                      file=sys.stderr)
        else:
            print("movement type: %s" % type(mv).__name__, file=sys.stderr)

    days = {}

    def rows_of(payload, *keys):
        if isinstance(payload, list):
            return payload
        for k in keys:
            v = payload.get(k)
            if isinstance(v, list):
                return v
        return []

    for d in rows_of(summaries, "data"):
        date = d.get("calendarDate")
        if not date:
            continue
        hr = d.get("heartRate") or {}
        bb = d.get("bodyBattery") or {}
        st = d.get("stress") or {}
        mv = d.get("movement")
        steps = extract_steps(d, mv)
        row = days.setdefault(date, {})
        row["restingHR"] = hr.get("restingValue")
        row["maxHR"] = hr.get("maxValue")
        row["stress"] = st.get("avgLevel")
        row["battery"] = [bb.get("latestValue"), bb.get("chargedValue"),
                          bb.get("drainedValue")]
        row["steps"] = steps
        row["dist"] = extract_distance(d, mv, steps)

    for s in rows_of(hrv, "hrvSummaries"):
        date = s.get("calendarDate")
        if not date:
            continue
        row = days.setdefault(date, {})
        row["hrv"] = s.get("lastNightAvg")
        row["hrvWeeklyAvg"] = s.get("weeklyAvg")

    for s in rows_of(sleep, "data", "sleepSummaries"):
        date = s.get("calendarDate")
        if not date:
            continue
        sc = s.get("sleepScores") or {}
        ov = sc.get("overall") or {}
        row = days.setdefault(date, {})
        row["sleep"] = ov.get("value")
        row["stages"] = extract_stages(s)
        row["sleepStartMin"] = local_minute(s.get("sleepStartTimestampLocal"))
        row["sleepEndMin"] = local_minute(s.get("sleepEndTimestampLocal"))

    # LIVE, Nov 4, 2026: fetch dailyHeartRate per recorded day and store
    # HR load for the v3b strain formula. Logs derived loads only, never
    # raw heart rates.
    for _date, _row in sorted(days.items()):
        _row["hrLoad"] = None
        _rhr = _row.get("restingHR")
        if _rhr is None:
            continue
        _hr = get("/wellness-service/wellness/dailyHeartRate?date=%s" % _date)
        if not isinstance(_hr, dict):
            print("hrload %s no data" % _date, file=sys.stderr)
            continue
        _vals = _hr.get("heartRateValues") or []
        _descs = _hr.get("heartRateValueDescriptors") or []
        _hr_idx = None
        _ts_idx = None
        for _d in _descs:
            if isinstance(_d, dict):
                _key = str(_d.get("key") or "").lower()
                if "heart" in _key:
                    _hr_idx = _d.get("index")
                elif "time" in _key or "stamp" in _key:
                    _ts_idx = _d.get("index")
        if _hr_idx is None or _ts_idx is None:
            print("hrload %s descriptors unmatched" % _date, file=sys.stderr)
            continue
        _div = 60000.0
        _first = None
        for _s in _vals:
            if isinstance(_s, (list, tuple)) and len(_s) > max(_hr_idx, _ts_idx):
                try:
                    _first = float(_s[_ts_idx])
                except (TypeError, ValueError):
                    _first = None
                break
        if _first is not None and _first <= 1e12:
            _div = 60.0 if _first > 1e9 else 1.0
        _excess = 0.0
        _prev_ts = None
        for _s in _vals:
            if not isinstance(_s, (list, tuple)) or len(_s) <= max(_hr_idx, _ts_idx):
                continue
            try:
                _h = float(_s[_hr_idx])
                _t = float(_s[_ts_idx])
            except (TypeError, ValueError):
                continue
            if _prev_ts is not None:
                _dt = (_t - _prev_ts) / _div
                if 0 < _dt <= 30:
                    _excess += max(0.0, _h - _rhr) * _dt
            _prev_ts = _t
        _load = min(15.0, _excess / 3000.0)
        _row["hrLoad"] = round_half_up(_load, 2)
        print("hrload %s samples=%d load=%.2f" % (_date, len(_vals), _load), file=sys.stderr)
        # HR series for the Daily chart: 30-minute average HR, local time.
        _sums = [0.0] * 48
        _counts = [0] * 48
        _first_min = None
        _last_min = None
        for _s in _vals:
            if not isinstance(_s, (list, tuple)) or len(_s) <= max(_hr_idx, _ts_idx):
                continue
            try:
                _h = float(_s[_hr_idx])
                _t = float(_s[_ts_idx])
            except (TypeError, ValueError):
                continue
            _sec = _t / 1000.0 if _t > 1e12 else (_t if _t > 1e9 else _t * 60.0)
            _ldt = datetime.datetime.fromtimestamp(_sec, tz=PT)
            _min = _ldt.hour * 60 + _ldt.minute
            if _first_min is None:
                _first_min = _min
            _last_min = _min
            _b = _min // 30
            if 0 <= _b < 48:
                _sums[_b] += _h
                _counts[_b] += 1
        _row["hrSeries"] = [int(round_half_up(_sums[_b] / _counts[_b])) if _counts[_b] else None for _b in range(48)]
        print("hrseries %s first_min=%s last_min=%s buckets=%d" % (_date, _first_min, _last_min, sum(1 for c in _counts if c)), file=sys.stderr)

    # Body Battery timeline for the Daily chart (Nov 6, 2026): one range
    # call; each day's record carries bodyBatteryValuesArray as
    # [timestamp, value] pairs (sparse -- logged at change points,
    # ~6/day, confirmed by probe run 42329886320). Best-effort: a failed
    # fetch or a day with no points yields all-null buckets and never
    # fails the run.
    _bb = get("/wellness-service/wellness/bodyBattery/reports/daily"
              "?startDate=%s&endDate=%s" % (start, end))
    _bb_by_date = {}
    _bb_records = _bb if isinstance(_bb, list) else []
    if isinstance(_bb, dict):
        for _k in ("bodyBatteryReports", "reports", "data"):
            if isinstance(_bb.get(_k), list):
                _bb_records = _bb[_k]
                break
    for _rec in _bb_records:
        if isinstance(_rec, dict) and _rec.get("date"):
            _bb_by_date[_rec["date"]] = _rec
    _bb_days_with_points = 0
    for _date, _row in sorted(days.items()):
        _series = [None] * 48
        _rec = _bb_by_date.get(_date)
        if isinstance(_rec, dict):
            _arr = _rec.get("bodyBatteryValuesArray") or []
            _ts_idx, _val_idx = 0, 1
            for _d in (_rec.get("bodyBatteryValueDescriptorDTOList") or []):
                if isinstance(_d, dict):
                    _key = str(_d.get("key") or "").lower()
                    if "time" in _key or "stamp" in _key:
                        _ts_idx = _d.get("index")
                    elif "batter" in _key or "value" in _key:
                        _val_idx = _d.get("index")
            _pts = []
            for _s in _arr:
                if isinstance(_s, (list, tuple)) and len(_s) > max(_ts_idx, _val_idx):
                    try:
                        _t = float(_s[_ts_idx])
                        _v = float(_s[_val_idx])
                    except (TypeError, ValueError):
                        continue
                    _sec = _t / 1000.0 if _t > 1e12 else (_t if _t > 1e9 else _t * 60.0)
                    _ldt = datetime.datetime.fromtimestamp(_sec, tz=PT)
                    _pts.append((_ldt.hour * 60 + _ldt.minute, _v))
            _pts.sort()
            if _pts:
                _bb_days_with_points += 1
                for _b in range(48):
                    _iv = interp_value(_pts, _b * 30 + 15)
                    _series[_b] = int(round_half_up(_iv)) if _iv is not None else None
        _row["batterySeries"] = _series
    print("batteryseries records=%d days_with_points=%d" % (len(_bb_by_date), _bb_days_with_points), file=sys.stderr)

    return True, days


def extract_steps(summary, movement):
    """Best-effort daily steps. The movement object's shape was never
    confirmed against a live response (the old vault pull never got past
    auth, so its parsing was never validated), so several candidate paths
    are tried in order."""
    if isinstance(movement, dict):
        for key in ("value", "steps", "stepCount", "totalSteps",
                    "dailySteps", "stepTotal", "stepsCount"):
            v = movement.get(key)
            if isinstance(v, (int, float)):
                return v
        nested = movement.get("steps")
        if isinstance(nested, dict):
            v = nested.get("value")
            if isinstance(v, (int, float)):
                return v
    if isinstance(movement, list):
        for item in movement:
            if isinstance(item, dict):
                kind = str(item.get("type") or item.get("typeKey") or "")
                if "step" in kind.lower():
                    v = item.get("value")
                    if isinstance(v, (int, float)):
                        return v
    for key in ("steps", "stepCount", "totalSteps", "dailySteps"):
        v = summary.get(key)
        if isinstance(v, (int, float)):
            return v
    return None


def extract_distance(summary, movement, steps):
    """Best-effort distance in miles. Unknown units are the risk: a daily
    distance over 100 can only be meters, and a large value with almost no
    steps can only be meters. Otherwise assume miles."""
    candidates = [summary.get("distance"), summary.get("totalDistance"),
                  summary.get("distanceInMeters"),
                  summary.get("distanceMeters"),
                  summary.get("totalDistanceInMeters"),
                  summary.get("distanceMiles")]
    if isinstance(movement, dict):
        candidates += [movement.get("distance"),
                       movement.get("distanceInMeters")]
    value = next((v for v in candidates
                  if isinstance(v, (int, float))), None)
    if value is None:
        return None
    if value > 100 or (value > 1 and isinstance(steps, (int, float))
                       and steps < 500):
        return round_half_up(value / 1609.344, 2)
    return round_half_up(float(value), 2)


def _stage_durations(record):
    """Return (deep, light, rem) durations in seconds, or None."""
    triples = [
        # Confirmed from the Oct 31 run's logs (exact field names).
        ("deepSleepSeconds", "lightSleepSeconds", "remSleepSeconds"),
        ("deepSleepDurationInSeconds", "lightSleepDurationInSeconds",
         "remSleepDurationInSeconds"),
        ("deepSleepDuration", "lightSleepDuration", "remSleepDuration"),
        ("deepDuration", "lightDuration", "remDuration"),
    ]
    for keys in triples:
        vals = [record.get(k) for k in keys]
        if all(isinstance(v, (int, float)) for v in vals):
            if sum(vals) > 100000:  # milliseconds, not seconds
                vals = [v / 1000.0 for v in vals]
            return vals
    for container_key in ("sleepStages", "stages", "sleepLevels"):
        cont = record.get(container_key)
        if isinstance(cont, dict):
            vals = []
            ok = True
            for stage in ("deep", "light", "rem"):
                v = cont.get(stage)
                if isinstance(v, (int, float)):
                    vals.append(v)
                elif isinstance(v, list):
                    total = 0.0
                    for iv in v:
                        if isinstance(iv, dict):
                            d = iv.get("durationInSeconds",
                                       iv.get("duration", 0))
                            if isinstance(d, (int, float)):
                                total += d
                    vals.append(total)
                else:
                    ok = False
                    break
            if ok and sum(vals) > 0:
                if sum(vals) > 100000:
                    vals = [v / 1000.0 for v in vals]
                return vals
    return None


def extract_stages(record):
    durations = _stage_durations(record)
    if not durations:
        return None
    total = sum(durations)
    if total <= 0:
        return None
    return [int(round_half_up(d / total * 100)) for d in durations]



# ---------------------------------------------------------------------------
# Whoop (Jadon Sun and Jacob Woo). Same board, different source: Whoop's
# API returns scored summaries, not minute-level heart rate, and there is
# no Body Battery. Recovery is the Garmin sleep/HRV terms rescaled to
# 62.5%/37.5%; strain is the v3b formula fed with the cycle's average
# heart rate. Only data dated on/after WHOOP_CUTOFF is used (older
# records on Jadon's account are from a previous wearer; Jacob's history
# is cut to the same fresh start by Austin's choice).
# ---------------------------------------------------------------------------

def github_api(pat, method, path, payload=None):
    """Call the GitHub REST API. Returns (status, body_text)."""
    req = urllib.request.Request(
        "https://api.github.com" + path,
        data=json.dumps(payload).encode() if payload is not None else None,
        method=method,
        headers={"Authorization": "Bearer " + pat,
                 "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json",
                 "User-Agent": WHOOP_UA},
    )
    return call(req)


def github_update_secret(pat, name, value, attempts=3):
    """Write a repo secret, sealed-box encrypted with the repo public key.

    Retries on failure. Returns True on success. The caller must treat
    False as fatal: the secret holds the only copy of the rotated token.
    """
    for attempt in range(1, attempts + 1):
        try:
            from nacl.public import PublicKey, SealedBox
        except ImportError:
            print("whoop secret write-back: PyNaCl not installed",
                  file=sys.stderr)
            return False
        status, body = github_api(
            pat, "GET",
            "/repos/%s/actions/secrets/public-key" % WHOOP_REPO)
        if status != 200:
            print("whoop secret write-back: public key fetch failed "
                  "status=%s" % status, file=sys.stderr)
        else:
            try:
                key = json.loads(body)
                sealed = SealedBox(
                    PublicKey(base64.b64decode(key["key"]))
                ).encrypt(value.encode())
                payload = {
                    "encrypted_value": base64.b64encode(sealed).decode(),
                    "key_id": key["key_id"],
                }
                status, _ = github_api(
                    pat, "PUT",
                    "/repos/%s/actions/secrets/%s" % (WHOOP_REPO, name),
                    payload)
                if status in (201, 204):
                    print("whoop secret write-back: %s updated (attempt %d)"
                          % (name, attempt), file=sys.stderr)
                    return True
                print("whoop secret write-back: PUT failed status=%s"
                      % status, file=sys.stderr)
            except Exception as e:
                print("whoop secret write-back: %s: %s"
                      % (type(e).__name__, e), file=sys.stderr)
        if attempt < attempts:
            time.sleep(5)
    return False


def whoop_refresh(client_id, client_secret, refresh_token):
    """Exchange a Whoop refresh token. Returns (access, new_refresh)."""
    data = urllib.parse.urlencode({
        "grant_type": "refresh_token",
        "refresh_token": refresh_token,
        "client_id": client_id,
        "client_secret": client_secret,
    }).encode()
    req = urllib.request.Request(
        WHOOP_TOKEN_URL, data=data, method="POST",
        headers={"Content-Type": "application/x-www-form-urlencoded",
                 "Accept": "application/json",
                 "User-Agent": WHOOP_UA},
    )
    status, body = call(req)
    if status != 200:
        print("whoop token refresh failed status=%s" % status,
              file=sys.stderr)
        return None, None
    try:
        tok = json.loads(body)
    except json.JSONDecodeError:
        print("whoop token refresh bad JSON", file=sys.stderr)
        return None, None
    access = tok.get("access_token")
    new_refresh = tok.get("refresh_token")
    if not access or not new_refresh:
        print("whoop token refresh missing tokens", file=sys.stderr)
        return None, None
    return access, new_refresh


def whoop_get_all(access, path, start_dt, end_dt):
    """GET a Whoop list endpoint, following next_token. List or None."""
    records = []
    next_token = None
    while True:
        qs = {"limit": 25,
              "start": start_dt.isoformat(),
              "end": end_dt.isoformat()}
        if next_token:
            qs["nextToken"] = next_token
        url = WHOOP_BASE + path + "?" + urllib.parse.urlencode(qs)
        req = urllib.request.Request(
            url,
            headers={"Authorization": "Bearer " + access,
                     "Accept": "application/json",
                     "User-Agent": WHOOP_UA})
        status, body = call(req)
        if status != 200:
            print("whoop GET_FAILED %s status=%s" % (path, status),
                  file=sys.stderr)
            return None
        try:
            payload = json.loads(body)
        except json.JSONDecodeError:
            print("whoop GET_BAD_JSON %s" % path, file=sys.stderr)
            return None
        records.extend(payload.get("records", []))
        next_token = payload.get("next_token")
        if not next_token:
            return records


def _whoop_dt(iso):
    """Aware datetime from a Whoop ISO string, or None."""
    if not iso:
        return None
    try:
        dt = datetime.datetime.fromisoformat(iso.replace("Z", "+00:00"))
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=datetime.timezone.utc)
    return dt


def whoop_local_date(iso):
    """PT date of a Whoop ISO datetime, or None."""
    dt = _whoop_dt(iso)
    return dt.astimezone(PT).date() if dt else None


def whoop_local_minute(iso):
    """PT minute-of-day of a Whoop ISO datetime, or None."""
    dt = _whoop_dt(iso)
    if not dt:
        return None
    local = dt.astimezone(PT)
    return local.hour * 60 + local.minute


def whoop_minutes(start_iso, end_iso):
    """Minutes between two Whoop ISO datetimes; end=None means now (the
    current, still-open cycle). None if the span is not positive."""
    start = _whoop_dt(start_iso)
    end = _whoop_dt(end_iso) or datetime.datetime.now(PT)
    if not start:
        return None
    minutes = (end - start).total_seconds() / 60.0
    return minutes if minutes > 0 else None


def fetch_whoop(start, end, person, token_secret):
    """Fetch one Whoop user's data. Returns (ok, day_rows_dict).

    `token_secret` is both the env var holding that user's refresh token
    and the repo secret it is written back to. Refreshes the OAuth token
    FIRST and writes the rotated refresh token back before fetching any
    data, so a later failure never strands the stored token. Any failure
    returns (False, {}) and main() publishes nothing. Only data dated
    on/after WHOOP_CUTOFF is kept; older records are from a previous
    wearer (Jadon) or cut by Austin's choice (Jacob). Day attribution:
    cycles by the PT date of cycle start, sleeps/recoveries by the PT
    date the sleep ends (the morning the recovery describes).
    """
    client_id = os.environ.get("WHOOP_CLIENT_ID", "").strip()
    client_secret = os.environ.get("WHOOP_CLIENT_SECRET", "").strip()
    refresh_token = os.environ.get(token_secret, "").strip()
    gh_pat = os.environ.get("GH_PAT", "").strip()
    for label, value in (("WHOOP_CLIENT_ID", client_id),
                         ("WHOOP_CLIENT_SECRET", client_secret),
                         (token_secret, refresh_token),
                         ("GH_PAT", gh_pat)):
        if not value:
            print("missing secret %s" % label, file=sys.stderr)
            return False, {}
    access, new_refresh = whoop_refresh(client_id, client_secret,
                                        refresh_token)
    if not access:
        return False, {}
    if not github_update_secret(gh_pat, token_secret, new_refresh):
        print("whoop refresh-token write-back failed for %s, publishing "
              "nothing" % person, file=sys.stderr)
        return False, {}
    # Fetch window, padded so a sleep/cycle straddling the boundary is not
    # missed; attribution and the cutoff filter below.
    fetch_start = datetime.date.fromisoformat(start) - datetime.timedelta(days=2)
    fetch_end = datetime.date.fromisoformat(end) + datetime.timedelta(days=1)
    start_dt = datetime.datetime.combine(
        fetch_start, datetime.time(0, 0), tzinfo=PT).astimezone(
            datetime.timezone.utc)
    end_dt = datetime.datetime.combine(
        fetch_end, datetime.time(0, 0), tzinfo=PT).astimezone(
            datetime.timezone.utc)
    recoveries = whoop_get_all(access, "/recovery", start_dt, end_dt)
    cycles = whoop_get_all(access, "/cycle", start_dt, end_dt)
    sleeps = whoop_get_all(access, "/activity/sleep", start_dt, end_dt)
    if recoveries is None or cycles is None or sleeps is None:
        return False, {}
    print("whoop records (%s): recovery=%d cycle=%d sleep=%d"
          % (person, len(recoveries), len(cycles), len(sleeps)),
          file=sys.stderr)
    days = {}
    sleeps_by_id = {}
    for s in sleeps:
        if not isinstance(s, dict) or s.get("nap"):
            continue
        sleeps_by_id[s.get("id")] = s
        d = whoop_local_date(s.get("end"))
        if d is None or d < WHOOP_CUTOFF:
            continue
        sc = s.get("score") or {}
        ss = sc.get("stage_summary") or {}
        deep = ss.get("total_slow_wave_sleep_time_milli")
        light = ss.get("total_light_sleep_time_milli")
        rem = ss.get("total_rem_sleep_time_milli")
        stages = None
        if all(isinstance(v, (int, float)) for v in (deep, light, rem)):
            total = deep + light + rem
            if total > 0:
                stages = [int(round_half_up(v / total * 100))
                          for v in (deep, light, rem)]
        row = days.setdefault(d.isoformat(), {})
        row["sleep"] = sc.get("sleep_performance_percentage")
        row["stages"] = stages
        row["sleepStartMin"] = whoop_local_minute(s.get("start"))
        row["sleepEndMin"] = whoop_local_minute(s.get("end"))
    for r in recoveries:
        if not isinstance(r, dict):
            continue
        sc = r.get("score") or {}
        sleep_rec = sleeps_by_id.get(r.get("sleep_id"))
        d = (whoop_local_date(sleep_rec.get("end")) if sleep_rec else None)
        if d is None:
            d = whoop_local_date(r.get("created_at"))
        if d is None or d < WHOOP_CUTOFF:
            continue
        row = days.setdefault(d.isoformat(), {})
        if sc.get("hrv_rmssd_milli") is not None:
            row["hrv"] = sc.get("hrv_rmssd_milli")
        if sc.get("resting_heart_rate") is not None:
            row["restingHR"] = sc.get("resting_heart_rate")
    for c in cycles:
        if not isinstance(c, dict):
            continue
        d = whoop_local_date(c.get("start"))
        if d is None or d < WHOOP_CUTOFF:
            continue
        sc = c.get("score") or {}
        avg_hr = sc.get("average_heart_rate")
        if not isinstance(avg_hr, (int, float)) or avg_hr <= 0:
            # Unscored / unworn cycle: a missing day, not zero.
            continue
        row = days.setdefault(d.isoformat(), {})
        if c.get("step_count") is not None:
            row["steps"] = c.get("step_count")
        row["maxHR"] = sc.get("max_heart_rate")
        row["_cycle_avg_hr"] = avg_hr
        row["_cycle_minutes"] = whoop_minutes(c.get("start"), c.get("end"))
    # HR load from the cycle average (v3b, same formula as Garmin, with
    # the minute-level sum replaced by (avg HR - resting) x cycle minutes).
    # Resting HR is the morning recovery's value for that date; without it
    # there is no load and strain stays null.
    for date, row in sorted(days.items()):
        row["hrLoad"] = None
        avg_hr = row.pop("_cycle_avg_hr", None)
        minutes = row.pop("_cycle_minutes", None)
        rhr = row.get("restingHR")
        if avg_hr is None or minutes is None or rhr is None:
            continue
        load = min(15.0, max(0.0, avg_hr - rhr) * minutes / 3000.0)
        row["hrLoad"] = round_half_up(load, 2)
    # No hrSeries / batterySeries / battery / stress / dist for Whoop: the
    # keys stay absent and compute_person fills them with None.
    return True, days
def compute_person(name, dates, rows, whoop=False):
    """Build the board's person object from raw day rows (None-padded).

    whoop=True selects the Whoop formulas (Jadon and Jacob): recovery is
    the sleep/HRV terms rescaled to 62.5%/37.5% (no Body Battery), and HR
    load already sits in the row (computed from the cycle average in
    fetch_whoop), so strain() is unchanged.
    """
    sleep, recovery, hrv, rhr, steps, stages = [], [], [], [], [], []
    battery, stress, maxhr, dist = [], [], [], []
    hrload = []
    hrSeries = []
    batterySeries = []
    sleepStart = []
    sleepEnd = []
    hrv_weekly = []

    for date in dates:
        r = rows.get(date.isoformat(), {})
        sleep.append(r.get("sleep"))
        hrv.append(r.get("hrv"))
        hrv_weekly.append(r.get("hrvWeeklyAvg"))
        rhr.append(r.get("restingHR"))
        steps.append(r.get("steps"))
        stages.append(r.get("stages"))
        battery.append(r.get("battery") or [None, None, None])
        stress.append(r.get("stress"))
        maxhr.append(r.get("maxHR"))
        dist.append(r.get("dist"))
        hrload.append(r.get("hrLoad"))
        hrSeries.append(r.get("hrSeries"))
        batterySeries.append(r.get("batterySeries"))
        sleepStart.append(r.get("sleepStartMin"))
        sleepEnd.append(r.get("sleepEndMin"))

    recorded_hrv = [v for v in hrv if v is not None]
    # Recovery baseline (Nov 6, 2026): mean HRV over the 30-day window,
    # rounded to 1 decimal. (With the exact mean, Jordan Oct 20 lands on
    # exactly 48.5, but the board says 48, which the 1-decimal baseline
    # (48.48) reproduces -- same rounding rule, wider window.)
    baseline = (round_half_up(sum(recorded_hrv) / len(recorded_hrv), 1)
                if recorded_hrv else None)

    for i, date in enumerate(dates):
        if sleep[i] is None or hrv[i] is None or baseline is None:
            recovery.append(None)
            continue

        component = 50 + (hrv[i] - baseline) * 2
        component = max(0, min(100, component))

        if whoop:
            # No Body Battery: rescale the Garmin 50/30 weights to 62.5/37.5.
            rec = 0.625 * sleep[i] + 0.375 * component
        else:
            if battery[i][1] is None:
                recovery.append(None)
                continue
            rec = 0.5 * sleep[i] + 0.3 * component + 0.2 * battery[i][1]
        recovery.append(int(round_half_up(rec)))

    def strain(i):
        # v3b: HR load + steps capped at 5.
        if steps[i] is None or hrload[i] is None:
            return None
        val = hrload[i] + min(5, steps[i] / 2000.0)
        return int(round_half_up(min(21, max(0, val))))

    def hrv_line(i):
        if hrv[i] is None:
            return "HRV —"
        base = baseline
        if base is None:
            base = hrv_weekly[i]
        if base is None:
            return "HRV %s" % hrv[i]
        return "HRV %s vs own avg %d" % (hrv[i], int(round_half_up(base)))

    def mean_or_none(vals):
        # Missing stays null, never 0: an average over no recorded days is
        # "no data", and the board and the points code both treat null as
        # "skip this person for this metric".
        rec = [v for v in vals if v is not None]
        return (sum(rec) / len(rec)) if rec else None

    def best(metric_vals, idxs):
        best_i, best_v = None, None
        for i in idxs:
            v = metric_vals[i]
            if v is not None and (best_v is None or v > best_v):
                best_i, best_v = i, v
        if best_i is None:
            return "—"
        return "%s (%s)" % (day_label(dates[best_i]), best_v)

    strains = [strain(i) for i in range(len(dates))]

    def aggregates(idxs):
        idxs = list(idxs)
        avg_sleep = mean_or_none([sleep[i] for i in idxs])
        avg_recovery = mean_or_none([recovery[i] for i in idxs])
        avg_hrv = mean_or_none([hrv[i] for i in idxs])
        avg_strain = mean_or_none([strains[i] for i in idxs])
        return {
            "steps": sum(steps[i] for i in idxs if steps[i] is not None),
            "dist": round_half_up(sum(dist[i] for i in idxs if dist[i] is not None), 2),
            "avgSleep": None if avg_sleep is None else round_half_up(avg_sleep, 1),
            "avgRecovery": None if avg_recovery is None else int(round_half_up(avg_recovery)),
            "avgHrv": None if avg_hrv is None else round_half_up(avg_hrv, 1),
            "avgStrain": None if avg_strain is None else round_half_up(avg_strain, 1),
            "totalStrain": sum(strains[i] for i in idxs if strains[i] is not None),
            "lowRhr": min((rhr[i] for i in idxs if rhr[i] is not None), default=999),
            "bestRec": best(recovery, idxs),
            "bestSleep": best(sleep, idxs),
        }

    n = len(dates)
    # Calendar week (Mon-Sun): Monday of the week containing the last day.
    weekly = aggregates(range(n - 1 - dates[-1].weekday(), n))
    monthly = aggregates(range(n))

  # Season: aggregates for every Mon-Sun week fully inside the window.
    # The "_" prefix keeps it out of data.js (see main() serialization).
    season_weeks = []
    for i, d in enumerate(dates):
        if d.weekday() == 0 and i + 6 < n:
            a = aggregates(range(i, i + 7))
            rec = sum(1 for j in range(i, i + 7)
                      if steps[j] is not None or sleep[j] is not None
                      or recovery[j] is not None)
            season_weeks.append({
                "start": d.isoformat(), "end": dates[i + 6].isoformat(),
                "steps": a["steps"], "avgSleep": a["avgSleep"],
                "avgRecovery": a["avgRecovery"], "avgStrain": a["avgStrain"],
                "days": rec,
            })

    return {
        "name": name,
        "sleep": sleep,
        "recovery": recovery,
        "hrv": hrv,
        "hrvBaseline30": baseline,
        "rhr": rhr,
        "steps": steps,
        "stages": stages,
        "battery": battery,
        "stress": stress,
        "maxhr": maxhr,
        "dist": dist,
        "strain": strains,
        "hrload": hrload,
        "hrSeries": hrSeries,
        "batterySeries": batterySeries,
        "sleepStart": sleepStart,
        "sleepEnd": sleepEnd,
        "strainYesterday": strain(len(dates) - 2),
        "strainToday": strain(len(dates) - 1),
        "hrvVsOwnYesterday": hrv_line(len(dates) - 2),
        "hrvVsOwnToday": hrv_line(len(dates) - 1),
        "weekly": weekly,
        "monthly": monthly,
        "_weeks": season_weeks,
    }


def fmt(n):
    return "%s" % format(n, ",") if isinstance(n, int) else str(n)


def build_summary(people):
    """Short data-driven weekly summary paragraphs (HTML strings).

    Leader lines compare the leader against the runner-up, so they work
    for any number of people on the board."""
    if len(people) < 2:
        return []
    lines = []

    def top_two(key):
        # A missing weekly average (no recorded days that week) ranks last.
        ranked = sorted(people,
                        key=lambda p: p["weekly"][key]
                        if p["weekly"][key] is not None else -1,
                        reverse=True)
        return ranked[0], ranked[1]

    leader, runner = top_two("steps")
    if leader["weekly"]["steps"] != runner["weekly"]["steps"]:
        ratio = ""
        if runner["weekly"]["steps"] > 0:
            ratio = " (%s×)" % round_half_up(
                leader["weekly"]["steps"] / runner["weekly"]["steps"], 1)
        lines.append("<b>%s leads steps</b> &mdash; %s vs %s this week%s."
                     % (leader["name"], fmt(leader["weekly"]["steps"]),
                        fmt(runner["weekly"]["steps"]), ratio))
    leader, runner = top_two("avgSleep")
    if (leader["weekly"]["avgSleep"] is not None
            and leader["weekly"]["avgSleep"] != runner["weekly"]["avgSleep"]):
        lines.append("<b>%s leads sleep</b> &mdash; avg %s vs %s."
                     % (leader["name"], leader["weekly"]["avgSleep"],
                        runner["weekly"]["avgSleep"]))
    leader, runner = top_two("avgRecovery")
    if (leader["weekly"]["avgRecovery"] is not None
            and leader["weekly"]["avgRecovery"] != runner["weekly"]["avgRecovery"]):
        lines.append("<b>%s leads recovery</b> &mdash; avg %s vs %s."
                     % (leader["name"], leader["weekly"]["avgRecovery"],
                        runner["weekly"]["avgRecovery"]))
    daily = [p for p in people if p["recovery"][-2] is not None]
    weekly_rec = [p for p in people
                  if p["weekly"]["avgRecovery"] is not None]
    if daily and weekly_rec:
        daily_leader = max(daily, key=lambda p: p["recovery"][-2])
        weekly_leader = max(weekly_rec,
                            key=lambda p: p["weekly"]["avgRecovery"])
        lines.append("<b>Bottom line</b> &mdash; %s leads the last full day; "
                     "%s leads the week."
                     % (daily_leader["name"], weekly_leader["name"]))
    return lines


def season_week_points(values):
    """3/2/1 by distinct value per metric, mirroring JS overallScores().

    Only players with at least one recorded day that week (days > 0) are
    ranked: a newcomer (or anyone with a blank week) earns 0, not pity
    points for tying at the all-zero averages a blank week produces."""
    points = {name: 0 for name in values}
    active = {n: a for n, a in values.items() if a.get("days", 0) > 0}
    for m in ("steps", "avgSleep", "avgRecovery", "avgStrain"):
        # None sorts last: a metric with no recorded days is "no data",
        # not zero. Without this, sorted() raises TypeError comparing
        # None with a number as soon as a newcomer is active on steps
        # alone (their averages are all None) -- which would break the
        # Dec 7-13 week rollup for Jadon and Jacob.
        ranked = sorted(active.items(),
                        key=lambda kv: (1, kv[1][m])
                        if kv[1][m] is not None else (0, 0),
                        reverse=True)
        last_v, last_pts, distinct = None, 0, 0
        for name, agg in ranked:
            v = agg[m]
            if v is None:
                continue
            if last_v is None or v != last_v:
                distinct += 1
                last_pts = 3 if distinct == 1 else (2 if distinct == 2 else 1)
                last_v = v
            points[name] += last_pts
    return points


def rollup_seasons(people, dates, today_pt, path="seasons.js"):
    """Append newly-closed Mon-Sun weeks to seasons.js. Idempotent: a week
    already recorded is skipped, and a week whose Sunday has not passed yet
    (end >= today) is never recorded. Returns the number of weeks added."""
    season = {"seasonStart": None, "weeks": []}
    try:
        with open(path) as f:
            text = f.read()
        m = re.search(r"window\.SEASON_DATA\s*=\s*(\{.*\});", text, re.S)
        if m:
            season = json.loads(m.group(1))
    except (OSError, ValueError):
        pass
    have = {w["start"] for w in season.get("weeks", [])}
    by_start = {}
    for p in people:
        for w in p.get("_weeks", []):
            by_start.setdefault(w["start"], {})[p["name"]] = w
    added = 0
    for start in sorted(by_start):
        vals = by_start[start]
        if len(vals) != len(people) or start in have:
            continue
        end = vals[people[0]["name"]]["end"]
        if datetime.date.fromisoformat(end) >= today_pt:
            continue
        points = season_week_points(vals)
        active = {n: a for n, a in vals.items() if a.get("days", 0) > 0}
        if not active:
            continue
        winners = {}
        for metric, key in [("avgRecovery", "recovery"), ("avgSleep", "sleep"),
                            ("steps", "steps"), ("avgStrain", "strain")]:
            scored = [(n, a[metric]) for n, a in active.items()
                      if a[metric] is not None]
            if not scored:
                winners[key] = []
                continue
            top = max(v for _, v in scored)
            winners[key] = sorted([n for n, v in scored if v == top])
        top_pts = max(points.values())
        winners["overall"] = sorted([n for n in active if points[n] == top_pts])
        season["weeks"].append({
            "start": start, "end": end,
            "winners": winners, "points": points,
            "played": sorted([n for n in vals if vals[n].get("days", 0) > 0]),
            "values": {n: {"steps": vals[n]["steps"], "avgSleep": vals[n]["avgSleep"],
                           "avgRecovery": vals[n]["avgRecovery"],
                           "avgStrain": vals[n]["avgStrain"]}
                       for n in vals},
        })
        have.add(start)
        added += 1
    if added:
        season["weeks"].sort(key=lambda w: w["start"])
        if not season.get("seasonStart") and season["weeks"]:
            season["seasonStart"] = season["weeks"][0]["start"]
        tmp_path = path + ".tmp"
        with open(tmp_path, "w") as f:
            f.write("window.SEASON_DATA = ")
            json.dump(season, f, indent=1)
            f.write(";\n")
        os.replace(tmp_path, path)
    print("season rollup: +%d weeks (%d total)"
          % (added, len(season.get("weeks", []))), file=sys.stderr)
    return added


def main():
    today_pt = datetime.datetime.now(PT).date()
    dates = [today_pt - datetime.timedelta(days=29 - i) for i in range(30)]
    start, end = dates[0].isoformat(), dates[-1].isoformat()

    people = []

    # Whoop first: the refresh rotates the token, so a failure here must
    # abort before the slower Garmin fetches. Each Whoop user refreshes
    # and writes back their own token; a failure for either aborts.
    whoop_data = {}
    for person, token_secret in WHOOP_PEOPLE:
        ok, whoop_rows = fetch_whoop(start, end, person, token_secret)
        if not ok:
            print("fetch failed for %s (Whoop), publishing nothing"
                  % person, file=sys.stderr)
            return 1
        whoop_data[person] = whoop_rows

    for name, env_var in PEOPLE:
        api_key = os.environ.get(env_var, "").strip()
        if not api_key:
            print("missing secret %s" % env_var, file=sys.stderr)
            return 2
        ok, rows = fetch_person(api_key, start, end)
        if not ok:
            print("fetch failed for %s, publishing nothing" % name,
                  file=sys.stderr)
            return 1
        recorded = {
            "sleep": sum(1 for d in dates if rows.get(d.isoformat(), {}).get("sleep") is not None),
            "hrv": sum(1 for d in dates if rows.get(d.isoformat(), {}).get("hrv") is not None),
            "steps": sum(1 for d in dates if rows.get(d.isoformat(), {}).get("steps") is not None),
        }
        print("%s: %d/30 sleep, %d/30 hrv, %d/30 steps"
              % (name, recorded["sleep"], recorded["hrv"], recorded["steps"]),
              file=sys.stderr)
        people.append(compute_person(name, dates, rows))
        print("%s: baseline30=%s"
              % (name, people[-1]["hrvBaseline30"]), file=sys.stderr)

    for person, _ in WHOOP_PEOPLE:
        rows = whoop_data[person]
        recorded = {
            "sleep": sum(1 for d in dates if rows.get(d.isoformat(), {}).get("sleep") is not None),
            "hrv": sum(1 for d in dates if rows.get(d.isoformat(), {}).get("hrv") is not None),
            "steps": sum(1 for d in dates if rows.get(d.isoformat(), {}).get("steps") is not None),
        }
        print("%s: %d/30 sleep, %d/30 hrv, %d/30 steps"
              % (person, recorded["sleep"], recorded["hrv"],
                 recorded["steps"]), file=sys.stderr)
        people.append(compute_person(person, dates, rows, whoop=True))
        print("%s: baseline30=%s"
              % (person, people[-1]["hrvBaseline30"]), file=sys.stderr)

    now_pt = datetime.datetime.now(PT)
    hour12 = now_pt.hour % 12 or 12
    updated_time = "%d:%02d %s %s" % (
        hour12, now_pt.minute,
        "AM" if now_pt.hour < 12 else "PM",
        now_pt.strftime("%Z"))
    updated_long = "%s %d, %s" % (
        MONTHS[now_pt.month - 1], now_pt.day, updated_time)

    board = {
        "meta": {
            "startDate": start,
            "endDate": end,
            "days": [day_label(d) for d in dates],
            "updatedAt": datetime.datetime.now(datetime.timezone.utc)
                         .isoformat().replace("+00:00", "Z"),
            "updatedTimePT": updated_time,
            "updatedLongPT": updated_long,
            "live": True,
        },
        "days": [day_label(d) for d in dates],
        "people": [{k: v for k, v in p.items() if not k.startswith("_")}
                   for p in people],
        "summary": build_summary(people),
    }

    tmp_path = "data.js.tmp"
    with open(tmp_path, "w") as f:
        f.write("window.BOARD_DATA = ")
        json.dump(board, f, indent=1)
        f.write(";\n")
    os.replace(tmp_path, "data.js")
    print("wrote data.js for %s to %s" % (start, end), file=sys.stderr)
    try:
        rollup_seasons(people, dates, today_pt)
    except Exception as e:
        print("season rollup failed: %s (data.js still written)" % e,
              file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
