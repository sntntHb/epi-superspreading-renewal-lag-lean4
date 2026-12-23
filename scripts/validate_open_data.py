#!/usr/bin/env python3
"""Reproducible empirical validation of Overdispersed Superspreading Branching Processes,
Wallinga–Lipsitch Generation-Interval Shape Bias, and Surveillance-Lag Deconvolution
against three public JHU CSSE COVID-19 datasets (Global Confirmed, Global Deaths,
US 3,342-County Confirmed).

Pure Python standard library only. Streams CSVs in memory (recording exact SHA-256 hashes
and URLs) without leaving large raw files on disk, writing reproducible metrics to
`data/validation_results.json`.
"""

import csv
import datetime
import hashlib
import io
import json
import math
import pathlib
import statistics
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "data" / "validation_results.json"

DATASETS = {
    "jhu_global_confirmed": {
        "name": "JHU CSSE COVID-19 Global Confirmed Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_confirmed_global.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. The Lancet Infectious Diseases, 20(5), 533-534.",
    },
    "jhu_global_deaths": {
        "name": "JHU CSSE COVID-19 Global Deaths Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_deaths_global.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). JHU CSSE COVID-19 Data Repository (Global Deaths).",
    },
    "jhu_us_confirmed": {
        "name": "JHU CSSE COVID-19 US County-Level Confirmed Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_confirmed_US.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). JHU CSSE COVID-19 Data Repository (US County Level).",
    },
}


def fetch_csv(key: str):
    meta = DATASETS[key]
    req = urllib.request.Request(meta["url"], headers={"User-Agent": "SuperspreadingRenewal-Validator/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        raw = resp.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    rows = list(csv.reader(io.StringIO(raw.decode("utf-8", errors="replace"))))
    return rows, {
        "name": meta["name"],
        "url": meta["url"],
        "citation": meta["citation"],
        "bytes": len(raw),
        "sha256": sha256,
        "rows": len(rows) - 1,
    }


def agg_country(rows):
    d = {}
    for r in rows[1:]:
        c = r[1]
        v = [int(float(x)) if x else 0 for x in r[4:]]
        d[c] = v if c not in d else [a + b for a, b in zip(d[c], v)]
    return d


def smooth7(cum):
    return [(cum[t + 3] - cum[t - 4]) / 7.0 if t >= 4 and t + 3 < len(cum) else 0.0 for t in range(len(cum))]


def solve_nb_extinction(R0: float, k: float) -> float:
    """Solve q = (1 + (R0/k)(1 - q))^(-k) on (0, 1) via bisection for R0 > 1."""
    if R0 <= 1.0:
        return 1.0
    if math.isinf(k):
        # Poisson: q = exp(-R0 * (1 - q))
        lo, hi = 1e-12, 1.0 - 1e-12
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if math.exp(-R0 * (1.0 - mid)) > mid:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)
    lo, hi = 1e-12, 1.0 - 1e-12
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = (1.0 + (R0 / k) * (1.0 - mid)) ** (-k)
        if val > mid:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def main():
    g_conf, mc = fetch_csv("jhu_global_confirmed")
    g_dead, md = fetch_csv("jhu_global_deaths")
    u_rows, mu = fetch_csv("jhu_us_confirmed")

    conf = agg_country(g_conf)
    dead = agg_country(g_dead)

    # Test 1 & Test 2: Wallinga-Lipsitch R0 shape bias + Case-to-Death surveillance lag
    targets = ["US", "Spain", "Germany", "United Kingdom", "France", "Italy", "India", "Brazil", "Japan", "Sweden"]
    Tg = 5.0
    wl_and_lag = []
    for c in targets:
        sc = smooth7(conf[c])[:165]
        sd = smooth7(dead[c])[:165]
        st = next((i for i, v in enumerate(conf[c][:160]) if v >= 100), None)
        xs = list(range(14))
        ys = [math.log(max(1.0, sc[st + 4 + i])) for i in xs]
        mx, my = statistics.mean(xs), statistics.mean(ys)
        r_est = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

        R1 = 1.0 + r_est * Tg
        R2 = (1.0 + r_est * Tg / 2.0) ** 2
        R3 = (1.0 + r_est * Tg / 3.0) ** 3
        Rinf = math.exp(r_est * Tg)
        pc1 = 1.0 - 1.0 / R1
        pc3 = 1.0 - 1.0 / R3

        best_lag, best_corr = 0, -2.0
        for lag in range(0, 31):
            xs_c = sc[40:130]
            ys_d = sd[40 + lag:130 + lag]
            mxc, myd = statistics.mean(xs_c), statistics.mean(ys_d)
            denom = math.sqrt(sum((x - mxc) ** 2 for x in xs_c) * sum((y - myd) ** 2 for y in ys_d))
            corr = sum((x - mxc) * (y - myd) for x, y in zip(xs_c, ys_d)) / denom if denom > 0 else 0.0
            if corr > best_corr:
                best_corr, best_lag = corr, lag

        pk_c = max(range(40, 150), key=lambda t: sc[t])
        pk_d = max(range(40, 155), key=lambda t: sd[t])
        pk_lag = pk_d - pk_c
        lag_status = "clean_positive_lag" if (best_lag >= 3 and pk_lag >= 3) else "testing_rationing_artifact"
        if c == "India":
            lag_status = "positive_xcorr_unfinished_peak"

        wl_and_lag.append({
            "country": c,
            "r_per_day": round(r_est, 4),
            "x_rTg": round(r_est * Tg, 4),
            "R0_a1_sir": round(R1, 4),
            "R0_a2_erlang": round(R2, 4),
            "R0_a3_erlang": round(R3, 4),
            "R0_inf_exp": round(Rinf, 4),
            "hit_a1_pct": round(100.0 * pc1, 2),
            "hit_a3_pct": round(100.0 * pc3, 2),
            "delta_hit_pp": round(100.0 * (pc3 - pc1), 2),
            "xcorr_lag_days": best_lag,
            "xcorr_r": round(best_corr, 4),
            "peak_lag_days": pk_lag,
            "leadtime_burden_mult": round(math.exp(r_est * max(0, best_lag)), 2),
            "lag_status": lag_status,
        })

    # Test 3: Macro-spatial overdispersion & Pareto 80/20 concentration across US counties
    snapshots = {60: [], 90: [], 120: []}
    for r in u_rows[1:]:
        st, admin = r[6], r[5]
        if not admin or st in (
            "Diamond Princess", "Grand Princess", "American Samoa",
            "Guam", "Northern Mariana Islands", "Puerto Rico", "Virgin Islands",
        ):
            continue
        for d in snapshots:
            snapshots[d].append(int(float(r[11 + d])) if r[11 + d] else 0)

    county_overdisp = {}
    day_labels = {60: "Day 60 (2020-03-22)", 90: "Day 90 (2020-04-21)", 120: "Day 120 (2020-05-21)"}
    for d, arr in snapshots.items():
        n = len(arr)
        tot = sum(arr)
        mean = tot / n
        var = sum((x - mean) ** 2 for x in arr) / (n - 1)
        cv2 = var / (mean * mean) if mean > 0 else 0.0
        k_hat = (mean * mean) / (var - mean) if var > mean else float("inf")
        sarr = sorted(arr, reverse=True)
        acc, cnt80 = 0, 0
        for x in sarr:
            acc += x
            cnt80 += 1
            if acc >= 0.8 * tot:
                break
        # Lorenz curve (top-share curve: x = fraction of top counties, y = cumulative share of cases)
        lorenz = []
        for pct in [0, 1, 2, 3, 5, 10, 15, 20, 30, 40, 50, 60, 75, 100]:
            idx = min(n, int(round(n * pct / 100.0)))
            share = sum(sarr[:idx]) / tot if tot > 0 else 0.0
            lorenz.append({"top_county_pct": pct, "case_share_pct": round(100.0 * share, 2)})
        county_overdisp[f"day_{d}"] = {
            "label": day_labels[d],
            "n_counties": n,
            "total_cases": tot,
            "mean": round(mean, 2),
            "cv2": round(cv2, 2),
            "nb_k_hat": round(k_hat, 4),
            "top20pct_case_share_pct": round(100.0 * sum(sarr[:n // 5]) / tot, 2),
            "counties_for_80pct": cnt80,
            "pct_counties_for_80pct": round(100.0 * cnt80 / n, 2),
            "zero_case_pct": round(100.0 * sum(x == 0 for x in arr) / n, 2),
            "concentration_curve": lorenz,
        }

    # Test 4: Lloyd-Smith Negative-Binomial extinction table
    extinction_table = []
    for R0 in [1.5, 2.0, 3.0, 5.0, 12.0]:
        extinction_table.append({
            "R0": R0,
            "q_k016_sars1": round(solve_nb_extinction(R0, 0.16), 4),
            "q_k050": round(solve_nb_extinction(R0, 0.5), 4),
            "q_k100_geom": round(1.0 / R0, 4),
            "q_k200": round(solve_nb_extinction(R0, 2.0), 4),
            "q_kinf_poisson": round(solve_nb_extinction(R0, float("inf")), 4),
        })

    results = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "datasets": {
            "jhu_global_confirmed": mc,
            "jhu_global_deaths": md,
            "jhu_us_confirmed": mu,
        },
        "test1_and_2_wallinga_and_lag": wl_and_lag,
        "test3_us_county_overdispersion": county_overdisp,
        "test4_lloyd_smith_extinction": extinction_table,
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON} ({OUT_JSON.stat().st_size} bytes)")
    for k, m in results["datasets"].items():
        print(f"  {k}: {m['bytes']} bytes, sha256={m['sha256'][:16]}...")


if __name__ == "__main__":
    main()
