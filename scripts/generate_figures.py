#!/usr/bin/env python3
"""Generate four publication-quality vector SVG figures from `data/validation_results.json`.
Pure Python standard library only.
"""

import json
import math
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_JSON = ROOT / "data" / "validation_results.json"
FIG_DIR = ROOT / "figures"

FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"


def esc(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def svg_header(w: int, h: int, title: str) -> str:
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">\n'
        f'  <title>{esc(title)}</title>\n'
        f'  <rect width="{w}" height="{h}" fill="#ffffff"/>\n'
        f'  <style>\n'
        f'    text {{ font-family: {FONT}; fill: #1f2937; }}\n'
        f'    .title {{ font-size: 14.5px; font-weight: 700; }}\n'
        f'    .subtitle {{ font-size: 10.8px; fill: #4b5563; }}\n'
        f'    .axis-label {{ font-size: 11px; font-weight: 600; }}\n'
        f'    .tick {{ font-size: 9.8px; fill: #374151; }}\n'
        f'    .legend {{ font-size: 9.8px; }}\n'
        f'    .note {{ font-size: 9.3px; fill: #4b5563; }}\n'
        f'  </style>\n'
    )


def solve_nb_ext(R0: float, k: float) -> float:
    if R0 <= 1.0:
        return 1.0
    lo, hi = 1e-12, 1.0 - 1e-12
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        val = math.exp(-R0 * (1.0 - mid)) if math.isinf(k) else (1.0 + (R0 / k) * (1.0 - mid)) ** (-k)
        if val > mid:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def make_fig1(res: dict) -> str:
    W, H = 760, 400
    out = [svg_header(W, H, "Figure 1: Lloyd-Smith Extinction Hierarchy & US 3,256-County Pareto Concentration")]
    out.append('  <text x="20" y="24" class="title">Figure 1. Superspreading Extinction Hierarchy &amp; US 3,256-County Spatial Concentration</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Negative-binomial extinction probability q_ext(R₀, k) across dispersion k. Right: Empirical JHU US county case concentration curves.</text>')

    # Panel A: q_ext vs R0 in [1, 6]
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def sx(r0): return x0 + (r0 - 1.0) / 5.0 * pw
    def sy(q): return y0 + ph - q * ph

    for tick in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        yy = sy(tick)
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick:.1f}</text>')
    for r0 in [1, 2, 3, 4, 5, 6]:
        xx = sx(r0)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{r0}</text>')

    r0s = [1.0 + i * 0.08 for i in range(63)]
    specs = [
        (0.16, "#dc2626", "k = 0.16 (SARS-1)"),
        (0.5, "#ea580c", "k = 1/2 (Proved > 1/R₀)"),
        (1.0, "#2563eb", "k = 1 (Exact 1/R₀)"),
        (2.0, "#0f766e", "k = 2 (Proved < 1/R₀)"),
        (float("inf"), "#6b7280", "k = ∞ (Poisson)"),
    ]
    for k, col, _ in specs:
        pts = " ".join(f"{sx(r):.1f},{sy(solve_nb_ext(r, k)):.1f}" for r in r0s)
        dash = ' stroke-dasharray="4,3"' if math.isinf(k) else ""
        out.append(f'  <polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2.1"{dash}/>')

    lx, ly = x0 + 148, y0 + 12
    out.append(f'  <rect x="{lx}" y="{ly}" width="158" height="86" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    for idx, (_, col, lbl) in enumerate(specs):
        yy = ly + 15 + idx * 15
        out.append(f'  <line x1="{lx+8}" y1="{yy}" x2="{lx+24}" y2="{yy}" stroke="{col}" stroke-width="2.1"/>')
        out.append(f'  <text x="{lx+30}" y="{yy+3}" class="legend">{esc(lbl)}</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Basic Reproduction Number R₀</text>')
    out.append(f'  <text x="18" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 18 {y0+ph/2})" class="axis-label">Single-Intro Extinction Prob. q_ext</text>')

    # Panel B: US 3,256-county concentration curve (Lorenz top-share)
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def psx(p): return px0 + p / 100.0 * ppw
    def psy(s): return py0 + pph - s / 100.0 * pph

    for v in [0, 20, 40, 60, 80, 100]:
        xx, yy = psx(v), psy(v)
        out.append(f'  <line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0+pph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{py0+pph+16}" text-anchor="middle" class="tick">{v}%</text>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{v}%</text>')

    out.append(f'  <line x1="{psx(0):.1f}" y1="{psy(0):.1f}" x2="{psx(100):.1f}" y2="{psy(100):.1f}" stroke="#9ca3af" stroke-dasharray="4,3"/>')
    co = res["test3_us_county_overdispersion"]
    day_specs = [
        ("day_60", "#dc2626", f"Day 60: 80% in top {co['day_60']['pct_counties_for_80pct']:.1f}% (k̂={co['day_60']['nb_k_hat']:.3f})"),
        ("day_90", "#2563eb", f"Day 90: 80% in top {co['day_90']['pct_counties_for_80pct']:.1f}% (k̂={co['day_90']['nb_k_hat']:.3f})"),
        ("day_120", "#0f766e", f"Day 120: 80% in top {co['day_120']['pct_counties_for_80pct']:.1f}% (k̂={co['day_120']['nb_k_hat']:.3f})"),
    ]
    for dk, col, _ in day_specs:
        pts = " ".join(f"{psx(p['top_county_pct']):.1f},{psy(p['case_share_pct']):.1f}" for p in co[dk]["concentration_curve"])
        out.append(f'  <polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2.2"/>')

    out.append(f'  <rect x="{px0+62}" y="{py0+186}" width="224" height="72" fill="#fff" fill-opacity="0.94" stroke="#d1d5db" rx="3"/>')
    for idx, (_, col, lbl) in enumerate(day_specs):
        yy = py0 + 201 + idx * 17
        out.append(f'  <line x1="{px0+70}" y1="{yy}" x2="{px0+86}" y2="{yy}" stroke="{col}" stroke-width="2.2"/>')
        out.append(f'  <text x="{px0+92}" y="{yy+3}" class="legend">{esc(lbl)}</text>')
    out.append(f'  <text x="{px0+70}" y="{py0+251}" class="note">Macro-spatial concentration (n=3,256 counties)</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">Top % of US Counties (Ranked by Cases)</text>')
    out.append(f'  <text x="{px0-36}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-36} {py0+pph/2})" class="axis-label">Cumulative Share of US Cases</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig2(res: dict) -> str:
    W, H = 760, 410
    rows = res["test1_and_2_wallinga_and_lag"]
    out = [svg_header(W, H, "Figure 2: Wallinga-Lipsitch Generation-Interval Shape Bias Across 10 Countries")]
    out.append('  <text x="20" y="24" class="title">Figure 2. Wallinga–Lipsitch Generation-Interval Shape Bias (JHU First Wave, T_g = 5.0d)</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Strictly ordered R₀(a=1 SIR) &lt; R₀(a=2) &lt; R₀(a=3 Erlang) &lt; exp(r T_g). Right: Herd-immunity underestimation ΔHIT (a=3 minus a=1).</text>')

    short = {"United Kingdom": "UK"}
    # Panel A: R0 horizontal bars (a=1 vs a=3 vs exp)
    x0, y0, pw, ph = 85, 65, 310, 290
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    max_r = 5.0
    for tick in [0, 1, 2, 3, 4, 5]:
        xx = x0 + tick / max_r * pw
        out.append(f'  <line x1="{xx:.1f}" y1="{y0}" x2="{xx:.1f}" y2="{y0+ph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+15}" text-anchor="middle" class="tick">{tick}</text>')

    rh = ph / len(rows)
    for idx, d in enumerate(rows):
        ry = y0 + idx * rh + 4
        w1 = min(d["R0_a1_sir"], max_r) / max_r * pw
        w3 = min(d["R0_a3_erlang"], max_r) / max_r * pw
        we = min(d["R0_inf_exp"], max_r) / max_r * pw
        out.append(f'  <rect x="{x0}" y="{ry:.1f}" width="{we:.1f}" height="6" fill="#cbd5e1"/>')
        out.append(f'  <rect x="{x0}" y="{ry+7:.1f}" width="{w3:.1f}" height="6.5" fill="#2563eb"/>')
        out.append(f'  <rect x="{x0}" y="{ry+14:.1f}" width="{w1:.1f}" height="6.5" fill="#ef4444"/>')
        lbl = short.get(d["country"], d["country"])
        out.append(f'  <text x="{x0-6}" y="{ry+14:.1f}" text-anchor="end" class="tick">{esc(lbl)}</text>')

    out.append(f'  <rect x="{x0+155}" y="{y0+ph-56}" width="148" height="50" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{x0+161}" y="{y0+ph-49}" width="10" height="7" fill="#cbd5e1"/>')
    out.append(f'  <text x="{x0+175}" y="{y0+ph-43}" class="legend">exp(r T_g) (a → ∞)</text>')
    out.append(f'  <rect x="{x0+161}" y="{y0+ph-35}" width="10" height="7" fill="#2563eb"/>')
    out.append(f'  <text x="{x0+175}" y="{y0+ph-29}" class="legend">Erlang-3 (a = 3)</text>')
    out.append(f'  <rect x="{x0+161}" y="{y0+ph-21}" width="10" height="7" fill="#ef4444"/>')
    out.append(f'  <text x="{x0+175}" y="{y0+ph-15}" class="legend">Markovian SIR (a = 1)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Inferred Basic Reproduction Number R₀</text>')

    # Panel B: Delta HIT underestimation (percentage points)
    bx0, by0, bpw, bph = 455, 65, 285, 290
    out.append(f'  <rect x="{bx0}" y="{by0}" width="{bpw}" height="{bph}" fill="#f9fafb" stroke="#d1d5db"/>')
    max_dh = 12.0
    for tick in [0, 2, 4, 6, 8, 10, 12]:
        xx = bx0 + tick / max_dh * bpw
        out.append(f'  <line x1="{xx:.1f}" y1="{by0}" x2="{xx:.1f}" y2="{by0+bph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{by0+bph+15}" text-anchor="middle" class="tick">+{tick}pp</text>')

    for idx, d in enumerate(rows):
        ry = by0 + idx * rh + 6
        wd = min(d["delta_hit_pp"], max_dh) / max_dh * bpw
        out.append(f'  <rect x="{bx0}" y="{ry:.1f}" width="{wd:.1f}" height="14" fill="#0f766e" rx="2"/>')
        out.append(f'  <text x="{bx0+wd+4:.1f}" y="{ry+10.5:.1f}" class="tick">+{d["delta_hit_pp"]:.1f}pp</text>')
    out.append(f'  <text x="{bx0+bpw/2}" y="{by0+bph+34}" text-anchor="middle" class="axis-label">SIR Herd-Immunity Underestimation (p_c(a=3) − p_c(a=1))</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig3(res: dict) -> str:
    W, H = 760, 400
    rows = res["test1_and_2_wallinga_and_lag"]
    out = [svg_header(W, H, "Figure 3: Empirical Case-to-Death Surveillance Convolution Lags")]
    out.append('  <text x="20" y="24" class="title">Figure 3. Case-to-Death Surveillance Lag &amp; Testing-Rationing Ascertainment Artifact</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Optimal cross-correlation lag (days) between daily cases and deaths. Right: Peak-to-peak lag revealing negative lags where testing was rationed.</text>')

    short = {"United Kingdom": "UK"}
    # Panel A: Cross-correlation lag (0..18 days)
    x0, y0, pw, ph = 85, 65, 295, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    for tick in [0, 3, 6, 9, 12, 15, 18]:
        xx = x0 + tick / 18.0 * pw
        out.append(f'  <line x1="{xx:.1f}" y1="{y0}" x2="{xx:.1f}" y2="{y0+ph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+15}" text-anchor="middle" class="tick">{tick}d</text>')

    rh = ph / len(rows)
    for idx, d in enumerate(rows):
        ry = y0 + idx * rh + 5
        col = "#1d4ed8" if d["lag_status"] != "testing_rationing_artifact" else "#d97706"
        w_bar = d["xcorr_lag_days"] / 18.0 * pw
        out.append(f'  <rect x="{x0}" y="{ry:.1f}" width="{max(2.0, w_bar):.1f}" height="14" fill="{col}" rx="2"/>')
        out.append(f'  <text x="{x0+max(2.0, w_bar)+4:.1f}" y="{ry+10.5:.1f}" class="tick">{d["xcorr_lag_days"]}d (r={d["xcorr_r"]:.2f})</text>')
        lbl = short.get(d["country"], d["country"])
        out.append(f'  <text x="{x0-6}" y="{ry+11:.1f}" text-anchor="end" class="tick">{esc(lbl)}</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Cross-Correlation Lag Δτ (Days)</text>')

    # Panel B: Peak-to-peak lag (clamped -20..+20, annotate Sweden -55d)
    bx0, by0, bpw, bph = 445, 65, 295, 270
    out.append(f'  <rect x="{bx0}" y="{by0}" width="{bpw}" height="{bph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def psx(v): return bx0 + (max(-20, min(20, v)) + 20) / 40.0 * bpw
    z0 = psx(0)
    for tick in [-20, -10, 0, 10, 20]:
        xx = psx(tick)
        out.append(f'  <line x1="{xx:.1f}" y1="{by0}" x2="{xx:.1f}" y2="{by0+bph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{by0+bph+15}" text-anchor="middle" class="tick">{tick:+d}d</text>')
    out.append(f'  <line x1="{z0:.1f}" y1="{by0}" x2="{z0:.1f}" y2="{by0+bph}" stroke="#374151" stroke-width="1.3"/>')

    for idx, d in enumerate(rows):
        ry = by0 + idx * rh + 5
        pk = d["peak_lag_days"]
        x_end = psx(pk)
        col = "#0f766e" if pk > 0 else "#dc2626"
        rx = min(z0, x_end)
        rw = max(2.0, abs(x_end - z0))
        out.append(f'  <rect x="{rx:.1f}" y="{ry:.1f}" width="{rw:.1f}" height="14" fill="{col}" rx="2"/>')
        tx = x_end + 4 if pk >= 0 else x_end - 4
        anch = "start" if pk >= 0 else "end"
        if pk < -20:
            tx, anch = bx0 + 6, "start"
        out.append(f'  <text x="{tx:.1f}" y="{ry+10.5:.1f}" text-anchor="{anch}" class="tick">{pk:+d}d</text>')

    out.append(f'  <rect x="{bx0+8}" y="{by0+8}" width="136" height="36" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{bx0+14}" y="{by0+15}" width="10" height="8" fill="#0f766e"/>')
    out.append(f'  <text x="{bx0+28}" y="{by0+22}" class="legend">Positive lead (cases first)</text>')
    out.append(f'  <rect x="{bx0+14}" y="{by0+29}" width="10" height="8" fill="#dc2626"/>')
    out.append(f'  <text x="{bx0+28}" y="{by0+36}" class="legend">Testing-rationing artifact</text>')
    out.append(f'  <text x="{bx0+bpw/2}" y="{by0+bph+34}" text-anchor="middle" class="axis-label">Peak-to-Peak Lag (Death Peak − Case Peak)</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig4(_res: dict) -> str:
    W, H = 760, 400
    out = [svg_header(W, H, "Figure 4: Targeted Superspreader Control Leverage & Lead-Time Burden Reduction")]
    out.append('  <text x="20" y="24" class="title">Figure 4. Targeted Superspreader Control Leverage &amp; Early-Warning Lead-Time Savings</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Effective R under targeted vs. equal-budget uniform control (θ = 0.2, m = 9). Right: Burden saved (ρ^(Δτ)) by Δτ days of early-warning lead time.</text>')

    # Panel A: Targeted vs Uniform control for theta=0.2, m=9, u in [0, 0.55]
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    theta, m = 0.2, 9.0
    mc = (1 - theta) + theta * m
    sm = (1 - theta) + theta * m * m
    R_base = sm / mc  # 85/13 ≈ 6.538
    us = [i * 0.01 for i in range(56)]
    def sx(u): return x0 + u / 0.55 * pw
    def sy(r): return y0 + ph - r / 7.0 * ph

    for tick in [0, 1, 2, 3, 4, 5, 6, 7]:
        yy = sy(tick)
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick}</text>')
    for u in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5]:
        xx = sx(u)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{int(u*100)}%</text>')

    pts_u = " ".join(f"{sx(u):.1f},{sy((1 - u) * R_base):.1f}" for u in us)
    pts_t = " ".join(
        f"{sx(u):.1f},{sy(((1 - theta) + theta * (m - u * mc / theta) ** 2) / ((1 - u) * mc)):.1f}"
        for u in us
    )
    out.append(f'  <polyline points="{pts_u}" fill="none" stroke="#dc2626" stroke-width="2.3" stroke-dasharray="5,3"/>')
    out.append(f'  <polyline points="{pts_t}" fill="none" stroke="#0f766e" stroke-width="2.5"/>')
    out.append(f'  <rect x="{x0+115}" y="{y0+12}" width="190" height="50" fill="#fff" fill-opacity="0.94" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <line x1="{x0+123}" y1="{y0+26}" x2="{x0+141}" y2="{y0+26}" stroke="#dc2626" stroke-width="2.2" stroke-dasharray="5,3"/>')
    out.append(f'  <text x="{x0+147}" y="{y0+29}" class="legend">Uniform control R_unif(u)</text>')
    out.append(f'  <line x1="{x0+123}" y1="{y0+44}" x2="{x0+141}" y2="{y0+44}" stroke="#0f766e" stroke-width="2.4"/>')
    out.append(f'  <text x="{x0+147}" y="{y0+47}" class="legend">Targeted control R_targ(u)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Population-Weighted Contact Reduction Budget u</text>')
    out.append(f'  <text x="18" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 18 {y0+ph/2})" class="axis-label">Next-Generation Spectral Multiplier</text>')

    # Panel B: Burden reduction multiplier exp(r * dtau) vs lead time dtau = 0..16 days
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    dts = list(range(0, 17))
    max_y = 25.0
    def psx(dt): return px0 + dt / 16.0 * ppw
    def psy(v): return py0 + pph - min(v, max_y) / max_y * pph

    for tick in [0, 5, 10, 15, 20, 25]:
        yy = psy(tick)
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick}×</text>')
    for dt in [0, 4, 8, 12, 16]:
        xx = psx(dt)
        out.append(f'  <line x1="{xx:.1f}" y1="{py0+pph}" x2="{xx:.1f}" y2="{py0+pph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{py0+pph+16}" text-anchor="middle" class="tick">{dt}d</text>')

    r_specs = [
        (0.221, "#dc2626", "Germany (r=0.221/d, 14d ⇒ 22.1×)"),
        (0.180, "#2563eb", "Italy (r=0.180/d, 14d ⇒ 12.4×)"),
        (0.094, "#0f766e", "Japan (r=0.094/d, 14d ⇒ 3.7×)"),
    ]
    for r, col, _ in r_specs:
        pts = " ".join(f"{psx(dt):.1f},{psy(math.exp(r * dt)):.1f}" for dt in dts if math.exp(r * dt) <= max_y + 2)
        out.append(f'  <polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2.3"/>')

    out.append(f'  <rect x="{px0+10}" y="{py0+12}" width="218" height="60" fill="#fff" fill-opacity="0.94" stroke="#d1d5db" rx="3"/>')
    for idx, (_, col, lbl) in enumerate(r_specs):
        yy = py0 + 26 + idx * 17
        out.append(f'  <line x1="{px0+18}" y1="{yy}" x2="{px0+34}" y2="{yy}" stroke="{col}" stroke-width="2.2"/>')
        out.append(f'  <text x="{px0+40}" y="{yy+3}" class="legend">{esc(lbl)}</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">Early-Warning Lead Time Δτ (Days)</text>')
    out.append(f'  <text x="{px0-36}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-36} {py0+pph/2})" class="axis-label">Burden Multiplier exp(r Δτ)</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def main():
    res = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    figs = {
        "fig1_superspreading_extinction_pareto.svg": make_fig1(res),
        "fig2_wallinga_lipsitch_bias.svg": make_fig2(res),
        "fig3_surveillance_lag_countries.svg": make_fig3(res),
        "fig4_targeted_control_leadtime.svg": make_fig4(res),
    }
    for name, content in figs.items():
        p = FIG_DIR / name
        p.write_text(content, encoding="utf-8")
        print(f"Wrote {p.name} ({len(content)} bytes)")


if __name__ == "__main__":
    main()
