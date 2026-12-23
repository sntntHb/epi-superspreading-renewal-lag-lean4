#!/usr/bin/env python3
"""Build a self-contained print-ready HTML manuscript embedding all four vector SVG figures
for headless Chrome PDF compilation (`paper/manuscript.pdf`).
"""

import html
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "validation_results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
OUT_HTML = ROOT / "paper" / "manuscript_print.html"


def load_svg(name: str) -> str:
    return (FIG_DIR / name).read_text(encoding="utf-8")


def main():
    t1_rows = []
    status_lbl = {
        "clean_positive_lag": "Clean positive lag",
        "testing_rationing_artifact": "Test-rationing artifact",
        "positive_xcorr_unfinished_peak": "Unfinished peak",
    }
    for d in DATA["test1_and_2_wallinga_and_lag"]:
        t1_rows.append(
            f"<tr><td>{html.escape(d['country'])}</td><td>{d['r_per_day']:.3f}</td>"
            f"<td>{d['R0_a1_sir']:.2f}</td><td>{d['R0_a2_erlang']:.2f}</td>"
            f"<td><strong>{d['R0_a3_erlang']:.2f}</strong></td><td>{d['R0_inf_exp']:.2f}</td>"
            f"<td><strong>+{d['delta_hit_pp']:.1f}pp</strong></td>"
            f"<td>{d['xcorr_lag_days']}d ({d['xcorr_r']:.2f})</td>"
            f"<td>{d['peak_lag_days']:+d}d</td><td>{status_lbl[d['lag_status']]}</td></tr>"
        )

    co_rows = []
    for dk in ["day_60", "day_90", "day_120"]:
        c = DATA["test3_us_county_overdispersion"][dk]
        co_rows.append(
            f"<tr><td>{html.escape(c['label'])}</td><td>{c['n_counties']:,}</td><td>{c['mean']:.1f}</td>"
            f"<td>{c['cv2']:.2f}</td><td><strong>{c['nb_k_hat']:.4f}</strong></td>"
            f"<td><strong>{c['top20pct_case_share_pct']:.1f}%</strong></td>"
            f"<td><strong>{c['pct_counties_for_80pct']:.2f}%</strong> ({c['counties_for_80pct']})</td>"
            f"<td>{c['zero_case_pct']:.1f}%</td></tr>"
        )

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Overdispersed Superspreading, Wallinga–Lipsitch Bias, and Surveillance-Lag Deconvolution</title>
<style>
  @page {{ size: A4; margin: 17mm 16mm 17mm 16mm; }}
  body {{ font-family: 'Georgia', 'Times New Roman', serif; font-size: 10.1pt; line-height: 1.45; color: #111827; max-width: 780px; margin: 0 auto; }}
  h1 {{ font-size: 15.8pt; line-height: 1.25; text-align: center; margin-bottom: 6px; color: #0f172a; }}
  .meta {{ text-align: center; font-size: 9.3pt; color: #475569; margin-bottom: 14px; font-family: system-ui, sans-serif; }}
  .abstract {{ background: #f8fafc; border-left: 3.5px solid #1d4ed8; padding: 10px 14px; margin: 12px 0 16px 0; font-size: 9.5pt; }}
  h2 {{ font-size: 12pt; color: #0f172a; border-bottom: 1px solid #cbd5e1; padding-bottom: 3px; margin-top: 16px; page-break-after: avoid; }}
  .thm {{ background: #f9fafb; border: 1px solid #e2e8f0; border-left: 3px solid #0f766e; padding: 8px 12px; margin: 9px 0; page-break-inside: avoid; }}
  .thm-title {{ font-weight: 700; color: #0f172a; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 8.5pt; margin: 10px 0 14px 0; font-family: system-ui, sans-serif; page-break-inside: avoid; }}
  th, td {{ border-bottom: 1px solid #e2e8f0; padding: 4.5px 5.5px; text-align: left; }}
  th {{ background: #f1f5f9; font-weight: 700; color: #0f172a; }}
  .fig {{ margin: 13px 0; text-align: center; page-break-inside: avoid; }}
  .fig svg {{ max-width: 100%; height: auto; }}
  .cap {{ font-size: 8.7pt; color: #475569; font-family: system-ui, sans-serif; margin-top: 4px; text-align: left; }}
  .caveat {{ background: #fffbeb; border: 1px solid #fde68a; border-left: 3.5px solid #d97706; padding: 9px 13px; margin: 10px 0; font-size: 9.4pt; page-break-inside: avoid; }}
  code {{ font-family: 'Consolas', monospace; font-size: 8.7pt; background: #f1f5f9; padding: 1px 3px; border-radius: 2px; }}
</style>
</head>
<body>
<h1>Overdispersed Superspreading Branching Processes, Wallinga–Lipsitch Generation-Interval Bias, and Surveillance-Lag Deconvolution:<br/>Lean 4 Formalization and Multi-Country Open-Data Validation</h1>
<div class="meta">
  <strong>Keito Takeyama</strong> &nbsp;|&nbsp; December 23, 2026 &nbsp;|&nbsp; Release <code>v1.0.0</code><br/>
  Lean 4.36.0 (<code>Init</code>-only, 2,080 lines, 181 theorems, 556 audited declarations, 0 warnings, standard axioms only)<br/>
  Repository: <code>https://github.com/sntntHb/epi-superspreading-renewal-lag-lean4</code>
</div>

<div class="abstract">
  <strong>Abstract.</strong> Real-time outbreak control depends on three mathematical pillars: negative-binomial superspreading extinction, Wallinga–Lipsitch renewal inference of <i>R</i><sub>0</sub> from growth rate <i>r</i>, and lagged surveillance streams. We formalize all three in standalone Lean 4.36.0 (<code>SuperspreadingRenewalLag.lean</code>, 0 external imports, 556 audited declarations, standard axioms only) over an arbitrary ordered field and cross-check via 10,000 randomized exact-rational trials. We prove: (1) the strict dispersion extinction hierarchy 0 &lt; <i>q</i><sub>2</sub> &lt; 1/<i>R</i><sub>0</sub> = <i>q</i><sub>1</sub> &lt; <i>q</i><sub>1/2</sub> &lt; 1 alongside the variance paradox Var(<i>Z</i>) = <i>R</i><sub>0</sub>(1 + <i>R</i><sub>0</sub>/<i>k</i>); (2) exact two-stratum CV<sup>2</sup> spectral amplification and strict dominance of targeted superspreader control over equal-budget uniform control; (3) all-shape Wallinga–Lipsitch monotonicity (1 + <i>x</i>/<i>a</i>)<sup><i>a</i></sup> &lt; (1 + <i>x</i>/(<i>a</i>+1))<sup><i>a</i>+1</sup> for all <i>a</i> &ge; 1 via strict Bernoulli inequality, proving Markovian SIR (<i>a</i> = 1) strictly underestimates both <i>R</i><sub>0</sub> and herd-immunity threshold <i>p</i><sub>c</sub>; and (4) growth-phase under-reporting, post-intervention false-alarm persistence, and exponential lead-time savings &rho;<sup>&Delta;&tau;</sup>. Empirical validation on JHU CSSE COVID-19 Global Confirmed/Deaths and 3,256 US Counties quantifies +7.1 to +10.5 pp SIR HIT underestimation, 13–14 day case-to-death lags in Germany/Japan/India, and extreme US county concentration (80% of cases in top 2.7%–5.9% of counties), while transparently documenting test-rationing negative peak lags in UK/France/Sweden.
</div>

<h2>1. Machine-Checked Theorems in Standalone Lean 4.36.0</h2>

<div class="thm">
  <span class="thm-title">Theorem 1 (Dispersion Extinction Hierarchy &amp; Variance Paradox — <code>extinction_hierarchy_master</code>, <code>nbVariance_strict_anti_k</code>).</span>
  Over any ordered field <i>K</i> and for every <i>R</i><sub>0</sub> &gt; 1, exact algebraic factorizations of the negative-binomial extinction fixed points at <i>k</i> &isin; {{1/2, 1, 2}} yield 0 &lt; <i>q</i><sub>2</sub> &lt; 1/<i>R</i><sub>0</sub> = <i>q</i><sub>1</sub> &lt; <i>q</i><sub>1/2</sub> &lt; 1, while offspring variance Var(<i>Z</i>) = <i>R</i><sub>0</sub>(1 + <i>R</i><sub>0</sub>/<i>k</i>) strictly increases as <i>k</i> decreases.
</div>

<div class="thm">
  <span class="thm-title">Theorem 2 (Two-Stratum Spectral Amplification &amp; Targeted Control Leverage — <code>R0Het_strictly_gt_meanContact</code>, <code>targeted_control_strictly_beats_uniform</code>).</span>
  For superspreader fraction 0 &lt; &theta; &lt; 1 with contact multiplier <i>m</i> &gt; 1, E[<i>c</i><sup>2</sup>] &minus; E[<i>c</i>]<sup>2</sup> = &theta;(1&minus;&theta;)(<i>m</i>&minus;1)<sup>2</sup> &gt; 0, so E[<i>c</i><sup>2</sup>]/E[<i>c</i>] &gt; E[<i>c</i>]. For any feasible population-weighted contact reduction <i>u</i> &isin; (0, 1) keeping superspreaders at or above baseline, targeted control strictly outperforms uniform control of the exact same population-weighted contact cost.
</div>

<div class="thm">
  <span class="thm-title">Theorem 3 (All-Shape Wallinga–Lipsitch Monotonicity — <code>wallingaR0_strict_mono</code>, <code>sir_underestimates_R0_and_HIT</code>).</span>
  Using the strict Bernoulli inequality 1 &minus; <i>n</i>&delta; &lt; (1&minus;&delta;)<sup><i>n</i></sup> (<i>n</i> &ge; 2, 0 &lt; &delta; &lt; 1), for every <i>x</i> = <i>rT<sub>g</sub></i> &gt; 0 and all integers 1 &le; <i>a</i> &lt; <i>b</i>, (1 + <i>x</i>/<i>a</i>)<sup><i>a</i></sup> &lt; (1 + <i>x</i>/<i>b</i>)<sup><i>b</i></sup> and <i>p</i><sub>c</sub>(<i>x</i>, <i>a</i>) &lt; <i>p</i><sub>c</sub>(<i>x</i>, <i>b</i>). Markovian SIR (<i>a</i> = 1) strictly underestimates both <i>R</i><sub>0</sub> and <i>p</i><sub>c</sub> for every Erlang shape <i>a</i> &ge; 2, with exact Erlang-2 gap <i>R</i><sub>0</sub>(<i>x</i>, 2) &minus; <i>R</i><sub>0</sub>(<i>x</i>, 1) = <i>x</i><sup>2</sup>/4.
</div>

<div class="thm">
  <span class="thm-title">Theorem 4 (Surveillance Lag, False-Alarm Persistence, &amp; Lead-Time Savings — <code>obs_incidence_strictly_lt_true_growth</code>, <code>obs_Rt_exceeds_true_after_drop</code>, <code>lead_time_burden_strictly_reduced</code>).</span>
  Under any positive lag kernel <i>Y<sub>t</sub></i> = <i>w</i><sub>0</sub><i>I<sub>t</sub></i> + <i>w</i><sub>1</sub><i>I</i><sub><i>t</i>&minus;1</sub> (<i>w</i><sub>0</sub> + <i>w</i><sub>1</sub> = 1, <i>w</i><sub>1</sub> &gt; 0), growth-phase observations strictly lag true incidence (<i>Y<sub>t</sub></i> &lt; <i>I<sub>t</sub></i>), post-intervention observed ratios strictly exceed true <i>R</i><sub>low</sub>, and &Delta;&tau; days of early-warning lead time save a factor &rho;<sup>&Delta;&tau;</sup> in incidence at trigger.
</div>

<div class="fig">
  {load_svg("fig1_superspreading_extinction_pareto.svg")}
  <div class="cap"><strong>Figure 1.</strong> Negative-binomial extinction hierarchy <i>q</i><sub>ext</sub>(<i>R</i><sub>0</sub>, <i>k</i>) (left) and empirical JHU US 3,256-county case concentration curves at Days 60, 90, and 120 (right).</div>
</div>

<h2>2. Multi-Country &amp; 3,256-County Real Open-Data Validation</h2>

<table>
  <thead>
    <tr><th>Country</th><th><i>r</i> (/d)</th><th><i>R</i><sub>0</sub>(<i>a</i>=1)</th><th><i>R</i><sub>0</sub>(<i>a</i>=2)</th><th><i>R</i><sub>0</sub>(<i>a</i>=3)</th><th><i>e<sup>rT<sub>g</sub></sup></i></th><th>&Delta;HIT</th><th>XCorr Lag (<i>r</i>)</th><th>Peak Lag</th><th>Regime</th></tr>
  </thead>
  <tbody>
    {"".join(t1_rows)}
  </tbody>
</table>

<div class="fig">
  {load_svg("fig2_wallinga_lipsitch_bias.svg")}
  <div class="cap"><strong>Figure 2.</strong> Empirical Wallinga–Lipsitch generation-interval shape bias across 10 countries (<i>T<sub>g</sub></i> = 5.0d), showing systematic Markovian SIR underestimation of <i>R</i><sub>0</sub> (left) and implied herd-immunity threshold <i>p</i><sub>c</sub> (right).</div>
</div>

<div class="fig">
  {load_svg("fig3_surveillance_lag_countries.svg")}
  <div class="cap"><strong>Figure 3.</strong> Empirical case-to-death cross-correlation lags (left) and peak-to-peak lags (right), contrasting clean 13–14d lead times in Germany, Japan, and India with test-rationing artifacts in the UK, France, and Sweden.</div>
</div>

<table>
  <thead>
    <tr><th>US County Snapshot</th><th>Counties</th><th>Mean</th><th>CV<sup>2</sup></th><th>NB <i>k&#770;</i></th><th>Top-20% Share</th><th>80% in Top %</th><th>Zero-Case %</th></tr>
  </thead>
  <tbody>
    {"".join(co_rows)}
  </tbody>
</table>

<div class="fig">
  {load_svg("fig4_targeted_control_leadtime.svg")}
  <div class="cap"><strong>Figure 4.</strong> Two-stratum targeted vs. equal-budget uniform control leverage (left) and exponential trigger-burden multiplier exp(<i>r</i>&Delta;&tau;) saved by early-warning lead time (right).</div>
</div>

<h2>3. Scope, Empirical Caveats, and Limitations</h2>
<div class="caveat">
  <strong>Honest Scientific Boundaries &amp; Empirical Caveats:</strong>
  <ol style="margin: 5px 0 0 18px; padding: 0;">
    <li><strong>Formal vs. Empirical Scope:</strong> Lean 4.36.0 machine-checks the mathematical theorems of the deterministic branching, renewal, and convolution-lag equations, not stationarity of real epidemics.</li>
    <li><strong>Test-Rationing Artifact (UK, France, Sweden):</strong> Rationed early testing followed by post-peak test expansion produces 0d or negative apparent case-to-death peak lags (&minus;9d UK/France, &minus;55d Sweden), motivating testing-independent wastewater/sentinel surveillance.</li>
    <li><strong>Macro-Spatial <i>k&#770;</i> vs. Individual <i>k</i>:</strong> County-level <i>k&#770;</i> &isin; [0.0115, 0.0287] combines population-size heterogeneity, hub connectivity, and arrival timing, and is distinct from individual secondary-case dispersion (<i>k</i><sub>indiv</sub> &approx; 0.1–0.5).</li>
  </ol>
</div>

<h2>4. References</h2>
<ol style="font-size: 9pt; line-height: 1.4;">
  <li>Lloyd-Smith, J. O., et al. (2005). Superspreading and the effect of individual variation on disease emergence. <em>Nature</em>, 438, 355–359.</li>
  <li>Wallinga, J., &amp; Lipsitch, M. (2007). How generation intervals shape the relationship between growth rates and reproductive numbers. <em>Proc. R. Soc. B</em>, 274, 599–604.</li>
  <li>Cori, A., et al. (2013). A new framework and software to estimate time-varying reproduction numbers during epidemics. <em>Am. J. Epidemiol.</em>, 178(9), 1505–1512.</li>
  <li>Dong, E., Du, H., &amp; Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. <em>Lancet Infect. Dis.</em>, 20(5), 533–534.</li>
</ol>
</body>
</html>
"""
    OUT_HTML.write_text(doc, encoding="utf-8")
    print(f"Wrote {OUT_HTML} ({len(doc)} bytes)")


if __name__ == "__main__":
    main()
