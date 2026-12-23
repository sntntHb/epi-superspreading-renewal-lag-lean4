# Overdispersed Superspreading, Wallinga–Lipsitch Generation-Interval Bias, and Surveillance-Lag Deconvolution (Lean 4 & Open-Data Validation)

[![Verify Lean 4](https://github.com/sntntHb/epi-superspreading-renewal-lag-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/epi-superspreading-renewal-lag-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25568924.svg)](https://doi.org/10.5281/zenodo.25568924)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

A standalone Lean 4.36.0 mathematical epidemiology formalization and reproducible real open-data validation study covering:
1. **Lloyd-Smith Negative-Binomial Superspreading Extinction & Variance Paradox** (`0 < q_2 < 1/R_0 = q_1 < q_{1/2} < 1` + `Var(Z) = R_0(1 + R_0/k)`);
2. **Two-Stratum Superspreader Spectral Amplification & Targeted Control Leverage** (`CV^2 > 0`, `R_0^{het} > E[c]`, targeted control strictly dominates equal-budget uniform control);
3. **All-Shape Wallinga–Lipsitch Renewal-Equation Generation-Interval Hierarchy** (`(1 + x/a)^a < (1 + x/(a+1))^{a+1}` for all `a ≥ 1`, proving Markovian SIR strictly underestimates both `R_0` and `p_c = 1 - 1/R_0`);
4. **Surveillance Convolution Lag, False-Alarm Persistence, & Early-Warning Lead-Time Burden Reduction** (`Y_t < I_t`, `Y_{t+1}/Y_t > R_low`, and exponential burden savings `ρ^{Δτ}`).

## Verification & Metrics

- **Standalone Lean 4.36.0 (`Init`-only):** [`SuperspreadingRenewalLag.lean`](SuperspreadingRenewalLag.lean) — `2,080` lines, `181` theorems, `46` definitions, **`556` audited declarations**, `0` errors, `0` warnings, `0` forbidden tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Independent Exact-Rational Verification:** [`verify_all.py`](verify_all.py) — `10,000` randomized `Fraction` trials + 5 certified `RatQ` pathogen/lag witnesses.
- **Open-Data Empirical Validation:** [`scripts/validate_open_data.py`](scripts/validate_open_data.py) on JHU CSSE Global Confirmed/Deaths (10 nations) and 3,256 US Counties (`data/validation_results.json`):
  - Markovian SIR (`a=1`) underestimates Erlang-3 (`a=3`) herd-immunity threshold by **`+7.1` to `+10.5` pp** across Italy, UK, France, Germany, Spain, and the US;
  - Clean case-to-death cross-correlation lags of **`13`–`14` days** in Germany (`r=0.978`), Japan (`r=0.946`), and India (`r=0.990`);
  - Extreme US macro-spatial concentration: **`80%` of cases in top `2.70%`–`5.93%` of counties** (`k_hat ∈ [0.0115, 0.0287]`).

## Scope, Empirical Caveats & Limitations

This repository is a **mathematical epidemiology formalization and open-data empirical validation study**, NOT a claim of resolving empirical epidemiology by formal proof alone. Empirical caveats are explicitly documented in [`paper/PAPER.md`](paper/PAPER.md), including negative apparent case-to-death peak lags in the UK, France, and Sweden due to early test rationing, and the distinction between macro-spatial county `k_hat` and individual-level superspreading `k`.

## Reproducible Verification

```bash
lean SuperspreadingRenewalLag.lean
python3 verify_all.py
python3 scripts/validate_open_data.py
python3 scripts/generate_figures.py
```

## Paper & Figures

- Manuscript: [`paper/PAPER.md`](paper/PAPER.md) | [`paper/manuscript.tex`](paper/manuscript.tex) | [`paper/manuscript.pdf`](paper/manuscript.pdf)
- Vector SVGs: [`figures/fig1_superspreading_extinction_pareto.svg`](figures/fig1_superspreading_extinction_pareto.svg), [`figures/fig2_wallinga_lipsitch_bias.svg`](figures/fig2_wallinga_lipsitch_bias.svg), [`figures/fig3_surveillance_lag_countries.svg`](figures/fig3_surveillance_lag_countries.svg), [`figures/fig4_targeted_control_leadtime.svg`](figures/fig4_targeted_control_leadtime.svg)

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25568924`](https://doi.org/10.5281/zenodo.25568924)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25568923`](https://doi.org/10.5281/zenodo.25568923)
