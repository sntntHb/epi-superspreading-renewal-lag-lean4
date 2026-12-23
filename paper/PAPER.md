# Overdispersed Superspreading Branching Processes, Wallinga–Lipsitch Generation-Interval Bias, and Surveillance-Lag Deconvolution in Mathematical Epidemiology: Lean 4 Formalization and Multi-Country Open-Data Validation

**Author:** Keito Takeyama  
**Date:** December 23, 2026  
**Repository:** [https://github.com/sntntHb/epi-superspreading-renewal-lag-lean4](https://github.com/sntntHb/epi-superspreading-renewal-lag-lean4)  
**Toolchain:** Lean 4.36.0 (`Init`-only, 2,080 lines, 181 theorems, 46 definitions, 556 audited declarations, 0 errors, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only)

---

## Abstract

Real-time outbreak assessment relies on three foundational pillars of mathematical epidemiology: (i) branching-process extinction and superspreading dispersion ($k$), (ii) renewal-equation inference of $R_0$ from the early exponential growth rate $r$ (Wallinga–Lipsitch), and (iii) lagged surveillance streams (clinical cases, hospitalizations, deaths, wastewater). Classical Markovian SIR approximations silently assume homogeneous transmission ($k \to \infty$), exponential generation intervals (Erlang shape $a = 1$), and instantaneous observation — introducing systematic, directional biases in extinction risk, intervention targeting, $R_0$ / herd-immunity estimation, and turning-point detection.

We formalize all three pillars in a standalone Lean 4.36.0 library (`SuperspreadingRenewalLag.lean`, `Init`-only, 0 external imports, 556 audited declarations, standard axioms only) over an arbitrary ordered field (`RenewalEpidemicField K`) and cross-check every result via 10,000 randomized exact-rational trials (`verify_all.py`). Formally, we prove:
1. **Strict Dispersion Extinction Hierarchy & Variance Paradox:** Exact algebraic factorizations of the negative-binomial extinction fixed point for $k \in \{1/2, 1, 2\}$ yielding $0 < q_2 < 1/R_0 = q_1 < q_{1/2} < 1$ for every $R_0 > 1$, while offspring variance $\mathrm{Var}(Z) = R_0(1 + R_0/k)$ strictly increases as $k$ decreases.
2. **Two-Stratum Spectral Amplification & Targeted Control Leverage:** Exact $\mathrm{CV}^2 = \theta(1-\theta)(m-1)^2 / ((1-\theta)+\theta m)^2 > 0$, $R_0^{\mathrm{het}} > \mathbb{E}[c]$, and strict dominance of targeted superspreader control over equal-budget uniform control whenever $m > 1$.
3. **All-Shape Wallinga–Lipsitch Monotonicity ($\forall a \ge 1$):** Pure-algebraic proof (via strict Bernoulli inequality) that $(1 + x/a)^a < (1 + x/(a+1))^{a+1}$ for all $x = r T_g > 0$ and every Erlang shape $a \ge 1$, proving that Markovian SIR ($a = 1$) strictly underestimates both $R_0$ and the required vaccination threshold $p_c = 1 - 1/R_0$ for all $a \ge 2$.
4. **Surveillance Convolution Lag, False-Alarm Persistence, & Lead-Time Savings:** Any positive reporting lag ($w_1 > 0$) causes growth-phase under-reporting ($Y_t < I_t$), post-intervention false-alarm persistence ($Y_{t+1}/Y_t > R_{\mathrm{low}}$), and exponential trigger-burden inflation $\rho^{\Delta\tau}$.

Empirical validation against three public **JHU CSSE COVID-19** open datasets (Global Confirmed, Global Deaths, and 3,256 US Counties) demonstrates: (a) Markovian SIR ($a=1$) underestimates Erlang-3 ($a=3$) herd-immunity thresholds by `+7.1` to `+10.5` percentage points across the US, Spain, Germany, UK, and Italy; (b) clean case-to-death cross-correlation lags of `13`–`14` days in Germany ($r=0.978$), Japan ($r=0.946$), and India ($r=0.990$); and (c) extreme macro-spatial overdispersion across 3,256 US counties (`80%` of cases concentrated in the top `2.7%`–`5.9%` of counties, $\hat{k} \in [0.0115, 0.0287]$). We transparently document empirical caveats, notably negative apparent case-to-death peak lags in the UK, France, and Sweden driven by early testing rationing.

---

## 1. Machine-Checked Theorems (`SuperspreadingRenewalLag.lean`)

### 1.1 Lloyd-Smith Negative-Binomial Extinction Hierarchy & Variance Paradox
For a negative-binomial offspring distribution with mean $R_0 > 1$ and dispersion $k > 0$, the extinction probability $q \in (0, 1)$ satisfies $q(1 + \frac{R_0}{k}(1 - q))^k = 1$.
- **Theorem 1 (`ext_poly_kHalf_factor`, `ext_poly_k1_factor`, `ext_poly_k2_factor`):** Exact polynomial factorizations isolate $(q - 1)$ at $k \in \{1/2, 1, 2\}$, reducing extinction to $1 + q - 2 R_0 q^2 = 0$ ($k = 1/2$), $1 - R_0 q = 0$ ($k = 1$), and $u^2 q^2 - (u^2 + 2u) q + 1 = 0$ ($k = 2, u = R_0/2$).
- **Theorem 2 (`extinction_hierarchy_master`, `nbVariance_strict_anti_k`):** For every $R_0 > 1$,
  $$0 < q_2 < \frac{1}{R_0} = q_1 < q_{1/2} < 1, \qquad \text{while} \qquad \mathrm{Var}(Z; R_0, k_2) < \mathrm{Var}(Z; R_0, k_1) \quad (0 < k_1 < k_2).$$
  Thus stronger superspreading (smaller $k$) simultaneously raises stochastic extinction probability and offspring variance (the **Superspreading Paradox**).

![Figure 1: Superspreading Extinction Hierarchy and US County Pareto Concentration](../figures/fig1_superspreading_extinction_pareto.svg)

### 1.2 Two-Stratum Spectral Amplification & Targeted Control Leverage
In a two-stratum proportionate-mixing network (fraction $\theta$ superspreaders with contact multiplier $m > 1$, fraction $1-\theta$ baseline with rate $1$):
- **Theorem 3 (`two_stratum_var_exact`, `R0Het_strictly_gt_meanContact`):** $\mathbb{E}[c^2] - \mathbb{E}[c]^2 = \theta(1-\theta)(m-1)^2 > 0$, hence $\mathrm{CV}^2 > 0$ and next-generation spectral multiplier $\mathbb{E}[c^2]/\mathbb{E}[c] > \mathbb{E}[c]$.
- **Theorem 4 (`targeted_control_strictly_beats_uniform`):** For any population-weighted contact-reduction budget $u \in (0, 1)$ that does not push superspreaders below baseline ($m - u \mathbb{E}[c]/\theta \ge 1$), targeting superspreaders yields a strictly lower effective reproduction number than uniform control of the exact same population-weighted contact cost.

### 1.3 All-Shape Wallinga–Lipsitch Renewal Hierarchy ($\forall a \ge 1$)
For an Erlang($a$) generation-interval distribution with dimensionless growth product $x = r T_g > 0$, Euler–Lotka gives $R_0(x, a) = (1 + x/a)^a$ and $p_c(x, a) = 1 - 1/R_0(x, a)$.
- **Theorem 5 (`bernoulli_strict_lt`, `wallingaR0_strict_mono_succ`, `wallingaR0_strict_mono`):** Proved purely algebraically over any ordered field $K$ via strict Bernoulli inequality $1 - n\delta < (1-\delta)^n$ ($\forall n \ge 2, 0 < \delta < 1$):
  $$\forall x > 0,\ \forall 1 \le a < b,\qquad \left(1 + \frac{x}{a}\right)^a < \left(1 + \frac{x}{b}\right)^b.$$
- **Theorem 6 (`sir_underestimates_R0_and_HIT`, `wallingaR0_gap_2_1`):** For every $a \ge 2$, Markovian SIR ($a = 1$) strictly underestimates both $R_0$ and $p_c = 1 - 1/R_0$, with exact Erlang-2 gap $R_0(x, 2) - R_0(x, 1) = x^2 / 4$.

### 1.4 Surveillance Convolution Lag & Lead-Time Burden Reduction
- **Theorem 7 (`obs_incidence_strictly_lt_true_growth`, `obs_Rt_exceeds_true_after_drop`, `lead_time_burden_strictly_reduced`):** Under any positive lag kernel $Y_t = w_0 I_t + w_1 I_{t-1}$ ($w_0 + w_1 = 1, w_1 > 0$), (a) during growth ($\rho > 1$), $Y_t < I_t$; (b) after an abrupt transmission drop $R_{\mathrm{high}} \to R_{\mathrm{low}}$, observed $Y_{t+1}/Y_t > R_{\mathrm{low}}$ strictly (false-alarm persistence); and (c) triggering intervention $\Delta\tau \ge 1$ days earlier strictly reduces incidence at trigger by factor $\rho^{\Delta\tau}$.

---

## 2. Multi-Country & 3,256-County Real Open-Data Validation

Reproduced from three public JHU CSSE COVID-19 time-series datasets (`scripts/validate_open_data.py`, SHA-256 checksums recorded in `data/validation_results.json`):

### 2.1 Wallinga–Lipsitch $R_0$ / HIT Bias & Case-to-Death Surveillance Lag ($T_g = 5.0$ days)

| Country | Early $r$ (/d) | $R_0^{(a=1)}$ SIR | $R_0^{(a=2)}$ | $R_0^{(a=3)}$ Erlang | $e^{r T_g}$ | $\Delta$HIT ($a=3$ vs $1$) | XCorr Lag ($r$) | Peak Lag | Lag Regime |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **US** | 0.310 | 2.55 | 3.15 | 3.49 | 4.71 | **+10.5 pp** | 3d (0.964) | +13d | Clean positive lag |
| **Spain** | 0.234 | 2.17 | 2.51 | 2.69 | 3.22 | **+8.8 pp** | 3d (0.934) | +3d | Clean positive lag |
| **Germany** | 0.221 | 2.10 | 2.41 | 2.56 | 3.01 | **+8.5 pp** | **14d** (0.978) | **+16d** | Clean positive lag |
| **UK** | 0.193 | 1.96 | 2.20 | 2.31 | 2.62 | **+7.6 pp** | 0d (0.945) | −9d | Testing-rationing artifact |
| **France** | 0.190 | 1.95 | 2.17 | 2.28 | 2.58 | **+7.5 pp** | 1d (0.542) | −9d | Testing-rationing artifact |
| **Italy** | 0.180 | 1.90 | 2.10 | 2.19 | 2.45 | **+7.1 pp** | 4d (0.997) | +7d | Clean positive lag |
| **India** | 0.145 | 1.72 | 1.85 | 1.91 | 2.06 | +5.7 pp | **13d** (0.990) | −1d | Unfinished peak |
| **Brazil** | 0.128 | 1.64 | 1.74 | 1.79 | 1.90 | +5.0 pp | 0d (0.976) | +3d | Testing-rationing artifact |
| **Japan** | 0.094 | 1.47 | 1.53 | 1.55 | 1.60 | +3.4 pp | **14d** (0.946) | **+18d** | Clean positive lag |
| **Sweden** | 0.040 | 1.20 | 1.21 | 1.21 | 1.22 | +0.9 pp | 0d (0.878) | −55d | Testing-rationing artifact |

![Figure 2: Wallinga-Lipsitch Generation-Interval Shape Bias](../figures/fig2_wallinga_lipsitch_bias.svg)

![Figure 3: Empirical Case-to-Death Surveillance Lag](../figures/fig3_surveillance_lag_countries.svg)

### 2.2 Macro-Spatial Overdispersion & Pareto Concentration (3,256 US Counties)

| Snapshot | Counties ($n$) | Mean Cases | $\mathrm{CV}^2$ | Empirical $\hat{k}$ | Top-20% Case Share | 80% of Cases in Top % | Zero-Case Counties |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Day 60 (2020-03-22) | 3,256 | 10.7 | 87.42 | 0.0115 | **98.2%** | **2.70%** (88 counties) | 64.3% |
| Day 90 (2020-04-21) | 3,256 | 253.0 | 50.48 | 0.0198 | **95.6%** | **4.08%** (133 counties) | 15.4% |
| Day 120 (2020-05-21) | 3,256 | 485.9 | 34.81 | 0.0287 | **94.0%** | **5.93%** (193 counties) | 9.6% |

![Figure 4: Targeted Superspreader Control Leverage and Lead-Time Savings](../figures/fig4_targeted_control_leadtime.svg)

---

## 3. Scope, Empirical Caveats, and Limitations

1. **Formal vs. Empirical Scope:** Lean 4.36.0 machine-checks the mathematical theorems of the negative-binomial branching, two-stratum next-generation, Wallinga–Lipsitch Erlang renewal, and discrete convolution-lag models — NOT that real populations satisfy stationary parameters.
2. **Testing-Rationing Ascertainment Artifact (UK, France, Sweden):** In Spring 2020, severe early test rationing meant only hospitalized patients were initially confirmed while testing scaled up *after* the true infection peak, producing `0d` or negative apparent case-to-death peak lags (`-9d` UK/France, `-55d` Sweden). This empirical discrepancy highlights why testing-independent streams (wastewater, sentinel syndromic surveillance) are needed to realize the theoretical lead-time advantage in practice.
3. **Macro-Spatial $\hat{k}$ vs. Individual-Level Superspreading $k$:** The US county empirical $\hat{k} \in [0.0115, 0.0287]$ reflects combined county population-size heterogeneity, urban hub connectivity, and regional arrival timing, and must NOT be equated directly with individual-level secondary-case dispersion ($k_{\mathrm{indiv}} \approx 0.1$–$0.5$).
4. **Early Exponential Window Sensitivity:** Wallinga–Lipsitch $R_0$ estimates assume constant early exponential growth $r$ and known mean generation interval $T_g = 5.0$ days; changes in testing intensity or behavioral adaptation during the 14-day window shift $r$.

---

## 4. References

1. Lloyd-Smith, J. O., Schreiber, S. J., Kopp, P. E., & Getz, W. M. (2005). Superspreading and the effect of individual variation on disease emergence. *Nature*, 438(7066), 355–359.
2. Wallinga, J., & Lipsitch, M. (2007). How generation intervals shape the relationship between growth rates and reproductive numbers. *Proceedings of the Royal Society B*, 274(1609), 599–604.
3. Cori, A., Ferguson, N. M., Fraser, C., & Cauchemez, S. (2013). A new framework and software to estimate time-varying reproduction numbers during epidemics. *American Journal of Epidemiology*, 178(9), 1505–1512.
4. Dong, E., Du, H., & Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. *The Lancet Infectious Diseases*, 20(5), 533–534.
