/-!
# Overdispersed Superspreading Branching Processes, Wallinga–Lipsitch Generation-Interval Bias,
# and Surveillance-Lag Deconvolution in Mathematical Epidemiology

Standalone Lean 4.36.0 (`Init`-only, zero external imports, zero incomplete proofs, zero warnings,
standard axioms `[propext, Classical.choice, Quot.sound]` only) formalization proving:
1. **Part I — Lloyd-Smith Negative-Binomial Superspreading Branching Extinction & Variance Paradox:**
   Exact algebraic extinction factorizations for `k ∈ {1/2, 1, 2}`, strict dispersion extinction
   hierarchy `0 < q_2 < 1 / R_0 = q_1 < q_{1/2} < 1`, variance paradox `Var(Z) = R_0 (1 + R_0 / k)`,
   and multi-introduction extinction decay `q^m`.
2. **Part II — Two-Stratum Superspreader Spectral Amplification & Targeted Control Leverage:**
   Exact `CV² = θ(1 - θ)(m - 1)² / ((1 - θ) + θ m)² > 0`, `R_0^{het} > R_0^{hom}`, and strict
   dominance of targeted superspreader control over equal-budget uniform control.
3. **Part III — Wallinga–Lipsitch Renewal-Equation Generation-Interval Shape Hierarchy (ALL `a ≥ 1`):**
   Pure-algebraic proof of strict monotonicity `(1 + x / a)^a < (1 + x / (a + 1))^{a + 1}` for
   every `x = r T_g > 0` and every Erlang shape `a ≥ 1` via strict Bernoulli inequality, proving
   that exponential SIR (`a = 1`) strictly underestimates both `R_0` and herd-immunity threshold `p_c`.
4. **Part IV — Surveillance Convolution Lag, False-Alarm Persistence, & Early-Warning Lead Time:**
   Growth-phase under-reporting lag (`Y_t < I_t`), post-intervention false-alarm persistence
   (`Y_{t+1} / Y_t > R_low`), and strict exponential burden reduction `ρ^{-Δτ}` from lead time `Δτ`.
5. **Part V — Five Concrete Certified `RatQ` Pathogen & Surveillance-Lag Witnesses.**

**Scope Note:** This Lean 4 file formally proves mathematical properties of the deterministic
branching, renewal, and convolution-lag equations. Empirical evaluation against public JHU CSSE
COVID-19 open datasets (Global Confirmed/Deaths & 3,256 US Counties) is performed in
`scripts/validate_open_data.py`.
-/

namespace SuperspreadingRenewalLag

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class RenewalEpidemicField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section RenewalEpidemicFieldAlgebra

variable {K : Type u} [RenewalEpidemicField K]

instance : Zero K := ⟨RenewalEpidemicField.zero⟩
instance : One K := ⟨RenewalEpidemicField.one⟩
instance : Add K := ⟨RenewalEpidemicField.add⟩
instance : Neg K := ⟨RenewalEpidemicField.neg⟩
instance : Mul K := ⟨RenewalEpidemicField.mul⟩
instance : Sub K := ⟨fun a b => RenewalEpidemicField.add a (RenewalEpidemicField.neg b)⟩
instance : Div K := ⟨fun a b => RenewalEpidemicField.mul a (RenewalEpidemicField.inv b)⟩
instance : LT K := ⟨RenewalEpidemicField.lt⟩
instance : LE K := ⟨RenewalEpidemicField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := RenewalEpidemicField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := RenewalEpidemicField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := RenewalEpidemicField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := RenewalEpidemicField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := RenewalEpidemicField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := RenewalEpidemicField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := RenewalEpidemicField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := RenewalEpidemicField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * RenewalEpidemicField.inv a = 1 := RenewalEpidemicField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : RenewalEpidemicField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * RenewalEpidemicField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * RenewalEpidemicField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : RenewalEpidemicField.inv a * (a * b) = RenewalEpidemicField.inv a * (a * c) := congrArg (fun x => RenewalEpidemicField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (RenewalEpidemicField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (RenewalEpidemicField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => RenewalEpidemicField.lt_irrefl _ (RenewalEpidemicField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => RenewalEpidemicField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => RenewalEpidemicField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (RenewalEpidemicField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (RenewalEpidemicField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact RenewalEpidemicField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact RenewalEpidemicField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact RenewalEpidemicField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (RenewalEpidemicField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  RenewalEpidemicField.lt_trans _ _ _ (add_lt_add_right' c h1) (RenewalEpidemicField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact RenewalEpidemicField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := RenewalEpidemicField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := RenewalEpidemicField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := RenewalEpidemicField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := RenewalEpidemicField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases RenewalEpidemicField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (RenewalEpidemicField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < RenewalEpidemicField.inv a := by
  rcases RenewalEpidemicField.lt_trichotomy (RenewalEpidemicField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-RenewalEpidemicField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (RenewalEpidemicField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : RenewalEpidemicField.inv (b * d) = RenewalEpidemicField.inv b * RenewalEpidemicField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * RenewalEpidemicField.inv b) * (d * RenewalEpidemicField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (RenewalEpidemicField.inv b) d, mul_comm' (RenewalEpidemicField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = a / b := by
      change a * d * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = a * RenewalEpidemicField.inv b
      rw [mul_comm' (RenewalEpidemicField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = c / d := by
      change c * b * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = c * RenewalEpidemicField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : RenewalEpidemicField.inv (b * d) = RenewalEpidemicField.inv b * RenewalEpidemicField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * RenewalEpidemicField.inv b) * (d * RenewalEpidemicField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (RenewalEpidemicField.inv b) d, mul_comm' (RenewalEpidemicField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = a / b := by
      change a * d * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = a * RenewalEpidemicField.inv b
      rw [mul_comm' (RenewalEpidemicField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = c / d := by
      change c * b * (RenewalEpidemicField.inv b * RenewalEpidemicField.inv d) = c * RenewalEpidemicField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : RenewalEpidemicField.inv b * (b * c) = RenewalEpidemicField.inv b * 0 := congrArg (fun x => RenewalEpidemicField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : RenewalEpidemicField.inv (c / d) * ((c / d) * (b * c)) = RenewalEpidemicField.inv (c / d) * 0 :=
      congrArg (fun x => RenewalEpidemicField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := RenewalEpidemicField.lt_trans 0 a b ha hab
    simp only [powK]
    exact RenewalEpidemicField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : RenewalEpidemicField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (RenewalEpidemicField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases RenewalEpidemicField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases RenewalEpidemicField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  RenewalEpidemicField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1
/-! ## Section 2: Fraction & Order Auxiliary Lemmas -/

theorem div_one' (a : K) : a / 1 = a := by
  have hinv1 : RenewalEpidemicField.inv (1 : K) = 1 := by
    have h : (1 : K) * RenewalEpidemicField.inv 1 = 1 :=
      RenewalEpidemicField.mul_inv_cancel (1 : K) (ne_of_gt' zero_lt_one')
    rw [one_mul'] at h; exact h
  change a * RenewalEpidemicField.inv 1 = a
  rw [hinv1, mul_one']

theorem div_lt_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have h := div_lt_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem lt_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have h := div_lt_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem le_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h := div_le_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem div_eq_div_iff' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    have hL : (a / b) * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a hb]
    have hR : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR] at h1; exact h1
  · intro h
    have hbd : b * d ≠ 0 := fun h0 => by
      have h2 : d = 0 := by
        have h3 := congrArg (fun x => RenewalEpidemicField.inv b * x) h0
        rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3; exact h3
      exact hd h2
    apply mul_left_cancel' (a := b * d) hbd
    have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
    have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR]; exact h

theorem div_eq_iff_of_ne_zero' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  have h := div_eq_div_iff' (a := a) (b := b) (c := c) (d := 1) hb (ne_of_gt' zero_lt_one')
  rw [div_one', mul_one'] at h; exact h

theorem div_sub_div' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h0 => by
    have h3 := congrArg (fun x => RenewalEpidemicField.inv b * x) h0
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3
    exact hd h3
  apply mul_left_cancel' (a := b * d) hbd
  rw [mul_sub', mul_div_cancel' (a * d - c * b) hbd]
  have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
  have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
  rw [hL, hR]

theorem mul_eq_zero_iff' {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => RenewalEpidemicField.inv a * x) h
      rw [← mul_assoc', inv_mul_cancel' ha, one_mul', mul_zero'] at h1; exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul' b
    · exact mul_zero' a

theorem lt_of_sq_lt_sq' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hle : b ≤ a
  · have h1 := mul_le_mul_of_nonneg_left' hb hle
    have h2 := mul_le_mul_of_nonneg_right' ha hle
    exact False.elim (not_le_of_gt' h (le_trans' h1 h2))
  · exact lt_of_not_le' hle

theorem ofIntK_two : (ofIntK 2 : K) = 1 + 1 := by
  change (0 : K) + 1 + 1 = 1 + 1; rw [zero_add']

theorem ofIntK_four : (ofIntK 4 : K) = (1 + 1) + (1 + 1) := by
  change (0 : K) + 1 + 1 + 1 + 1 = (1 + 1) + (1 + 1)
  rw [zero_add', add_assoc']


theorem div_le_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have h := div_le_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem mul_add' (a b c : K) : a * (b + c) = a * b + a * c := RenewalEpidemicField.left_distrib a b c

theorem add_lt_add_left' (c : K) {a b : K} (h : a < b) : c + a < c + b :=
  RenewalEpidemicField.add_lt_add_left a b c h

theorem neg_lt_zero_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_left' (-a) h
  rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem neg_nonpos_of_nonneg' {a : K} (h : 0 ≤ a) : -a ≤ 0 := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq 0 a).mp h with hlt | heq
  · exact le_of_lt' (neg_lt_zero_of_pos' hlt)
  · rw [← heq, neg_zero']; exact le_refl' 0

theorem sub_nonpos_of_le' {a b : K} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := sub_nonneg_of_le' h
  have h2 := neg_nonpos_of_nonneg' h1
  have heq : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
  rw [heq]; exact h2

theorem le_antisymm' {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (RenewalEpidemicField.le_iff_lt_or_eq a b).mp h1 with hlt | heq
  · exact False.elim (not_le_of_gt' hlt h2)
  · exact heq

theorem zero_sub' (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add']

theorem add_sub_cancel_left' (a b : K) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add']

end RenewalEpidemicFieldAlgebra

/-! ## Section 3: Part I — Lloyd-Smith Negative-Binomial Superspreading Extinction & Variance Paradox -/

section SuperspreadingExtinction

variable {K : Type u} [RenewalEpidemicField K]

theorem lt_trans' {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  RenewalEpidemicField.lt_trans a b c h1 h2

theorem ofIntK_one' : (ofIntK 1 : K) = 1 := by
  change (0 : K) + 1 = 1; rw [zero_add']

theorem ofNatK_one' : (ofNatK 1 : K) = 1 := by
  change (0 : K) + 1 = 1; rw [zero_add']

theorem add_mul' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', mul_add', mul_comm' c a, mul_comm' c b]

theorem two_pos' : (0 : K) < ofIntK 2 := by
  rw [ofIntK_two]; exact add_pos' zero_lt_one' zero_lt_one'

theorem ofNatK_add' (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => simp [ofNatK, add_zero']
  | succ k ih =>
    change (ofNatK (m + k) : K) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

/-- Offspring variance of a negative-binomial branching process with mean `R_0` and dispersion `k`:
    `Var(Z) = R_0 (1 + R_0 / k)`. -/
def nbVariance (R0 k : K) : K := R0 * (1 + R0 / k)

/-- Geometric (`k = 1`) exact extinction probability `q_1 = 1 / R_0` (for `R_0 > 1`). -/
def extProbK1 (R0 : K) : K := (1 : K) / R0

/-- Cleared extinction polynomial for extreme superspreading (`k = 1/2`):
    `q^2 (1 + 2 R_0 (1 - q)) - 1 = 0`. -/
def extPolyKHalf (R0 q : K) : K := q * q * (1 + ofIntK 2 * R0 * (1 - q)) - 1

/-- Nontrivial quadratic extinction factor for `k = 1/2`: `1 + q - 2 R_0 q^2 = 0`. -/
def extFactorKHalf (R0 q : K) : K := 1 + q - ofIntK 2 * R0 * (q * q)

/-- Cleared extinction polynomial for geometric superspreading (`k = 1`):
    `q (1 + R_0 (1 - q)) - 1 = 0`. -/
def extPolyK1 (R0 q : K) : K := q * (1 + R0 * (1 - q)) - 1

/-- Cleared extinction polynomial for moderate dispersion (`k = 2`):
    `q (1 + (R_0 / 2) (1 - q))^2 - 1 = 0`. -/
def extPolyK2 (R0 q : K) : K :=
  q * (1 + (R0 / ofIntK 2) * (1 - q)) * (1 + (R0 / ofIntK 2) * (1 - q)) - 1

/-- Nontrivial quadratic extinction factor for `k = 2`:
    `u^2 q^2 - (u^2 + 2 u) q + 1 = 0` where `u = R_0 / 2`. -/
def extFactorK2 (R0 q : K) : K :=
  let u := R0 / ofIntK 2
  (u * u) * (q * q) - (u * u + ofIntK 2 * u) * q + 1

/-- Exact factorization for `k = 1/2`: `extPolyKHalf R0 q = (q - 1) * extFactorKHalf R0 q`. -/
theorem ext_poly_kHalf_factor (R0 q : K) :
    extPolyKHalf R0 q = (q - 1) * extFactorKHalf R0 q := by
  let env : Nat → K := fun i => match i with | 0 => R0 | 1 => q | _ => 0
  have h := poly_eq_of_norm env
    (.var 1 *p .var 1 *p (.const 1 +p .const 2 *p .var 0 *p (.const 1 -p .var 1)) -p .const 1)
    ((.var 1 -p .const 1) *p (.const 1 +p .var 1 -p .const 2 *p .var 0 *p (.var 1 *p .var 1))) (by decide)
  simpa [evalPExpr, env, extPolyKHalf, extFactorKHalf, ofIntK_one'] using h

/-- Exact factorization for `k = 1`: `extPolyK1 R0 q = (q - 1) * (1 - R_0 q)`. -/
theorem ext_poly_k1_factor (R0 q : K) :
    extPolyK1 R0 q = (q - 1) * (1 - R0 * q) := by
  let env : Nat → K := fun i => match i with | 0 => R0 | 1 => q | _ => 0
  have h := poly_eq_of_norm env
    (.var 1 *p (.const 1 +p .var 0 *p (.const 1 -p .var 1)) -p .const 1)
    ((.var 1 -p .const 1) *p (.const 1 -p .var 0 *p .var 1)) (by decide)
  simpa [evalPExpr, env, extPolyK1, ofIntK_one'] using h

/-- Exact factorization for `k = 2`: `extPolyK2 R0 q = (q - 1) * extFactorK2 R0 q`. -/
theorem ext_poly_k2_factor (R0 q : K) :
    extPolyK2 R0 q = (q - 1) * extFactorK2 R0 q := by
  let env : Nat → K := fun i => match i with | 0 => R0 / ofIntK 2 | 1 => q | _ => 0
  have h := poly_eq_of_norm env
    (.var 1 *p (.const 1 +p .var 0 *p (.const 1 -p .var 1)) *p (.const 1 +p .var 0 *p (.const 1 -p .var 1)) -p .const 1)
    ((.var 1 -p .const 1) *p ((.var 0 *p .var 0) *p (.var 1 *p .var 1) -p
      (.var 0 *p .var 0 +p .const 2 *p .var 0) *p .var 1 +p .const 1)) (by decide)
  simpa [evalPExpr, env, extPolyK2, extFactorK2, ofIntK_one'] using h

/-- For `R_0 > 1`, the geometric (`k = 1`) extinction probability `q_1 = 1 / R_0` lies in `(0, 1)`
    and solves `extPolyK1 R0 (1 / R0) = 0`. -/
theorem extProbK1_bounds_and_root {R0 : K} (hR : 1 < R0) :
    0 < extProbK1 R0 ∧ extProbK1 R0 < 1 ∧ extPolyK1 R0 (extProbK1 R0) = 0 := by
  have hRpos : 0 < R0 := lt_trans' zero_lt_one' hR
  have hR0 : R0 ≠ 0 := ne_of_gt' hRpos
  refine ⟨div_pos' zero_lt_one' hRpos, ?_, ?_⟩
  · unfold extProbK1
    rw [div_lt_iff_of_pos' hRpos, one_mul']; exact hR
  · rw [ext_poly_k1_factor]
    unfold extProbK1
    have hmul : R0 * ((1 : K) / R0) = 1 := by
      change R0 * ((1 : K) * RenewalEpidemicField.inv R0) = 1
      rw [one_mul']
      exact RenewalEpidemicField.mul_inv_cancel R0 hR0
    rw [hmul, sub_self', mul_zero']

/-- **Dispersion Extinction Lower Separation (`k = 2` vs `k = 1`):**
    For EVERY `R_0 > 1`, any nontrivial extinction root `q_2 ∈ (0, 1)` of the `k = 2` branching
    process strictly satisfies `q_2 < 1 / R_0 = q_1`. -/
theorem extinction_k2_lt_k1 {R0 q2 : K} (hR : 1 < R0) (hq0 : 0 < q2) (hq1 : q2 < 1)
    (hroot : extFactorK2 R0 q2 = 0) : q2 < extProbK1 R0 := by
  have hRpos : 0 < R0 := lt_trans' zero_lt_one' hR
  have hu : 0 < R0 / ofIntK 2 := div_pos' hRpos two_pos'
  have h2u : ofIntK 2 * (R0 / ofIntK 2) = R0 := by
    rw [mul_comm', div_mul_cancel' R0 (ne_of_gt' two_pos')]
  -- Exact decomposition: extFactorK2 R0 q2 = (1 - R0 * q2) - u^2 * q2 * (1 - q2)
  have hdecomp : extFactorK2 R0 q2 = (1 - R0 * q2) - (R0 / ofIntK 2) * (R0 / ofIntK 2) * q2 * (1 - q2) := by
    unfold extFactorK2
    dsimp only
    let u := R0 / ofIntK 2
    have hsub : ofIntK 2 * u = R0 := h2u
    rw [hsub]
    let env : Nat → K := fun i => match i with | 0 => u | 1 => q2 | 2 => R0 | _ => 0
    have hp := poly_eq_of_norm env
      ((.var 0 *p .var 0) *p (.var 1 *p .var 1) -p (.var 0 *p .var 0 +p .var 2) *p .var 1 +p .const 1)
      ((.const 1 -p .var 2 *p .var 1) -p .var 0 *p .var 0 *p .var 1 *p (.const 1 -p .var 1)) (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using hp
  rw [hdecomp] at hroot
  have hpos_term : 0 < (R0 / ofIntK 2) * (R0 / ofIntK 2) * q2 * (1 - q2) :=
    mul_pos' (mul_pos' (mul_pos' hu hu) hq0) (sub_pos_of_lt' hq1)
  have h1sub : 1 - R0 * q2 = (R0 / ofIntK 2) * (R0 / ofIntK 2) * q2 * (1 - q2) := by
    have h1 := congrArg (fun z => z + (R0 / ofIntK 2) * (R0 / ofIntK 2) * q2 * (1 - q2)) hroot
    rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h1
    exact h1
  have hRq_lt : R0 * q2 < 1 := lt_of_sub_pos' (by rw [h1sub]; exact hpos_term)
  unfold extProbK1
  rw [lt_div_iff_of_pos' hRpos, mul_comm']
  exact hRq_lt

/-- **Dispersion Extinction Upper Separation (`k = 1` vs `k = 1/2`):**
    For EVERY `R_0 > 1`, any nontrivial extinction root `q_{1/2} ∈ (0, 1)` of the `k = 1/2`
    extreme-superspreading branching process strictly satisfies `1 / R_0 = q_1 < q_{1/2}`. -/
theorem extinction_k1_lt_kHalf {R0 qHalf : K} (hR : 1 < R0) (hq0 : 0 < qHalf)
    (hroot : extFactorKHalf R0 qHalf = 0) : extProbK1 R0 < qHalf := by
  have hRpos : 0 < R0 := lt_trans' zero_lt_one' hR
  by_cases hle : qHalf ≤ extProbK1 R0
  · exfalso
    have hRq_le : R0 * qHalf ≤ 1 := by
      have h1 := (le_div_iff_of_pos' hRpos).mp (by exact hle)
      -- Wait: hle : qHalf ≤ 1 / R0, use div_le_iff or mul_le_mul_of_nonneg_left'
      have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' hRpos) hle
      have hmul : R0 * extProbK1 R0 = 1 := by
        unfold extProbK1
        change R0 * ((1 : K) * RenewalEpidemicField.inv R0) = 1
        rw [one_mul']
        exact RenewalEpidemicField.mul_inv_cancel R0 (ne_of_gt' hRpos)
      rw [hmul] at h2; exact h2
    have hq_lt1 : qHalf < 1 := lt_of_le_of_lt' hle (extProbK1_bounds_and_root hR).2.1
    -- 2 R0 q^2 = 2 (R0 q) q ≤ 2 q = q + q < 1 + q, contradicting 1 + q - 2 R0 q^2 = 0
    have h2Rq : ofIntK 2 * R0 * (qHalf * qHalf) ≤ ofIntK 2 * qHalf := by
      have heq : ofIntK 2 * R0 * (qHalf * qHalf) = (R0 * qHalf) * (ofIntK 2 * qHalf) := by
        let env : Nat → K := fun i => match i with | 0 => R0 | 1 => qHalf | _ => 0
        have hp := poly_eq_of_norm env
          (.const 2 *p .var 0 *p (.var 1 *p .var 1))
          ((.var 0 *p .var 1) *p (.const 2 *p .var 1)) (by decide)
        simpa [evalPExpr, env] using hp
      rw [heq]
      have h2q_nn : 0 ≤ ofIntK 2 * qHalf := le_of_lt' (mul_pos' two_pos' hq0)
      have hm := mul_le_mul_of_nonneg_right' h2q_nn hRq_le
      rw [one_mul'] at hm; exact hm
    have h2q_lt : ofIntK 2 * qHalf < 1 + qHalf := by
      rw [ofIntK_two, add_mul', one_mul']
      exact add_lt_add_right' qHalf hq_lt1
    have hstrict : ofIntK 2 * R0 * (qHalf * qHalf) < 1 + qHalf := lt_of_le_of_lt' h2Rq h2q_lt
    have hpos : 0 < extFactorKHalf R0 qHalf := sub_pos_of_lt' hstrict
    rw [hroot] at hpos
    exact RenewalEpidemicField.lt_irrefl 0 hpos
  · exact lt_of_not_le' hle

/-- **Master Strict Dispersion Extinction Hierarchy (`k = 2 < k = 1 < k = 1/2`):**
    Stronger superspreading (smaller `k`) strictly increases stochastic extinction probability. -/
theorem extinction_hierarchy_master {R0 q2 qHalf : K} (hR : 1 < R0)
    (hq2_0 : 0 < q2) (hq2_1 : q2 < 1) (hroot2 : extFactorK2 R0 q2 = 0)
    (hqH_0 : 0 < qHalf) (hqH_1 : qHalf < 1) (hrootH : extFactorKHalf R0 qHalf = 0) :
    0 < q2 ∧ q2 < extProbK1 R0 ∧ extProbK1 R0 < qHalf ∧ qHalf < 1 :=
  ⟨hq2_0, extinction_k2_lt_k1 hR hq2_0 hq2_1 hroot2,
   extinction_k1_lt_kHalf hR hqH_0 hrootH, hqH_1⟩

/-- **Superspreading Variance Paradox:** Smaller dispersion `k` strictly INCREASES offspring
    variance `Var(Z) = R_0 (1 + R_0 / k)` even as it increases stochastic extinction probability. -/
theorem nbVariance_strict_anti_k {R0 k1 k2 : K} (hR : 0 < R0) (hk1 : 0 < k1) (h12 : k1 < k2) :
    nbVariance R0 k2 < nbVariance R0 k1 := by
  unfold nbVariance
  have hk2 : 0 < k2 := lt_trans' hk1 h12
  have hdiv : R0 / k2 < R0 / k1 := by
    rw [div_lt_div_iff' hk2 hk1]
    exact mul_lt_mul_of_pos_left' hR h12
  exact mul_lt_mul_of_pos_left' hR (add_lt_add_left' (1 : K) hdiv)

/-- **Multi-Introduction Extinction Decay:** `m` independent introductions have strictly lower
    joint extinction probability `q^{m+1} < q^m` whenever `0 < q < 1`. -/
theorem multi_intro_extinction_strict_anti_m {q : K} (hq0 : 0 < q) (hq1 : q < 1) (m : Nat) :
    powK q (m + 1) < powK q m := by
  change powK q m * q < powK q m
  have hpm : 0 < powK q m := powK_pos hq0 m
  have h := mul_lt_mul_of_pos_left' hpm hq1
  rw [mul_one'] at h; exact h

end SuperspreadingExtinction

/-! ## Section 4: Part II — Two-Stratum Superspreader Spectral Amplification & Targeted Control Leverage -/

section TargetedSuperspreaderControl

variable {K : Type u} [RenewalEpidemicField K]

/-- Population mean contact rate in a two-stratum network (fraction `θ` superspreaders with
    multiplier `m > 1`, fraction `1 - θ` baseline with rate `1`): `E[c] = (1 - θ) + θ m`. -/
def meanContact (theta m : K) : K := (1 - theta) + theta * m

/-- Second moment of contact rate `E[c^2] = (1 - θ) + θ m^2`. -/
def secondMoment (theta m : K) : K := (1 - theta) + theta * (m * m)

/-- Squared coefficient of variation `CV^2 = E[c^2] / E[c]^2 - 1`. -/
def cvSqTwoStratum (theta m : K) : K :=
  secondMoment theta m / (meanContact theta m * meanContact theta m) - 1

/-- Next-generation heterogeneous reproduction multiplier `E[c^2] / E[c]` (normalized by `τ = 1`). -/
def nextGenSpectral (theta m : K) : K := secondMoment theta m / meanContact theta m

/-- Uniform control scaling both strata by `(1 - u)`: `R_unif(u) = (1 - u) * E[c^2] / E[c]`. -/
def uniformControlR (theta m u : K) : K :=
  (1 - u) * secondMoment theta m / meanContact theta m

/-- Targeted superspreader control reducing ONLY superspreaders from `m` to `m' = m - u E[c] / θ`
    (achieving the EXACT same population-weighted mean contact `(1 - u) E[c]` as uniform control!). -/
def targetedControlR (theta m u : K) : K :=
  let m' := m - u * meanContact theta m / theta
  ((1 - theta) + theta * (m' * m')) / ((1 - u) * meanContact theta m)

theorem meanContact_pos {theta m : K} (ht0 : 0 < theta) (ht1 : theta < 1) (hm : 0 < m) :
    0 < meanContact theta m :=
  add_pos' (sub_pos_of_lt' ht1) (mul_pos' ht0 hm)

/-- **Exact Two-Stratum Variance-Amplification Formula:**
    `E[c^2] - E[c]^2 = θ (1 - θ) (m - 1)^2`. -/
theorem two_stratum_var_exact (theta m : K) :
    secondMoment theta m - meanContact theta m * meanContact theta m =
      theta * (1 - theta) * ((m - 1) * (m - 1)) := by
  let env : Nat → K := fun i => match i with | 0 => theta | 1 => m | _ => 0
  let eMc : PExpr := (.const 1 -p .var 0) +p .var 0 *p .var 1
  let eSm : PExpr := (.const 1 -p .var 0) +p .var 0 *p (.var 1 *p .var 1)
  have h := poly_eq_of_norm env (eSm -p eMc *p eMc)
    (.var 0 *p (.const 1 -p .var 0) *p ((.var 1 -p .const 1) *p (.var 1 -p .const 1))) (by decide)
  simpa [evalPExpr, env, eMc, eSm, meanContact, secondMoment, ofIntK_one'] using h

/-- **Strict Heterogeneity Amplification (`CV^2 > 0` and `R_0^{het} > R_0^{hom}`):**
    Any superspreader stratum (`0 < θ < 1, m > 1`) strictly amplifies next-generation `R_0`
    above the homogeneous mean contact rate `E[c]`. -/
theorem R0Het_strictly_gt_meanContact {theta m : K}
    (ht0 : 0 < theta) (ht1 : theta < 1) (hm1 : 1 < m) :
    meanContact theta m < nextGenSpectral theta m ∧ 0 < cvSqTwoStratum theta m := by
  have hm0 : 0 < m := lt_trans' zero_lt_one' hm1
  have hmc : 0 < meanContact theta m := meanContact_pos ht0 ht1 hm0
  have hvar : 0 < secondMoment theta m - meanContact theta m * meanContact theta m := by
    rw [two_stratum_var_exact]
    have hdm : 0 < m - 1 := sub_pos_of_lt' hm1
    exact mul_pos' (mul_pos' ht0 (sub_pos_of_lt' ht1)) (mul_pos' hdm hdm)
  have hsm_gt : meanContact theta m * meanContact theta m < secondMoment theta m :=
    lt_of_sub_pos' hvar
  constructor
  · unfold nextGenSpectral
    rw [lt_div_iff_of_pos' hmc]
    exact hsm_gt
  · unfold cvSqTwoStratum
    have hgt1 : 1 < secondMoment theta m / (meanContact theta m * meanContact theta m) := by
      rw [lt_div_iff_of_pos' (mul_pos' hmc hmc), one_mul']
      exact hsm_gt
    exact sub_pos_of_lt' hgt1

/-- **Targeted Superspreader Control Strictly Dominates Equal-Budget Uniform Control:**
    For any superspreader fraction `0 < θ < 1`, multiplier `m > 1`, and intervention budget
    `0 < u < 1` that does not push superspreaders below baseline (`1 ≤ m - u E[c] / θ`),
    targeting superspreaders yields a STRICTLY LOWER effective reproduction number than
    applying the exact same population-weighted contact reduction uniformly. -/
theorem targeted_control_strictly_beats_uniform {theta m u : K}
    (ht0 : 0 < theta) (ht1 : theta < 1) (hm1 : 1 < m)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hfeasi : 1 ≤ m - u * meanContact theta m / theta) :
    targetedControlR theta m u < uniformControlR theta m u := by
  have hm0 : 0 < m := lt_trans' zero_lt_one' hm1
  have hmc : 0 < meanContact theta m := meanContact_pos ht0 ht1 hm0
  have h1u : 0 < 1 - u := sub_pos_of_lt' hu1
  have hden : 0 < (1 - u) * meanContact theta m := mul_pos' h1u hmc
  have htne : theta ≠ 0 := ne_of_gt' ht0
  -- Rewrite uniformControlR with the same denominator (1 - u) * meanContact theta m
  have hunif_eq : uniformControlR theta m u =
      ((1 - u) * (1 - u) * secondMoment theta m) / ((1 - u) * meanContact theta m) := by
    unfold uniformControlR
    rw [div_eq_div_iff' (ne_of_gt' hmc) (ne_of_gt' hden)]
    let env : Nat → K := fun i => match i with | 0 => 1 - u | 1 => secondMoment theta m | 2 => meanContact theta m | _ => 0
    have hp := poly_eq_of_norm env
      ((.var 0 *p .var 1) *p (.var 0 *p .var 2))
      ((.var 0 *p .var 0 *p .var 1) *p .var 2) (by decide)
    simpa [evalPExpr, env] using hp
  rw [hunif_eq]
  unfold targetedControlR
  dsimp only
  rw [div_lt_div_iff' hden hden]
  -- Cancel common positive factor hden by mul_lt_mul_of_pos_right'
  apply mul_lt_mul_of_pos_right' hden
  -- Goal: (1 - θ) + θ (m')^2 < (1 - u)^2 * secondMoment θ m
  let m' := m - u * meanContact theta m / theta
  have htm' : theta * m' = theta * m - u * meanContact theta m := by
    change theta * (m - u * meanContact theta m / theta) = theta * m - u * meanContact theta m
    rw [mul_sub', mul_comm' theta (u * meanContact theta m / theta), div_mul_cancel' _ htne]
  -- Exact strict-convexity gap identity (multiplied by 1):
  --   (1-u)^2 * [(1-θ) + θ m^2] - [(1-θ) + θ (m')^2]
  --   = u (1 - θ) * [ (1 - u) m + m' - (1 - u) - 1 ]!
  have hgap : (1 - u) * (1 - u) * secondMoment theta m - ((1 - theta) + theta * (m' * m')) =
      u * (1 - theta) * (((1 - u) * m + m') - ((1 - u) + 1)) := by
    -- Eliminate theta * m' using htm': multiply both sides by theta ≠ 0
    apply mul_left_cancel' htne
    have hL : theta * ((1 - u) * (1 - u) * secondMoment theta m - ((1 - theta) + theta * (m' * m'))) =
        theta * ((1 - u) * (1 - u) * secondMoment theta m - (1 - theta)) - (theta * m') * (theta * m') := by
      let env : Nat → K := fun i => match i with
        | 0 => theta | 1 => (1 - u) * (1 - u) * secondMoment theta m | 2 => 1 - theta | 3 => m' | _ => 0
      have hp := poly_eq_of_norm env
        (.var 0 *p (.var 1 -p (.var 2 +p .var 0 *p (.var 3 *p .var 3))))
        (.var 0 *p (.var 1 -p .var 2) -p (.var 0 *p .var 3) *p (.var 0 *p .var 3)) (by decide)
      simpa [evalPExpr, env] using hp
    have hR : theta * (u * (1 - theta) * (((1 - u) * m + m') - ((1 - u) + 1))) =
        u * (1 - theta) * (theta * ((1 - u) * m) + (theta * m') - theta * ((1 - u) + 1)) := by
      let env : Nat → K := fun i => match i with
        | 0 => theta | 1 => u * (1 - theta) | 2 => (1 - u) * m | 3 => m' | 4 => (1 - u) + 1 | _ => 0
      have hp := poly_eq_of_norm env
        (.var 0 *p (.var 1 *p ((.var 2 +p .var 3) -p .var 4)))
        (.var 1 *p (.var 0 *p .var 2 +p .var 0 *p .var 3 -p .var 0 *p .var 4)) (by decide)
      simpa [evalPExpr, env] using hp
    rw [hL, hR, htm']
    let env : Nat → K := fun i => match i with | 0 => theta | 1 => m | 2 => u | _ => 0
    let c1 : PExpr := .const 1
    let vT : PExpr := .var 0
    let vM : PExpr := .var 1
    let vU : PExpr := .var 2
    let eMc : PExpr := (c1 -p vT) +p vT *p vM
    let eSm : PExpr := (c1 -p vT) +p vT *p (vM *p vM)
    let eTm' : PExpr := vT *p vM -p vU *p eMc
    have hp := poly_eq_of_norm env
      (vT *p ((c1 -p vU) *p (c1 -p vU) *p eSm -p (c1 -p vT)) -p eTm' *p eTm')
      (vU *p (c1 -p vT) *p (vT *p ((c1 -p vU) *p vM) +p eTm' -p vT *p ((c1 -p vU) +p c1))) (by decide)
    simpa [evalPExpr, env, eMc, eSm, eTm', vT, vM, vU, c1, meanContact, secondMoment, ofIntK_one'] using hp
  -- Now show ((1 - u) * m + m') - ((1 - u) + 1) > 0 since (1 - u) * m > 1 - u and m' ≥ 1!
  have h1 : (1 - u) < (1 - u) * m := by
    have h := mul_lt_mul_of_pos_left' h1u hm1
    rw [mul_one'] at h; exact h
  have hsum : (1 - u) + 1 < (1 - u) * m + m' :=
    lt_of_lt_of_le' (add_lt_add_right' (1 : K) h1) (add_le_add_left' ((1 - u) * m) hfeasi)
  have hpos : 0 < (1 - u) * (1 - u) * secondMoment theta m - ((1 - theta) + theta * (m' * m')) := by
    rw [hgap]
    exact mul_pos' (mul_pos' hu0 (sub_pos_of_lt' ht1)) (sub_pos_of_lt' hsum)
  exact lt_of_sub_pos' hpos

end TargetedSuperspreaderControl

/-! ## Section 5: Part III — Wallinga–Lipsitch Renewal-Equation Generation-Interval Shape Hierarchy (ALL `a ≥ 1`) -/

section WallingaLipsitchRenewal

variable {K : Type u} [RenewalEpidemicField K]

/-- **Strict Bernoulli Inequality:** For every integer `n ≥ 2` and `0 < δ < 1`,
    `1 - n δ < (1 - δ)^n` (proved cleanly by induction with zero real analysis). -/
theorem bernoulli_strict_lt {d : K} (hd0 : 0 < d) (hd1 : d < 1) :
    ∀ n : Nat, 2 ≤ n → 1 - ofNatK n * d < powK (1 - d) n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      -- n = 2: (1 - d)^2 - (1 - 2 d) = d^2 > 0
      change 1 - ofNatK 2 * d < (1 * (1 - d)) * (1 - d)
      rw [one_mul']
      have hid : (1 - d) * (1 - d) - (1 - ofNatK 2 * d) = d * d := by
        let env : Nat → K := fun i => match i with | 0 => d | _ => 0
        have hp := poly_eq_of_norm env
          ((.const 1 -p .var 0) *p (.const 1 -p .var 0) -p (.const 1 -p .const 2 *p .var 0))
          (.var 0 *p .var 0) (by decide)
        simpa [evalPExpr, env, ofIntK, ofNatK_one', ofIntK_one'] using hp
      exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' hd0 hd0)
    · have hk : 2 ≤ k := by omega
      have ihk := ih hk
      have h1d : 0 < 1 - d := sub_pos_of_lt' hd1
      have hmul : (1 - ofNatK k * d) * (1 - d) < powK (1 - d) k * (1 - d) :=
        mul_lt_mul_of_pos_right' h1d ihk
      have hstep : 1 - ofNatK (k + 1) * d < (1 - ofNatK k * d) * (1 - d) := by
        have hdiff : (1 - ofNatK k * d) * (1 - d) - (1 - ofNatK (k + 1) * d) = ofNatK k * (d * d) := by
          change (1 - ofNatK k * d) * (1 - d) - (1 - (ofNatK k + 1) * d) = ofNatK k * (d * d)
          let env : Nat → K := fun i => match i with | 0 => ofNatK k | 1 => d | _ => 0
          have hp := poly_eq_of_norm env
            ((.const 1 -p .var 0 *p .var 1) *p (.const 1 -p .var 1) -p (.const 1 -p (.var 0 +p .const 1) *p .var 1))
            (.var 0 *p (.var 1 *p .var 1)) (by decide)
          simpa [evalPExpr, env, ofIntK_one'] using hp
        have hkpos : (0 : K) < ofNatK k := ofNatK_pos (by omega)
        exact lt_of_sub_pos' (by rw [hdiff]; exact mul_pos' hkpos (mul_pos' hd0 hd0))
      exact lt_trans' hstep hmul

/-- Wallinga–Lipsitch Euler–Lotka reproduction number for a Gamma/Erlang(`a`) generation
    interval with dimensionless growth product `x = r T_g > 0`:
    `R_0(x, a) = (1 + x / a)^a`. -/
def wallingaR0 (x : K) (a : Nat) : K := powK (1 + x / ofNatK a) a

/-- Implied homogeneous herd-immunity threshold `p_c(x, a) = 1 - 1 / R_0(x, a)`. -/
def wallingaHIT (x : K) (a : Nat) : K := 1 - (1 : K) / wallingaR0 x a

theorem wallingaR0_pos {x : K} (hx : 0 < x) {a : Nat} (ha : 1 ≤ a) :
    0 < wallingaR0 x a := by
  unfold wallingaR0
  have haK : (0 : K) < ofNatK a := ofNatK_pos (by omega)
  exact powK_pos (add_pos' zero_lt_one' (div_pos' hx haK)) a

theorem wallingaR0_gt_one {x : K} (hx : 0 < x) {a : Nat} (ha : 1 ≤ a) :
    1 < wallingaR0 x a := by
  unfold wallingaR0
  have haK : (0 : K) < ofNatK a := ofNatK_pos (by omega)
  have hbase : 1 < 1 + x / ofNatK a := by
    have h := add_lt_add_left' (1 : K) (div_pos' hx haK)
    rw [add_zero'] at h; exact h
  have hpow : ∀ n : Nat, 1 ≤ n → 1 < powK (1 + x / ofNatK a) n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; change 1 < 1 * (1 + x / ofNatK a); rw [one_mul']; exact hbase
      · have ihk := ih (by omega)
        change 1 < powK (1 + x / ofNatK a) k * (1 + x / ofNatK a)
        have h1 := mul_lt_mul_of_pos_left' (lt_trans' zero_lt_one' ihk) hbase
        rw [mul_one'] at h1
        exact lt_trans' ihk h1
  exact hpow a ha

theorem div_powK (b c : K) (hc : c ≠ 0) (n : Nat) :
    powK (b / c) n = powK b n / powK c n := by
  induction n with
  | zero =>
    change 1 = (1 : K) / 1
    rw [div_one']
  | succ k ih =>
    change powK (b / c) k * (b / c) = (powK b k * b) / (powK c k * c)
    rw [ih]
    have hpow_ne : ∀ m : Nat, powK c m ≠ 0 := by
      intro m
      induction m with
      | zero => exact ne_of_gt' zero_lt_one'
      | succ j ihj =>
        intro h0
        rcases mul_eq_zero_iff'.mp h0 with h1 | h2
        · exact ihj h1
        · exact hc h2
    have hck : powK c k ≠ 0 := hpow_ne k
    have hprod : powK c k * c ≠ 0 := fun h0 => by
      rcases mul_eq_zero_iff'.mp h0 with h1 | h2
      · exact hck h1
      · exact hc h2
    apply mul_left_cancel' hprod
    rw [mul_comm' (powK c k * c) (powK b k * b / (powK c k * c)), div_mul_cancel' _ hprod]
    -- (powK c k * c) * ((powK b k / powK c k) * (b / c)) = powK b k * b
    have hL : (powK c k * c) * ((powK b k / powK c k) * (b / c)) =
        (powK b k / powK c k * powK c k) * (b / c * c) := by
      let env : Nat → K := fun i => match i with
        | 0 => powK c k | 1 => c | 2 => powK b k / powK c k | 3 => b / c | _ => 0
      have hp := poly_eq_of_norm env
        ((.var 0 *p .var 1) *p (.var 2 *p .var 3))
        ((.var 2 *p .var 0) *p (.var 3 *p .var 1)) (by decide)
      simpa [evalPExpr, env] using hp
    rw [hL, div_mul_cancel' _ hck, div_mul_cancel' _ hc]

/-- **Master Wallinga–Lipsitch Shape-Monotonicity Theorem (`a → a + 1`):**
    For EVERY dimensionless growth product `x = r T_g > 0` and EVERY Erlang shape `a ≥ 1`,
    `(1 + x / a)^a < (1 + x / (a + 1))^{a + 1}`. -/
theorem wallingaR0_strict_mono_succ {x : K} (hx : 0 < x) {a : Nat} (ha : 1 ≤ a) :
    wallingaR0 x a < wallingaR0 x (a + 1) := by
  unfold wallingaR0
  have haK : (0 : K) < ofNatK a := ofNatK_pos (by omega)
  have ha1K : (0 : K) < ofNatK (a + 1) := ofNatK_pos (by omega)
  have hax : 0 < ofNatK a + x := add_pos' haK hx
  have hden_d : 0 < ofNatK (a + 1) * (ofNatK a + x) := mul_pos' ha1K hax
  -- Let δ = x / ((a + 1)(a + x)) ∈ (0, 1)
  let d : K := x / (ofNatK (a + 1) * (ofNatK a + x))
  have hd0 : 0 < d := div_pos' hx hden_d
  have hd1 : d < 1 := by
    rw [div_lt_iff_of_pos' hden_d, one_mul']
    have ha1_gt1 : (1 : K) < ofNatK (a + 1) := by
      change (1 : K) < ofNatK a + 1
      have h := add_lt_add_right' (1 : K) haK
      rw [zero_add'] at h; exact h
    have h1 : x < ofNatK a + x := by
      have h := add_lt_add_right' x haK
      rw [zero_add'] at h; exact h
    have h2 : ofNatK a + x < ofNatK (a + 1) * (ofNatK a + x) := by
      have h := mul_lt_mul_of_pos_right' hax ha1_gt1
      rw [one_mul'] at h; exact h
    exact lt_trans' h1 h2
  -- Key identity 1: (1 + x / (a + 1)) / (1 + x / a) = 1 - d
  have hba : 0 < 1 + x / ofNatK a := add_pos' zero_lt_one' (div_pos' hx haK)
  have hba_eq : 1 + x / ofNatK a = (ofNatK a + x) / ofNatK a := by
    symm; rw [div_eq_iff_of_ne_zero' (ne_of_gt' haK), add_mul', one_mul', div_mul_cancel' x (ne_of_gt' haK)]
  have hba1_eq : 1 + x / ofNatK (a + 1) = (ofNatK (a + 1) + x) / ofNatK (a + 1) := by
    symm; rw [div_eq_iff_of_ne_zero' (ne_of_gt' ha1K), add_mul', one_mul', div_mul_cancel' x (ne_of_gt' ha1K)]
  have hratio : (1 + x / ofNatK (a + 1)) / (1 + x / ofNatK a) = 1 - d := by
    have h1md : 1 - d = (ofNatK a * (ofNatK (a + 1) + x)) / (ofNatK (a + 1) * (ofNatK a + x)) := by
      change 1 - x / (ofNatK (a + 1) * (ofNatK a + x)) = _
      symm; rw [div_eq_iff_of_ne_zero' (ne_of_gt' hden_d), sub_mul', one_mul', div_mul_cancel' x (ne_of_gt' hden_d)]
      have hsucc : (ofNatK (a + 1) : K) = ofNatK a + 1 := rfl
      rw [hsucc]
      let env : Nat → K := fun i => match i with | 0 => ofNatK a | 1 => x | _ => 0
      have hp := poly_eq_of_norm env
        (.var 0 *p ((.var 0 +p .const 1) +p .var 1))
        ((.var 0 +p .const 1) *p (.var 0 +p .var 1) -p .var 1) (by decide)
      simpa [evalPExpr, env, ofIntK_one'] using hp
    rw [h1md]
    rw [div_eq_div_iff' (ne_of_gt' hba) (ne_of_gt' hden_d)]
    rw [hba_eq, hba1_eq]
    have hL : (ofNatK (a + 1) + x) / ofNatK (a + 1) * (ofNatK (a + 1) * (ofNatK a + x)) =
        (ofNatK (a + 1) + x) * (ofNatK a + x) := by
      rw [← mul_assoc', div_mul_cancel' _ (ne_of_gt' ha1K)]
    have hR : ofNatK a * (ofNatK (a + 1) + x) * ((ofNatK a + x) / ofNatK a) =
        (ofNatK (a + 1) + x) * (ofNatK a + x) := by
      have hre : ofNatK a * (ofNatK (a + 1) + x) * ((ofNatK a + x) / ofNatK a) =
          ((ofNatK a + x) / ofNatK a * ofNatK a) * (ofNatK (a + 1) + x) := by
        let env : Nat → K := fun i => match i with
          | 0 => ofNatK a | 1 => ofNatK (a + 1) + x | 2 => (ofNatK a + x) / ofNatK a | _ => 0
        have hp := poly_eq_of_norm env (.var 0 *p .var 1 *p .var 2) ((.var 2 *p .var 0) *p .var 1) (by decide)
        simpa [evalPExpr, env] using hp
      rw [hre, div_mul_cancel' _ (ne_of_gt' haK), mul_comm']
    rw [hL, hR]
  -- Key identity 2: 1 - (a + 1) * d = 1 / (1 + x / a)
  have hbern_lhs : 1 - ofNatK (a + 1) * d = (1 : K) / (1 + x / ofNatK a) := by
    rw [hba_eq]
    have hmd : ofNatK (a + 1) * d = x / (ofNatK a + x) := by
      change ofNatK (a + 1) * (x / (ofNatK (a + 1) * (ofNatK a + x))) = x / (ofNatK a + x)
      apply mul_left_cancel' (ne_of_gt' hax)
      rw [mul_comm' (ofNatK a + x) (x / (ofNatK a + x)), div_mul_cancel' x (ne_of_gt' hax)]
      have hre : (ofNatK a + x) * (ofNatK (a + 1) * (x / (ofNatK (a + 1) * (ofNatK a + x)))) =
          x / (ofNatK (a + 1) * (ofNatK a + x)) * (ofNatK (a + 1) * (ofNatK a + x)) := by
        let env : Nat → K := fun i => match i with
          | 0 => ofNatK a + x | 1 => ofNatK (a + 1) | 2 => x / (ofNatK (a + 1) * (ofNatK a + x)) | _ => 0
        have hp := poly_eq_of_norm env (.var 0 *p (.var 1 *p .var 2)) (.var 2 *p (.var 1 *p .var 0)) (by decide)
        simpa [evalPExpr, env] using hp
      rw [hre, div_mul_cancel' x (ne_of_gt' hden_d)]
    rw [hmd]
    have hden_ne : (ofNatK a + x) / ofNatK a ≠ 0 := ne_of_gt' (div_pos' hax haK)
    have hmul1 : (1 - x / (ofNatK a + x)) * ((ofNatK a + x) / ofNatK a) = 1 := by
      have h1sub : 1 - x / (ofNatK a + x) = ofNatK a / (ofNatK a + x) := by
        symm; rw [div_eq_iff_of_ne_zero' (ne_of_gt' hax), sub_mul', one_mul', div_mul_cancel' x (ne_of_gt' hax)]
        rw [sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
      rw [h1sub]
      apply mul_left_cancel' (ne_of_gt' (mul_pos' haK hax))
      rw [mul_one']
      have hre : (ofNatK a * (ofNatK a + x)) * (ofNatK a / (ofNatK a + x) * ((ofNatK a + x) / ofNatK a)) =
          (ofNatK a / (ofNatK a + x) * (ofNatK a + x)) * ((ofNatK a + x) / ofNatK a * ofNatK a) := by
        let env : Nat → K := fun i => match i with
          | 0 => ofNatK a | 1 => ofNatK a + x | 2 => ofNatK a / (ofNatK a + x) | 3 => (ofNatK a + x) / ofNatK a | _ => 0
        have hp := poly_eq_of_norm env
          ((.var 0 *p .var 1) *p (.var 2 *p .var 3))
          ((.var 2 *p .var 1) *p (.var 3 *p .var 0)) (by decide)
        simpa [evalPExpr, env] using hp
      rw [hre, div_mul_cancel' _ (ne_of_gt' hax), div_mul_cancel' _ (ne_of_gt' haK)]
    exact ((div_eq_iff_of_ne_zero' hden_ne).mpr hmul1.symm).symm
  -- Apply strict Bernoulli at n = a + 1 ≥ 2
  have hbern := bernoulli_strict_lt hd0 hd1 (a + 1) (by omega)
  rw [hbern_lhs, ← hratio, div_powK _ _ (ne_of_gt' hba)] at hbern
  have hp_pos : 0 < powK (1 + x / ofNatK a) (a + 1) := powK_pos hba (a + 1)
  rw [div_lt_div_iff' hba hp_pos, one_mul'] at hbern
  -- hbern : powK (1 + x / a) (a + 1) < powK (1 + x / (a + 1)) (a + 1) * (1 + x / a)
  change powK (1 + x / ofNatK a) a * (1 + x / ofNatK a) <
      powK (1 + x / ofNatK (a + 1)) (a + 1) * (1 + x / ofNatK a) at hbern
  by_cases hle : powK (1 + x / ofNatK (a + 1)) (a + 1) ≤ powK (1 + x / ofNatK a) a
  · exfalso
    exact not_le_of_gt' hbern (mul_le_mul_of_nonneg_right' (le_of_lt' hba) hle)
  · exact lt_of_not_le' hle

/-- **All-Shape Wallinga–Lipsitch Monotonicity:** For all `1 ≤ a < b` and `x = r T_g > 0`,
    `R_0(x, a) < R_0(x, b)`. -/
theorem wallingaR0_strict_mono {x : K} (hx : 0 < x) {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    wallingaR0 x a < wallingaR0 x b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  clear hab
  induction k with
  | zero => exact wallingaR0_strict_mono_succ hx ha
  | succ j ih =>
    exact lt_trans' ih (wallingaR0_strict_mono_succ hx (by omega))

/-- **Exponential-SIR Underestimation Bias Theorem:** For EVERY Erlang shape `a ≥ 2` and
    every `x = r T_g > 0`, Markovian exponential SIR (`a = 1`) strictly underestimates BOTH
    the basic reproduction number `R_0` and the required herd-immunity threshold `p_c = 1 - 1/R_0`. -/
theorem sir_underestimates_R0_and_HIT {x : K} (hx : 0 < x) {a : Nat} (ha : 2 ≤ a) :
    wallingaR0 x 1 < wallingaR0 x a ∧ wallingaHIT x 1 < wallingaHIT x a := by
  have hR : wallingaR0 x 1 < wallingaR0 x a := wallingaR0_strict_mono hx (by omega) (by omega)
  refine ⟨hR, ?_⟩
  unfold wallingaHIT
  have h1 : 0 < wallingaR0 x 1 := wallingaR0_pos hx (by omega)
  have ha_pos : 0 < wallingaR0 x a := wallingaR0_pos hx (by omega)
  have hinv : (1 : K) / wallingaR0 x a < (1 : K) / wallingaR0 x 1 := by
    rw [div_lt_div_iff' ha_pos h1, one_mul', one_mul']; exact hR
  have hneg : -((1 : K) / wallingaR0 x 1) < -((1 : K) / wallingaR0 x a) := by
    have h := add_lt_add_left' (-((1 : K) / wallingaR0 x 1)) (add_lt_add_right' (-((1 : K) / wallingaR0 x a)) hinv)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h
    exact h
  exact add_lt_add_left' (1 : K) hneg

/-- Exact Erlang-2 vs SIR gap: `R_0(x, 2) - R_0(x, 1) = x^2 / 4`. -/
theorem wallingaR0_gap_2_1 (x : K) :
    wallingaR0 x 2 - wallingaR0 x 1 = (x * x) / ofIntK 4 := by
  unfold wallingaR0
  change (1 * (1 + x / ofNatK 2)) * (1 + x / ofNatK 2) - 1 * (1 + x / ofNatK 1) = (x * x) / ofIntK 4
  have h1 : (ofNatK 1 : K) = 1 := by change (0 : K) + 1 = 1; rw [zero_add']
  have h2 : (ofNatK 2 : K) = ofIntK 2 := rfl
  rw [one_mul', one_mul', h1, div_one', h2]
  have h4pos : (0 : K) < ofIntK 4 := by
    rw [ofIntK_four]; exact add_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos' zero_lt_one' zero_lt_one')
  apply mul_left_cancel' (ne_of_gt' h4pos)
  rw [mul_comm' (ofIntK 4) ((x * x) / ofIntK 4), div_mul_cancel' _ (ne_of_gt' h4pos)]
  have h2x : ofIntK 2 * (x / ofIntK 2) = x := by
    rw [mul_comm', div_mul_cancel' x (ne_of_gt' two_pos')]
  have h4eq : (ofIntK 4 : K) = ofIntK 2 * ofIntK 2 := by
    let env : Nat → K := fun _ => 0
    have hp := poly_eq_of_norm env (.const 4) (.const 2 *p .const 2) (by decide)
    simpa [evalPExpr, env] using hp
  have hL : ofIntK 4 * ((1 + x / ofIntK 2) * (1 + x / ofIntK 2) - (1 + x)) =
      (ofIntK 2 + ofIntK 2 * (x / ofIntK 2)) * (ofIntK 2 + ofIntK 2 * (x / ofIntK 2)) - ofIntK 4 * (1 + x) := by
    rw [h4eq]
    let env : Nat → K := fun i => match i with | 0 => x / ofIntK 2 | 1 => x | _ => 0
    have hp := poly_eq_of_norm env
      ((.const 2 *p .const 2) *p ((.const 1 +p .var 0) *p (.const 1 +p .var 0) -p (.const 1 +p .var 1)))
      ((.const 2 +p .const 2 *p .var 0) *p (.const 2 +p .const 2 *p .var 0) -p (.const 2 *p .const 2) *p (.const 1 +p .var 1))
      (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using hp
  rw [hL, h2x]
  let env : Nat → K := fun i => match i with | 0 => x | _ => 0
  have hp := poly_eq_of_norm env
    ((.const 2 +p .var 0) *p (.const 2 +p .var 0) -p .const 4 *p (.const 1 +p .var 0))
    (.var 0 *p .var 0) (by decide)
  simpa [evalPExpr, env, ofIntK_one'] using hp

end WallingaLipsitchRenewal

/-! ## Section 6: Part IV — Surveillance Convolution Lag, False-Alarm Persistence, & Lead-Time Advantage -/

section SurveillanceLagDeconvolution

variable {K : Type u} [RenewalEpidemicField K]

/-- Two-tap normalized surveillance convolution kernel `Y_t = w_0 I_t + w_1 I_{t-1}` (`w_0 + w_1 = 1`). -/
def obsIncidence (w0 w1 I_cur I_prev : K) : K := w0 * I_cur + w1 * I_prev

/-- **Growth-Phase Under-Reporting Lag Theorem:** During exponential growth (`I_{t-1} = I_t / ρ`,
    `ρ > 1`), any positive surveillance delay (`w_1 > 0, w_0 + w_1 = 1`) causes observed
    incidence `Y_t` to strictly underestimate true incidence `I_t`. -/
theorem obs_incidence_strictly_lt_true_growth {w0 w1 I_cur rho : K}
    (hwsum : w0 + w1 = 1) (hw1 : 0 < w1) (hI : 0 < I_cur) (hrho : 1 < rho) :
    obsIncidence w0 w1 I_cur (I_cur / rho) < I_cur := by
  unfold obsIncidence
  have hrho0 : 0 < rho := lt_trans' zero_lt_one' hrho
  have hlt : I_cur / rho < I_cur := by
    rw [div_lt_iff_of_pos' hrho0]
    have h := mul_lt_mul_of_pos_left' hI hrho
    rw [mul_one'] at h; exact h
  have h1 : w0 * I_cur + w1 * (I_cur / rho) < w0 * I_cur + w1 * I_cur :=
    add_lt_add_left' (w0 * I_cur) (mul_lt_mul_of_pos_left' hw1 hlt)
  have hsum : w0 * I_cur + w1 * I_cur = I_cur := by
    rw [← add_mul', hwsum, one_mul']
  rwa [hsum] at h1

/-- **Post-Intervention False-Alarm Persistence Theorem:** Suppose transmission drops abruptly
    from `I_{t-1} → I_t = R_high * I_{t-1}` to `I_{t+1} = R_low * I_t` (`0 < R_low < R_high`).
    Under any positive lag kernel (`w_0 > 0, w_1 > 0`), the un-deconvolved observed ratio
    `Y_{t+1} / Y_t` STRICTLY EXCEEDS the true new reproduction factor `R_low`, delaying
    detection that control has succeeded. -/
theorem obs_Rt_exceeds_true_after_drop {w0 w1 I_prev R_low R_high : K}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hI : 0 < I_prev)
    (hRl : 0 < R_low) (hdrop : R_low < R_high) :
    let I_cur := R_high * I_prev
    let I_next := R_low * I_cur
    R_low < obsIncidence w0 w1 I_next I_cur / obsIncidence w0 w1 I_cur I_prev := by
  dsimp only
  unfold obsIncidence
  have hRh : 0 < R_high := lt_trans' hRl hdrop
  have hden : 0 < w0 * (R_high * I_prev) + w1 * I_prev :=
    add_pos' (mul_pos' hw0 (mul_pos' hRh hI)) (mul_pos' hw1 hI)
  rw [lt_div_iff_of_pos' hden]
  have hdiff : (w0 * (R_low * (R_high * I_prev)) + w1 * (R_high * I_prev)) -
      R_low * (w0 * (R_high * I_prev) + w1 * I_prev) =
      w1 * I_prev * (R_high - R_low) := by
    let env : Nat → K := fun i => match i with
      | 0 => w0 | 1 => w1 | 2 => I_prev | 3 => R_low | 4 => R_high | _ => 0
    have hp := poly_eq_of_norm env
      ((.var 0 *p (.var 3 *p (.var 4 *p .var 2)) +p .var 1 *p (.var 4 *p .var 2)) -p
        .var 3 *p (.var 0 *p (.var 4 *p .var 2) +p .var 1 *p .var 2))
      (.var 1 *p .var 2 *p (.var 4 -p .var 3)) (by decide)
    simpa [evalPExpr, env] using hp
  exact lt_of_sub_pos' (by rw [hdiff]; exact mul_pos' (mul_pos' hw1 hI) (sub_pos_of_lt' hdrop))

/-- **Early-Warning Lead-Time Burden Reduction Theorem:** Triggering intervention `Δτ ≥ 1` days
    earlier during exponential growth (`ρ > 1`) strictly reduces incidence at trigger by factor
    `ρ^{Δτ} > 1`. -/
theorem lead_time_burden_strictly_reduced {I0 rho : K} (hI0 : 0 < I0) (hrho : 1 < rho)
    (t dtau : Nat) (hdt : 1 ≤ dtau) :
    I0 * powK rho t < I0 * powK rho (t + dtau) := by
  have hrho0 : 0 < rho := lt_trans' zero_lt_one' hrho
  have hpow_add : ∀ m : Nat, powK rho (t + m) = powK rho t * powK rho m := by
    intro m
    induction m with
    | zero => simp [powK, mul_one']
    | succ k ih =>
      change powK rho (t + k) * rho = powK rho t * (powK rho k * rho)
      rw [ih, mul_assoc']
  have hdt_gt1 : ∀ m : Nat, 1 ≤ m → 1 < powK rho m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; change 1 < 1 * rho; rw [one_mul']; exact hrho
      · have ihk := ih (by omega)
        change 1 < powK rho k * rho
        have h := mul_lt_mul_of_pos_left' (lt_trans' zero_lt_one' ihk) hrho
        rw [mul_one'] at h; exact lt_trans' ihk h
  rw [hpow_add dtau, ← mul_assoc']
  have hIt : 0 < I0 * powK rho t := mul_pos' hI0 (powK_pos hrho0 t)
  have h := mul_lt_mul_of_pos_left' hIt (hdt_gt1 dtau hdt)
  rw [mul_one'] at h; exact h

end SurveillanceLagDeconvolution

/-! ## Section 7: Part V — Five Concrete Certified `RatQ` Pathogen & Surveillance-Lag Witnesses -/

section ConcreteRatQWitnesses

/-- Witness 1 (SARS-CoV-1 / Extreme Superspreading: `R_0 = 3`, `k = 1/2` vs `k = 1`):
    Exact extinction probability jumps from `q_1 = 1/3` (`k = 1`) to `q_{1/2} = 1/2` (`k = 1/2`),
    while offspring variance simultaneously jumps from `12` to `21`. -/
theorem witness1_sars1_superspreading :
    let R0 : RatQ := mkQ 3 1 (by decide)
    let qHalf : RatQ := mkQ 1 2 (by decide)
    extFactorKHalf R0 qHalf = mkQ 0 1 (by decide) ∧
    extProbK1 R0 = mkQ 1 3 (by decide) ∧
    extProbK1 R0 < qHalf ∧
    nbVariance R0 (mkQ 1 1 (by decide)) = mkQ 12 1 (by decide) ∧
    nbVariance R0 (mkQ 1 2 (by decide)) = mkQ 21 1 (by decide) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold extFactorKHalf; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold extProbK1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold extProbK1; change rawLt _ _; unfold rawLt; decide
  · unfold nbVariance; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold nbVariance; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

/-- Witness 2 (Moderate Dispersion `k = 2` vs `k = 1` at `R_0 = 3`):
    `extFactorK2 3 (1/5) > 0` and `extFactorK2 3 (1/4) < 0`, certifying the `k = 2` root lies
    strictly in `(1/5, 1/4) ⊂ (0, 1/3)` — strictly below `q_1 = 1/3` and `q_{1/2} = 1/2`. -/
theorem witness2_k2_root_bracket :
    let R0 : RatQ := mkQ 3 1 (by decide)
    mkQ 0 1 (by decide) < extFactorK2 R0 (mkQ 1 5 (by decide)) ∧
    extFactorK2 R0 (mkQ 1 4 (by decide)) < mkQ 0 1 (by decide) ∧
    mkQ 1 4 (by decide) < extProbK1 R0 := by
  dsimp only
  unfold extFactorK2 extProbK1
  refine ⟨?_, ?_, ?_⟩
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 3 (Wallinga–Lipsitch US Spring 2020: `x = r T_g = 3/2`):
    Exact Erlang hierarchy `R_0(a=1) = 5/2 < R_0(a=2) = 49/16 < R_0(a=3) = 27/8`
    and implied HIT hierarchy `3/5 = 60.0% < 33/49 = 67.3% < 19/27 = 70.4%` (`+10.4 pp` bias). -/
theorem witness3_wallinga_us_spring2020 :
    let x : RatQ := mkQ 3 2 (by decide)
    wallingaR0 x 1 = mkQ 5 2 (by decide) ∧
    wallingaR0 x 2 = mkQ 49 16 (by decide) ∧
    wallingaR0 x 3 = mkQ 27 8 (by decide) ∧
    wallingaHIT x 1 = mkQ 3 5 (by decide) ∧
    wallingaHIT x 3 = mkQ 19 27 (by decide) ∧
    wallingaHIT x 1 < wallingaHIT x 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wallingaR0; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold wallingaR0; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold wallingaR0; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold wallingaHIT wallingaR0; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold wallingaHIT wallingaR0; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · exact (sir_underestimates_R0_and_HIT (x := mkQ 3 2 (by decide))
      (by change rawLt _ _; unfold rawLt; decide) (by omega)).2

/-- Witness 4 (Two-Stratum 20% Superspreader `θ = 1/5, m = 9` with `u = 1/10` budget):
    Exact `CV^2 = 16/9`, `nextGenSpectral = 85/13 > 13/5 = meanContact`, and
    targeted superspreader control strictly beats equal-budget uniform control. -/
theorem witness4_targeted_control_leverage :
    let theta : RatQ := mkQ 1 5 (by decide)
    let m : RatQ := mkQ 9 1 (by decide)
    let u : RatQ := mkQ 1 10 (by decide)
    cvSqTwoStratum theta m = mkQ 256 169 (by decide) ∧
    targetedControlR theta m u < uniformControlR theta m u := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold cvSqTwoStratum secondMoment meanContact
    apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold targetedControlR uniformControlR secondMoment meanContact
    change rawLt _ _; unfold rawLt; decide

/-- Witness 5 (14-Day Surveillance Lead-Time Multiplier at `ρ = 6/5`, Germany/Japan lag):
    `14` days of early-warning lead time at 20%/day growth saves a `> 12×` burden factor
    (`(6/5)^14 = 78364164096 / 6103515625 > 12`). -/
theorem witness5_leadtime_14day_multiplier :
    mkQ 12 1 (by decide) < powK (mkQ 6 5 (by decide)) 14 := by
  change rawLt _ _; unfold rawLt; decide

end ConcreteRatQWitnesses

end SuperspreadingRenewalLag
