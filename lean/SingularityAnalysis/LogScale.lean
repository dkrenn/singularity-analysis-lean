module

public import SingularityAnalysis.Weighted
public import SingularityAnalysis.Statements

/-!
# Theorem 2 and Corollary 4: the scale `(1-z)^α (log)^γ (log log)^δ`

We apply the weighted transfer theorems of `Weighted.lean` to the regularized weight
`logWeight γ δ x = (log (x + c₀))^γ (log log (x + c₀))^δ`, `c₀ = e^e`, which has polynomially
bounded ratios (`potterWeight_logWeight`) and is comparable to
* `|L(1/(1-z))| = |log (1/(1-z))|^γ |log log (1/(1-z))|^δ` as `z → 1` (`isBigO_Lc_logWeight`),
* `L(n) = (log n)^γ (log log n)^δ` as `n → ∞` (`isBigO_logWeight_Lr`).

The paper assumes `η` small and uses the principal branch of the logarithms; we use Mathlib's
principal branch `Complex.log` throughout (`Lc`).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The shift `c₀ = e^e`. -/
def logShift : ℝ := Real.exp (Real.exp 1)

/-- The regularized weight `(log (x + e^e))^γ (log log (x + e^e))^δ`. -/
def logWeight (γ δ : ℝ) (x : ℝ) : ℝ :=
  Real.log (x + logShift) ^ γ * Real.log (Real.log (x + logShift)) ^ δ

lemma logShift_pos : 0 < logShift := Real.exp_pos _

lemma exp_one_le_logShift : Real.exp 1 ≤ logShift := by
  unfold logShift
  exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp 1])

lemma exp_one_le_log_add_shift {x : ℝ} (hx : 0 ≤ x) : Real.exp 1 ≤ Real.log (x + logShift) := by
  rw [Real.le_log_iff_exp_le (by linarith [logShift_pos])]
  unfold logShift; linarith

lemma one_le_loglog_add_shift {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.log (x + logShift)) := by
  have h := exp_one_le_log_add_shift hx
  rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
  exact h

/-- If `b ≤ m a` and `a ≤ m b` then `b^γ ≤ m^{|γ|} a^γ`. -/
lemma rpow_ratio_le {a b m γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m)
    (hab : b ≤ m * a) (hba : a ≤ m * b) : b ^ γ ≤ m ^ |γ| * a ^ γ := by
  have hm0 : 0 < m := by linarith
  rcases le_total 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ]
    calc b ^ γ ≤ (m * a) ^ γ := Real.rpow_le_rpow hb.le hab hγ
      _ = m ^ γ * a ^ γ := Real.mul_rpow hm0.le ha.le
  · rw [abs_of_nonpos hγ]
    have h1 : a / m ≤ b := by rw [div_le_iff₀ hm0]; linarith
    calc b ^ γ ≤ (a / m) ^ γ := Real.rpow_le_rpow_of_nonpos (div_pos ha hm0) h1 hγ
      _ = m ^ (-γ) * a ^ γ := by
          rw [Real.div_rpow ha.le hm0.le, Real.rpow_neg hm0.le]; ring

/-- For `a, b ≥ e`: `log b ≤ max(b/a, a/b) log a`. -/
lemma log_le_max_mul_log {a b : ℝ} (ha : Real.exp 1 ≤ a) (hb : Real.exp 1 ≤ b) :
    Real.log b ≤ max (b / a) (a / b) * Real.log a := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hla : 1 ≤ Real.log a := by rw [Real.le_log_iff_exp_le ha0]; exact ha
  rcases le_total b a with h | h
  · have h1 : 1 ≤ a / b := by rw [le_div_iff₀ hb0]; linarith
    have h2 : 1 ≤ max (b / a) (a / b) := le_max_of_le_right h1
    calc Real.log b ≤ Real.log a := Real.log_le_log hb0 h
      _ ≤ max (b / a) (a / b) * Real.log a := by nlinarith
  · have hr : 1 ≤ b / a := by rw [le_div_iff₀ ha0]; linarith
    have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log b = Real.log a + Real.log (b / a) := by
      rw [Real.log_div hb0.ne' ha0.ne']; ring
    calc Real.log b = Real.log a + Real.log (b / a) := hsplit
      _ ≤ Real.log a + (b / a - 1) * Real.log a := by nlinarith
      _ = b / a * Real.log a := by ring
      _ ≤ max (b / a) (a / b) * Real.log a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

lemma shift_ratio_le {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c) :
    (y + c) / (x + c) ≤ max (y / x) (x / y) := by
  rcases le_total x y with h | h
  · apply le_max_of_le_left
    rw [div_le_div_iff₀ (by linarith) hx]; nlinarith
  · apply le_max_of_le_right
    calc (y + c) / (x + c) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ x / y := by rw [le_div_iff₀ hy]; linarith

lemma one_le_max_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 ≤ max (y / x) (x / y) := by
  rcases le_total x y with h | h
  · exact le_max_of_le_left (by rw [le_div_iff₀ hx]; linarith)
  · exact le_max_of_le_right (by rw [le_div_iff₀ hy]; linarith)

/-- From `max(b/a, a/b) ≤ m` (with `a, b > 0`) we get `b ≤ m a`. -/
lemma le_mul_of_max_div_le {a b m : ℝ} (ha : 0 < a) (h : max (b / a) (a / b) ≤ m) :
    b ≤ m * a := by
  have := (le_max_left _ _).trans h
  rwa [div_le_iff₀ ha] at this

/-- The regularized log-weight has polynomially bounded ratios. -/
theorem potterWeight_logWeight (γ δ : ℝ) : PotterWeight (logWeight γ δ) 1 (|γ| + |δ|) where
  pos x hx := by
    unfold logWeight
    have h1 := exp_one_le_log_add_shift hx.le
    have h2 := one_le_loglog_add_shift hx.le
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 1]) _)
      (Real.rpow_pos_of_pos (by linarith) _)
  nonneg_κ := by positivity
  bound x y hx hy := by
    set m := max (y / x) (x / y) with hm
    have hm1 : 1 ≤ m := one_le_max_div hx hy
    have hm0 : 0 < m := by linarith
    have hc := logShift_pos
    have hxc : Real.exp 1 ≤ x + logShift := by linarith [exp_one_le_logShift]
    have hyc : Real.exp 1 ≤ y + logShift := by linarith [exp_one_le_logShift]
    set A := Real.log (x + logShift) with hA
    set B := Real.log (y + logShift) with hB
    have hA1 := exp_one_le_log_add_shift hx.le
    have hB1 := exp_one_le_log_add_shift hy.le
    rw [← hA] at hA1; rw [← hB] at hB1
    have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA1
    have hB0 : 0 < B := lt_of_lt_of_le (Real.exp_pos 1) hB1
    have hshift : max ((y + logShift) / (x + logShift)) ((x + logShift) / (y + logShift)) ≤ m :=
      max_le (shift_ratio_le hx hy hc.le)
        (by rw [hm, max_comm]; exact shift_ratio_le hy hx hc.le)
    have hBA : B ≤ m * A :=
      (log_le_max_mul_log hxc hyc).trans (mul_le_mul_of_nonneg_right hshift hA0.le)
    have hAB : A ≤ m * B := by
      have h := log_le_max_mul_log hyc hxc
      rw [max_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_right hshift hB0.le)
    have hmAB : max (B / A) (A / B) ≤ m :=
      max_le (by rw [div_le_iff₀ hA0]; linarith) (by rw [div_le_iff₀ hB0]; linarith)
    have hlA : 1 ≤ Real.log A := by rw [Real.le_log_iff_exp_le hA0]; exact hA1
    have hlB : 1 ≤ Real.log B := by rw [Real.le_log_iff_exp_le hB0]; exact hB1
    have hBA' : Real.log B ≤ m * Real.log A :=
      (log_le_max_mul_log hA1 hB1).trans (mul_le_mul_of_nonneg_right hmAB (by linarith))
    have hAB' : Real.log A ≤ m * Real.log B := by
      have h := log_le_max_mul_log hB1 hA1
      rw [max_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_right hmAB (by linarith))
    have h1 := rpow_ratio_le (γ := γ) hA0 hB0 hm1 hBA hAB
    have h2 := rpow_ratio_le (γ := δ) (by linarith) (by linarith) hm1 hBA' hAB'
    unfold logWeight
    rw [← hA, ← hB, one_mul, Real.rpow_add hm0]
    calc B ^ γ * Real.log B ^ δ ≤ (m ^ |γ| * A ^ γ) * (m ^ |δ| * Real.log A ^ δ) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
            (mul_nonneg (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg hA0.le _))
      _ = m ^ |γ| * m ^ |δ| * (A ^ γ * Real.log A ^ δ) := by ring

/-- For `|u| ≥ e^{e^5}`: `|L(u)| ≤ 2^{|γ|} 2^{|δ|} logWeight γ δ |u|`. -/
theorem norm_Lc_le {γ δ : ℝ} {u : ℂ} (hu : Real.exp (Real.exp 5) ≤ ‖u‖) :
    ‖Lc γ δ u‖ ≤ 2 ^ |γ| * 2 ^ |δ| * logWeight γ δ ‖u‖ := by
  have hpi4 := Real.pi_le_four
  have hρ0 : 0 < ‖u‖ := lt_of_lt_of_le (Real.exp_pos _) hu
  set ℓ := Real.log ‖u‖ with hℓ
  have hℓ5 : Real.exp 5 ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hρ0]; exact hu
  have he5 : 6 ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hℓ6 : 6 ≤ ℓ := by linarith
  have hlℓ : 5 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hℓ5
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  -- the factor `log u`
  set a := ‖log u‖ with ha
  have ha1 : ℓ ≤ a := by
    have := Complex.re_le_norm (log u); rwa [Complex.log_re] at this
  have ha2 : a ≤ ℓ + π := by
    have h := Complex.norm_le_abs_re_add_abs_im (log u)
    rw [Complex.log_re, Complex.log_im, ← hℓ, abs_of_pos (by linarith)] at h
    linarith [Complex.abs_arg_le_pi u]
  have hcρ : logShift ≤ ‖u‖ := by
    refine le_trans ?_ hu
    unfold logShift
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))
  set A := Real.log (‖u‖ + logShift) with hA
  have hA1 : ℓ ≤ A := Real.log_le_log hρ0 (by linarith [logShift_pos])
  have hA2 : A ≤ ℓ + 1 := by
    have : A ≤ Real.log (2 * ‖u‖) := Real.log_le_log (by linarith [logShift_pos]) (by linarith)
    rw [Real.log_mul (by norm_num) hρ0.ne', ← hℓ] at this
    linarith
  have hγ := rpow_ratio_le (γ := γ) (a := A) (b := a) (m := 2) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  -- the factor `log log u`
  have ha0 : 0 < a := by linarith
  set b := ‖log (log u)‖ with hb
  have hla : Real.log ℓ ≤ Real.log a := Real.log_le_log (by linarith) ha1
  have hla2 : Real.log a ≤ Real.log ℓ + 1 := by
    have : Real.log a ≤ Real.log (2 * ℓ) := Real.log_le_log ha0 (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hb1 : Real.log ℓ ≤ b := by
    have := Complex.re_le_norm (log (log u)); rw [Complex.log_re, ← ha] at this; linarith
  have hb2 : b ≤ Real.log ℓ + 5 := by
    have h := Complex.norm_le_abs_re_add_abs_im (log (log u))
    rw [Complex.log_re, Complex.log_im, ← ha, abs_of_pos (by linarith)] at h
    linarith [Complex.abs_arg_le_pi (log u)]
  set B := Real.log A with hB
  have hB1 : Real.log ℓ ≤ B := Real.log_le_log (by linarith) hA1
  have hB2 : B ≤ Real.log ℓ + 1 := by
    have : B ≤ Real.log (2 * ℓ) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hδ := rpow_ratio_le (γ := δ) (a := B) (b := b) (m := 2) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  unfold Lc logWeight
  rw [norm_mul, norm_cpow_real, norm_cpow_real, ← ha, ← hb, ← hA, ← hB]
  calc a ^ γ * b ^ δ ≤ (2 ^ |γ| * A ^ γ) * (2 ^ |δ| * B ^ δ) :=
        mul_le_mul hγ hδ (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    _ = 2 ^ |γ| * 2 ^ |δ| * (A ^ γ * B ^ δ) := by ring

/-- Comparison of the hypotheses: `|1-z|^α |L(1/(1-z))| = O(|1-z|^α logWeight(1/|1-z|))`. -/
theorem isBigO_Lc_logWeight (φ η α γ δ : ℝ) :
    (fun z : ℂ => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹) := by
  refine IsBigO.of_bound (2 ^ |γ| * 2 ^ |δ|) ?_
  have hε : 0 < Real.exp (-Real.exp 5) := Real.exp_pos _
  have : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧ z ∈ ball (1 : ℂ) (Real.exp (-Real.exp 5)) :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 1 hε))
  filter_upwards [this] with z ⟨hzΔ, hz1⟩
  have hr0 : 0 < ‖1 - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hzΔ).symm)
  have hr1 : ‖1 - z‖ ≤ Real.exp (-Real.exp 5) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp hz1).le
  have hu : ‖1 / (1 - z)‖ = ‖1 - z‖⁻¹ := by rw [norm_div, norm_one, one_div]
  have hbig : Real.exp (Real.exp 5) ≤ ‖1 / (1 - z)‖ := by
    rw [hu]
    have h := inv_anti₀ hr0 hr1
    rwa [Real.exp_neg, inv_inv] at h
  have hb := norm_Lc_le (γ := γ) (δ := δ) hbig
  rw [hu] at hb
  have hw := (potterWeight_logWeight γ δ).pos _ (inv_pos.mpr hr0)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (norm_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) hw.le)]
  calc ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖ ≤
        ‖1 - z‖ ^ α * (2 ^ |γ| * 2 ^ |δ| * logWeight γ δ ‖1 - z‖⁻¹) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr0.le _)
    _ = 2 ^ |γ| * 2 ^ |δ| * (‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹) := by ring

/-- Comparison of the conclusions: `n^{-α-1} logWeight(n) = O(n^{-α-1} (log n)^γ (log log n)^δ)`. -/
theorem isBigO_logWeight_Lr (α γ δ : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ (-α - 1) * logWeight γ δ n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) := by
  refine (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (-α - 1)) atTop).mul ?_
  refine IsBigO.of_bound (2 ^ |γ| * 2 ^ |δ|) ?_
  filter_upwards [eventually_ge_atTop ⌈logShift⌉₊] with n hn
  have hn' : logShift ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hc := logShift_pos
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  set ℓ := Real.log n with hℓ
  have hℓe : Real.exp 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hn0]; exact hn'
  have hℓ1 : 1 ≤ ℓ := by linarith [Real.add_one_le_exp 1]
  have hlℓ : 1 ≤ Real.log ℓ := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hℓe
  set A := Real.log (n + logShift) with hA
  have hA1 : ℓ ≤ A := Real.log_le_log hn0 (by linarith)
  have hA2 : A ≤ 2 * ℓ := by
    have : A ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hn0.ne', ← hℓ] at this
    linarith
  have hγ := rpow_ratio_le (γ := γ) (a := ℓ) (b := A) (m := 2) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  set B := Real.log A with hB
  have hB1 : Real.log ℓ ≤ B := Real.log_le_log (by linarith) hA1
  have hB2 : B ≤ 2 * Real.log ℓ := by
    have : B ≤ Real.log (2 * ℓ) := Real.log_le_log (by linarith) hA2
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hδ := rpow_ratio_le (γ := δ) (a := Real.log ℓ) (b := B) (m := 2) (by linarith)
    (by linarith) (by norm_num) (by linarith) (by linarith)
  have hw := (potterWeight_logWeight γ δ).pos n hn0
  have hL0 : 0 ≤ Lr γ δ n :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  rw [Real.norm_of_nonneg hw.le, Real.norm_of_nonneg hL0]
  unfold logWeight Lr
  rw [← hA, ← hB, ← hℓ]
  calc A ^ γ * B ^ δ ≤ (2 ^ |γ| * ℓ ^ γ) * (2 ^ |δ| * Real.log ℓ ^ δ) :=
        mul_le_mul hγ hδ (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    _ = 2 ^ |γ| * 2 ^ |δ| * (ℓ ^ γ * Real.log ℓ ^ δ) := by ring

/-- **Theorem 2** (`O`-transfer for the scale `(1-z)^α L(1/(1-z))`,
`L(u) = (log u)^γ (log log u)^δ`). -/
theorem theorem2 {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) :=
  (transfer_bigO_weighted (potterWeight_logWeight γ δ) hφ hφ' hη hf
    (hO.trans (isBigO_Lc_logWeight φ η α γ δ))).trans (isBigO_logWeight_Lr α γ δ)

/-- **Corollary 4** (`o`-transfer for the same scale). -/
theorem corollary4 {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) :=
  (transfer_littleO_weighted (potterWeight_logWeight γ δ) hφ hφ' hη hf
    (ho.trans_isBigO (isBigO_Lc_logWeight φ η α γ δ))).trans_isBigO (isBigO_logWeight_Lr α γ δ)

end SingularityAnalysis
