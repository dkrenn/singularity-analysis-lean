module

public import SingularityAnalysis.LogScale
public import SingularityAnalysis.ComplexAlpha
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 2 and Corollary 4 with complex exponents

`Lcc γ δ u = (log u)^γ (log log u)^δ` for complex `γ, δ`.  Since `|w^γ| = |w|^{Re γ} e^{-arg w · Im γ}`
and `|arg w| ≤ π`, we have `|Lcc γ δ u| ≍ |Lc (Re γ) (Re δ) u|`; together with
`|(1-z)^α| ≍ |1-z|^{Re α}` this reduces the complex versions to `theorem2` / `corollary4`.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- `L(u) = (log u)^γ (log log u)^δ` with complex exponents (principal branches). -/
def Lcc (γ δ : ℂ) (u : ℂ) : ℂ := log u ^ γ * log (log u) ^ δ

lemma norm_cpow_le_exp_re (w γ : ℂ) :
    ‖w ^ γ‖ ≤ Real.exp (π * |γ.im|) * ‖w‖ ^ γ.re := by
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  have h1 := Complex.abs_arg_le_pi w
  have : -(arg w * γ.im) ≤ |arg w| * |γ.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  nlinarith [abs_nonneg γ.im]

lemma rpow_re_le_exp_norm_cpow {w : ℂ} (hw : w ≠ 0) (γ : ℂ) :
    ‖w‖ ^ γ.re ≤ Real.exp (π * |γ.im|) * ‖w ^ γ‖ := by
  rw [Complex.norm_cpow_of_ne_zero hw, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  have h1 := Complex.abs_arg_le_pi w
  have : arg w * γ.im ≤ |arg w| * |γ.im| := by
    rw [← abs_mul]; exact le_abs_self _
  nlinarith [abs_nonneg γ.im]

lemma norm_Lc_eq_mul (a b : ℝ) (u : ℂ) :
    ‖Lc a b u‖ = ‖log u‖ ^ a * ‖log (log u)‖ ^ b := by
  unfold Lc; rw [norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real]

/-- `|Lcc γ δ u| ≤ K |Lc (Re γ) (Re δ) u|` for all `u`. -/
lemma norm_Lcc_le (γ δ : ℂ) (u : ℂ) :
    ‖Lcc γ δ u‖ ≤ (Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|)) * ‖Lc γ.re δ.re u‖ := by
  rw [norm_Lc_eq_mul]; unfold Lcc; rw [norm_mul]
  calc ‖log u ^ γ‖ * ‖log (log u) ^ δ‖
      ≤ (Real.exp (π * |γ.im|) * ‖log u‖ ^ γ.re) *
          (Real.exp (π * |δ.im|) * ‖log (log u)‖ ^ δ.re) :=
        mul_le_mul (norm_cpow_le_exp_re _ _) (norm_cpow_le_exp_re _ _) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by ring

/-- `|Lc (Re γ) (Re δ) u| ≤ K |Lcc γ δ u|` whenever `log u ≠ 0` and `log log u ≠ 0`. -/
lemma norm_Lc_le_Lcc (γ δ : ℂ) {u : ℂ} (h1 : log u ≠ 0) (h2 : log (log u) ≠ 0) :
    ‖Lc γ.re δ.re u‖ ≤ (Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|)) * ‖Lcc γ δ u‖ := by
  rw [norm_Lc_eq_mul]; unfold Lcc; rw [norm_mul]
  calc ‖log u‖ ^ γ.re * ‖log (log u)‖ ^ δ.re
      ≤ (Real.exp (π * |γ.im|) * ‖log u ^ γ‖) * (Real.exp (π * |δ.im|) * ‖log (log u) ^ δ‖) :=
        mul_le_mul (rpow_re_le_exp_norm_cpow h1 _) (rpow_re_le_exp_norm_cpow h2 _)
          (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    _ = _ := by ring

/-- On the reals, `Lr a b n = |Lc a b n|` for `n ≥ 3`. -/
lemma Lr_eq_norm_Lc (a b : ℝ) {n : ℕ} (hn : 3 ≤ n) : Lr a b n = ‖Lc a b (n : ℂ)‖ := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hl : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  rw [norm_Lc_eq_mul]
  have e1 : log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hn0.le]; simp
  have e2 : log ((Real.log n : ℝ) : ℂ) = ((Real.log (Real.log n) : ℝ) : ℂ) :=
    (Complex.ofReal_log (by linarith)).symm
  rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (Real.log_nonneg hl.le)]
  rfl

lemma log_natCast_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    log (n : ℂ) ≠ 0 ∧ log (log (n : ℂ)) ≠ 0 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hl : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  have e1 : log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hn0.le]; simp
  have e2 : log ((Real.log n : ℝ) : ℂ) = ((Real.log (Real.log n) : ℝ) : ℂ) :=
    (Complex.ofReal_log (by linarith)).symm
  rw [e1, e2]
  refine ⟨?_, ?_⟩ <;> rw [Ne, Complex.ofReal_eq_zero]
  · linarith
  · exact (Real.log_pos hl).ne'

lemma isBigO_cpow_Lcc_hyp {φ η : ℝ} (α γ δ : ℂ) :
    (fun z : ℂ => (1 - z) ^ α * Lcc γ δ (1 / (1 - z))) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ α.re * ‖Lc γ.re δ.re (1 / (1 - z))‖) := by
  refine IsBigO.of_bound (Real.exp (π * |α.im|) *
    (Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|))) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (norm_nonneg _))]
  calc ‖(1 - z) ^ α‖ * ‖Lcc γ δ (1 / (1 - z))‖
      ≤ (Real.exp (π * |α.im|) * ‖1 - z‖ ^ α.re) *
        ((Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|)) * ‖Lc γ.re δ.re (1 / (1 - z))‖) :=
        mul_le_mul (norm_one_sub_cpow_le_exp α z) (norm_Lcc_le γ δ _) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by ring

lemma isBigO_Lr_Lcc (α γ δ : ℂ) :
    (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Lr γ.re δ.re n) =O[atTop]
      (fun n : ℕ => (n : ℂ) ^ (-α - 1) * Lcc γ δ n) := by
  refine IsBigO.of_bound (Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|)) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  obtain ⟨h1, h2⟩ := log_natCast_ne_zero hn
  rw [Lr_eq_norm_Lc _ _ hn, norm_mul, norm_mul, norm_natCast_cpow_of_pos hn0,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_norm]
  have hre : (-α - 1).re = -α.re - 1 := by simp
  rw [hre]
  calc (n : ℝ) ^ (-α.re - 1) * ‖Lc γ.re δ.re (n : ℂ)‖
      ≤ (n : ℝ) ^ (-α.re - 1) *
        ((Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|)) * ‖Lcc γ δ n‖) :=
        mul_le_mul_of_nonneg_left (norm_Lc_le_Lcc γ δ h1 h2) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by ring

/-- **Theorem 2 with complex exponents** `α, γ, δ ∈ ℂ`:
`f = O((1-z)^α L(1/(1-z)))` implies `[zⁿ] f = O(n^{-α-1} L(n))`,
`L(u) = (log u)^γ (log log u)^δ`. -/
theorem theorem2_complex {f : ℂ → ℂ} {φ η : ℝ} {α γ δ : ℂ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α * Lcc γ δ (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1) * Lcc γ δ n) :=
  (theorem2 hφ hφ' hη hf (hO.trans (isBigO_cpow_Lcc_hyp α γ δ))).trans (isBigO_Lr_Lcc α γ δ)

/-- **Corollary 4 with complex exponents** `α, γ, δ ∈ ℂ`. -/
theorem corollary4_complex {f : ℂ → ℂ} {φ η : ℝ} {α γ δ : ℂ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α * Lcc γ δ (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1) * Lcc γ δ n) :=
  (corollary4 hφ hφ' hη hf (ho.trans_isBigO (isBigO_cpow_Lcc_hyp α γ δ))).trans_isBigO
    (isBigO_Lr_Lcc α γ δ)

end SingularityAnalysis
