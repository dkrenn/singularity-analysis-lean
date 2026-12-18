module

public import SingularityAnalysis.Corollaries

/-!
# Theorem 1, Corollary 1 and Corollary 2 for complex exponents

For complex `α` we have `|(1-z)^α| ≍ |1-z|^{Re α}` on `Δ` and `|n^{-α-1}| = n^{-Re α - 1}`,
so the real versions transfer.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

lemma norm_one_sub_cpow_le_exp (α : ℂ) (z : ℂ) :
    ‖(1 - z) ^ α‖ ≤ Real.exp (π * |α.im|) * ‖1 - z‖ ^ α.re := by
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  have h1 := Complex.abs_arg_le_pi (1 - z)
  have : -(arg (1 - z) * α.im) ≤ |arg (1 - z)| * |α.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  nlinarith [abs_nonneg α.im]

lemma norm_one_sub_cpow_ge_exp (α : ℂ) (z : ℂ) (hz : 1 - z ≠ 0) :
    ‖1 - z‖ ^ α.re ≤ Real.exp (π * |α.im|) * ‖(1 - z) ^ α‖ := by
  rw [Complex.norm_cpow_of_ne_zero hz, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  have h1 := Complex.abs_arg_le_pi (1 - z)
  have : arg (1 - z) * α.im ≤ |arg (1 - z)| * |α.im| := by
    rw [← abs_mul]; exact le_abs_self _
  nlinarith [abs_nonneg α.im]

lemma rpow_isBigO_cpow (α : ℂ) :
    (fun n : ℕ => (n : ℝ) ^ (-α.re - 1)) =O[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_natCast_cpow_of_pos (by omega), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  simp

lemma cpow_isBigO_rpow (α : ℂ) :
    (fun n : ℕ => (n : ℂ) ^ (-α - 1)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_natCast_cpow_of_pos (by omega), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  simp

lemma isBigO_cpow_rpow_re {φ η : ℝ} (α : ℂ) :
    (fun z : ℂ => (1 - z) ^ α) =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α.re) :=
  IsBigO.of_bound _ (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_one_sub_cpow_le_exp α z)

lemma isBigO_rpow_re_cpow {φ η : ℝ} (α : ℂ) :
    (fun z : ℂ => ‖1 - z‖ ^ α.re) =O[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α) := by
  refine IsBigO.of_bound (Real.exp (π * |α.im|)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact norm_one_sub_cpow_ge_exp α z (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)

/-- **Theorem 1 for complex `α`.** -/
theorem transfer_bigO_complex {f : ℂ → ℂ} {φ η : ℝ} {α : ℂ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1)) :=
  (transfer_bigO hφ hφ' hη hf (hO.trans (isBigO_cpow_rpow_re α))).trans (rpow_isBigO_cpow α)

/-- **Corollary 1 for complex `α`.** -/
theorem transfer_littleO_complex {f : ℂ → ℂ} {φ η : ℝ} {α : ℂ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1)) :=
  (transfer_littleO hφ hφ' hη hf (ho.trans_isBigO (isBigO_cpow_rpow_re α))).trans_isBigO
    (rpow_isBigO_cpow α)

/-- `[zⁿ](1-z)^α = n^{-α-1}/Γ(-α) + o(n^{-α-1})` for complex `α`. -/
theorem coeff_one_sub_cpow_sub_isLittleO_complex (α : ℂ) :
    (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ α) n - (n : ℂ) ^ (-α - 1) / Gamma (-α))
      =o[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1)) := by
  have h := tendsto_coeff_one_sub_cpow α
  have h0 : Tendsto (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ α) n * (n : ℂ) ^ (α + 1) -
      (Gamma (-α))⁻¹) atTop (𝓝 0) := by simpa using h.sub_const (Gamma (-α))⁻¹
  have h1 := ((isLittleO_one_iff ℂ).mpr h0).mul_isBigO
    (isBigO_refl (fun n : ℕ => (n : ℂ) ^ (-α - 1)) atTop)
  refine (h1.congr' ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hp : (n : ℂ) ^ (α + 1) * (n : ℂ) ^ (-α - 1) = 1 := by
      rw [← cpow_add _ _ hnC]; ring_nf; exact cpow_zero _
    rw [sub_mul, mul_assoc, hp, mul_one]; ring
  · filter_upwards with n; simp

/-- **Corollary 2 for complex `α`** (`∼`-transfer, `o`-form). -/
theorem transfer_sim_littleO_complex {f : ℂ → ℂ} {φ η : ℝ} {α : ℂ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) (K : ℂ)
    (ho : (fun z => f z - K * (1 - z) ^ α) =o[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α)) :
    (fun n : ℕ => coeff f n - K * ((n : ℂ) ^ (-α - 1) / Gamma (-α)))
      =o[atTop] (fun n : ℕ => (n : ℂ) ^ (-α - 1)) := by
  have hg : DifferentiableOn ℂ (fun z => f z - K * (1 - z) ^ α) (Delta φ η) :=
    hf.sub ((differentiableOn_one_sub_cpow hφ (by linarith) α).const_mul K)
  have h1 := transfer_littleO_complex hφ hφ' hη hg ho
  have hfa := analyticAt_zero_of_differentiableOn_Delta hφ hφ' hη hf
  have hca : AnalyticAt ℂ (fun z => K * (1 - z) ^ α) 0 :=
    analyticAt_const.mul (analyticAt_one_sub_cpow α)
  have h2 := (coeff_one_sub_cpow_sub_isLittleO_complex α).const_mul_left K
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [coeff_sub hfa hca, coeff_const_mul]
  ring

/-- **Corollary 2 (i) for complex `α`** (`∼` form). -/
theorem transfer_isEquivalent_complex {f : ℂ → ℂ} {φ η : ℝ} {α : ℂ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) {K : ℂ} (hK : K ≠ 0)
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => K * (1 - z) ^ α)) :
    (fun n : ℕ => coeff f n) ~[atTop] (fun n : ℕ => K * ((n : ℂ) ^ (-α - 1) / Gamma (-α))) := by
  have hG : Gamma (-α) ≠ 0 := by
    apply Gamma_ne_zero
    intro m hm
    exact hα m (by rw [← neg_neg α, hm]; simp)
  have ho : (fun z => f z - K * (1 - z) ^ α) =o[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ α) :=
    hsim.isLittleO.trans_isBigO ((isBigO_refl _ _).const_mul_left K)
  have h := transfer_sim_littleO_complex hφ hφ' hη hf K ho
  refine h.trans_isBigO ?_
  refine IsBigO.of_bound (‖Gamma (-α)‖ / ‖K‖) ?_
  filter_upwards with n
  rw [norm_mul, norm_div]
  field_simp
  rfl

end SingularityAnalysis
