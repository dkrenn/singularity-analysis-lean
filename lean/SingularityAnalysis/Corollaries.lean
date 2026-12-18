module

public import SingularityAnalysis.Binomial

/-!
# `∼`-transfer and `Σ`-transfer (Corollaries 2 and 3)

* `coeff_one_sub_cpow_sub_isLittleO` — `[zⁿ](1-z)^α = n^{-α-1}/Γ(-α) + o(n^{-α-1})` (α real).
* `transfer_sim_littleO` — **Corollary 2** in the unified form
  `f(z) = K (1-z)^α + o(|1-z|^α)  ⟹  fₙ = K n^{-α-1}/Γ(-α) + o(n^{-α-1})`;
  for `α ∈ ℕ` this is part (ii) since `1/Γ(-α) = 0` in Mathlib.
* `transfer_isEquivalent` — **Corollary 2 (i)** with `∼`.
* `transfer_sum` — **Corollary 3**, formula (2.27b).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

lemma analyticAt_zero_of_differentiableOn_Delta {f : ℂ → ℂ} {φ η : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) :
    AnalyticAt ℂ f 0 :=
  hf.analyticAt ((isOpen_Delta φ η).mem_nhds (zero_mem_Delta hφ (by linarith) hη))

lemma norm_natCast_cpow_real {n : ℕ} (hn : 0 < n) (β : ℝ) :
    ‖(n : ℂ) ^ (β : ℂ)‖ = (n : ℝ) ^ β := by
  rw [norm_natCast_cpow_of_pos hn]; simp

/-- `[zⁿ](1 - z)^α = n^{-α-1}/Γ(-α) + o(n^{-α-1})` for real `α`. -/
theorem coeff_one_sub_cpow_sub_isLittleO (α : ℝ) :
    (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ (α : ℂ)) n -
        (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ))) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  have h := tendsto_coeff_one_sub_cpow (α : ℂ)
  set L := (Gamma (-(α : ℂ)))⁻¹
  have h0 : Tendsto (fun n : ℕ =>
      coeff (fun z : ℂ => (1 - z) ^ (α : ℂ)) n * (n : ℂ) ^ ((α : ℂ) + 1) - L) atTop (𝓝 0) := by
    simpa using h.sub_const L
  have h1 := (isLittleO_one_iff ℝ).mpr h0
  have h2 : (fun n : ℕ => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_natCast_cpow_real hn, one_mul]
    exact Real.le_norm_self _
  have h3 := h1.mul_isBigO h2
  refine (h3.congr' ?_ (Eventually.of_forall fun n => one_mul _))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (n : ℂ) ^ ((α : ℂ) + 1) * (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) = 1 := by
    rw [← cpow_add _ _ hn']; push_cast; ring_nf; simp
  rw [sub_mul, mul_assoc, hp, mul_one, div_eq_mul_inv, mul_comm ((n : ℂ) ^ _)]

/-- **Corollary 2** (unified form).  If `f` is analytic in `Δ(φ, η)` and
`f(z) = K (1-z)^α + o(|1-z|^α)` as `z → 1` in `Δ`, then
`fₙ = K n^{-α-1}/Γ(-α) + o(n^{-α-1})`.  For `α ∈ ℕ`, `1/Γ(-α) = 0` and this is
Corollary 2 (ii): `fₙ = o(n^{-α-1})`. -/
theorem transfer_sim_littleO {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) (K : ℂ)
    (ho : (fun z => f z - K * (1 - z) ^ (α : ℂ)) =o[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n - K * ((n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ))))
      =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  have hg : DifferentiableOn ℂ (fun z => f z - K * (1 - z) ^ (α : ℂ)) (Delta φ η) :=
    hf.sub ((differentiableOn_one_sub_cpow hφ (by linarith) (α : ℂ)).const_mul K)
  have h1 := transfer_littleO hφ hφ' hη hg ho
  have hfa := analyticAt_zero_of_differentiableOn_Delta hφ hφ' hη hf
  have hca := analyticAt_one_sub_cpow (α : ℂ)
  have h2 := (coeff_one_sub_cpow_sub_isLittleO α).const_mul_left K
  refine (h1.add h2).congr' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun _ => rfl)
  simp only
  have hca' : AnalyticAt ℂ (fun z => K * (1 - z) ^ (α : ℂ)) 0 := analyticAt_const.mul hca
  rw [coeff_sub hfa hca', coeff_const_mul]
  ring

/-- **Corollary 2 (i)** with asymptotic equivalence: if `α ∉ {0, 1, 2, …}`, `K ≠ 0`, and
`f(z) ∼ K (1 - z)^α` as `z → 1` in `Δ`, then `fₙ ∼ K n^{-α-1} / Γ(-α)`. -/
theorem transfer_isEquivalent {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) {K : ℂ} (hK : K ≠ 0)
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => K * (1 - z) ^ (α : ℂ))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => K * ((n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)))) := by
  have hG : Gamma (-(α : ℂ)) ≠ 0 := by
    apply Gamma_ne_zero
    intro m hm
    apply hα m
    have := congrArg Complex.re hm
    simpa using this
  -- the hypothesis in `o`-form
  have ho : (fun z => f z - K * (1 - z) ^ (α : ℂ)) =o[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ α) := by
    refine hsim.isLittleO.trans_isBigO (IsBigO.of_bound ‖K‖ (Eventually.of_forall fun z => ?_))
    rw [norm_mul, norm_cpow_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h := transfer_sim_littleO hφ hφ' hη hf K ho
  -- the comparison function is of exact order `n^{-α-1}`
  have hv : (fun n : ℕ => (n : ℝ) ^ (-α - 1)) =O[atTop]
      (fun n : ℕ => K * ((n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)))) := by
    refine IsBigO.of_bound (‖Gamma (-(α : ℂ))‖ / ‖K‖) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_mul, norm_div, norm_natCast_cpow_real hn,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hK' : 0 < ‖K‖ := norm_pos_iff.mpr hK
    have hG' : 0 < ‖Gamma (-(α : ℂ))‖ := norm_pos_iff.mpr hG
    field_simp
    rfl
  exact h.trans_isBigO hv

/-- **Corollary 3** (formula (2.27b)).  If `f` is analytic in `Δ(φ, η)` and
`f(z) = ∑_{j} c_j (1-z)^{α_j} + O(|1-z|^A)` as `z → 1` in `Δ`, then
`fₙ = ∑_j c_j [zⁿ](1-z)^{α_j} + O(n^{-A-1})`. -/
theorem transfer_sum {f : ℂ → ℂ} {φ η A : ℝ} {m : ℕ} (c α : Fin m → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - ∑ j, c j * (1 - z) ^ α j) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ A)) :
    (fun n : ℕ => coeff f n - ∑ j, c j * coeff (fun z : ℂ => (1 - z) ^ α j) n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
  have hsd : DifferentiableOn ℂ (fun z => ∑ j, c j * (1 - z) ^ α j) (Delta φ η) := by
    intro z hz
    have : DifferentiableWithinAt ℂ (∑ j, fun z : ℂ => c j * (1 - z) ^ α j) (Delta φ η) z :=
      DifferentiableWithinAt.sum fun j _ =>
        ((differentiableOn_one_sub_cpow hφ (by linarith) (α j)).const_mul (c j)) z hz
    rw [Finset.sum_fn] at this
    exact this
  have h := transfer_bigO (f := fun z => f z - ∑ j, c j * (1 - z) ^ α j) hφ hφ' hη
    (hf.sub hsd) hO
  have hfa := analyticAt_zero_of_differentiableOn_Delta hφ hφ' hη hf
  have hsa : AnalyticAt ℂ (fun z => ∑ j, c j * (1 - z) ^ α j) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_one_sub_cpow (α j))
  refine h.congr' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun _ => rfl)
  simp only
  rw [coeff_sub hfa hsa, coeff_sum (f := fun j z => c j * (1 - z) ^ α j) _ (fun j _ => analyticAt_const.mul (analyticAt_one_sub_cpow (α j)))]
  simp only [coeff_const_mul]

end SingularityAnalysis
