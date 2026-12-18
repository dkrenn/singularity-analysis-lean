module

public import SingularityAnalysis.Contour
public import SingularityAnalysis.Binomial

/-!
# Uniform Taylor remainders (Cauchy estimates) and scaling of coefficients

* `norm_sub_taylor_le`: if `h` is holomorphic on `closedBall 0 R` and `|h| ≤ B` on the circle
  `|w| = R`, then `|h(w) - ∑_{k<M} h_k w^k| ≤ 2B (|w|/R)^M` for `|w| ≤ R/2`.  The constant
  depends only on `B`, which makes the bound uniform in parameters.
* `coeff_comp_mul`: `[u^k] h(c u) = c^k [u^k] h(u)`.
-/

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real NNReal

@[expose] public noncomputable section
namespace SingularityAnalysis

theorem norm_sub_taylor_le {h : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ h (closedBall 0 R)) (hB : ∀ w ∈ sphere (0 : ℂ) R, ‖h w‖ ≤ B)
    (M : ℕ) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    ‖h w - ∑ k ∈ Finset.range M, coeff h k * w ^ k‖ ≤ 2 * B * (‖w‖ / R) ^ M := by
  set R' : ℝ≥0 := ⟨R, hR.le⟩ with hR'
  have hR'0 : (0 : ℝ≥0) < R' := by rw [hR']; exact_mod_cast hR
  have hcl : DiffContOnCl ℂ h (ball (0 : ℂ) R') := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by simp [hR'] ; exact hR.ne')]
    exact hd
  have hps := hcl.hasFPowerSeriesOnBall hR'0
  set p := cauchyPowerSeries h 0 R' with hp
  have hcoeff : ∀ k, coeff h k = p.coeff k := fun k =>
    coeff_eq_of_hasFPowerSeriesAt hps.hasFPowerSeriesAt k
  have hwR : w ∈ Metric.eball (0 : ℂ) R' := by
    rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_zero_right]
    have : ‖w‖ < R := by linarith
    exact this
  have hsum := hps.hasSum hwR
  rw [zero_add] at hsum
  have hterm : ∀ k, p k (fun _ => w) = coeff h k * w ^ k := by
    intro k
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, hcoeff, mul_comm]
  simp_rw [hterm] at hsum
  have htail := (hasSum_nat_add_iff' M).mpr hsum
  -- coefficient bounds
  have hB0 : 0 ≤ B := by
    have := hB (R : ℂ) (by simp [abs_of_pos hR])
    exact (norm_nonneg _).trans this
  have hcb : ∀ k, ‖coeff h k‖ ≤ B * (R⁻¹) ^ k := by
    intro k
    rw [hcoeff, ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    have hcirc : ∀ θ, circleMap 0 R θ ∈ sphere (0 : ℂ) R := fun θ => by
      rw [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_of_pos hR]
    have h0 := norm_cauchyPowerSeries_le h 0 R' k
    rw [show ((R' : ℝ≥0) : ℝ) = R from rfl] at h0
    refine h0.trans ?_
    have hint : ∫ θ in (0 : ℝ)..2 * π, ‖h (circleMap 0 R θ)‖ ≤ ∫ θ in (0 : ℝ)..2 * π, B := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.norm
        exact hd.continuousOn.comp (continuous_circleMap 0 R).continuousOn
          (fun θ _ => sphere_subset_closedBall (hcirc θ))
      · exact intervalIntegrable_const
      · intro θ _
        exact hB _ (hcirc θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    rw [abs_of_pos hR]
    calc (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, ‖h (circleMap 0 R θ)‖) * R⁻¹ ^ k ≤
        (2 * π)⁻¹ * (2 * π * B) * R⁻¹ ^ k := by gcongr
      _ = B * R⁻¹ ^ k := by field_simp
  set q := ‖w‖ / R with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hR]; linarith
  have hgeom : HasSum (fun k : ℕ => B * q ^ M * q ^ k) (B * q ^ M * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hle := htail.norm_le_of_bounded hgeom (fun k => by
    rw [norm_mul, norm_pow]
    calc ‖coeff h (k + M)‖ * ‖w‖ ^ (k + M) ≤ B * R⁻¹ ^ (k + M) * ‖w‖ ^ (k + M) := by
          gcongr; exact hcb _
      _ = B * q ^ M * q ^ k := by rw [hq, div_eq_mul_inv]; ring)
  refine hle.trans ?_
  have : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hBq : 0 ≤ B * q ^ M := by positivity
  calc B * q ^ M * (1 - q)⁻¹ ≤ B * q ^ M * 2 := by gcongr
    _ = 2 * B * q ^ M := by ring

/-- `dslope` and scaling. -/
lemma swap_dslope_comp_mul {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0) (c : ℂ) :
    Function.swap dslope 0 (fun u => g (c * u)) = fun u => c * Function.swap dslope 0 g (c * u) := by
  funext u
  simp only [Function.swap]
  rcases eq_or_ne u 0 with rfl | hu
  · rw [dslope_same, mul_zero, dslope_same]
    have h1 : HasDerivAt (fun u => g (c * u)) (deriv g (c * 0) * c) 0 := by
      have := hg.hasDerivAt.comp_of_eq (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul c) (by simp)
      simpa [Function.comp_def] using this
    rw [h1.deriv]; simp [mul_comm]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [dslope_of_ne _ hu, slope_def_field]
    rw [dslope_of_ne _ hu, dslope_of_ne _ (mul_ne_zero hc hu), slope_def_field, slope_def_field]
    simp only [mul_zero, sub_zero]
    field_simp

/-- `[u^k] h(c u) = c^k [u^k] h(u)` for `h` analytic at `0`. -/
lemma coeff_comp_mul {h : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hd : DifferentiableOn ℂ h U) (c : ℂ) (k : ℕ) :
    coeff (fun u => h (c * u)) k = c ^ k * coeff h k := by
  -- all iterated dslopes are differentiable near 0
  have hiter : ∀ j, DifferentiableAt ℂ ((Function.swap dslope 0)^[j] h) 0 := fun j =>
    (differentiableOn_iterate_dslope hU hd j).differentiableAt hU
  have key : ∀ j, (Function.swap dslope 0)^[j] (fun u => h (c * u)) =
      fun u => c ^ j * (Function.swap dslope 0)^[j] h (c * u) := by
    intro j
    induction j with
    | zero => funext u; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have hsm : (fun u => c ^ j * (Function.swap dslope 0)^[j] h (c * u)) =
          fun u => c ^ j * ((Function.swap dslope 0)^[j] h (c * u)) := rfl
      funext u
      simp only [Function.swap]
      rcases eq_or_ne u 0 with rfl | hu
      · rw [dslope_same, mul_zero, dslope_same]
        have h1 : HasDerivAt (fun u => c ^ j * (Function.swap dslope 0)^[j] h (c * u))
            (c ^ j * (deriv ((Function.swap dslope 0)^[j] h) (c * 0) * c)) 0 := by
          have := (hiter j).hasDerivAt.comp_of_eq (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul c)
            (by simp)
          simpa using this.const_mul (c ^ j)
        rw [h1.deriv]; simp; ring
      · rcases eq_or_ne c 0 with rfl | hc
        · simp [dslope_of_ne _ hu, slope_def_field]
        rw [dslope_of_ne _ hu, dslope_of_ne _ (mul_ne_zero hc hu), slope_def_field,
          slope_def_field]
        simp only [mul_zero]
        field_simp
        ring
  have ha : AnalyticAt ℂ h 0 := hd.analyticAt hU
  have hca : AnalyticAt ℂ (fun u => h (c * u)) 0 :=
    ha.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  rw [coeff_eq_iterate_dslope hca, coeff_eq_iterate_dslope ha, key]
  simp

end SingularityAnalysis
