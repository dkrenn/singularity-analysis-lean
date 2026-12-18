module

public import SingularityAnalysis.Estimates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large functions (Section 4.1, Theorem 4)

**Theorem 4.**  If `f` is analytic in `|z| < 1` and `f(z) = O(|1 - z|^α)` with `α < -1`, then
`fₙ = O(n^{-α-1})`.  No analytic continuation beyond the unit disc is needed; the proof
integrates over the circle `|z| = 1 - 1/n`.

*Interpretation of the hypothesis.*  Read literally ("as `z → 1` in this domain") the statement
is false: `f(z) = (1 + z)^{-10}` is `O(|1-z|^{-2})` near `1` but `fₙ` grows like `n⁹`.  The
proof in the paper uses the bound `|f(z)| ≤ K|1-z|^α` on the whole circle `|z| = 1 - 1/n`, i.e.
uniformly in the disc.  We therefore formalize the hypothesis as
`f =O[𝓟 (ball 0 1)] (fun z => ‖1 - z‖ ^ α)` (see the list of questions).
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real NNReal

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- Lower bound `|1 - r e^{iθ}| ≥ (1 - r + |θ|)/(2π)` for `1/2 ≤ r ≤ 1`, `|θ| ≤ π`. -/
lemma norm_one_sub_circleMap_ge {r θ : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ π) : (1 - r + |θ|) / (2 * π) ≤ ‖1 - circleMap 0 r θ‖ := by
  have hpi := Real.pi_pos
  set w := 1 - circleMap 0 r θ with hw
  have hre : w.re = 1 - r * Real.cos θ := by simp [hw, circleMap]
  have him : w.im = -(r * Real.sin θ) := by simp [hw, circleMap]
  have hnormsq : ‖w‖ ^ 2 = (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  set x := |θ| / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ π / 2 := by rw [hx]; linarith
  have hsinx : 2 / π * x ≤ Real.sin x := Real.mul_le_sin hx0 hx1
  have hcos : Real.cos θ = 1 - 2 * Real.sin x ^ 2 := by
    have h1 : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
    rw [h1, show |θ| = 2 * x by rw [hx]; ring, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq x
    linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  have hkey : ‖w‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin x ^ 2 := by
    rw [hnormsq]; nlinarith
  have hsx : (|θ| / π) ^ 2 ≤ Real.sin x ^ 2 := by
    have h2 : |θ| / π = 2 / π * x := by rw [hx]; field_simp
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) hsinx 2
  have hlow : ((1 - r + |θ|) / (2 * π)) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hkey, div_pow]
    rw [div_le_iff₀ (by positivity)]
    have hθsq : |θ| ^ 2 ≤ π ^ 2 * Real.sin x ^ 2 := by
      have := hsx; rw [div_pow, div_le_iff₀ (by positivity)] at this; linarith
    have hpi2 : 1 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg (1 - r - |θ|), abs_nonneg θ, sq_nonneg (1 - r)]
  have hpos : 0 ≤ (1 - r + |θ|) / (2 * π) := by
    apply div_nonneg _ (by positivity); linarith [abs_nonneg θ]
  nlinarith [norm_nonneg w]

/-- `(1 - 1/n)^n ≥ e^{-3}` for `n ≥ 2`. -/
lemma exp_neg_three_le_apex_pow {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-3) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  have h := one_div_pow_le_exp hn (le_refl 0) zero_le_one
  simp only [add_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  have hA0 : 0 < 1 - 1 / (n : ℝ) := apex_pos hn
  have hA1 : 1 - 1 / (n : ℝ) ≤ 1 := (apex_lt_one (n := n) (by omega)).le
  have h1 : Real.exp (-3) ≤ (1 - 1 / (n : ℝ)) ^ (n + 1) := by
    rw [one_div_le (pow_pos hA0 _) (Real.exp_pos _)] at h
    rwa [Real.exp_neg, ← one_div]
  calc Real.exp (-3) ≤ (1 - 1 / (n : ℝ)) ^ (n + 1) := h1
    _ ≤ (1 - 1 / (n : ℝ)) ^ n := pow_le_pow_of_le_one hA0.le hA1 (by omega)

/-- `∫₀^π (1/n + θ)^α dθ ≤ n^{-α-1}/(-α-1)` for `α < -1`. -/
lemma integral_rpow_shift_le {α : ℝ} (hα : α < -1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..π, (1 / (n : ℝ) + θ) ^ α ≤ (n : ℝ) ^ (-α - 1) / (-α - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (0 : ℝ) < 1 / n := by positivity
  rw [intervalIntegral.integral_comp_add_left (fun x => x ^ α), add_zero]
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    intro h; linarith [h.1]⟩)]
  have h1 : 0 ≤ (1 / (n : ℝ) + π) ^ (α + 1) := Real.rpow_nonneg (by positivity) _
  have h2 : (1 / (n : ℝ)) ^ (α + 1) = (n : ℝ) ^ (-α - 1) := by
    rw [one_div, Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]; ring_nf
  rw [h2, div_le_iff_of_neg (by linarith : α + 1 < 0)]
  have h3 : (n : ℝ) ^ (-α - 1) / (-α - 1) * (α + 1) = -(n : ℝ) ^ (-α - 1) := by
    have : -α - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [h3]; linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem 4.**  If `f` is analytic in the unit disc and `|f(z)| = O(|1 - z|^α)` uniformly
in the disc, with `α < -1`, then `[zⁿ] f(z) = O(n^{-α-1})`. -/
theorem transfer_large {f : ℂ → ℂ} {α : ℝ} (hα : α < -1)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hO : f =O[𝓟 (ball (0 : ℂ) 1)] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  obtain ⟨K, hK0, hK⟩ := hO.exists_nonneg
  have hKb := hK.bound
  rw [eventually_principal] at hKb
  have hpi := Real.pi_pos
  set C : ℝ := (2 * π)⁻¹ * (K * (2 * π) ^ (-α) * (2 * ((1 : ℝ) / (-α - 1)))) * Real.exp 3
    with hC
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set r : ℝ := 1 - 1 / (n : ℝ) with hr
  have hr0 : 0 < r := apex_pos hn
  have hr1 : r < 1 := apex_lt_one (n := n) (by omega)
  have hrhalf : 1 / 2 ≤ r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hr]; have : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
    linarith
  -- power series on the disc of radius `r`
  have hd : DifferentiableOn ℂ f (closedBall 0 (r.toNNReal : ℝ)) := by
    rw [Real.coe_toNNReal _ hr0.le]
    exact hf.mono (closedBall_subset_ball hr1)
  have hps := hd.hasFPowerSeriesOnBall (by simpa using hr0)
  rw [coeff_eq_of_hasFPowerSeriesAt hps.hasFPowerSeriesAt, ←
    FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hcp := norm_cauchyPowerSeries_le f 0 (r.toNNReal : ℝ) n
  have hrr : ((r.toNNReal : ℝ)) = r := Real.coe_toNNReal _ hr0.le
  rw [hrr] at hcp ⊢
  refine hcp.trans ?_
  -- bound of the circle integral
  have hcont : Continuous (fun θ => ‖f (circleMap 0 r θ)‖) := by
    refine continuous_norm.comp ?_
    refine (hf.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => ?_)
    simp [norm_circleMap_zero, abs_of_pos hr0, hr1]
  have hper : Function.Periodic (fun θ => ‖f (circleMap 0 r θ)‖) (2 * π) := by
    intro θ; simp [periodic_circleMap 0 r θ]
  have hshift : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ =
      ∫ θ in (-π)..π, ‖f (circleMap 0 r θ)‖ := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    simp only [zero_add] at this
    rw [this]; ring_nf
  set g : ℝ → ℝ := fun θ => K * (2 * π) ^ (-α) * (1 / (n : ℝ) + |θ|) ^ α with hg
  have hgcont : Continuous g := by
    refine continuous_const.mul ?_
    refine Continuous.rpow_const (by fun_prop) (fun θ => Or.inl ?_)
    have : (0 : ℝ) < 1 / n := by positivity
    linarith [abs_nonneg θ]
  have hpt : ∀ θ ∈ Icc (-π) π, ‖f (circleMap 0 r θ)‖ ≤ g θ := by
    intro θ hθ
    have hθ' : |θ| ≤ π := abs_le.mpr hθ
    have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      simp [norm_circleMap_zero, abs_of_pos hr0, hr1]
    have h1 := hKb _ hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h1
    have hlow := norm_one_sub_circleMap_ge hrhalf hr1.le hθ'
    have hX : 0 < (1 - r + |θ|) / (2 * π) := by
      apply div_pos _ (by positivity); rw [hr]; have : (0 : ℝ) < 1 / n := by positivity
      linarith [abs_nonneg θ]
    have h2 : ‖1 - circleMap 0 r θ‖ ^ α ≤ ((1 - r + |θ|) / (2 * π)) ^ α :=
      Real.rpow_le_rpow_of_nonpos hX hlow (by linarith)
    have h3 : ((1 - r + |θ|) / (2 * π)) ^ α = (2 * π) ^ (-α) * (1 / (n : ℝ) + |θ|) ^ α := by
      rw [Real.div_rpow (by linarith [abs_nonneg θ]) (by positivity), Real.rpow_neg (by positivity), hr]
      ring_nf
    calc ‖f (circleMap 0 r θ)‖ ≤ K * ‖1 - circleMap 0 r θ‖ ^ α := h1
      _ ≤ K * ((1 - r + |θ|) / (2 * π)) ^ α := by gcongr
      _ = g θ := by rw [h3, hg]; ring
  have hint : ∫ θ in (-π)..π, g θ ≤ K * (2 * π) ^ (-α) * (2 * ((n : ℝ) ^ (-α - 1) / (-α - 1))) := by
    rw [hg, intervalIntegral.integral_const_mul]
    gcongr
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := -π) (b := 0) (c := π) (μ := volume)
      (f := fun θ => (1 / (n : ℝ) + |θ|) ^ α)
      ((Continuous.rpow_const (by fun_prop) (fun θ => Or.inl (by
        have : (0 : ℝ) < 1 / n := by positivity
        linarith [abs_nonneg θ]))).intervalIntegrable _ _)
      ((Continuous.rpow_const (by fun_prop) (fun θ => Or.inl (by
        have : (0 : ℝ) < 1 / n := by positivity
        linarith [abs_nonneg θ]))).intervalIntegrable _ _)
    rw [← hsplit]
    have hneg : ∫ θ in (-π)..0, (1 / (n : ℝ) + |θ|) ^ α =
        ∫ θ in (0 : ℝ)..π, (1 / (n : ℝ) + |θ|) ^ α := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
        (fun θ => (1 / (n : ℝ) + |θ|) ^ α)
      simp only [abs_neg, neg_zero] at this
      exact this.symm
    have hpos : ∫ θ in (0 : ℝ)..π, (1 / (n : ℝ) + |θ|) ^ α =
        ∫ θ in (0 : ℝ)..π, (1 / (n : ℝ) + θ) ^ α := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le hpi.le] at hθ
      simp only [abs_of_nonneg hθ.1]
    rw [hneg, hpos]
    have := integral_rpow_shift_le hα (n := n) (by omega)
    linarith
  have hcirc : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ ≤
      K * (2 * π) ^ (-α) * (2 * ((n : ℝ) ^ (-α - 1) / (-α - 1))) := by
    rw [hshift]
    refine le_trans ?_ hint
    exact intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      (hgcont.intervalIntegrable _ _) hpt
  have hrn : |r|⁻¹ ^ n ≤ Real.exp 3 := by
    rw [abs_of_pos hr0, inv_pow]
    have := exp_neg_three_le_apex_pow hn
    rw [← hr] at this
    calc (r ^ n)⁻¹ ≤ (Real.exp (-3))⁻¹ := inv_anti₀ (Real.exp_pos _) this
      _ = Real.exp 3 := by rw [← Real.exp_neg, neg_neg]
  have hnb : ‖(n : ℝ) ^ (-α - 1)‖ = (n : ℝ) ^ (-α - 1) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)
  rw [hnb, hC]
  have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  calc (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖) * |r|⁻¹ ^ n
      ≤ (2 * π)⁻¹ * (K * (2 * π) ^ (-α) * (2 * ((n : ℝ) ^ (-α - 1) / (-α - 1)))) *
          Real.exp 3 := by
        gcongr
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (mul_nonneg zero_le_two (div_nonneg (by positivity) (by linarith))))
    _ = (2 * π)⁻¹ * (K * (2 * π) ^ (-α) * (2 * (1 / (-α - 1)))) * Real.exp 3 *
          (n : ℝ) ^ (-α - 1) := by ring

end SingularityAnalysis
