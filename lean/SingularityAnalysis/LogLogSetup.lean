module

public import SingularityAnalysis.HankelSetup

/-!
# Setup for Theorem 3B: `logLogFactor` on `ℂ \ [1, ∞)`

* `logFactor z = ∫₀¹ dt / (1 - t z)` for `z ∈ ℂ \ [1, ∞)`, hence `Im (logFactor z)` has the
  sign of `Im z`.
* Consequently `logLogFactor z = (1/z) log (logFactor z)` never lies on `(-∞, 0]`, so
  `f3B α γ δ z = (1-z)^α logFactor(z)^γ logLogFactor(z)^δ` is analytic on `ℂ \ [1, ∞)`.
-/

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

lemma one_sub_smul_mem_slitPlane {z : ℂ} (hz : z ∈ slitRegion) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 1 - (t : ℂ) * z ∈ slitPlane := by
  have h := starConvex_slitRegion hz (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
  simpa [slitRegion, Complex.real_smul] using h

lemma hasDerivAt_neg_log_one_sub_mul {z : ℂ} {t : ℝ} (h : 1 - (t : ℂ) * z ∈ slitPlane) :
    HasDerivAt (fun s : ℝ => -log (1 - (s : ℂ) * z)) (z / (1 - (t : ℂ) * z)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * z) (-z) t := by
    have := ((hasDerivAt_id (t : ℂ)).comp_ofReal (z := t)).mul_const z
    simpa using (this.const_sub 1)
  have := (h1.clog_real h).neg
  convert this using 1
  field_simp

/-- `logFactor z = ∫₀¹ dt / (1 - t z)`. -/
lemma logFactor_eq_integral {z : ℂ} (hz : z ∈ slitRegion) (hz0 : z ≠ 0) :
    logFactor z = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ := by
  have hne : ∀ t ∈ uIcc (0 : ℝ) 1, 1 - (t : ℂ) * z ∈ slitPlane := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact one_sub_smul_mem_slitPlane hz ht.1 ht.2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -log (1 - (s : ℂ) * z)) (z / (1 - (t : ℂ) * z)) t :=
    fun t ht => hasDerivAt_neg_log_one_sub_mul (hne t ht)
  have hcont : ContinuousOn (fun t : ℝ => z / (1 - (t : ℂ) * z)) (uIcc 0 1) := by
    intro t ht
    have hc : ContinuousAt (fun s : ℝ => 1 - (s : ℂ) * z) t := by fun_prop
    exact (continuousAt_const.div hc (slitPlane_ne_zero (hne t ht))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have e : -log (1 - ((1 : ℝ) : ℂ) * z) - -log (1 - ((0 : ℝ) : ℂ) * z) = -log (1 - z) := by
    simp
  rw [e] at hftc
  rw [logFactor_of_ne hz0, ← hftc]
  have : (fun t : ℝ => z / (1 - (t : ℂ) * z)) = fun t : ℝ => z * (1 - (t : ℂ) * z)⁻¹ := by
    funext t; rw [div_eq_mul_inv]
  rw [this, intervalIntegral.integral_const_mul]
  field_simp

/-- `Im (logFactor z) > 0` if `Im z > 0`. -/
lemma logFactor_im_pos {z : ℂ} (hz : z ∈ slitRegion) (him : 0 < z.im) :
    0 < (logFactor z).im := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at him; simp at him
  rw [logFactor_eq_integral hz hz0]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (t : ℂ) * z ≠ 0 := fun t ht =>
    slitPlane_ne_zero (one_sub_smul_mem_slitPlane hz ht.1 ht.2)
  have hcont : ContinuousOn (fun t : ℝ => (1 - (t : ℂ) * z)⁻¹) (Icc 0 1) := by
    intro t ht
    have hc : ContinuousAt (fun s : ℝ => 1 - (s : ℂ) * z) t := by fun_prop
    exact (hc.inv₀ (hne t ht)).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) * z)⁻¹) volume 0 1 :=
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
  simp only [Complex.imCLM_apply]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one
  · intro t ht
    have hw := hne t ⟨ht.1.le, ht.2.le⟩
    rw [Complex.inv_im]
    apply div_pos _ (Complex.normSq_pos.mpr hw)
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_sub, neg_neg]
    exact mul_pos ht.1 him
  · exact zero_lt_one

lemma logFactor_im_neg {z : ℂ} (hz : z ∈ slitRegion) (him : z.im < 0) :
    (logFactor z).im < 0 := by
  -- symmetry `logFactor (conj z) = conj (logFactor z)`
  have hz0 : z ≠ 0 := by intro h; rw [h] at him; simp at him
  have hzc : (starRingEnd ℂ) z ∈ slitRegion := by
    have : 1 - (starRingEnd ℂ) z = (starRingEnd ℂ) (1 - z) := by simp
    show 1 - (starRingEnd ℂ) z ∈ slitPlane
    rw [this]
    have h : 1 - z ∈ slitPlane := hz
    rw [mem_slitPlane_iff] at h ⊢
    simpa using h
  have hpos := logFactor_im_pos hzc (by simpa using him)
  have hconj : logFactor ((starRingEnd ℂ) z) = (starRingEnd ℂ) (logFactor z) := by
    rw [logFactor_of_ne hz0, logFactor_of_ne (by simpa using hz0), map_div₀, map_neg]
    congr 1
    rw [show 1 - (starRingEnd ℂ) z = (starRingEnd ℂ) (1 - z) by simp,
      Complex.log_conj_eq_ite, ite_eq_right_iff.mpr (fun h => absurd h (slitPlane_arg_ne_pi hz))]
  rw [hconj] at hpos
  simpa using hpos

/-- `logLogFactor z = (1/z) log (logFactor z)` for `z ≠ 0`. -/
lemma logLogFactor_of_ne {z : ℂ} (hz : z ≠ 0) : logLogFactor z = log (logFactor z) / z := by
  unfold logLogFactor
  rw [dslope_of_ne _ hz, slope_def_field]
  simp [logFactor_zero]

lemma differentiableOn_log_logFactor :
    DifferentiableOn ℂ (fun w => log (logFactor w)) slitRegion := fun w hw =>
  (((differentiableOn_logFactor w hw).differentiableAt
    (isOpen_slitRegion.mem_nhds hw)).clog (logFactor_mem_slitPlane hw)).differentiableWithinAt

lemma differentiableOn_logLogFactor : DifferentiableOn ℂ logLogFactor slitRegion := by
  unfold logLogFactor
  exact (differentiableOn_dslope (isOpen_slitRegion.mem_nhds zero_mem_slitRegion)).mpr
    differentiableOn_log_logFactor

/-- On `(0, 1/8]`: `logLogFactor x ≥ 1/5`. -/
lemma logLogFactor_re_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 8) :
    1 / 5 ≤ (logLogFactor (x : ℂ)).re := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have h1x : 0 < 1 - x := by linarith
  set a := -Real.log (1 - x) / x with ha
  -- `-log(1-x) ≥ x + x²/4`
  have hser := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos hx0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_pos hx0] at hser
  have hcube : x ^ 3 / (1 - x) ≤ 8 / 7 * x ^ 3 := by
    rw [div_le_iff₀ h1x]; nlinarith [pow_pos hx0 3]
  have hlog : x + x ^ 2 / 4 ≤ -Real.log (1 - x) := by
    have h2 := (abs_le.mp hser).2
    norm_num at h2
    have hx3 : x ^ 3 ≤ x ^ 2 / 8 := by nlinarith [sq_nonneg x]
    nlinarith [hcube, h2, hx3, sq_nonneg x]
  have ha1 : 1 + x / 4 ≤ a := by
    rw [ha, le_div_iff₀ hx0]; nlinarith
  have ha0 : 0 < a := by linarith
  have hlf : logFactor (x : ℂ) = (a : ℂ) := by
    rw [logFactor_of_ne hxC, ha]
    push_cast
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log h1x.le]
  have hll : logLogFactor (x : ℂ) = ((Real.log a / x : ℝ) : ℂ) := by
    rw [logLogFactor_of_ne hxC, hlf, ← Complex.ofReal_log ha0.le]; push_cast; ring
  rw [hll, Complex.ofReal_re, le_div_iff₀ hx0]
  -- `log a ≥ log (1 + x/4) ≥ (x/4)/(1 + x/4)`
  have hl1 : Real.log (1 + x / 4) ≤ Real.log a := Real.log_le_log (by positivity) ha1
  have hl2 : (x / 4) / (1 + x / 4) ≤ Real.log (1 + x / 4) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + x / 4) by positivity)
    rw [one_div, Real.log_inv] at h
    have : (1 + x / 4)⁻¹ - 1 = -((x / 4) / (1 + x / 4)) := by field_simp; ring
    linarith
  have hl3 : 1 / 5 * x ≤ (x / 4) / (1 + x / 4) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- `logLogFactor` maps `ℂ \ [1, ∞)` into the slit plane. -/
lemma logLogFactor_mem_slitPlane {z : ℂ} (hz : z ∈ slitRegion) :
    logLogFactor z ∈ slitPlane := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hcont : ContinuousAt logLogFactor 0 :=
      ((differentiableOn_logLogFactor 0 zero_mem_slitRegion).differentiableAt
        (isOpen_slitRegion.mem_nhds zero_mem_slitRegion)).continuousAt
    have hlow : ∀ x : ℝ, 0 < x → x ≤ 1 / 8 → 1 / 5 ≤ (logLogFactor (x : ℂ)).re :=
      fun x hx0 hx1 => logLogFactor_re_ge hx0 hx1
    have ht : Tendsto (fun x : ℝ => (logLogFactor (x : ℂ)).re) (𝓝[>] 0)
        (𝓝 (logLogFactor 0).re) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_ofReal.tendsto (0 : ℝ))
      exact ((Complex.continuous_re.tendsto _).comp (hcont.tendsto.comp h1)).mono_left
        nhdsWithin_le_nhds
    have h15 : 1 / 5 ≤ (logLogFactor 0).re := by
      apply ge_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with x hx
      exact hlow x hx.1 hx.2.le
    rw [mem_slitPlane_iff]; left; linarith
  by_contra hc
  rw [mem_slitPlane_iff] at hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set c := logLogFactor z with hcdef
  set A := logFactor z with hA
  have heq : log A = c * z := by rw [hcdef, logLogFactor_of_ne hz0]; field_simp; rfl
  have hIm := congrArg Complex.im heq
  have hRe := congrArg Complex.re heq
  simp only [Complex.log_im, Complex.log_re, Complex.mul_im, Complex.mul_re, him, zero_mul,
    add_zero, mul_zero, sub_zero] at hIm hRe
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have h1 := logFactor_im_neg hz hneg
    have h2 : arg A < 0 := Complex.arg_neg_iff.mpr h1
    nlinarith
  · have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzero]
    have hx1 : 0 < 1 - z.re := by
      have h : 1 - z ∈ slitPlane := hz
      rw [mem_slitPlane_iff] at h
      rcases h with h | h
      · simpa using h
      · exfalso; apply h; simp [hzero]
    have hx0 : z.re ≠ 0 := by intro h; apply hz0; rw [hzr, h]; simp
    have hAr : A = ((-Real.log (1 - z.re) / z.re : ℝ) : ℂ) := by
      rw [hA, logFactor_of_ne hz0, hzr]
      push_cast
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log hx1.le]
      simp
    have hnA : ‖A‖ = |-Real.log (1 - z.re) / z.re| := by rw [hAr, Complex.norm_real, Real.norm_eq_abs]
    rw [hnA] at hRe
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have hl : Real.log (1 - z.re) < -z.re :=
        by have := Real.log_lt_sub_one_of_pos hx1 (by linarith); linarith
      have hl0 : 0 < Real.log (1 - z.re) := Real.log_pos (by linarith)
      have ha0 : 0 < -Real.log (1 - z.re) / z.re := div_pos_of_neg_of_neg (by linarith) hneg
      have ha1 : -Real.log (1 - z.re) / z.re < 1 := by
        rw [div_lt_one_of_neg hneg]; linarith
      rw [abs_of_pos ha0] at hRe
      have := Real.log_neg ha0 ha1
      nlinarith
    · have hx1' : z.re < 1 := by linarith
      have hl : Real.log (1 - z.re) < -z.re :=
        by have := Real.log_lt_sub_one_of_pos hx1 (by linarith); linarith
      have ha1 : 1 < -Real.log (1 - z.re) / z.re := by
        rw [one_lt_div hpos]; linarith
      rw [abs_of_pos (by linarith)] at hRe
      have := Real.log_pos ha1
      nlinarith
  · have h1 := logFactor_im_pos hz hpos
    have h2 : 0 < arg A := by
      have := Complex.arg_nonneg_iff.mpr h1.le
      rcases eq_or_lt_of_le this with h | h
      · exfalso; rw [eq_comm, Complex.arg_eq_zero_iff] at h; linarith [h.2]
      · exact h
    nlinarith

end SingularityAnalysis
