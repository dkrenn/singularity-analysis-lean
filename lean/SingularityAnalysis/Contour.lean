module

public import SingularityAnalysis.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cauchy's coefficient formula along a Δ-contour

The proofs in the paper evaluate `fₙ = (2πi)⁻¹ ∮ f(z) z^{-n-1} dz` along a contour which leaves
the unit disc near `z = 1` at an angle.  We use the following (slightly modified) contour with
*apex* `a ∈ (0,1)` and *corner* `P` (`Re P > 0`, `Im P > 0`):

* the segment from `a` to `P`,
* the arc of the circle `|z| = |P|` from `P` counter-clockwise to `conj P`,
* the segment from `conj P` back to `a`.

(The paper uses a small circle of radius `1/n` around `1` together with two rays from `1`;
our apex `a = 1 - 1/n` plays the same rôle, cf. `Transfer.lean`.)

Main result: `coeff_eq_deltaContourInt` — if `f` is holomorphic on an open set `U` which is
star-convex with respect to `0` and contains the contour, then
`∮ f(z)/z^{n+1} dz = 2πi · [zⁿ] f(z)`.

The proof avoids a general Cauchy theorem: we write
`f(z) = ∑_{k ≤ n} c_k z^k + z^{n+1} g(z)` with `g` holomorphic on `U` (iterated `dslope`),
construct a primitive of `g` on the star-convex set `U` explicitly
(`G(z) = z ∫₀¹ g(tz) dt`), and compute `∮ dz/z = 2πi` directly.
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real ComplexConjugate Interval

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Line integrals over segments and arcs -/

/-- `∫` of `F` along the oriented segment from `p` to `q`. -/
def segInt (F : ℂ → ℂ) (p q : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, F (p + s * (q - p)) * (q - p)

/-- `∫` of `F` along the arc `θ ↦ R e^{iθ}`, `θ ∈ [θ₁, θ₂]`. -/
def arcInt (F : ℂ → ℂ) (R θ₁ θ₂ : ℝ) : ℂ :=
  ∫ θ in θ₁..θ₂, F (circleMap 0 R θ) * (circleMap 0 R θ * I)

/-- The integral along the Δ-contour with apex `a` and corner `P`. -/
def deltaContourInt (F : ℂ → ℂ) (a : ℝ) (P : ℂ) : ℂ :=
  segInt F a P + arcInt F ‖P‖ (arg P) (2 * π - arg P) - segInt F a (conj P)

/-- The trace of the Δ-contour. -/
def deltaContour (a : ℝ) (P : ℂ) : Set ℂ :=
  segment ℝ (a : ℂ) P ∪ circleMap 0 ‖P‖ '' Icc (arg P) (2 * π - arg P) ∪
    segment ℝ (a : ℂ) (conj P)

lemma seg_mem {p q : ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    p + (s : ℂ) * (q - p) ∈ segment ℝ p q := by
  rw [segment_eq_image']
  exact ⟨s, hs, by simp [Complex.real_smul]⟩

lemma seg_hasDerivAt (p q : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => p + (s : ℂ) * (q - p)) (q - p) s := by
  have := (((hasDerivAt_id s).ofReal_comp).mul_const (q - p)).const_add p
  simpa using this

lemma seg_continuous (p q : ℂ) : Continuous (fun s : ℝ => p + (s : ℂ) * (q - p)) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- Fundamental theorem of calculus along a segment. -/
lemma segInt_eq_sub {F Φ : ℂ → ℂ} {p q : ℂ}
    (hΦ : ∀ z ∈ segment ℝ p q, HasDerivAt Φ (F z) z) (hF : ContinuousOn F (segment ℝ p q)) :
    segInt F p q = Φ q - Φ p := by
  unfold segInt
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => Φ (p + s * (q - p))) (f' := fun s => F (p + s * (q - p)) * (q - p)) ?_ ?_
  · simpa using h
  · intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact (hΦ _ (seg_mem hs)).comp s (seg_hasDerivAt p q s)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hF.comp (seg_continuous p q).continuousOn (fun s hs => seg_mem hs)

/-- Fundamental theorem of calculus along an arc. -/
lemma arcInt_eq_sub {F Φ : ℂ → ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (hΦ : ∀ θ ∈ Icc θ₁ θ₂, HasDerivAt Φ (F (circleMap 0 R θ)) (circleMap 0 R θ))
    (hF : ContinuousOn F (circleMap 0 R '' Icc θ₁ θ₂)) :
    arcInt F R θ₁ θ₂ = Φ (circleMap 0 R θ₂) - Φ (circleMap 0 R θ₁) := by
  unfold arcInt
  apply integral_eq_sub_of_hasDerivAt (f := fun θ => Φ (circleMap 0 R θ))
  · intro θ hθ'
    rw [uIcc_of_le hθ] at hθ'
    exact (hΦ θ hθ').comp θ (hasDerivAt_circleMap 0 R θ)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hθ]
    refine ContinuousOn.mul ?_ ((continuous_circleMap 0 R).continuousOn.mul continuousOn_const)
    exact hF.comp (continuous_circleMap 0 R).continuousOn (fun θ hθ => ⟨θ, hθ, rfl⟩)

lemma circleMap_arg (P : ℂ) : circleMap 0 ‖P‖ (arg P) = P := by
  simp [circleMap, Complex.norm_mul_exp_arg_mul_I]

lemma circleMap_two_pi_sub_arg (P : ℂ) : circleMap 0 ‖P‖ (2 * π - arg P) = conj P := by
  have h1 : Complex.exp (((2 * π - arg P : ℝ) : ℂ) * I) = Complex.exp (-((arg P : ℂ) * I)) := by
    rw [show (((2 * π - arg P : ℝ) : ℂ) * I) = -((arg P : ℂ) * I) + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : conj P = ‖P‖ * Complex.exp (-((arg P : ℂ) * I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I P]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  simp only [circleMap, zero_add, h1, h2]

lemma arg_le_two_pi_sub_arg (P : ℂ) : arg P ≤ 2 * π - arg P := by
  linarith [arg_le_pi P, Real.pi_pos]

lemma segment_subset_deltaContour (a : ℝ) (P : ℂ) : segment ℝ (a : ℂ) P ⊆ deltaContour a P :=
  fun _ h => Or.inl (Or.inl h)

lemma arc_subset_deltaContour (a : ℝ) (P : ℂ) :
    circleMap 0 ‖P‖ '' Icc (arg P) (2 * π - arg P) ⊆ deltaContour a P :=
  fun _ h => Or.inl (Or.inr h)

lemma segment_conj_subset_deltaContour (a : ℝ) (P : ℂ) :
    segment ℝ (a : ℂ) (conj P) ⊆ deltaContour a P :=
  fun _ h => Or.inr h

/-- If `F` has a primitive along the Δ-contour, its contour integral vanishes. -/
theorem deltaContourInt_eq_zero_of_primitive {F Φ : ℂ → ℂ} {a : ℝ} {P : ℂ}
    (hΦ : ∀ z ∈ deltaContour a P, HasDerivAt Φ (F z) z)
    (hF : ContinuousOn F (deltaContour a P)) :
    deltaContourInt F a P = 0 := by
  unfold deltaContourInt
  rw [segInt_eq_sub (Φ := Φ) (fun z hz => hΦ z (segment_subset_deltaContour a P hz))
      (hF.mono (segment_subset_deltaContour a P)),
    segInt_eq_sub (Φ := Φ) (fun z hz => hΦ z (segment_conj_subset_deltaContour a P hz))
      (hF.mono (segment_conj_subset_deltaContour a P)),
    arcInt_eq_sub (Φ := Φ) (arg_le_two_pi_sub_arg P)
      (fun θ hθ => hΦ _ (arc_subset_deltaContour a P ⟨θ, hθ, rfl⟩))
      (hF.mono (arc_subset_deltaContour a P)),
    circleMap_arg, circleMap_two_pi_sub_arg]
  ring

/-! ### Linearity -/

lemma segInt_intervalIntegrable {F : ℂ → ℂ} {p q : ℂ} (hF : ContinuousOn F (segment ℝ p q)) :
    IntervalIntegrable (fun s : ℝ => F (p + s * (q - p)) * (q - p)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (hF.comp (seg_continuous p q).continuousOn (fun s hs => seg_mem hs)).mul
    continuousOn_const

lemma arcInt_intervalIntegrable {F : ℂ → ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (hF : ContinuousOn F (circleMap 0 R '' Icc θ₁ θ₂)) :
    IntervalIntegrable (fun θ => F (circleMap 0 R θ) * (circleMap 0 R θ * I)) volume θ₁ θ₂ := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hθ]
  exact (hF.comp (continuous_circleMap 0 R).continuousOn (fun θ hθ => ⟨θ, hθ, rfl⟩)).mul
    ((continuous_circleMap 0 R).continuousOn.mul continuousOn_const)

theorem deltaContourInt_add {F G : ℂ → ℂ} {a : ℝ} {P : ℂ}
    (hF : ContinuousOn F (deltaContour a P)) (hG : ContinuousOn G (deltaContour a P)) :
    deltaContourInt (fun z => F z + G z) a P = deltaContourInt F a P + deltaContourInt G a P := by
  unfold deltaContourInt segInt arcInt
  simp only [add_mul]
  rw [intervalIntegral.integral_add (segInt_intervalIntegrable (hF.mono (segment_subset_deltaContour a P)))
      (segInt_intervalIntegrable (hG.mono (segment_subset_deltaContour a P))),
    intervalIntegral.integral_add (segInt_intervalIntegrable (hF.mono (segment_conj_subset_deltaContour a P)))
      (segInt_intervalIntegrable (hG.mono (segment_conj_subset_deltaContour a P))),
    intervalIntegral.integral_add (arcInt_intervalIntegrable (arg_le_two_pi_sub_arg P)
        (hF.mono (arc_subset_deltaContour a P)))
      (arcInt_intervalIntegrable (arg_le_two_pi_sub_arg P)
        (hG.mono (arc_subset_deltaContour a P)))]
  ring

lemma segInt_const_mul (c : ℂ) (F : ℂ → ℂ) (p q : ℂ) :
    segInt (fun z => c * F z) p q = c * segInt F p q := by
  unfold segInt
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext s; beta_reduce; ring

lemma arcInt_const_mul (c : ℂ) (F : ℂ → ℂ) (R θ₁ θ₂ : ℝ) :
    arcInt (fun z => c * F z) R θ₁ θ₂ = c * arcInt F R θ₁ θ₂ := by
  unfold arcInt
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext θ; beta_reduce; ring

theorem deltaContourInt_const_mul (c : ℂ) (F : ℂ → ℂ) (a : ℝ) (P : ℂ) :
    deltaContourInt (fun z => c * F z) a P = c * deltaContourInt F a P := by
  unfold deltaContourInt
  rw [segInt_const_mul, segInt_const_mul, arcInt_const_mul]
  ring

lemma segInt_congr {F G : ℂ → ℂ} {p q : ℂ} (h : EqOn F G (segment ℝ p q)) :
    segInt F p q = segInt G p q := by
  unfold segInt
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  beta_reduce
  rw [h (seg_mem hs)]

lemma arcInt_congr {F G : ℂ → ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h : EqOn F G (circleMap 0 R '' Icc θ₁ θ₂)) : arcInt F R θ₁ θ₂ = arcInt G R θ₁ θ₂ := by
  unfold arcInt
  apply intervalIntegral.integral_congr
  intro θ hθ'
  rw [uIcc_of_le hθ] at hθ'
  beta_reduce
  rw [h ⟨θ, hθ', rfl⟩]

theorem deltaContourInt_congr {F G : ℂ → ℂ} {a : ℝ} {P : ℂ}
    (h : EqOn F G (deltaContour a P)) : deltaContourInt F a P = deltaContourInt G a P := by
  unfold deltaContourInt
  rw [segInt_congr (h.mono (segment_subset_deltaContour a P)),
    segInt_congr (h.mono (segment_conj_subset_deltaContour a P)),
    arcInt_congr (arg_le_two_pi_sub_arg P) (h.mono (arc_subset_deltaContour a P))]

/-! ### Geometry of the contour -/

lemma segment_subset_re_pos {a : ℝ} {P : ℂ} (ha : 0 < a) (hP : 0 < P.re) :
    segment ℝ (a : ℂ) P ⊆ {z | 0 < z.re} :=
  (convex_halfSpace_re_gt 0).segment_subset (by simpa using ha) hP

lemma segment_conj_subset_re_pos {a : ℝ} {P : ℂ} (ha : 0 < a) (hP : 0 < P.re) :
    segment ℝ (a : ℂ) (conj P) ⊆ {z | 0 < z.re} :=
  (convex_halfSpace_re_gt 0).segment_subset (by simpa using ha) (by simpa using hP)

lemma zero_notMem_deltaContour {a : ℝ} {P : ℂ} (ha : 0 < a) (hP : 0 < P.re) :
    (0 : ℂ) ∉ deltaContour a P := by
  rintro ((h | ⟨θ, -, hθ⟩) | h)
  · simpa using segment_subset_re_pos ha hP h
  · have hP0 : P ≠ 0 := fun h => by simp [h] at hP
    have := congrArg norm hθ
    simp [norm_circleMap_zero, hP0] at this
  · simpa using segment_conj_subset_re_pos ha hP h

lemma ne_zero_of_mem_deltaContour {a : ℝ} {P : ℂ} (ha : 0 < a) (hP : 0 < P.re) {z : ℂ}
    (hz : z ∈ deltaContour a P) : z ≠ 0 := by
  rintro rfl; exact zero_notMem_deltaContour ha hP hz

/-- `∮ dz / z = 2πi` along the Δ-contour. -/
theorem deltaContourInt_inv {a : ℝ} {P : ℂ} (ha : 0 < a) (hPre : 0 < P.re) (hPim : 0 < P.im) :
    deltaContourInt (fun z => z⁻¹) a P = 2 * π * I := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hPre
  have hslit : ∀ z, 0 < z.re → z ∈ slitPlane := fun z hz => Or.inl hz
  have h1 : segInt (fun z => z⁻¹) a P = log P - log a := by
    apply segInt_eq_sub (Φ := Complex.log)
    · intro z hz; exact hasDerivAt_log (hslit z (segment_subset_re_pos ha hPre hz))
    · intro z hz
      have : z ≠ 0 := fun h => by simpa [h] using segment_subset_re_pos ha hPre hz
      exact (continuousAt_inv₀ this).continuousWithinAt
  have h2 : segInt (fun z => z⁻¹) a (conj P) = log (conj P) - log a := by
    apply segInt_eq_sub (Φ := Complex.log)
    · intro z hz; exact hasDerivAt_log (hslit z (segment_conj_subset_re_pos ha hPre hz))
    · intro z hz
      have : z ≠ 0 := fun h => by simpa [h] using segment_conj_subset_re_pos ha hPre hz
      exact (continuousAt_inv₀ this).continuousWithinAt
  have h3 : arcInt (fun z => z⁻¹) ‖P‖ (arg P) (2 * π - arg P) = (2 * π - 2 * arg P) * I := by
    unfold arcInt
    have hR : (‖P‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hP0
    have : ∀ θ : ℝ, (circleMap 0 ‖P‖ θ)⁻¹ * (circleMap 0 ‖P‖ θ * I) = I := by
      intro θ
      have : circleMap 0 ‖P‖ θ ≠ 0 := circleMap_ne_center hR
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    simp only [this]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  have harg : arg P ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.1]
  unfold deltaContourInt
  rw [h1, h2, h3, Complex.log_conj P harg]
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im] <;> ring

/-! ### Primitives on star-convex domains -/

/-- A holomorphic function on an open set which is star-convex with respect to `0` has a
primitive there, namely `G(z) = z ∫₀¹ g(t z) dt`. -/
theorem exists_primitive_of_starConvex {U : Set ℂ} {g : ℂ → ℂ} (hU : IsOpen U)
    (hst : StarConvex ℝ 0 U) (hg : DifferentiableOn ℂ g U) :
    ∃ G : ℂ → ℂ, ∀ z ∈ U, HasDerivAt G (g z) z := by
  have hcl : ∀ z : ℂ, Continuous (fun t : ℝ => (t : ℂ) * z) :=
    fun z => Complex.continuous_ofReal.mul continuous_const
  refine ⟨fun z => z * ∫ t in (0 : ℝ)..1, g (t * z), fun z₀ hz₀ => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcb : closedBall z₀ (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  set K : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Icc (0 : ℝ) 1 ×ˢ closedBall z₀ (ε / 2))
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hmemK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall z₀ (ε / 2), (t : ℂ) * z ∈ K :=
    fun t ht z hz => ⟨(t, z), ⟨ht, hz⟩, rfl⟩
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    have := hst (hcb hz) (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    simpa [Complex.real_smul] using this
  have hg' : DifferentiableOn ℂ (deriv g) U := hg.deriv hU
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hg'.continuousOn.mono hKU)
  have hIoc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hgcont : ∀ z ∈ closedBall z₀ (ε / 2),
      ContinuousOn (fun t : ℝ => g (t * z)) (Icc (0 : ℝ) 1) := by
    intro z hz
    exact hg.continuousOn.comp (hcl z).continuousOn (fun t ht => hKU (hmemK t ht z hz))
  have hgdiff : ∀ w ∈ U, HasDerivAt g (deriv g w) w :=
    fun w hw => (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  -- differentiation under the integral sign
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (t : ℝ) => g (t * z)) (F' := fun z (t : ℝ) => deriv g (t * z) * t)
    (x₀ := z₀) (s := ball z₀ (ε / 2)) (a := 0) (b := 1) (bound := fun _ => M)
    (ball_mem_nhds _ (by linarith)) ?meas ?int ?meas' ?bnd intervalIntegrable_const ?diff
  case meas =>
    filter_upwards [ball_mem_nhds z₀ (show 0 < ε / 2 by linarith)] with z hz
    exact ((hgcont z (ball_subset_closedBall hz)).mono
      (fun t ht => hIoc t ht)).aestronglyMeasurable measurableSet_uIoc
  case int =>
    exact ((hgcont z₀ (mem_closedBall_self (by linarith))).intervalIntegrable_of_Icc zero_le_one)
  case meas' =>
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul ?_ Complex.continuous_ofReal.continuousOn
    exact hg'.continuousOn.comp (hcl z₀).continuousOn
      (fun t ht => hKU (hmemK t (hIoc t ht) z₀ (mem_closedBall_self (by linarith))))
  case bnd =>
    refine Eventually.of_forall (fun t ht z hz => ?_)
    have ht' := hIoc t ht
    have h1 := hM _ (hmemK t ht' z (ball_subset_closedBall hz))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
    calc ‖deriv g (↑t * z)‖ * t ≤ M * 1 := by
          apply mul_le_mul h1 ht'.2 ht'.1 ((norm_nonneg _).trans h1)
      _ = M := mul_one M
  case diff =>
    refine Eventually.of_forall (fun t ht z hz => ?_)
    have ht' := hIoc t ht
    have hw : (t : ℂ) * z ∈ U := hKU (hmemK t ht' z (ball_subset_closedBall hz))
    have := (hgdiff _ hw).comp z ((hasDerivAt_id z).const_mul (t : ℂ))
    simp only [mul_one, id] at this
    exact this
  obtain ⟨-, hD⟩ := hderiv
  have hprod := (hasDerivAt_id z₀).mul hD
  -- identify the derivative with `g z₀` via the fundamental theorem of calculus
  have hz₀K : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z₀ ∈ U :=
    fun t ht => hKU (hmemK t ht z₀ (mem_closedBall_self (by linarith)))
  have hFTC : ∫ t in (0 : ℝ)..1, (g (t * z₀) + t * (deriv g (t * z₀) * z₀)) = g z₀ := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (t : ℂ) * g (t * z₀))]
    · simp
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 := (hgdiff _ (hz₀K t ht)).comp t
        (((hasDerivAt_id t).ofReal_comp).mul_const z₀)
      have h2 := ((hasDerivAt_id t).ofReal_comp).mul h1
      exact h2.congr_deriv (by simp)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.add (hgcont z₀ (mem_closedBall_self (by linarith))) ?_
      refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn
        (ContinuousOn.mul ?_ continuousOn_const)
      exact hg'.continuousOn.comp (hcl z₀).continuousOn (fun t ht => hz₀K t ht)
  have hi1 : IntervalIntegrable (fun t : ℝ => g (t * z₀)) volume 0 1 :=
    (hgcont z₀ (mem_closedBall_self (by linarith))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) * (deriv g (t * z₀) * z₀)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn
      (ContinuousOn.mul ?_ continuousOn_const)
    exact hg'.continuousOn.comp (hcl z₀).continuousOn (fun t ht => hz₀K t ht)
  rw [intervalIntegral.integral_add hi1 hi2] at hFTC
  have h3 : ∫ t in (0 : ℝ)..1, (t : ℂ) * (deriv g (t * z₀) * z₀) =
      z₀ * ∫ t in (0 : ℝ)..1, deriv g (t * z₀) * t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [h3] at hFTC
  refine hprod.congr_deriv ?_
  rw [← hFTC]
  simp only [id_eq, one_mul]

/-! ### Iterated `dslope` decomposition and identification of the coefficients -/

/-- `f(z) = ∑_{k<m} c_k z^k + z^m g_m(z)` with `g_m = (dslope · 0)^[m] f`. -/
lemma eq_sum_add_pow_mul_iterate_dslope (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    f z = (∑ k ∈ Finset.range m, (Function.swap dslope 0)^[k] f 0 * z ^ k) +
      z ^ m * (Function.swap dslope 0)^[m] f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, Function.iterate_succ_apply']
    have h := sub_smul_dslope ((Function.swap dslope 0)^[m] f) 0 z
    simp only [sub_zero, smul_eq_mul] at h
    simp only [Function.swap]
    have : (Function.swap dslope 0)^[m] f z =
        (Function.swap dslope 0)^[m] f 0 + z * dslope ((Function.swap dslope 0)^[m] f) 0 z := by
      rw [h]; ring
    rw [this]; ring

lemma differentiableOn_iterate_dslope {f : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hf : DifferentiableOn ℂ f U) (m : ℕ) :
    DifferentiableOn ℂ ((Function.swap dslope 0)^[m] f) U := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (Complex.differentiableOn_dslope hU).mpr ih

/-- If `f` has the power series `p` at `0`, then `[zⁿ] f = p.coeff n`. -/
lemma coeff_eq_of_hasFPowerSeriesAt {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) : coeff f n = p.coeff n := by
  obtain ⟨r, hr⟩ := hp
  have h3 := hr.factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h3
  unfold coeff
  rw [← h3, FormalMultilinearSeries.coeff]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [nsmul_eq_mul]
  field_simp
  rfl

/-- The Taylor coefficient equals the value at `0` of the iterated `dslope`. -/
lemma coeff_eq_iterate_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff f n = (Function.swap dslope 0)^[n] f 0 := by
  obtain ⟨p, hp⟩ := hf
  rw [coeff_eq_of_hasFPowerSeriesAt hp]
  have := (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1
  rw [← this]
  have h2 := FormalMultilinearSeries.coeff_iterate_fslope (p := p) n 0
  rw [zero_add] at h2
  rw [← h2]
  rfl

/-! ### Cauchy's coefficient formula along the Δ-contour -/

/-- **Cauchy's formula along the Δ-contour.** -/
theorem coeff_eq_deltaContourInt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hst : StarConvex ℝ 0 U) (h0 : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U)
    {a : ℝ} {P : ℂ} (ha : 0 < a) (hPre : 0 < P.re) (hPim : 0 < P.im)
    (hC : deltaContour a P ⊆ U) (n : ℕ) :
    deltaContourInt (fun z => f z / z ^ (n + 1)) a P = 2 * π * I * coeff f n := by
  have hUn : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds h0
  have hgd : DifferentiableOn ℂ ((Function.swap dslope 0)^[n + 1] f) U :=
    differentiableOn_iterate_dslope hUn hf (n + 1)
  obtain ⟨G, hG⟩ := exists_primitive_of_starConvex hU hst hgd
  have hne : ∀ z ∈ deltaContour a P, z ≠ 0 := fun z hz => ne_zero_of_mem_deltaContour ha hPre hz
  -- `Φ` is a primitive of `H` on the contour
  have hΦH : ∀ z ∈ deltaContour a P, HasDerivAt
      (fun w => (∑ k ∈ Finset.range n, (Function.swap dslope 0)^[k] f 0 *
          (w ^ ((k : ℤ) - n) / (((k : ℤ) - n : ℤ) : ℂ))) + G w)
      ((∑ k ∈ Finset.range n, (Function.swap dslope 0)^[k] f 0 * z ^ ((k : ℤ) - n - 1)) +
        (Function.swap dslope 0)^[n + 1] f z) z := by
    intro z hz
    have hz0 := hne z hz
    refine HasDerivAt.add (HasDerivAt.fun_sum fun k hk => ?_) (hG z (hC hz))
    have hk : (k : ℤ) - n ≠ 0 := by
      have := Finset.mem_range.mp hk; omega
    have hk' : ((((k : ℤ) - n : ℤ)) : ℂ) ≠ 0 := by exact_mod_cast hk
    have := ((hasDerivAt_zpow ((k : ℤ) - n) z (Or.inl hz0)).div_const
      ((((k : ℤ) - n : ℤ)) : ℂ)).const_mul ((Function.swap dslope 0)^[k] f 0)
    convert this using 1
    rw [mul_div_cancel_left₀ _ hk']
  have hHc : ContinuousOn
      (fun w => (∑ k ∈ Finset.range n, (Function.swap dslope 0)^[k] f 0 * w ^ ((k : ℤ) - n - 1)) +
        (Function.swap dslope 0)^[n + 1] f w) (deltaContour a P) := by
    refine ContinuousOn.add ?_ (hgd.continuousOn.mono hC)
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul continuousOn_const ?_
    exact fun z hz => (continuousAt_zpow₀ _ _ (Or.inl (hne z hz))).continuousWithinAt
  have hinvc : ContinuousOn (fun z : ℂ => (Function.swap dslope 0)^[n] f 0 * z⁻¹)
      (deltaContour a P) :=
    fun z hz => (continuousAt_const.mul (continuousAt_inv₀ (hne z hz))).continuousWithinAt
  -- decomposition on the contour
  have hdec : EqOn (fun z => f z / z ^ (n + 1))
      (fun z => ((∑ k ∈ Finset.range n, (Function.swap dslope 0)^[k] f 0 * z ^ ((k : ℤ) - n - 1)) +
        (Function.swap dslope 0)^[n + 1] f z) + (Function.swap dslope 0)^[n] f 0 * z⁻¹)
      (deltaContour a P) := by
    intro z hz
    have hz0 := hne z hz
    have hpow : z ^ (n + 1) ≠ 0 := pow_ne_zero _ hz0
    have hfz := eq_sum_add_pow_mul_iterate_dslope f (n + 1) z
    simp only
    rw [hfz, Finset.sum_range_succ, add_div, add_div, Finset.sum_div]
    have hterm : ∀ k ∈ Finset.range n,
        (Function.swap dslope 0)^[k] f 0 * z ^ k / z ^ (n + 1) =
          (Function.swap dslope 0)^[k] f 0 * z ^ ((k : ℤ) - n - 1) := by
      intro k _
      rw [mul_div_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz0]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    have hlast : (Function.swap dslope 0)^[n] f 0 * z ^ n / z ^ (n + 1) =
        (Function.swap dslope 0)^[n] f 0 * z⁻¹ := by
      rw [pow_succ]; field_simp
    rw [hlast, mul_div_cancel_left₀ _ hpow]
    ring
  rw [deltaContourInt_congr hdec, deltaContourInt_add hHc hinvc,
    deltaContourInt_eq_zero_of_primitive hΦH hHc, deltaContourInt_const_mul,
    deltaContourInt_inv ha hPre hPim,
    coeff_eq_iterate_dslope (hf.analyticAt hUn) n]
  ring

end SingularityAnalysis
