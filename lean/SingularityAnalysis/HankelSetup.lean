module

public import SingularityAnalysis.Statements
public import SingularityAnalysis.Estimates

/-!
# Setup for Theorem 3A

* `slitRegion = {z | 1 - z ∈ slitPlane} = ℂ \ [1, ∞)`: open, star-convex w.r.t. `0`.
* `logFactor z = (1/z) log (1/(1-z))` is analytic on `slitRegion` and takes values in the
  slit plane there (`logFactor_mem_slitPlane`), so `f3A α γ z = (1-z)^α logFactor(z)^γ` is
  analytic on `slitRegion` (the paper: "analytic in the plane slit along `[1, +∞)`").
* The contour: the Δ-contour with apex `1 - 1/n` and corner `P_n = 1 - 1/n + (1+i)/4`
  (so that both edges have the *fixed* directions `(1 ± i)/4`), contained in `slitRegion`.
-/

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- `ℂ \ [1, ∞)`. -/
def slitRegion : Set ℂ := {z | 1 - z ∈ slitPlane}

lemma isOpen_slitRegion : IsOpen slitRegion :=
  isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

lemma zero_mem_slitRegion : (0 : ℂ) ∈ slitRegion := by
  simp [slitRegion, mem_slitPlane_iff]

lemma starConvex_slitRegion : StarConvex ℝ 0 slitRegion := by
  intro z hz p q hp hq hpq
  simp only [slitRegion, mem_ofPred_eq, mem_slitPlane_iff, smul_zero, zero_add] at hz ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.smul_re, Complex.sub_im, Complex.one_im,
    Complex.smul_im, smul_eq_mul, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero] at hz ⊢
  rcases eq_or_lt_of_le hq with rfl | hq'
  · left; simp
  rcases hz with h | h
  · left
    rcases le_or_gt z.re 0 with h' | h'
    · nlinarith
    · have : q * z.re ≤ z.re := by nlinarith
      linarith
  · right; push Not at h ⊢; exact ⟨hq'.ne', fun h0 => h (by simpa using h0)⟩

/-- `-log (1 - w)`. -/
lemma hasDerivAt_neg_log_one_sub {w : ℂ} (hw : 1 - w ∈ slitPlane) :
    HasDerivAt (fun w => -log (1 - w)) (1 / (1 - w)) w := by
  have h := ((hasDerivAt_id w).const_sub 1).clog hw
  convert h.neg using 1
  · funext x; simp
  · simp only [id]; ring

lemma logFactor_of_ne {z : ℂ} (hz : z ≠ 0) : logFactor z = -log (1 - z) / z := by
  unfold logFactor
  rw [dslope_of_ne _ hz, slope_def_field]
  simp

lemma logFactor_zero : logFactor 0 = 1 := by
  unfold logFactor
  rw [dslope_same]
  have h := hasDerivAt_neg_log_one_sub (w := 0) (by simp [mem_slitPlane_iff])
  rw [h.deriv]; simp

lemma differentiableOn_neg_log_one_sub :
    DifferentiableOn ℂ (fun w => -log (1 - w)) slitRegion :=
  fun w hw => (hasDerivAt_neg_log_one_sub hw).differentiableAt.differentiableWithinAt

lemma differentiableOn_logFactor : DifferentiableOn ℂ logFactor slitRegion := by
  unfold logFactor
  exact (differentiableOn_dslope (isOpen_slitRegion.mem_nhds zero_mem_slitRegion)).mpr
    differentiableOn_neg_log_one_sub

/-- `logFactor` maps `ℂ \ [1, ∞)` into the slit plane. -/
lemma logFactor_mem_slitPlane {z : ℂ} (hz : z ∈ slitRegion) : logFactor z ∈ slitPlane := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [logFactor_zero]; simp [mem_slitPlane_iff]
  by_contra hc
  rw [mem_slitPlane_iff] at hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set c := logFactor z with hcdef
  set w := 1 - z with hw
  have hwz : z = 1 - w := by rw [hw]; ring
  have hw0 : w ≠ 0 := slitPlane_ne_zero (show w ∈ slitPlane from hz)
  have heq : log w = -(c * z) := by
    rw [hcdef, logFactor_of_ne hz0, hw]; field_simp
  have hIm := congrArg Complex.im heq
  have hRe := congrArg Complex.re heq
  simp only [Complex.log_im, Complex.log_re, Complex.neg_im, Complex.mul_im, Complex.neg_re,
    Complex.mul_re, him, zero_mul, add_zero, mul_zero, sub_zero] at hIm hRe
  rw [hwz] at hIm hRe
  simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.sub_re, Complex.one_re] at hIm hRe
  have hwsl : w ∈ slitPlane := hz
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · have h1 : arg w < 0 := Complex.arg_neg_iff.mpr hneg
    nlinarith
  · have hwre : 0 < w.re := by
      rcases mem_slitPlane_iff.mp hwsl with h | h
      · exact h
      · exact absurd hzero h
    have hnorm : ‖w‖ = w.re := by
      rw [← Complex.re_add_im w, hzero]; simp [abs_of_pos hwre]
    rw [hnorm] at hRe
    rcases lt_trichotomy w.re 1 with h1 | h1 | h1
    · have := Real.log_neg hwre h1; nlinarith
    · apply hz0; rw [hwz]; apply Complex.ext <;> simp [h1, hzero]
    · have := Real.log_pos h1; nlinarith
  · have h1 : 0 ≤ arg w := Complex.arg_nonneg_iff.mpr hpos.le
    have h2 : arg w ≠ 0 := by
      rw [Ne, Complex.arg_eq_zero_iff]; rintro ⟨-, h⟩; linarith
    have h3 : 0 < arg w := lt_of_le_of_ne h1 (Ne.symm h2)
    nlinarith

/-- The function of Theorem 3A. -/
def f3A (α γ : ℂ) (z : ℂ) : ℂ := (1 - z) ^ α * logFactor z ^ γ

lemma differentiableOn_f3A (α γ : ℂ) : DifferentiableOn ℂ (f3A α γ) slitRegion := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 - z) ^ α) z :=
    ((differentiableAt_const _).sub differentiableAt_id).cpow_const hz
  have h2 : DifferentiableAt ℂ (fun z => logFactor z ^ γ) z :=
    ((differentiableOn_logFactor z hz).differentiableAt
      (isOpen_slitRegion.mem_nhds hz)).cpow_const (logFactor_mem_slitPlane hz)
  exact h1.mul h2

/-! ### The contour -/

/-- The fixed edge direction `Q = (1 + i)/4`. -/
def hQ : ℂ := (1 + I) / 4

@[simp] lemma hQ_re : hQ.re = 1 / 4 := by simp [hQ]
@[simp] lemma hQ_im : hQ.im = 1 / 4 := by simp [hQ]

/-- The corner `P_n = 1 - 1/n + Q`. -/
def cornerP (n : ℕ) : ℂ := (apex n : ℂ) + hQ

@[simp] lemma cornerP_re (n : ℕ) : (cornerP n).re = apex n + 1 / 4 := by simp [cornerP]
@[simp] lemma cornerP_im (n : ℕ) : (cornerP n).im = 1 / 4 := by simp [cornerP]

lemma conj_cornerP (n : ℕ) : conj (cornerP n) = (apex n : ℂ) + conj hQ := by
  simp [cornerP, map_add, Complex.conj_ofReal]

lemma segment_subset_slitRegion {a : ℝ} (ha : a < 1) {P : ℂ} (hP : P.im ≠ 0) :
    segment ℝ (a : ℂ) P ⊆ slitRegion := by
  rintro z ⟨p, q, hp, hq, hpq, rfl⟩
  simp only [slitRegion, mem_ofPred_eq, mem_slitPlane_iff]
  rcases eq_or_lt_of_le hq with rfl | hq'
  · left
    have : p = 1 := by linarith
    subst this; simp; linarith
  · right
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.smul_im,
      Complex.ofReal_im, smul_eq_mul, mul_zero, zero_add, zero_sub, ne_eq, neg_eq_zero,
      mul_eq_zero, not_or]
    exact ⟨hq'.ne', hP⟩

lemma arc_subset_slitRegion {P : ℂ} (hPre : 0 < P.re) (hPim : 0 < P.im) :
    circleMap 0 ‖P‖ '' Icc (arg P) (2 * π - arg P) ⊆ slitRegion := by
  rintro z ⟨θ, hθ, rfl⟩
  have hR : 0 < ‖P‖ := norm_pos_iff.mpr (by rintro rfl; simp at hPre)
  have harg0 : 0 < arg P := by
    have h1 : 0 ≤ arg P := Complex.arg_nonneg_iff.mpr hPim.le
    have h2 : arg P ≠ 0 := by rw [Ne, Complex.arg_eq_zero_iff]; rintro ⟨-, h⟩; linarith
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hargπ : arg P < π := by
    have := Complex.arg_le_pi P
    rcases eq_or_lt_of_le this with h | h
    · rw [Complex.arg_eq_pi_iff] at h; linarith [h.2]
    · exact h
  by_contra hc
  simp only [slitRegion, mem_ofPred_eq, mem_slitPlane_iff, not_or, not_lt, not_not] at hc
  obtain ⟨hre, him⟩ := hc
  have e1 : (circleMap 0 ‖P‖ θ).re = ‖P‖ * Real.cos θ := by
    simp [circleMap, Complex.exp_re, Complex.exp_im]
  have e2 : (circleMap 0 ‖P‖ θ).im = ‖P‖ * Real.sin θ := by
    simp [circleMap, Complex.exp_re, Complex.exp_im]
  rw [Complex.sub_re, Complex.one_re, e1] at hre
  rw [Complex.sub_im, Complex.one_im, e2] at him
  have hsin : Real.sin θ = 0 := by
    have : ‖P‖ * Real.sin θ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hcos : 0 < Real.cos θ := by
    by_contra h; push Not at h
    have : ‖P‖ * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR.le h
    linarith
  have hθπ : θ - π = 0 := by
    rw [← Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])]
    rw [Real.sin_sub_pi, hsin, neg_zero]
  have : θ = π := by linarith
  rw [this, Real.cos_pi] at hcos
  linarith

lemma deltaContour_cornerP_subset {n : ℕ} (hn : 2 ≤ n) :
    deltaContour (apex n) (cornerP n) ⊆ slitRegion := by
  have ha : apex n < 1 := apex_lt_one (by omega)
  have ha0 : 0 < apex n := apex_pos hn
  rintro z ((hz | hz) | hz)
  · exact segment_subset_slitRegion ha (by simp) hz
  · exact arc_subset_slitRegion (by simp; linarith) (by simp) hz
  · exact segment_subset_slitRegion ha (by simp [conj_cornerP]) hz

/-- **Cauchy's formula for Theorem 3A** along the Δ-contour with corner `P_n`. -/
theorem coeff_f3A_eq (α γ : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    deltaContourInt (fun z => f3A α γ z / z ^ (n + 1)) (apex n) (cornerP n) =
      2 * π * I * coeff (f3A α γ) n :=
  coeff_eq_deltaContourInt isOpen_slitRegion starConvex_slitRegion zero_mem_slitRegion
    (differentiableOn_f3A α γ) (apex_pos hn) (by simp; linarith [apex_pos hn])
    (by simp) (deltaContour_cornerP_subset hn) n

end SingularityAnalysis
