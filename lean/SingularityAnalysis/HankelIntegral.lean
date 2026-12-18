module

public import SingularityAnalysis.HankelSetup
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hankel integrals

On the rays `t = tE Q r = -1 + r Q`, `r ≥ 0`, `Q ∈ {(1+i)/4, (1-i)/4}` (the images of the two
edges of the contour under `z = 1 + t/n`) we define

  `hankel α k = (2πi)⁻¹ (∫₀^∞ h(-1 + rQ) Q dr - ∫₀^∞ h(-1 + rQ̄) Q̄ dr)`,
  `h(t) = (-t)^α (log(-t))^k e^{-t}`,

i.e. `(2πi)⁻¹ ∫_H (-t)^α log^k(-t) e^{-t} dt` over a Hankel contour `H`.  We prove the
basic bounds, integrability, and `∂/∂α hankel α k = hankel α (k+1)`.
-/

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The two edge directions. -/
def IsDir (Q : ℂ) : Prop := Q = hQ ∨ Q = conj hQ

lemma IsDir.re {Q : ℂ} (h : IsDir Q) : Q.re = 1 / 4 := by
  rcases h with rfl | rfl <;> simp

lemma IsDir.abs_im {Q : ℂ} (h : IsDir Q) : |Q.im| = 1 / 4 := by
  rcases h with rfl | rfl <;> simp [abs_of_pos]

lemma IsDir.im_ne {Q : ℂ} (h : IsDir Q) : Q.im ≠ 0 := by
  intro h0; have := h.abs_im; rw [h0, abs_zero] at this; norm_num at this

lemma IsDir.norm_le {Q : ℂ} (h : IsDir Q) : ‖Q‖ ≤ 1 / 2 := by
  have h1 := Complex.norm_le_abs_re_add_abs_im Q
  rw [h.re, h.abs_im, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
  linarith

lemma isDir_hQ : IsDir hQ := Or.inl rfl
lemma isDir_conj_hQ : IsDir (conj hQ) := Or.inr rfl

/-- The ray `t = -1 + r Q`. -/
def tE (Q : ℂ) (r : ℝ) : ℂ := -1 + r * Q

@[simp] lemma tE_re (Q : ℂ) (r : ℝ) : (tE Q r).re = -1 + r * Q.re := by simp [tE]
@[simp] lemma tE_im (Q : ℂ) (r : ℝ) : (tE Q r).im = r * Q.im := by simp [tE]

lemma norm_tE_le {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) : ‖tE Q r‖ ≤ 1 + r := by
  calc ‖tE Q r‖ ≤ ‖(-1 : ℂ)‖ + ‖(r : ℂ) * Q‖ := norm_add_le _ _
    _ ≤ 1 + r := by
        rw [norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
        have := hQd.norm_le; nlinarith

lemma norm_tE_ge {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) : (1 + r) / 8 ≤ ‖tE Q r‖ := by
  have hsq : ‖tE Q r‖ ^ 2 = (-1 + r * Q.re) ^ 2 + (r * Q.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, tE_re, tE_im]; ring
  have him2 : Q.im ^ 2 = 1 / 16 := by
    have := hQd.abs_im; rw [← sq_abs, this]; norm_num
  rw [hQd.re] at hsq
  have h : ((1 + r) / 8) ^ 2 ≤ ‖tE Q r‖ ^ 2 := by
    rw [hsq, mul_pow, him2]; nlinarith [sq_nonneg (r - 17 / 7)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h

lemma neg_tE_mem_slitPlane {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) :
    -tE Q r ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases eq_or_lt_of_le hr with rfl | hr'
  · left; simp
  · right; simp only [Complex.neg_im, tE_im, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
    exact ⟨hr'.ne', hQd.im_ne⟩

lemma tE_ne_zero {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) : tE Q r ≠ 0 := by
  intro h; have := norm_tE_ge hQd hr; rw [h, norm_zero] at this; linarith

lemma norm_exp_neg_tE (Q : ℂ) (hQd : IsDir Q) (r : ℝ) :
    ‖exp (-tE Q r)‖ = Real.exp (1 - r / 4) := by
  rw [Complex.norm_exp, Complex.neg_re, tE_re, hQd.re]; ring_nf

/-! ### Elementary bounds -/

lemma log_eight_le_three : Real.log 8 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.add_one_le_exp 1
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have := pow_le_pow_left₀ (by norm_num) h2 3
  rw [h3]; norm_num at this ⊢; linarith

lemma norm_log_le_abs_log_norm_add_pi (w : ℂ) : ‖log w‖ ≤ |Real.log ‖w‖| + π := by
  have h := Complex.norm_le_abs_re_add_abs_im (log w)
  rw [Complex.log_re, Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi w]

lemma norm_log_neg_tE_le {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) :
    ‖log (-tE Q r)‖ ≤ Real.log (1 + r) + 7 := by
  have hmain := norm_log_le_abs_log_norm_add_pi (-tE Q r)
  rw [norm_neg] at hmain
  refine hmain.trans ?_
  have h1 := norm_tE_le hQd hr
  have h2 := norm_tE_ge hQd hr
  have hpos : 0 < ‖tE Q r‖ := lt_of_lt_of_le (by positivity) h2
  have hu : Real.log ‖tE Q r‖ ≤ Real.log (1 + r) := Real.log_le_log hpos h1
  have hl : Real.log ((1 + r) / 8) ≤ Real.log ‖tE Q r‖ := Real.log_le_log (by positivity) h2
  rw [Real.log_div (by positivity) (by norm_num)] at hl
  have h0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have := log_eight_le_three
  have hpi := Real.pi_le_four
  have : |Real.log ‖tE Q r‖| ≤ Real.log (1 + r) + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- `‖w^α‖ ≤ ‖w‖^{Re α} e^{π |Im α|}`. -/
lemma norm_cpow_le_exp (w α : ℂ) : ‖w ^ α‖ ≤ ‖w‖ ^ α.re * Real.exp (π * |α.im|) := by
  refine (Complex.norm_cpow_le w α).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  have h1 := Complex.abs_arg_le_pi w
  have : -(arg w * α.im) ≤ |arg w| * |α.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  nlinarith [abs_nonneg α.im]

/-- For `x ≥ 1`: `x^p ≤ x^{|p|}`. -/
lemma rpow_le_rpow_abs {x p : ℝ} (hx : 1 ≤ x) : x ^ p ≤ x ^ |p| :=
  Real.rpow_le_rpow_of_exponent_le hx (le_abs_self p)

/-- If `c x₀ ≤ y ≤ x₀` with `x₀ ≥ 1`, `0 < c ≤ 1`, then `y^p ≤ c^{-|p|} x₀^{|p|}`. -/
lemma rpow_le_of_between {y x c p : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hc1 : c ≤ 1)
    (h1 : c * x ≤ y) (h2 : y ≤ x) : y ^ p ≤ (c⁻¹) ^ |p| * x ^ |p| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (mul_pos hc hx0) h1
  have hci : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1
  rcases le_total 0 p with hp | hp
  · calc y ^ p ≤ x ^ p := Real.rpow_le_rpow hy0.le h2 hp
      _ ≤ x ^ |p| := rpow_le_rpow_abs hx
      _ ≤ (c⁻¹) ^ |p| * x ^ |p| := by
          have : 1 ≤ (c⁻¹) ^ |p| := Real.one_le_rpow hci (abs_nonneg p)
          nlinarith [Real.rpow_nonneg hx0.le |p|]
  · calc y ^ p ≤ (c * x) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hp
      _ = c ^ p * x ^ p := Real.mul_rpow hc.le hx0.le
      _ ≤ (c⁻¹) ^ |p| * x ^ |p| := by
          rw [abs_of_nonpos hp, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_neg]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le _)
          calc x ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hp
            _ ≤ x ^ (-p) := Real.one_le_rpow hx (by linarith)

lemma norm_neg_tE_cpow_le {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) (α : ℂ) :
    ‖(-tE Q r) ^ α‖ ≤ Real.exp (π * |α.im|) * 8 ^ |α.re| * (1 + r) ^ |α.re| := by
  refine (norm_cpow_le_exp _ _).trans ?_
  rw [norm_neg]
  have h1 := norm_tE_le hQd hr
  have h2 := norm_tE_ge hQd hr
  have hb := rpow_le_of_between (p := α.re) (by linarith : (1 : ℝ) ≤ 1 + r)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by linarith) h1
  rw [show ((1 : ℝ) / 8)⁻¹ = 8 by norm_num] at hb
  calc ‖tE Q r‖ ^ α.re * Real.exp (π * |α.im|) ≤
        (8 ^ |α.re| * (1 + r) ^ |α.re|) * Real.exp (π * |α.im|) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by ring

/-- `(1 + r)^q ≤ C e^{ε r}` for `r ≥ 0`. -/
lemma one_add_rpow_le_exp {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ q ≤ C * Real.exp (ε * r) := by
  rcases eq_or_lt_of_le hq with rfl | hq'
  · exact ⟨1, one_pos, fun r _ => by simp [Real.one_le_exp (by positivity : 0 ≤ ε * r)]⟩
  refine ⟨Real.exp (ε - q - q * Real.log (ε / q)), Real.exp_pos _, fun r hr => ?_⟩
  have h1r : 0 < 1 + r := by linarith
  have h1 : Real.log (ε * (1 + r) / q) ≤ ε * (1 + r) / q - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (ε * (1 + r) / q) = Real.log (1 + r) + Real.log (ε / q) := by
    rw [show ε * (1 + r) / q = (1 + r) * (ε / q) by ring,
      Real.log_mul h1r.ne' (by positivity)]
  rw [Real.rpow_def_of_pos h1r, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h3 : q * Real.log (1 + r) ≤ q * (ε * (1 + r) / q - 1 - Real.log (ε / q)) := by
    apply mul_le_mul_of_nonneg_left _ hq; linarith
  have h4 : q * (ε * (1 + r) / q - 1 - Real.log (ε / q)) =
      ε * (1 + r) - q - q * Real.log (ε / q) := by field_simp
  nlinarith

lemma log_one_add_add_seven_le {r : ℝ} (hr : 0 ≤ r) : Real.log (1 + r) + 7 ≤ 7 * (1 + r) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith); linarith

/-- `(1 + r)^p (log (1+r) + 7)^k ≤ C e^{ε r}`. -/
lemma weight_le_exp (p : ℝ) (hp : 0 ≤ p) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ p * (Real.log (1 + r) + 7) ^ k ≤ C * Real.exp (ε * r) := by
  obtain ⟨C, hC, hCb⟩ := one_add_rpow_le_exp (q := p + k) (by positivity) hε
  refine ⟨7 ^ k * C, by positivity, fun r hr => ?_⟩
  have h1r : 0 < 1 + r := by linarith
  have hl : 0 ≤ Real.log (1 + r) + 7 := by have := Real.log_nonneg (by linarith : 1 ≤ 1 + r); linarith
  calc (1 + r) ^ p * (Real.log (1 + r) + 7) ^ k ≤ (1 + r) ^ p * (7 * (1 + r)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (log_one_add_add_seven_le hr) k)
          (Real.rpow_nonneg h1r.le _)
    _ = 7 ^ k * (1 + r) ^ (p + k) := by
        rw [mul_pow, Real.rpow_add h1r, Real.rpow_natCast]; ring
    _ ≤ 7 ^ k * (C * Real.exp (ε * r)) := by gcongr; exact hCb r hr
    _ = 7 ^ k * C * Real.exp (ε * r) := by ring

/-! ### The Hankel integrand -/

/-- `h(t) = (-t)^α (log (-t))^k e^{-t}`. -/
def hInt (α : ℂ) (k : ℕ) (t : ℂ) : ℂ := (-t) ^ α * log (-t) ^ k * exp (-t)

/-- The constant `A(α) = e^{π |Im α|} 8^{|Re α|} e`. -/
def hConst (α : ℂ) : ℝ := Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 1

lemma hConst_pos (α : ℂ) : 0 < hConst α := by unfold hConst; positivity

lemma norm_hInt_le {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) (α : ℂ) (k : ℕ) :
    ‖hInt α k (tE Q r)‖ ≤
      hConst α * ((1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ k) * Real.exp (-(r / 4)) := by
  unfold hInt
  rw [norm_mul, norm_mul, norm_pow, norm_exp_neg_tE Q hQd]
  have h1 := norm_neg_tE_cpow_le hQd hr α
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_log_neg_tE_le hQd hr) k
  have he : Real.exp (1 - r / 4) = Real.exp 1 * Real.exp (-(r / 4)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  calc ‖(-tE Q r) ^ α‖ * ‖log (-tE Q r)‖ ^ k * (Real.exp 1 * Real.exp (-(r / 4)))
      ≤ (Real.exp (π * |α.im|) * 8 ^ |α.re| * (1 + r) ^ |α.re|) *
          (Real.log (1 + r) + 7) ^ k * (Real.exp 1 * Real.exp (-(r / 4))) := by gcongr
    _ = _ := by unfold hConst; ring

lemma continuousOn_hInt_tE {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (k : ℕ) :
    ContinuousOn (fun r : ℝ => hInt α k (tE Q r)) (Ici 0) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have hsl := neg_tE_mem_slitPlane hQd (r := r) hr
  have ht : Continuous (fun r : ℝ => -tE Q r) := by unfold tE; fun_prop
  unfold hInt
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
  · exact ContinuousAt.comp (g := fun w => w ^ α) (continuousAt_cpow_const hsl) ht.continuousAt
  · have hl : ContinuousAt (fun r : ℝ => log (-tE Q r)) r :=
      ContinuousAt.comp (g := log) (f := fun r : ℝ => -tE Q r) (continuousAt_clog hsl)
        ht.continuousAt
    exact hl.pow k
  · exact (Complex.continuous_exp.comp ht).continuousAt

/-- Exponential majorant of the Hankel integrand. -/
lemma exists_hInt_bound (α : ℂ) (k : ℕ) :
    ∃ C, 0 < C ∧ ∀ Q, IsDir Q → ∀ r : ℝ, 0 ≤ r →
      ‖hInt α k (tE Q r)‖ ≤ C * Real.exp (-(r / 8)) := by
  obtain ⟨C, hC, hCb⟩ := weight_le_exp |α.re| (abs_nonneg _) k (ε := 1 / 8) (by norm_num)
  refine ⟨hConst α * C, mul_pos (hConst_pos α) hC, fun Q hQd r hr => ?_⟩
  refine (norm_hInt_le hQd hr α k).trans ?_
  have := hCb r hr
  calc hConst α * ((1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ k) * Real.exp (-(r / 4))
      ≤ hConst α * (C * Real.exp (1 / 8 * r)) * Real.exp (-(r / 4)) := by
        gcongr; exact (hConst_pos α).le
    _ = hConst α * C * Real.exp (-(r / 8)) := by
        rw [show hConst α * (C * Real.exp (1 / 8 * r)) * Real.exp (-(r / 4)) =
          hConst α * C * (Real.exp (1 / 8 * r) * Real.exp (-(r / 4))) by ring, ← Real.exp_add]
        ring_nf

lemma integrableOn_exp_neg_div (c : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => c * Real.exp (-(r / b))) (Ioi 0) := by
  have h : IntegrableOn (fun r : ℝ => c * Real.exp (-(1 / b) * r)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (show 0 < 1 / b by positivity)).const_mul c
  have e : (fun r : ℝ => c * Real.exp (-(r / b))) = fun r => c * Real.exp (-(1 / b) * r) := by
    funext r; ring_nf
  rw [e]; exact h

lemma integrableOn_hInt {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (k : ℕ) (c : ℂ) :
    IntegrableOn (fun r : ℝ => hInt α k (tE Q r) * c) (Ioi 0) := by
  obtain ⟨C, hC, hCb⟩ := exists_hInt_bound α k
  refine Integrable.mono' ((integrableOn_exp_neg_div (C * ‖c‖) (b := 8) (by norm_num))) ?_ ?_
  · exact (((continuousOn_hInt_tE hQd α k).mono Ioi_subset_Ici_self).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    rw [norm_mul]
    calc ‖hInt α k (tE Q r)‖ * ‖c‖ ≤ C * Real.exp (-(r / 8)) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (hCb Q hQd r (le_of_lt hr)) (norm_nonneg _)
      _ = C * ‖c‖ * Real.exp (-(r / 8)) := by ring

/-! ### Hankel integrals and their `α`-derivatives -/

/-- `∫₀^∞ h(-1 + rQ) Q dr`. -/
def edgeHankel (Q α : ℂ) (k : ℕ) : ℂ := ∫ r in Ioi (0 : ℝ), hInt α k (tE Q r) * Q

/-- The Hankel integral `(2πi)⁻¹ ∫_H (-t)^α log^k(-t) e^{-t} dt`. -/
def hankel (α : ℂ) (k : ℕ) : ℂ :=
  (2 * π * I)⁻¹ * (edgeHankel hQ α k - edgeHankel (conj hQ) α k)

lemma hasDerivAt_hInt {Q : ℂ} (hQd : IsDir Q) {r : ℝ} (hr : 0 ≤ r) (α : ℂ) (k : ℕ) :
    HasDerivAt (fun α => hInt α k (tE Q r)) (hInt α (k + 1) (tE Q r)) α := by
  have hne : -tE Q r ≠ 0 := neg_ne_zero.mpr (tE_ne_zero hQd hr)
  have h := (hasDerivAt_id α).const_cpow (c := -tE Q r) (Or.inl hne)
  simp only [id_eq, mul_one] at h
  have := (h.mul_const (log (-tE Q r) ^ k)).mul_const (exp (-tE Q r))
  unfold hInt
  convert this using 1
  ring

lemma hasDerivAt_edgeHankel {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (k : ℕ) :
    HasDerivAt (fun α => edgeHankel Q α k) (edgeHankel Q α (k + 1)) α := by
  -- uniform majorant on `ball α 1`
  set p := |α.re| + 1
  obtain ⟨C, hC, hCb⟩ := weight_le_exp p (by positivity) (k + 1) (ε := 1 / 8) (by norm_num)
  set A := Real.exp (π * (|α.im| + 1)) * 8 ^ p * Real.exp 1 with hA
  have hbound : ∀ r : ℝ, 0 ≤ r → ∀ β ∈ ball α 1,
      ‖hInt β (k + 1) (tE Q r) * Q‖ ≤ A * C * Real.exp (-(r / 8)) := by
    intro r hr β hβ
    have hβ' : ‖β - α‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hβ
    have hre : |β.re| ≤ p := by
      have h1 : |β.re - α.re| ≤ ‖β - α‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have := abs_sub_abs_le_abs_sub β.re α.re
      linarith
    have him : |β.im| ≤ |α.im| + 1 := by
      have h1 : |β.im - α.im| ≤ ‖β - α‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have := abs_sub_abs_le_abs_sub β.im α.im
      linarith
    have h1 := norm_hInt_le hQd hr β (k + 1)
    have hQn : ‖Q‖ ≤ 1 := hQd.norm_le.trans (by norm_num)
    have hc : hConst β ≤ A := by
      unfold hConst; rw [hA]
      have e1 : Real.exp (π * |β.im|) ≤ Real.exp (π * (|α.im| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
      have e2 : (8 : ℝ) ^ |β.re| ≤ 8 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hre
      exact mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (by positivity) (by positivity))
        (Real.exp_pos 1).le
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    have hw : (1 + r) ^ |β.re| ≤ (1 + r) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hre
    have hl : 0 ≤ Real.log (1 + r) + 7 := by
      have := Real.log_nonneg (by linarith : 1 ≤ 1 + r); linarith
    rw [norm_mul]
    calc ‖hInt β (k + 1) (tE Q r)‖ * ‖Q‖ ≤ ‖hInt β (k + 1) (tE Q r)‖ * 1 :=
          mul_le_mul_of_nonneg_left hQn (norm_nonneg _)
      _ ≤ hConst β * ((1 + r) ^ |β.re| * (Real.log (1 + r) + 7) ^ (k + 1)) *
            Real.exp (-(r / 4)) := by rw [mul_one]; exact h1
      _ ≤ A * ((1 + r) ^ p * (Real.log (1 + r) + 7) ^ (k + 1)) * Real.exp (-(r / 4)) := by
          gcongr
      _ ≤ A * (C * Real.exp (1 / 8 * r)) * Real.exp (-(r / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCb r hr) hA0)
            (Real.exp_pos _).le
      _ = A * C * Real.exp (-(r / 8)) := by
          rw [show A * (C * Real.exp (1 / 8 * r)) * Real.exp (-(r / 4)) =
            A * C * (Real.exp (1 / 8 * r) * Real.exp (-(r / 4))) by ring, ← Real.exp_add]
          ring_nf
  have hmeas : ∀ β : ℂ, AEStronglyMeasurable (fun r : ℝ => hInt β k (tE Q r) * Q)
      (volume.restrict (Ioi 0)) := fun β =>
    (((continuousOn_hInt_tE hQd β k).mono Ioi_subset_Ici_self).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun β r => hInt β k (tE Q r) * Q)
    (F' := fun β r => hInt β (k + 1) (tE Q r) * Q)
    (bound := fun r => A * C * Real.exp (-(r / 8)))
    (ball_mem_nhds α one_pos) (Eventually.of_forall hmeas) (integrableOn_hInt hQd α k Q)
    ((((continuousOn_hInt_tE hQd α (k + 1)).mono Ioi_subset_Ici_self).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr β hβ =>
      hbound r (le_of_lt hr) β hβ))
    (integrableOn_exp_neg_div (A * C) (b := 8) (by norm_num))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr β _ =>
      (hasDerivAt_hInt hQd (le_of_lt hr) β k).mul_const Q))
  exact h.2

lemma hasDerivAt_hankel (α : ℂ) (k : ℕ) :
    HasDerivAt (fun α => hankel α k) (hankel α (k + 1)) α := by
  unfold hankel
  exact ((hasDerivAt_edgeHankel isDir_hQ α k).sub
    (hasDerivAt_edgeHankel isDir_conj_hQ α k)).const_mul _

lemma iteratedDeriv_hankel (k : ℕ) :
    iteratedDeriv k (fun α => hankel α 0) = fun α => hankel α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext α
    exact (hasDerivAt_hankel α k).deriv

end SingularityAnalysis
