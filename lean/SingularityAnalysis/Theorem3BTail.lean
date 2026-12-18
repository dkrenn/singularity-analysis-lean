module

public import SingularityAnalysis.Theorem3BPointwise
public import SingularityAnalysis.Theorem3A
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 3B: bounds on the whole contour

* `exists_logLogFactor_lower`: `|logLogFactor z| ≥ m > 0` on all edges (compactness away from
  `z = 1`, explicit near `z = 1`).
* `norm_logLogFactor_ez_le`: `|logLogFactor z| ≤ 4(log n + 9)` on the edges.
* `exists_f3B_arc_bound`: `f3B` is bounded on all arcs (compactness in `(R, θ)`).
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The function of Theorem 3B. -/
def f3B (α γ δ : ℂ) (z : ℂ) : ℂ := f3A α γ z * logLogFactor z ^ δ

lemma differentiableOn_f3B (α γ δ : ℂ) : DifferentiableOn ℂ (f3B α γ δ) slitRegion := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hU := isOpen_slitRegion.mem_nhds hz
  exact ((differentiableOn_f3A α γ z hz).differentiableAt hU).mul
    (((differentiableOn_logLogFactor z hz).differentiableAt hU).cpow_const
      (logLogFactor_mem_slitPlane hz))

lemma logLogFactor_ne_zero {z : ℂ} (hz : z ∈ slitRegion) : logLogFactor z ≠ 0 :=
  slitPlane_ne_zero (logLogFactor_mem_slitPlane hz)

/-- The compact pieces of the edges away from `1`. -/
lemma exists_logLogFactor_lower_away {Q : ℂ} (hQd : IsDir Q) :
    ∃ m > 0, ∀ a s : ℝ, a ∈ Icc (1 / 2 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      Real.exp (-6) ≤ ‖1 - ((a : ℂ) + s * Q)‖ → m ≤ ‖logLogFactor ((a : ℂ) + s * Q)‖ := by
  set K := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Q) '' (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    {z : ℂ | Real.exp (-6) ≤ ‖1 - z‖} with hK
  have hKc : IsCompact K := by
    apply IsCompact.inter_right
    · exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  have hKs : K ⊆ slitRegion := by
    rintro z ⟨⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩, hz⟩
    have hz' : Real.exp (-6) ≤ ‖1 - ((a : ℂ) + s * Q)‖ := hz
    show 1 - ((a : ℂ) + s * Q) ∈ slitPlane
    rw [mem_slitPlane_iff]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs.1) with h | h
    · left
      rw [← h] at hz' ⊢
      simp only [ofReal_zero, zero_mul, add_zero] at hz' ⊢
      rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      rcases eq_or_lt_of_le (show a ≤ 1 from ha.2) with h1 | h1
      · exfalso; rw [h1, ofReal_one, sub_self, norm_zero] at hz'; linarith [Real.exp_pos (-6)]
      · linarith
    · right
      rw [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add, zero_sub, neg_ne_zero]
      exact mul_ne_zero h.ne' hQd.im_ne
  have hcont : ContinuousOn (fun z => ‖logLogFactor z‖⁻¹) K := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hzs := hKs hz
    have hc : ContinuousAt logLogFactor z :=
      ((differentiableOn_logLogFactor z hzs).differentiableAt
        (isOpen_slitRegion.mem_nhds hzs)).continuousAt
    exact hc.norm.inv₀ (norm_ne_zero_iff.mpr (logLogFactor_ne_zero hzs))
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨(max C 1)⁻¹, by positivity, fun a s ha hs hz => ?_⟩
  have hmem : (a : ℂ) + s * Q ∈ K := ⟨⟨(a, s), ⟨ha, hs⟩, rfl⟩, hz⟩
  have h1 := hC _ hmem
  have hpos : 0 < ‖logLogFactor ((a : ℂ) + s * Q)‖ :=
    norm_pos_iff.mpr (logLogFactor_ne_zero (hKs hmem))
  rw [norm_inv, norm_norm] at h1
  rw [inv_le_comm₀ (by positivity) hpos]
  exact h1.trans (le_max_left _ _)

/-- Near `1`: `|logLogFactor z| ≥ 1/5` if `|1 - z| < e^{-6}` and `1/2 ≤ |z| ≤ 3`. -/
lemma logLogFactor_lower_near {z : ℂ} (hz : z ∈ slitRegion) (h1 : ‖1 - z‖ < Real.exp (-6))
    (h2 : 1 / 2 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) : 1 / 5 ≤ ‖logLogFactor z‖ := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
  have hw0 : 1 - z ≠ 0 := slitPlane_ne_zero hz
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hw0
  -- `|log (1-z)| ≥ 6`
  have hL : 6 ≤ ‖log (1 - z)‖ := by
    have h := Complex.abs_re_le_norm (log (1 - z))
    rw [Complex.log_re] at h
    have : Real.log ‖1 - z‖ < -6 := by
      rw [Real.log_lt_iff_lt_exp hpos]; exact h1
    rw [abs_of_neg (by linarith)] at h
    linarith
  set A := logFactor z with hA
  have hAn : 2 ≤ ‖A‖ := by
    rw [hA, logFactor_of_ne hz0, norm_div, norm_neg, le_div_iff₀ (by linarith)]; linarith
  have hlogA : Real.log 2 ≤ ‖log A‖ := by
    have h := Complex.abs_re_le_norm (log A)
    rw [Complex.log_re] at h
    have := Real.log_le_log (by norm_num) hAn
    have h0 : 0 ≤ Real.log ‖A‖ := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg h0] at h
    linarith
  have hl2 : (3 : ℝ) / 5 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [logLogFactor_of_ne hz0, norm_div, ← hA, le_div_iff₀ (by linarith)]
  linarith

/-- A uniform lower bound for `|logLogFactor|` on all edges. -/
lemma exists_logLogFactor_lower :
    ∃ m > 0, ∀ Q, IsDir Q → ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 ≤ r → r ≤ n →
      m ≤ ‖logLogFactor (ez Q n r)‖ := by
  obtain ⟨m1, hm1, h1⟩ := exists_logLogFactor_lower_away isDir_hQ
  obtain ⟨m2, hm2, h2⟩ := exists_logLogFactor_lower_away isDir_conj_hQ
  refine ⟨min (min m1 m2) (1 / 5), by positivity, fun Q hQd n hn r hr hrn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hez := ez_eq_apex Q hn1 r
  have ha : apex n ∈ Icc (1 / 2 : ℝ) 1 := by
    have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · have : (1 : ℝ) / n ≤ 1 / 2 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
      unfold apex; linarith
    · exact (apex_lt_one hn1).le
  have hs : r / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hn0]; exact hrn⟩
  rcases lt_or_ge ‖1 - ez Q n r‖ (Real.exp (-6)) with hnear | hfar
  · exact (min_le_right _ _).trans (logLogFactor_lower_near (ez_mem_slitRegion hQd hn1 hr) hnear
      (norm_ez_ge hQd hn hr) (norm_ez_le hQd hn1 hr hrn))
  · rw [hez] at hfar ⊢
    rcases hQd with rfl | rfl
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h1 _ _ ha hs hfar)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h2 _ _ ha hs hfar)

lemma norm_logLogFactor_ez_le {Q : ℂ} (hQd : IsDir Q) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hrn : r ≤ n) : ‖logLogFactor (ez Q n r)‖ ≤ 4 * (Real.log n + 9) := by
  have hn1 : 1 ≤ n := by omega
  have hz0 := ez_ne_zero hQd hn hr
  obtain ⟨hlo, hhi⟩ := norm_logFactor_ez hQd hn hr hrn
  have hzlo := norm_ez_ge hQd hn hr
  have hlam0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hA0 : 0 < ‖logFactor (ez Q n r)‖ := by linarith
  have hl1 : Real.log ‖logFactor (ez Q n r)‖ ≤ 2 * (Real.log n + 7) := by
    have := Real.log_le_sub_one_of_pos hA0; linarith
  have h12 : Real.log 12 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [pow_le_pow_left₀ (by norm_num) h27 3]
  have hl2 : -3 ≤ Real.log ‖logFactor (ez Q n r)‖ := by
    have h := Real.log_le_log (by norm_num) hlo
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog := norm_log_le_abs_log_norm_add_pi (logFactor (ez Q n r))
  have habs : |Real.log ‖logFactor (ez Q n r)‖| ≤ 2 * (Real.log n + 7) :=
    abs_le.mpr ⟨by linarith, hl1⟩
  rw [logLogFactor_of_ne hz0, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_le_four]

/-! ### The arcs -/

lemma circleMap_mem_slitRegion {R θ θ₀ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ₀)
    (hθ : θ ∈ Icc θ₀ (2 * π - θ₀)) : circleMap 0 R θ ∈ slitRegion := by
  by_contra hc
  simp only [slitRegion, mem_ofPred_eq, mem_slitPlane_iff, not_or, not_lt, not_not] at hc
  obtain ⟨hre, him⟩ := hc
  have e1 : (circleMap 0 R θ).re = R * Real.cos θ := by
    simp [circleMap, Complex.exp_re, Complex.exp_im]
  have e2 : (circleMap 0 R θ).im = R * Real.sin θ := by
    simp [circleMap, Complex.exp_re, Complex.exp_im]
  rw [Complex.sub_re, Complex.one_re, e1] at hre
  rw [Complex.sub_im, Complex.one_im, e2] at him
  have hsin : Real.sin θ = 0 := by
    have : R * Real.sin θ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hcos : 0 < Real.cos θ := by
    by_contra h; push Not at h
    have : R * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR.le h
    linarith
  have hθπ : θ - π = 0 := by
    rw [← Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])]
    rw [Real.sin_sub_pi, hsin, neg_zero]
  have : θ = π := by linarith
  rw [this, Real.cos_pi] at hcos
  linarith

/-- The angle `θ_min = arcsin (1/6) ≤ arg P_n`. -/
def thetaMin : ℝ := Real.arcsin (1 / 6)

lemma thetaMin_pos : 0 < thetaMin := by
  unfold thetaMin; rw [Real.arcsin_pos]; norm_num

lemma thetaMin_le_arg {n : ℕ} (hn : 8 ≤ n) : thetaMin ≤ arg (cornerP n) := by
  obtain ⟨h1, h2⟩ := norm_cornerP_bounds hn
  have hre : 0 ≤ (cornerP n).re := by
    rw [cornerP_re]; linarith [apex_pos (show 2 ≤ n by omega)]
  rw [Complex.arg_of_re_nonneg hre, cornerP_im]
  unfold thetaMin
  apply Real.arcsin_le_arcsin
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

lemma exists_f3B_arc_bound (α γ δ : ℂ) :
    ∃ B, 0 ≤ B ∧ ∀ R ∈ Icc (9 / 8 : ℝ) (3 / 2), ∀ θ ∈ Icc thetaMin (2 * π - thetaMin),
      ‖f3B α γ δ (circleMap 0 R θ)‖ ≤ B := by
  set K := Icc (9 / 8 : ℝ) (3 / 2) ×ˢ Icc thetaMin (2 * π - thetaMin)
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ p ∈ K, circleMap 0 p.1 p.2 ∈ slitRegion := fun p hp =>
    circleMap_mem_slitRegion (by linarith [hp.1.1]) thetaMin_pos hp.2
  have hcont : ContinuousOn (fun p : ℝ × ℝ => f3B α γ δ (circleMap 0 p.1 p.2)) K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
      unfold circleMap; fun_prop
    exact ContinuousAt.comp (g := f3B α γ δ) ((differentiableOn_f3B α γ δ _ (hmem p hp)).differentiableAt
      (isOpen_slitRegion.mem_nhds (hmem p hp))).continuousAt hc.continuousAt
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont
  exact ⟨max B 0, le_max_right _ _, fun R hR θ hθ => (hB (R, θ) ⟨hR, hθ⟩).trans (le_max_left _ _)⟩

lemma norm_arc_f3B_le (α γ δ : ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ R ∈ Icc (9 / 8 : ℝ) (3 / 2), ∀ θ ∈ Icc thetaMin (2 * π - thetaMin),
      ‖f3B α γ δ (circleMap 0 R θ)‖ ≤ B) {n : ℕ} (hn : 8 ≤ n) :
    ‖arcInt (fun z => f3B α γ δ z / z ^ (n + 1)) ‖cornerP n‖ (arg (cornerP n))
        (2 * π - arg (cornerP n))‖ ≤ 2 * π * B * (8 / 9) ^ n := by
  obtain ⟨hR1, hR2⟩ := norm_cornerP_bounds hn
  set R := ‖cornerP n‖ with hR
  have hR0 : 0 < R := by linarith
  have hPim : 0 < (cornerP n).im := by rw [cornerP_im]; norm_num
  have harg0 : 0 ≤ arg (cornerP n) := Complex.arg_nonneg_iff.mpr hPim.le
  have hθm := thetaMin_le_arg hn
  have hle : arg (cornerP n) ≤ 2 * π - arg (cornerP n) := arg_le_two_pi_sub_arg _
  unfold arcInt
  have hbound : ∀ θ ∈ Set.uIoc (arg (cornerP n)) (2 * π - arg (cornerP n)),
      ‖f3B α γ δ (circleMap 0 R θ) / circleMap 0 R θ ^ (n + 1) * (circleMap 0 R θ * I)‖ ≤
        B * (8 / 9) ^ n := by
    intro θ hθ
    rw [uIoc_of_le hle] at hθ
    have hf := hB R ⟨hR1, hR2⟩ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hzn : ‖circleMap 0 R θ‖ = R := by simp [norm_circleMap_zero, abs_of_pos hR0]
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, hzn]
    have hRn : R / R ^ (n + 1) = (R ^ n)⁻¹ := by rw [pow_succ]; field_simp
    have hRn2 : (R ^ n)⁻¹ ≤ (8 / 9) ^ n := by
      rw [← inv_pow, show ((8 : ℝ) / 9) = (9 / 8)⁻¹ by norm_num]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hR1) n
    calc ‖f3B α γ δ (circleMap 0 R θ)‖ / R ^ (n + 1) * R =
          ‖f3B α γ δ (circleMap 0 R θ)‖ * (R / R ^ (n + 1)) := by ring
      _ ≤ B * (8 / 9) ^ n := by
          rw [hRn]; exact mul_le_mul hf hRn2 (by positivity) hB0
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [abs_of_nonneg (by linarith)]
  have hB' : 0 ≤ B * (8 / 9) ^ n := by positivity
  nlinarith [mul_nonneg hB' harg0]

end SingularityAnalysis
