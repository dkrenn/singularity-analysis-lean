module

public import SingularityAnalysis.HankelIntegral

/-!
# Pointwise estimates on the edges (proof of Theorem 3A)

On the edge `z = 1 + t/n`, `t = -1 + rQ`, `0 ≤ r ≤ n`, of the contour we write
`λ = log n`, `v = log(-t)/λ`.  In the *main range* (`r ≤ λ²`) we show

  `logFactor(z)^γ z^{-n-1} = λ^γ (1 - v)^γ exp(-(γ + n + 1) log z)`

and compare with `λ^γ ∑_{k<M} b_k v^k e^{-t}`, `b_k = [w^k](1-w)^γ`; on the whole edge we
have crude bounds `1/12 ≤ |logFactor z| ≤ 2(λ + 7)` and `|z|^{-n-1} ≤ e³ e^{-r/8}`.
-/

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Binomial expansion with remainder -/

/-- `b_k(γ) = [w^k] (1 - w)^γ`. -/
def bcoef (γ : ℂ) (k : ℕ) : ℂ := coeff (fun w : ℂ => (1 - w) ^ γ) k

lemma exists_binomial_remainder (γ : ℂ) (M : ℕ) :
    ∃ D, 0 ≤ D ∧ ∀ v : ℂ, ‖v‖ ≤ 1 / 2 →
      ‖(1 - v) ^ γ - ∑ k ∈ Finset.range M, bcoef γ k * v ^ k‖ ≤ D * ‖v‖ ^ M := by
  set h : ℂ → ℂ := fun w => (1 - w) ^ γ with hh
  have hd : DifferentiableOn ℂ h (ball 0 1) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply ((differentiableAt_const _).sub differentiableAt_id).cpow_const
    left
    have : ‖w‖ < 1 := by simpa using hw
    have := Complex.re_le_norm w
    simp; linarith
  have hgd := differentiableOn_iterate_dslope (ball_mem_nhds 0 one_pos) hd M
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hgd.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  refine ⟨max D 0, le_max_right _ _, fun v hv => ?_⟩
  have he : (1 - v) ^ γ = (∑ k ∈ Finset.range M, (Function.swap dslope 0)^[k] h 0 * v ^ k) +
      v ^ M * (Function.swap dslope 0)^[M] h v := eq_sum_add_pow_mul_iterate_dslope h M v
  have hc : ∀ k, bcoef γ k = (Function.swap dslope 0)^[k] h 0 := fun k =>
    coeff_eq_iterate_dslope (analyticAt_one_sub_cpow γ) k
  simp_rw [hc]
  rw [he, add_sub_cancel_left, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hD v (by simpa using hv)).trans (le_max_left _ _))
    (by positivity)

lemma bcoef_eq (γ : ℂ) (k : ℕ) : bcoef γ k = (-1) ^ k * cchoose γ k := by
  unfold bcoef cchoose
  rw [coeff_one_sub_cpow]
  have h : ∏ j ∈ Finset.range k, ((j : ℂ) - γ) = (-1) ^ k * ∏ j ∈ Finset.range k, (γ - j) := by
    rw [show (-1 : ℂ) ^ k = ∏ j ∈ Finset.range k, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _; ring
  rw [h, mul_div_assoc]

/-! ### Elementary complex-analytic facts -/

lemma norm_log_ge_quarter {w : ℂ} (hw : w ≠ 0) (h : 1 / 2 ≤ ‖w - 1‖) : 1 / 4 ≤ ‖log w‖ := by
  by_contra hc
  push Not at hc
  have h1 : ‖exp (log w) - 1‖ ≤ 2 * ‖log w‖ := Complex.norm_exp_sub_one_le (by linarith)
  rw [exp_log hw] at h1
  linarith

lemma ofReal_cpow_mul_div_cpow {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : w ≠ 0) (α : ℂ) :
    (x : ℂ) ^ α * (w / x) ^ α = w ^ α := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero hx', cpow_def_of_ne_zero (div_ne_zero hw hx'),
    cpow_def_of_ne_zero hw, ← Complex.exp_add]
  congr 1
  have h1 : w / x = ((x⁻¹ : ℝ) : ℂ) * w := by push_cast; ring
  rw [h1, log_ofReal_mul (inv_pos.mpr hx) hw, Real.log_inv, ← Complex.ofReal_log hx.le]
  push_cast; ring

/-! ### Edge geometry -/

section Edge

variable {Q : ℂ} {n : ℕ} {r : ℝ}

/-- The point `z = 1 + t/n` of the edge. -/
def ez (Q : ℂ) (n : ℕ) (r : ℝ) : ℂ := 1 + tE Q r / n

lemma ez_re (hQd : IsDir Q) (n : ℕ) (r : ℝ) : (ez Q n r).re = 1 - 1 / n + r / (4 * n) := by
  unfold ez
  rw [Complex.add_re, Complex.one_re, Complex.div_natCast_re, tE_re, hQd.re]
  field_simp
  ring

lemma one_sub_ez (Q : ℂ) (n : ℕ) (r : ℝ) : 1 - ez Q n r = -tE Q r / n := by
  unfold ez; ring

lemma ez_eq_apex (Q : ℂ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ez Q n r = (apex n : ℂ) + (r / n : ℝ) * Q := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold ez tE apex
  push_cast
  field_simp
  ring

lemma norm_ez_ge (hQd : IsDir Q) (hn : 2 ≤ n) (hr : 0 ≤ r) : 1 / 2 ≤ ‖ez Q n r‖ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ r / (4 * n) := by positivity
  calc 1 / 2 ≤ (ez Q n r).re := by rw [ez_re hQd]; linarith
    _ ≤ ‖ez Q n r‖ := Complex.re_le_norm _

lemma norm_tE_div_le (hQd : IsDir Q) (hn : 1 ≤ n) (hr : 0 ≤ r) :
    ‖tE Q r / n‖ ≤ (1 + r) / n := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_tE_le hQd hr) (by positivity)

lemma norm_ez_le (hQd : IsDir Q) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) : ‖ez Q n r‖ ≤ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := norm_tE_div_le hQd hn hr
  have h2 : (1 + r) / n ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc ‖ez Q n r‖ ≤ ‖(1 : ℂ)‖ + ‖tE Q r / n‖ := norm_add_le _ _
    _ ≤ 3 := by rw [norm_one]; linarith

lemma ez_mem_slitRegion (hQd : IsDir Q) (hn : 1 ≤ n) (hr : 0 ≤ r) : ez Q n r ∈ slitRegion := by
  show 1 - ez Q n r ∈ slitPlane
  rw [one_sub_ez]
  have hs := neg_tE_mem_slitPlane hQd hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [mem_slitPlane_iff] at hs ⊢
  rw [Complex.div_natCast_re, Complex.div_natCast_im]
  rcases hs with h | h
  · left; positivity
  · right; exact div_ne_zero h hn0.ne'

lemma ez_ne_zero (hQd : IsDir Q) (hn : 2 ≤ n) (hr : 0 ≤ r) : ez Q n r ≠ 0 := by
  intro h; have := norm_ez_ge hQd hn hr; rw [h, norm_zero] at this; linarith

lemma one_sub_ez_ne_zero (hQd : IsDir Q) (hn : 1 ≤ n) (hr : 0 ≤ r) : 1 - ez Q n r ≠ 0 :=
  slitPlane_ne_zero (ez_mem_slitRegion hQd hn hr)

/-- `|z|^{-n-1} ≤ e³ e^{-r/8}` on the edge. -/
lemma inv_norm_ez_pow_le (hQd : IsDir Q) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) :
    1 / ‖ez Q n r‖ ^ (n + 1) ≤ Real.exp 3 * Real.exp (-(r / 8)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 ≤ r / (4 * n) := by positivity
  have hx1 : r / (4 * n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h := one_div_pow_le_exp hn hx0 hx1
  have hpos : 0 < 1 - 1 / (n : ℝ) + r / (4 * n) := by
    have := apex_pos hn; unfold apex at this; linarith
  have hre : 1 - 1 / (n : ℝ) + r / (4 * n) ≤ ‖ez Q n r‖ := by
    rw [← ez_re hQd]; exact Complex.re_le_norm _
  have he : -((n : ℝ) * (r / (4 * n))) / 2 = -(r / 8) := by field_simp; ring
  rw [he] at h
  refine le_trans ?_ h
  exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hre _)

/-- `1/12 ≤ |logFactor z| ≤ 2 (log n + 7)` on the edge. -/
lemma norm_logFactor_ez (hQd : IsDir Q) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) :
    1 / 12 ≤ ‖logFactor (ez Q n r)‖ ∧ ‖logFactor (ez Q n r)‖ ≤ 2 * (Real.log n + 7) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hz0 := ez_ne_zero hQd hn hr
  have hzlo := norm_ez_ge hQd hn hr
  have hzhi := norm_ez_le hQd hn1 hr hrn
  have hzpos : 0 < ‖ez Q n r‖ := by linarith
  rw [logFactor_of_ne hz0, norm_div, norm_neg]
  set w := 1 - ez Q n r with hw
  have hw0 : w ≠ 0 := one_sub_ez_ne_zero hQd hn1 hr
  have hwz : ‖w - 1‖ = ‖ez Q n r‖ := by rw [hw, show 1 - ez Q n r - 1 = -ez Q n r by ring, norm_neg]
  have hlo := norm_log_ge_quarter hw0 (by rw [hwz]; exact hzlo)
  constructor
  · rw [le_div_iff₀ hzpos]; nlinarith
  · -- upper bound
    have hnw : ‖w‖ = ‖tE Q r‖ / n := by
      rw [hw, one_sub_ez, norm_div, norm_neg, Complex.norm_natCast]
    have h1 := norm_tE_le hQd hr
    have h2 := norm_tE_ge hQd hr
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwhi : ‖w‖ ≤ 2 := by
      rw [hnw, div_le_iff₀ hn0]; linarith
    have hwlo : 1 / (8 * n) ≤ ‖w‖ := by
      rw [hnw, div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have hl1 : Real.log ‖w‖ ≤ 1 := by
      have := Real.log_le_sub_one_of_pos hwpos; linarith
    have hl2 : -(3 + Real.log n) ≤ Real.log ‖w‖ := by
      have := Real.log_le_log (by positivity) hwlo
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hn0.ne'] at this
      linarith [log_eight_le_three]
    have hlam : 0 ≤ Real.log n := Real.log_nonneg hn1'
    have habs : |Real.log ‖w‖| ≤ Real.log n + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog := norm_log_le_abs_log_norm_add_pi w
    have hpi := Real.pi_le_four
    rw [div_le_iff₀ hzpos]
    nlinarith

end Edge

/-! ### The rescaled integrand -/

/-- `G_n(r) = n^α F(z)`, `F(z) = f3A α γ z / z^{n+1}`, `z = 1 + t/n`. -/
def edgeG (α γ : ℂ) (n : ℕ) (Q : ℂ) (r : ℝ) : ℂ :=
  (n : ℂ) ^ α * (f3A α γ (ez Q n r) / ez Q n r ^ (n + 1))

lemma edgeG_eq {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    edgeG α γ n Q r = (-tE Q r) ^ α * (logFactor (ez Q n r) ^ γ / ez Q n r ^ (n + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold edgeG f3A
  rw [one_sub_ez]
  have h := ofReal_cpow_mul_div_cpow hn0 (neg_ne_zero.mpr (tE_ne_zero hQd hr)) α
  push_cast at h
  rw [← h]; ring

lemma norm_logFactor_cpow_ez_le {Q : ℂ} (hQd : IsDir Q) (γ : ℂ) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hrn : r ≤ n) :
    ‖logFactor (ez Q n r) ^ γ‖ ≤
      Real.exp (π * |γ.im|) * 12 ^ |γ.re| * (2 * (Real.log n + 7)) ^ (2 * |γ.re|) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlo, hhi⟩ := norm_logFactor_ez hQd hn hr hrn
  have hlam : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  set X := 2 * (Real.log n + 7) with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  refine (norm_cpow_le_exp _ _).trans ?_
  have hb := rpow_le_of_between (p := γ.re) hX1 (c := 1 / (24 * (Real.log n + 7)))
    (by positivity) (by rw [div_le_one (by positivity)]; nlinarith)
    (by
      have : 1 / (24 * (Real.log n + 7)) * X = 1 / 12 := by rw [hX]; field_simp; norm_num
      rw [this]; exact hlo) hhi
  have hc : (1 / (24 * (Real.log n + 7)))⁻¹ = 12 * X := by rw [hX]; field_simp; ring
  rw [hc, Real.mul_rpow (by norm_num) (by positivity)] at hb
  have h2 : X ^ (2 * |γ.re|) = X ^ |γ.re| * X ^ |γ.re| := by
    rw [two_mul, Real.rpow_add (by positivity)]
  calc ‖logFactor (ez Q n r)‖ ^ γ.re * Real.exp (π * |γ.im|) ≤
        (12 ^ |γ.re| * X ^ |γ.re| * X ^ |γ.re|) * Real.exp (π * |γ.im|) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by rw [h2]; ring

/-- Crude bound for the rescaled integrand on the whole edge. -/
lemma norm_edgeG_le {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hrn : r ≤ n) :
    ‖edgeG α γ n Q r‖ ≤ Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 *
      (Real.exp (π * |γ.im|) * 12 ^ |γ.re| * (2 * (Real.log n + 7)) ^ (2 * |γ.re|)) *
      ((1 + r) ^ |α.re| * Real.exp (-(r / 8))) := by
  have hn1 : 1 ≤ n := by omega
  rw [edgeG_eq hQd α γ hn1 hr, norm_mul, norm_div, norm_pow, div_eq_mul_one_div]
  have h1 := norm_neg_tE_cpow_le hQd hr α
  have h2 := norm_logFactor_cpow_ez_le hQd γ hn hr hrn
  have h3 := inv_norm_ez_pow_le hQd hn hr hrn
  calc ‖(-tE Q r) ^ α‖ * (‖logFactor (ez Q n r) ^ γ‖ * (1 / ‖ez Q n r‖ ^ (n + 1))) ≤
      (Real.exp (π * |α.im|) * 8 ^ |α.re| * (1 + r) ^ |α.re|) *
        ((Real.exp (π * |γ.im|) * 12 ^ |γ.re| * (2 * (Real.log n + 7)) ^ (2 * |γ.re|)) *
          (Real.exp 3 * Real.exp (-(r / 8)))) := by gcongr
    _ = _ := by ring

/-! ### The main range -/

/-- `|t - (γ + n + 1) log (1 + t/n)| ≤ (|γ| + 2)(|t| + |t|²)/n` for `|t|/n ≤ 1/2`. -/
lemma norm_delta_le (γ : ℂ) {t : ℂ} {n : ℕ} (hn : 1 ≤ n) (ht : ‖t‖ / n ≤ 1 / 2) :
    ‖t - (γ + (n + 1)) * log (1 + t / n)‖ ≤ (‖γ‖ + 2) * (‖t‖ + ‖t‖ ^ 2) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set w := t / n with hw
  have hwn : ‖w‖ = ‖t‖ / n := by rw [hw, norm_div, Complex.norm_natCast]
  have hw1 : ‖w‖ < 1 := by linarith
  have hε := Complex.norm_log_one_add_sub_self_le hw1
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hε' : ‖log (1 + w) - w‖ ≤ ‖w‖ ^ 2 := by
    calc ‖log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := hε
      _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖w‖ ^ 2 := by ring
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hnw : (n : ℂ) * w = t := by
    rw [hw]; field_simp
  have hexpr : t - (γ + (n + 1)) * log (1 + w) =
      -((γ + 1) * w) - (γ + (n + 1)) * (log (1 + w) - w) := by
    linear_combination (-1 : ℂ) * hnw
  rw [hexpr]
  have hg1 : ‖γ + 1‖ ≤ ‖γ‖ + 1 := by
    calc ‖γ + 1‖ ≤ ‖γ‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖γ‖ + 1 := by rw [norm_one]
  have hg2 : ‖γ + (n + 1)‖ ≤ ‖γ‖ + (n + 1) := by
    calc ‖γ + (n + 1)‖ ≤ ‖γ‖ + ‖((n : ℂ) + 1)‖ := norm_add_le _ _
      _ = ‖γ‖ + (n + 1) := by
          congr 1; rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
            Complex.norm_natCast]; push_cast; ring
  calc ‖-((γ + 1) * w) - (γ + (n + 1)) * (log (1 + w) - w)‖
      ≤ ‖(γ + 1) * w‖ + ‖(γ + (n + 1)) * (log (1 + w) - w)‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
    _ ≤ (‖γ‖ + 1) * ‖w‖ + (‖γ‖ + (n + 1)) * ‖w‖ ^ 2 := by
        rw [norm_mul, norm_mul]
        gcongr
    _ ≤ (‖γ‖ + 2) * (‖t‖ + ‖t‖ ^ 2) / n := by
        rw [hwn]
        have key : (‖γ‖ + 1) * (‖t‖ / n) + (‖γ‖ + (n + 1)) * (‖t‖ / n) ^ 2 =
            ((‖γ‖ + 1) * ‖t‖ * n + (‖γ‖ + (n + 1)) * ‖t‖ ^ 2) / (n : ℝ) ^ 2 := by
          field_simp
        have key2 : (‖γ‖ + 2) * (‖t‖ + ‖t‖ ^ 2) / n =
            ((‖γ‖ + 2) * (‖t‖ + ‖t‖ ^ 2) * n) / (n : ℝ) ^ 2 := by
          field_simp
        rw [key, key2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have ha := norm_nonneg t
        have hg := norm_nonneg γ
        nlinarith [mul_nonneg (mul_nonneg hg (sub_nonneg.mpr hn1)) (sq_nonneg ‖t‖),
          mul_nonneg ha hn0.le, mul_nonneg (sq_nonneg ‖t‖) (sub_nonneg.mpr hn1)]

lemma arg_lt_of_re_pos {z : ℂ} (hz : 0 < z.re) : |arg z| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

/-- The exact representation in the main range:
`logFactor(z)^γ / z^{n+1} = λ^γ (1 - v)^γ exp(-(γ + n + 1) log z)`. -/
lemma logFactor_cpow_div_pow_eq {Q : ℂ} (hQd : IsDir Q) (γ : ℂ) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hlam : 0 < Real.log n)
    (hv : ‖log (-tE Q r) / (Real.log n : ℂ)‖ ≤ 1 / 2) (hw : ‖tE Q r‖ / n ≤ 1 / 2) :
    logFactor (ez Q n r) ^ γ / ez Q n r ^ (n + 1) =
      ((Real.log n : ℝ) : ℂ) ^ γ * (1 - log (-tE Q r) / (Real.log n : ℂ)) ^ γ *
        exp (-(γ + (n + 1)) * log (ez Q n r)) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set t := tE Q r with ht
  set z := ez Q n r with hz
  set L : ℂ := ((Real.log n : ℝ) : ℂ) with hL
  set u := 1 - log (-t) / L with hu
  have hL0 : L ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hz0 : z ≠ 0 := ez_ne_zero hQd hn hr
  have ht0 : -t ≠ 0 := neg_ne_zero.mpr (tE_ne_zero hQd hr)
  -- `-log (1 - z) = L u`
  have h1 : -log (1 - z) = L * u := by
    rw [hz, one_sub_ez, ← ht]
    have : -t / (n : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (-t) := by push_cast; ring
    rw [this, log_ofReal_mul (inv_pos.mpr hn0) ht0, Real.log_inv, hu]
    field_simp
    rw [hL]; push_cast; ring
  have hlf : logFactor z = L * (u * z⁻¹) := by
    rw [logFactor_of_ne hz0, h1]; field_simp
  -- real parts
  have hure : 0 < u.re := by
    have h := Complex.abs_re_le_norm (log (-t) / L)
    rw [hu, Complex.sub_re, Complex.one_re]
    have := abs_le.mp (h.trans hv)
    linarith [this.2]
  have hzre : 0 < z.re := by
    have h := Complex.abs_re_le_norm (t / n)
    have hn' : ‖t / (n : ℂ)‖ = ‖t‖ / n := by rw [norm_div, Complex.norm_natCast]
    rw [hz, ez, Complex.add_re, Complex.one_re]
    have := abs_le.mp (h.trans (hn' ▸ hw))
    linarith [this.1]
  have hu0 : u ≠ 0 := fun h => by rw [h] at hure; simp at hure
  have hargz := arg_lt_of_re_pos hzre
  have hargu := arg_lt_of_re_pos hure
  have hzπ : arg z ≠ π := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at hargz; linarith [Real.pi_pos]
  have hlog1 : log (u * z⁻¹) = log u + log z⁻¹ := by
    rw [log_mul_eq_add_log_iff hu0 (inv_ne_zero hz0), arg_inv, ite_eq_right_iff.mpr (fun h => absurd h hzπ)]
    constructor <;> linarith [abs_lt.mp hargz, abs_lt.mp hargu]
  have hlog : log (logFactor z) = (Real.log (Real.log n) : ℂ) + log u - log z := by
    rw [hlf, hL, log_ofReal_mul hlam (mul_ne_zero hu0 (inv_ne_zero hz0)), hlog1, log_inv z hzπ]
    ring
  have hlf0 : logFactor z ≠ 0 := by
    rw [hlf]; exact mul_ne_zero hL0 (mul_ne_zero hu0 (inv_ne_zero hz0))
  have hzpow : z ^ (n + 1) = exp ((n + 1 : ℕ) * log z) := by
    rw [Complex.exp_nat_mul, exp_log hz0]
  rw [cpow_def_of_ne_zero hlf0, hlog, hzpow, cpow_def_of_ne_zero hL0, cpow_def_of_ne_zero hu0,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub, hL,
    ← Complex.ofReal_log hlam.le]
  congr 1
  push_cast; ring

/-- The comparison integrand `T(r) = λ^γ ∑_{k<M} b_k λ^{-k} h_k(t)`. -/
def edgeT (α γ : ℂ) (M n : ℕ) (Q : ℂ) (r : ℝ) : ℂ :=
  ((Real.log n : ℝ) : ℂ) ^ γ *
    ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k * hInt α k (tE Q r)

lemma edgeT_eq (α γ : ℂ) (M n : ℕ) (Q : ℂ) (r : ℝ) :
    edgeT α γ M n Q r = (-tE Q r) ^ α * ((Real.log n : ℝ) : ℂ) ^ γ *
      (∑ k ∈ Finset.range M, bcoef γ k * (log (-tE Q r) / ((Real.log n : ℝ) : ℂ)) ^ k) *
      exp (-tE Q r) := by
  unfold edgeT hInt
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

/-- The bound `B_γ` for `|(1 - v)^γ|`, `|v| ≤ 1/2`. -/
def bConst (γ : ℂ) : ℝ := Real.exp (π * |γ.im|) * 4 ^ |γ.re| * 2 ^ |γ.re|

lemma bConst_nonneg (γ : ℂ) : 0 ≤ bConst γ := by unfold bConst; positivity

lemma norm_one_sub_cpow_le {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) (γ : ℂ) : ‖(1 - v) ^ γ‖ ≤ bConst γ := by
  refine (norm_cpow_le_exp _ _).trans ?_
  have h1 : 1 / 2 ≤ ‖1 - v‖ := by
    have := norm_sub_norm_le (1 : ℂ) v; rw [norm_one] at this; linarith
  have h2 : ‖1 - v‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) v; rw [norm_one] at this; linarith
  have hb := rpow_le_of_between (p := γ.re) (x := 2) (c := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) h2
  rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num] at hb
  unfold bConst
  calc ‖1 - v‖ ^ γ.re * Real.exp (π * |γ.im|) ≤ (4 ^ |γ.re| * 2 ^ |γ.re|) *
        Real.exp (π * |γ.im|) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by ring

/-- **Pointwise estimate in the main range.** -/
lemma norm_edgeG_sub_edgeT_le {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) (M : ℕ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 →
      ‖(1 - v) ^ γ - ∑ k ∈ Finset.range M, bcoef γ k * v ^ k‖ ≤ D * ‖v‖ ^ M)
    {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hlam : 1 ≤ Real.log n)
    (hw : (1 + r) / n ≤ 1 / 2) (hv : (Real.log (1 + r) + 7) / Real.log n ≤ 1 / 2)
    (hδ : (‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n ≤ 1) :
    ‖edgeG α γ n Q r - edgeT α γ M n Q r‖ ≤
      Real.log n ^ γ.re * (hConst α * ((1 + r) ^ |α.re| * Real.exp (-(r / 4)))) *
        (bConst γ * (2 * ((‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n)) +
          D * ((Real.log (1 + r) + 7) / Real.log n) ^ M) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam0 : 0 < Real.log n := by linarith
  have hvn : ‖log (-tE Q r) / ((Real.log n : ℝ) : ℂ)‖ ≤ (Real.log (1 + r) + 7) / Real.log n := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    exact div_le_div_of_nonneg_right (norm_log_neg_tE_le hQd hr) hlam0.le
  have hv2 := hvn.trans hv
  have htn : ‖tE Q r‖ / n ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (norm_tE_le hQd hr) hn0.le).trans hw
  have hrep := logFactor_cpow_div_pow_eq hQd γ hn hr hlam0 hv2 htn
  rw [edgeG_eq hQd α γ hn1 hr, hrep, edgeT_eq]
  set t := tE Q r with ht
  set z := ez Q n r with hz
  set L : ℂ := ((Real.log n : ℝ) : ℂ) with hL
  set v := log (-t) / L with hvdef
  set S := ∑ k ∈ Finset.range M, bcoef γ k * v ^ k with hS
  set δ := t - (γ + (n + 1)) * log z with hδdef
  have hE : exp (-(γ + (n + 1)) * log z) = exp (-t) * exp δ := by
    rw [← Complex.exp_add]; congr 1; rw [hδdef]; ring
  have hδn : ‖δ‖ ≤ (‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n := by
    have h := norm_delta_le γ hn1 htn
    have h2 : ‖t‖ + ‖t‖ ^ 2 ≤ 2 * (1 + r) ^ 2 := by
      have := norm_tE_le hQd hr; nlinarith [norm_nonneg t]
    calc ‖δ‖ ≤ (‖γ‖ + 2) * (‖t‖ + ‖t‖ ^ 2) / n := h
      _ ≤ _ := by gcongr
  have hexpδ : ‖exp δ - 1‖ ≤ 2 * ‖δ‖ := Complex.norm_exp_sub_one_le (hδn.trans hδ)
  have hu := norm_one_sub_cpow_le hv2 γ
  have halg : (-t) ^ α * (L ^ γ * (1 - v) ^ γ * (exp (-t) * exp δ)) -
      (-t) ^ α * L ^ γ * S * exp (-t) =
      (-t) ^ α * L ^ γ * exp (-t) * ((1 - v) ^ γ * (exp δ - 1) + ((1 - v) ^ γ - S)) := by ring
  rw [hE, halg, norm_mul, norm_mul, norm_mul]
  have h1 := norm_neg_tE_cpow_le hQd hr α
  have h2 : ‖L ^ γ‖ = Real.log n ^ γ.re := norm_cpow_eq_rpow_re_of_pos hlam0 γ
  have h3 : ‖exp (-t)‖ = Real.exp 1 * Real.exp (-(r / 4)) := by
    rw [norm_exp_neg_tE Q hQd, ← Real.exp_add]; ring_nf
  have h4 : ‖(1 - v) ^ γ * (exp δ - 1) + ((1 - v) ^ γ - S)‖ ≤
      bConst γ * (2 * ((‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n)) +
        D * ((Real.log (1 + r) + 7) / Real.log n) ^ M := by
    calc ‖(1 - v) ^ γ * (exp δ - 1) + ((1 - v) ^ γ - S)‖ ≤
          ‖(1 - v) ^ γ‖ * ‖exp δ - 1‖ + ‖(1 - v) ^ γ - S‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ bConst γ * (2 * ‖δ‖) + D * ‖v‖ ^ M := by
          gcongr
          · exact bConst_nonneg γ
          · exact hD v hv2
      _ ≤ _ := by
          gcongr
          exact bConst_nonneg γ
  rw [h2, h3]
  calc ‖(-t) ^ α‖ * Real.log n ^ γ.re * (Real.exp 1 * Real.exp (-(r / 4))) *
        ‖(1 - v) ^ γ * (exp δ - 1) + ((1 - v) ^ γ - S)‖ ≤
      (Real.exp (π * |α.im|) * 8 ^ |α.re| * (1 + r) ^ |α.re|) * Real.log n ^ γ.re *
        (Real.exp 1 * Real.exp (-(r / 4))) *
        (bConst γ * (2 * ((‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n)) +
          D * ((Real.log (1 + r) + 7) / Real.log n) ^ M) := by gcongr
    _ = _ := by unfold hConst; ring

end SingularityAnalysis
