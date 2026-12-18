module

public import SingularityAnalysis.EdgeGeneric
public import SingularityAnalysis.LogLogSetup
public import SingularityAnalysis.TaylorUniform

/-!
# Theorem 3B: the auxiliary function `H` and the pointwise estimate

`H_x(v) = (1-v)^γ (1 + log(1-v)/x)^δ`.  For `x ≥ 4` it is holomorphic on `|v| ≤ 1/2` and bounded
by `B = B_γ B_δ` independently of `x`, so its Taylor remainders are uniform in `x`.  The
polynomials of Theorem 3B are `E_k(x) = x^k [v^k] H_x(v)`.
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- `H_x(v) = (1-v)^γ (1 + log(1-v)/x)^δ`. -/
def H3B (γ δ : ℂ) (x : ℝ) (v : ℂ) : ℂ := (1 - v) ^ γ * (1 + log (1 - v) / x) ^ δ

/-- The coefficients `c_k(x) = [v^k] H_x(v)`. -/
def c3B (γ δ : ℂ) (x : ℝ) (k : ℕ) : ℂ := coeff (H3B γ δ x) k

lemma norm_log_one_sub_le {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : ‖log (1 - v)‖ ≤ 3 / 2 * ‖v‖ := by
  have := Complex.norm_log_one_add_half_le_self (z := -v) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg, norm_neg] at this

lemma one_sub_mem_slitPlane_of_norm_le {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : 1 - v ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have := Complex.abs_re_le_norm v
  rw [Complex.sub_re, Complex.one_re]
  linarith [(abs_le.mp (this.trans hv)).2]

lemma norm_log_div_le {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) {x : ℝ} (hx : 4 ≤ x) :
    ‖log (1 - v) / (x : ℂ)‖ ≤ 3 / 16 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
  have := norm_log_one_sub_le hv
  nlinarith [norm_nonneg v]

lemma differentiableOn_H3B (γ δ : ℂ) {x : ℝ} (hx : 4 ≤ x) :
    DifferentiableOn ℂ (H3B γ δ x) (closedBall 0 (1 / 2)) := by
  intro v hv
  have hv' : ‖v‖ ≤ 1 / 2 := by simpa using hv
  have h1 := one_sub_mem_slitPlane_of_norm_le hv'
  have h2 : 1 + log (1 - v) / (x : ℂ) ∈ slitPlane := by
    have := norm_log_div_le hv' hx
    have h3 : ‖-(log (1 - v) / (x : ℂ))‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
    simpa [sub_neg_eq_add] using one_sub_mem_slitPlane_of_norm_le h3
  apply DifferentiableAt.differentiableWithinAt
  unfold H3B
  apply DifferentiableAt.mul
  · exact ((differentiableAt_const _).sub differentiableAt_id).cpow_const h1
  · apply DifferentiableAt.cpow_const (f := fun v : ℂ => 1 + log (1 - v) / (x : ℂ)) _ h2
    apply (differentiableAt_const _).add
    exact (((differentiableAt_const _).sub differentiableAt_id).clog h1).div_const _

lemma norm_H3B_le (γ δ : ℂ) {x : ℝ} (hx : 4 ≤ x) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    ‖H3B γ δ x v‖ ≤ bConst γ * bConst δ := by
  unfold H3B
  rw [norm_mul]
  have h1 := norm_one_sub_cpow_le hv γ
  have h3 : ‖-(log (1 - v) / (x : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_neg]; linarith [norm_log_div_le hv hx]
  have h2 := norm_one_sub_cpow_le h3 δ
  rw [sub_neg_eq_add] at h2
  exact mul_le_mul h1 h2 (norm_nonneg _) (bConst_nonneg γ)

/-- Uniform Taylor remainder of `H_x`. -/
lemma norm_H3B_sub_le (γ δ : ℂ) {x : ℝ} (hx : 4 ≤ x) (M : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1 / 4) :
    ‖H3B γ δ x v - ∑ k ∈ Finset.range M, c3B γ δ x k * v ^ k‖ ≤
      2 * (bConst γ * bConst δ) * 2 ^ M * ‖v‖ ^ M := by
  have h := norm_sub_taylor_le (h := H3B γ δ x) (R := 1 / 2) (B := bConst γ * bConst δ)
    (by norm_num) (differentiableOn_H3B γ δ hx)
    (fun w hw => norm_H3B_le γ δ hx (by rw [mem_sphere_zero_iff_norm] at hw; linarith)) M
    (w := v) (by linarith)
  have e : ‖v‖ / (1 / 2) = 2 * ‖v‖ := by ring
  rw [e, mul_pow] at h
  unfold c3B
  calc _ ≤ 2 * (bConst γ * bConst δ) * (2 ^ M * ‖v‖ ^ M) := h
    _ = _ := by ring

/-- Uniform bound for the coefficients `c_k(x)`. -/
lemma norm_c3B_le (γ δ : ℂ) {x : ℝ} (hx : 4 ≤ x) (k : ℕ) :
    ‖c3B γ δ x k‖ ≤ 3 * (bConst γ * bConst δ) * 2 ^ k := by
  set v : ℂ := 1 / 4
  have hv : ‖v‖ = 1 / 4 := by simp [v]
  have h1 := norm_H3B_sub_le γ δ hx k (v := v) (by rw [hv])
  have h2 := norm_H3B_sub_le γ δ hx (k + 1) (v := v) (by rw [hv])
  rw [Finset.sum_range_succ] at h2
  have hdiff : c3B γ δ x k * v ^ k =
      (H3B γ δ x v - ∑ j ∈ Finset.range k, c3B γ δ x j * v ^ j) -
      (H3B γ δ x v - (∑ j ∈ Finset.range k, c3B γ δ x j * v ^ j + c3B γ δ x k * v ^ k)) := by
    ring
  have hnorm : ‖c3B γ δ x k‖ * (1 / 4) ^ k ≤
      2 * (bConst γ * bConst δ) * 2 ^ k * (1 / 4) ^ k +
        2 * (bConst γ * bConst δ) * 2 ^ (k + 1) * (1 / 4) ^ (k + 1) := by
    have := norm_sub_le (H3B γ δ x v - ∑ j ∈ Finset.range k, c3B γ δ x j * v ^ j)
      (H3B γ δ x v - (∑ j ∈ Finset.range k, c3B γ δ x j * v ^ j + c3B γ δ x k * v ^ k))
    rw [← hdiff, norm_mul, norm_pow, hv] at this
    rw [hv] at h1 h2
    linarith
  have hB := mul_nonneg (bConst_nonneg γ) (bConst_nonneg δ)
  have h4 : (0 : ℝ) < (1 / 4) ^ k := by positivity
  have e1 : (2 : ℝ) ^ k * (1 / 4) ^ k = (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ (k + 1) * (1 / 4) ^ (k + 1) = (1 / 2) ^ k * (1 / 2) := by
    rw [← mul_pow, pow_succ]; norm_num
  have e3 : (1 / 2 : ℝ) ^ k = 2 ^ k * (1 / 4) ^ k := by rw [← mul_pow]; norm_num
  rw [mul_assoc (2 * _), mul_assoc (2 * _), e1, e2, e3] at hnorm
  have : ‖c3B γ δ x k‖ * (1 / 4) ^ k ≤ 3 * (bConst γ * bConst δ) * 2 ^ k * (1 / 4) ^ k := by
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
  exact le_of_mul_le_mul_right this h4

/-- `E_k(x) = x^k c_k(x)`. -/
lemma E3B_eq (γ δ : ℂ) {x : ℝ} (hx : 4 ≤ x) (k : ℕ) :
    E3B γ δ k (x : ℂ) = (x : ℂ) ^ k * c3B γ δ x k := by
  unfold E3B c3B
  have hU : closedBall (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds 0 (by norm_num)
  rw [← coeff_comp_mul hU (differentiableOn_H3B γ δ hx) (x : ℂ) k]
  rfl

/-! ### `logLogFactor` in the main range -/

/-- `logLogFactor(z)^δ = μ^δ w^δ e^{-δ log z}` with `w = 1 + (log(1-v) - log z)/μ`. -/
lemma logLogFactor_cpow_eq {Q : ℂ} (hQd : IsDir Q) (δ : ℂ) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hlam : 0 < Real.log n) (hmu : 0 < Real.log (Real.log n))
    (hv : ‖log (-tE Q r) / (Real.log n : ℂ)‖ ≤ 1 / 2) (hw : ‖tE Q r‖ / n ≤ 1 / 2)
    (hw1 : ‖(log (1 - log (-tE Q r) / ((Real.log n : ℝ) : ℂ)) - log (ez Q n r)) /
      ((Real.log (Real.log n) : ℝ) : ℂ)‖ ≤ 1 / 2) :
    logLogFactor (ez Q n r) ^ δ =
      ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        (1 + (log (1 - log (-tE Q r) / ((Real.log n : ℝ) : ℂ)) - log (ez Q n r)) /
          ((Real.log (Real.log n) : ℝ) : ℂ)) ^ δ * exp (-(δ * log (ez Q n r))) := by
  set z := ez Q n r with hz
  set μ : ℂ := ((Real.log (Real.log n) : ℝ) : ℂ) with hμ
  set ℓ := log (1 - log (-tE Q r) / ((Real.log n : ℝ) : ℂ)) with hℓ
  set w := 1 + (ℓ - log z) / μ with hwdef
  have hz0 : z ≠ 0 := ez_ne_zero hQd hn hr
  have hμ0 : μ ≠ 0 := ofReal_ne_zero.mpr hmu.ne'
  have hzre : 0 < z.re := by
    have h := Complex.abs_re_le_norm (tE Q r / n)
    have hn' : ‖tE Q r / (n : ℂ)‖ = ‖tE Q r‖ / n := by rw [norm_div, Complex.norm_natCast]
    rw [hz, ez, Complex.add_re, Complex.one_re]
    have := abs_le.mp (h.trans (hn' ▸ hw))
    linarith [this.1]
  have hwre : 0 < w.re := by
    have h := Complex.abs_re_le_norm ((ℓ - log z) / μ)
    rw [hwdef, Complex.add_re, Complex.one_re]
    have := abs_le.mp (h.trans hw1)
    linarith [this.1]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; simp at hwre
  have hlog := log_logFactor_ez hQd hn hr hlam hv hw
  rw [← hℓ, ← hz, ← hμ] at hlog
  have hll : logLogFactor z = μ * (w * z⁻¹) := by
    rw [logLogFactor_of_ne hz0, hlog, hwdef]
    field_simp
    ring
  have hargz := arg_lt_of_re_pos hzre
  have hargw := arg_lt_of_re_pos hwre
  have hzπ : arg z ≠ π := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at hargz; linarith [Real.pi_pos]
  have hlog1 : log (w * z⁻¹) = log w + log z⁻¹ := by
    rw [log_mul_eq_add_log_iff hw0 (inv_ne_zero hz0), arg_inv,
      ite_eq_right_iff.mpr (fun h => absurd h hzπ)]
    constructor <;> linarith [abs_lt.mp hargz, abs_lt.mp hargw]
  have hll0 : logLogFactor z ≠ 0 := by
    rw [hll]; exact mul_ne_zero hμ0 (mul_ne_zero hw0 (inv_ne_zero hz0))
  rw [cpow_def_of_ne_zero hll0, hll, hμ, log_ofReal_mul hmu (mul_ne_zero hw0 (inv_ne_zero hz0)),
    hlog1, log_inv z hzπ, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hmu.ne'),
    cpow_def_of_ne_zero hw0, ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_log hmu.le]
  congr 1
  ring

/-! ### The integrands -/

/-- `G(r) = n^α f(z)/z^{n+1}` for the function of Theorem 3B. -/
def edgeG3B (α γ δ : ℂ) (n : ℕ) (Q : ℂ) (r : ℝ) : ℂ :=
  edgeG α γ n Q r * logLogFactor (ez Q n r) ^ δ

/-- `T(r) = λ^γ μ^δ ∑_{k<M} c_k(μ) λ^{-k} h_k(t)`, `μ = log λ`. -/
def edgeT3B (α γ δ : ℂ) (M n : ℕ) (Q : ℂ) (r : ℝ) : ℂ :=
  ((Real.log n : ℝ) : ℂ) ^ γ * ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
    ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k / ((Real.log n : ℝ) : ℂ) ^ k *
      hInt α k (tE Q r)

lemma edgeT3B_eq (α γ δ : ℂ) (M n : ℕ) (Q : ℂ) (r : ℝ) :
    edgeT3B α γ δ M n Q r = (-tE Q r) ^ α * ((Real.log n : ℝ) : ℂ) ^ γ *
      ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
      (∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k *
        (log (-tE Q r) / ((Real.log n : ℝ) : ℂ)) ^ k) * exp (-tE Q r) := by
  unfold edgeT3B hInt
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

lemma norm_log_ez_le {Q : ℂ} (hQd : IsDir Q) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (hw : (1 + r) / n ≤ 1 / 2) : ‖log (ez Q n r)‖ ≤ 3 / 2 * ((1 + r) / n) := by
  have h1 := norm_tE_div_le hQd hn hr
  have := Complex.norm_log_one_add_half_le_self (z := tE Q r / n) (h1.trans hw)
  unfold ez
  linarith

/-- Lipschitz bound for `w ↦ w^δ` near `1`. -/
lemma norm_cpow_sub_cpow_le {w w₀ : ℂ} (δ : ℂ) (hw : ‖w - 1‖ ≤ 1 / 4) (hw₀ : ‖w₀ - 1‖ ≤ 1 / 4)
    (hsmall : 2 * ‖δ‖ * ‖w - w₀‖ ≤ 1) :
    ‖w ^ δ - w₀ ^ δ‖ ≤ bConst δ * (4 * ‖δ‖ * ‖w - w₀‖) := by
  have hball : ∀ ζ ∈ ball (1 : ℂ) (1 / 2), ζ ∈ slitPlane ∧ 1 / 2 ≤ ‖ζ‖ := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have h1 : ‖-(ζ - 1)‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
    refine ⟨by simpa using one_sub_mem_slitPlane_of_norm_le h1, ?_⟩
    have := norm_sub_norm_le (1 : ℂ) (1 - ζ)
    rw [norm_one, show (1 : ℂ) - (1 - ζ) = ζ by ring, ← norm_neg, neg_sub] at this
    linarith
  have hwb : w ∈ ball (1 : ℂ) (1 / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hw₀b : w₀ ∈ ball (1 : ℂ) (1 / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hlip : ‖log w - log w₀‖ ≤ 2 * ‖w - w₀‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := ball (1 : ℂ) (1 / 2))
      (fun ζ hζ => (Complex.hasDerivAt_log (hball ζ hζ).1).differentiableAt) _
      (convex_ball _ _) hw₀b hwb
    intro ζ hζ
    rw [(Complex.hasDerivAt_log (hball ζ hζ).1).deriv, norm_inv]
    have := (hball ζ hζ).2
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hw0 : w ≠ 0 := slitPlane_ne_zero (hball w hwb).1
  have hw₀0 : w₀ ≠ 0 := slitPlane_ne_zero (hball w₀ hw₀b).1
  have hsplit : w ^ δ - w₀ ^ δ = w₀ ^ δ * (exp ((log w - log w₀) * δ) - 1) := by
    rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero hw₀0, mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  have hu : ‖(log w - log w₀) * δ‖ ≤ 2 * ‖δ‖ * ‖w - w₀‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg δ]
  have he := Complex.norm_exp_sub_one_le (hu.trans hsmall)
  have hw₀δ : ‖w₀ ^ δ‖ ≤ bConst δ := by
    have := norm_one_sub_cpow_le (v := 1 - w₀) (by rw [← norm_neg, neg_sub]; linarith) δ
    simpa using this
  rw [hsplit, norm_mul]
  calc ‖w₀ ^ δ‖ * ‖exp ((log w - log w₀) * δ) - 1‖ ≤ bConst δ * (2 * (2 * ‖δ‖ * ‖w - w₀‖)) :=
        mul_le_mul hw₀δ (he.trans (by gcongr)) (norm_nonneg _) (bConst_nonneg δ)
    _ = _ := by ring

/-- **Pointwise estimate in the main range for Theorem 3B.** -/
lemma norm_edgeG3B_sub_le {Q : ℂ} (hQd : IsDir Q) (α γ δ : ℂ) (M : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 ≤ r) (hlam : 1 ≤ Real.log n) (hmu : 4 ≤ Real.log (Real.log n))
    (hw : (1 + r) / n ≤ 1 / 4) (hv : (Real.log (1 + r) + 7) / Real.log n ≤ 1 / 4)
    (hε : (‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n ≤ 1) (hδl : 2 * ‖δ‖ * ((1 + r) / n) ≤ 1) :
    ‖edgeG3B α γ δ n Q r - edgeT3B α γ δ M n Q r‖ ≤
      Real.log n ^ γ.re * Real.log (Real.log n) ^ δ.re *
        (hConst α * ((1 + r) ^ |α.re| * Real.exp (-(r / 4)))) *
        (bConst γ * bConst δ * (2 * ((‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n) +
            4 * ‖δ‖ * ((1 + r) / n)) +
          2 * (bConst γ * bConst δ) * 2 ^ M * ((Real.log (1 + r) + 7) / Real.log n) ^ M) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam0 : 0 < Real.log n := by linarith
  have hmu0 : 0 < Real.log (Real.log n) := by linarith
  set t := tE Q r with ht
  set z := ez Q n r with hz
  set L : ℂ := ((Real.log n : ℝ) : ℂ) with hL
  set μ : ℂ := ((Real.log (Real.log n) : ℝ) : ℂ) with hμ
  set v := log (-t) / L with hvdef
  have hvn : ‖v‖ ≤ (Real.log (1 + r) + 7) / Real.log n := by
    rw [hvdef, norm_div, hL, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    exact div_le_div_of_nonneg_right (norm_log_neg_tE_le hQd hr) hlam0.le
  have hv4 : ‖v‖ ≤ 1 / 4 := hvn.trans hv
  have hv2 : ‖v‖ ≤ 1 / 2 := by linarith
  have htn : ‖t‖ / n ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (norm_tE_le hQd hr) hn0.le).trans (by linarith)
  have hlz : ‖log z‖ ≤ 3 / 2 * ((1 + r) / n) := norm_log_ez_le hQd hn1 hr (by linarith)
  set ℓ := log (1 - v) with hℓ
  have hℓn : ‖ℓ‖ ≤ 3 / 2 * ‖v‖ := norm_log_one_sub_le hv2
  have hμn : ‖μ‖ = Real.log (Real.log n) := by
    rw [hμ, Complex.norm_real, Real.norm_of_nonneg hmu0.le]
  set w := 1 + (ℓ - log z) / μ with hwdef
  set w₀ := 1 + ℓ / μ with hw₀def
  have hdivμ : ∀ a : ℂ, ‖a / μ‖ ≤ ‖a‖ / 4 := by
    intro a
    rw [norm_div, hμn]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hmu
  have hw1 : ‖(ℓ - log z) / μ‖ ≤ 1 / 4 := by
    refine (hdivμ _).trans ?_
    have := norm_sub_le ℓ (log z)
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hw1' : ‖w - 1‖ ≤ 1 / 4 := by rw [hwdef]; simpa using hw1
  have hw₀1 : ‖w₀ - 1‖ ≤ 1 / 4 := by
    rw [hw₀def, add_sub_cancel_left]
    refine (hdivμ _).trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hwdiff : ‖w - w₀‖ = ‖log z‖ / Real.log (Real.log n) := by
    rw [hwdef, hw₀def, show 1 + (ℓ - log z) / μ - (1 + ℓ / μ) = -(log z / μ) by ring, norm_neg,
      norm_div, hμn]
  have hwdiff' : ‖w - w₀‖ ≤ 3 / 8 * ((1 + r) / n) := by
    rw [hwdiff, div_le_iff₀ hmu0]; nlinarith [norm_nonneg (log z)]
  -- representation of `G`
  have hrep1 := logFactor_cpow_div_pow_eq hQd γ hn hr hlam0 hv2 htn
  have hrep2 := logLogFactor_cpow_eq hQd δ hn hr hlam0 hmu0 hv2 htn
    (by rw [← hℓ, ← hz]; linarith)
  rw [← hℓ, ← hz, ← hwdef] at hrep2
  unfold edgeG3B
  rw [edgeG_eq hQd α γ hn1 hr, hrep1, hrep2, edgeT3B_eq]
  set ε := t - ((γ + δ) + (n + 1)) * log z with hεdef
  have hE : exp (-(γ + (n + 1)) * log z) * exp (-(δ * log z)) = exp (-t) * exp ε := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hεdef]; ring
  have hεn : ‖ε‖ ≤ (‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n := by
    have h := norm_delta_le (γ + δ) hn1 htn
    have h2 : ‖t‖ + ‖t‖ ^ 2 ≤ 2 * (1 + r) ^ 2 := by
      have := norm_tE_le hQd hr; nlinarith [norm_nonneg t]
    calc ‖ε‖ ≤ (‖γ + δ‖ + 2) * (‖t‖ + ‖t‖ ^ 2) / n := h
      _ ≤ _ := by gcongr
  have hexpε : ‖exp ε - 1‖ ≤ 2 * ‖ε‖ := Complex.norm_exp_sub_one_le (hεn.trans hε)
  have hu := norm_one_sub_cpow_le hv2 γ
  have hwδ : ‖w ^ δ‖ ≤ bConst δ := by
    have := norm_one_sub_cpow_le (v := 1 - w) (by rw [← norm_neg, neg_sub]; linarith) δ
    simpa using this
  have hlipδ := norm_cpow_sub_cpow_le δ hw1' hw₀1 (by
    calc 2 * ‖δ‖ * ‖w - w₀‖ ≤ 2 * ‖δ‖ * (3 / 8 * ((1 + r) / n)) := by gcongr
      _ ≤ 2 * ‖δ‖ * ((1 + r) / n) := by
          have : 0 ≤ (1 + r) / n := by positivity
          nlinarith [norm_nonneg δ]
      _ ≤ 1 := hδl)
  have hH : H3B γ δ (Real.log (Real.log n)) v = (1 - v) ^ γ * w₀ ^ δ := by
    unfold H3B; rw [hw₀def, hℓ]
  have hHS := norm_H3B_sub_le γ δ hmu M hv4
  rw [hH] at hHS
  set S := ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k * v ^ k with hS
  have halg : (-t) ^ α * (L ^ γ * (1 - v) ^ γ * exp (-(γ + (n + 1)) * log z)) *
      (μ ^ δ * w ^ δ * exp (-(δ * log z))) - (-t) ^ α * L ^ γ * μ ^ δ * S * exp (-t) =
      (-t) ^ α * L ^ γ * μ ^ δ * exp (-t) * ((1 - v) ^ γ * w ^ δ * (exp ε - 1) +
        (1 - v) ^ γ * (w ^ δ - w₀ ^ δ) + ((1 - v) ^ γ * w₀ ^ δ - S)) := by
    have : exp (-(γ + (n + 1)) * log z) * exp (-(δ * log z)) = exp (-t) * exp ε := hE
    linear_combination (-t) ^ α * L ^ γ * (1 - v) ^ γ * μ ^ δ * w ^ δ * this
  rw [halg, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 := norm_neg_tE_cpow_le hQd hr α
  have h2 : ‖L ^ γ‖ = Real.log n ^ γ.re := norm_cpow_eq_rpow_re_of_pos hlam0 γ
  have h2' : ‖μ ^ δ‖ = Real.log (Real.log n) ^ δ.re := norm_cpow_eq_rpow_re_of_pos hmu0 δ
  have h3 : ‖exp (-t)‖ = Real.exp 1 * Real.exp (-(r / 4)) := by
    rw [norm_exp_neg_tE Q hQd, ← Real.exp_add]; ring_nf
  have hB := mul_nonneg (bConst_nonneg γ) (bConst_nonneg δ)
  have h4 : ‖(1 - v) ^ γ * w ^ δ * (exp ε - 1) + (1 - v) ^ γ * (w ^ δ - w₀ ^ δ) +
      ((1 - v) ^ γ * w₀ ^ δ - S)‖ ≤
      bConst γ * bConst δ * (2 * ((‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n) +
          4 * ‖δ‖ * ((1 + r) / n)) +
        2 * (bConst γ * bConst δ) * 2 ^ M * ((Real.log (1 + r) + 7) / Real.log n) ^ M := by
    have ha : ‖(1 - v) ^ γ * w ^ δ * (exp ε - 1)‖ ≤
        bConst γ * bConst δ * (2 * ((‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n)) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hu hwδ (norm_nonneg _) (bConst_nonneg γ))
        (hexpε.trans (by gcongr)) (norm_nonneg _) hB
    have hb : ‖(1 - v) ^ γ * (w ^ δ - w₀ ^ δ)‖ ≤ bConst γ * bConst δ * (4 * ‖δ‖ * ((1 + r) / n)) := by
      rw [norm_mul]
      calc ‖(1 - v) ^ γ‖ * ‖w ^ δ - w₀ ^ δ‖ ≤ bConst γ * (bConst δ * (4 * ‖δ‖ * ‖w - w₀‖)) :=
            mul_le_mul hu hlipδ (norm_nonneg _) (bConst_nonneg γ)
        _ ≤ bConst γ * (bConst δ * (4 * ‖δ‖ * ((1 + r) / n))) := by
            gcongr
            · exact bConst_nonneg γ
            · exact bConst_nonneg δ
            · exact hwdiff'.trans (by have : 0 ≤ (1 + r) / n := by positivity
                                      linarith)
        _ = _ := by ring
    have hc : ‖(1 - v) ^ γ * w₀ ^ δ - S‖ ≤
        2 * (bConst γ * bConst δ) * 2 ^ M * ((Real.log (1 + r) + 7) / Real.log n) ^ M :=
      hHS.trans (by gcongr)
    calc _ ≤ ‖(1 - v) ^ γ * w ^ δ * (exp ε - 1)‖ + ‖(1 - v) ^ γ * (w ^ δ - w₀ ^ δ)‖ +
          ‖(1 - v) ^ γ * w₀ ^ δ - S‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ ≤ _ := by
          have := add_le_add (add_le_add ha hb) hc
          linarith
  rw [h2, h2', h3]
  calc ‖(-t) ^ α‖ * Real.log n ^ γ.re * Real.log (Real.log n) ^ δ.re *
        (Real.exp 1 * Real.exp (-(r / 4))) * ‖_‖ ≤
      (Real.exp (π * |α.im|) * 8 ^ |α.re| * (1 + r) ^ |α.re|) * Real.log n ^ γ.re *
        Real.log (Real.log n) ^ δ.re * (Real.exp 1 * Real.exp (-(r / 4))) *
        (bConst γ * bConst δ * (2 * ((‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n) +
            4 * ‖δ‖ * ((1 + r) / n)) +
          2 * (bConst γ * bConst δ) * 2 ^ M * ((Real.log (1 + r) + 7) / Real.log n) ^ M) := by
        gcongr
    _ = _ := by unfold hConst; ring

end SingularityAnalysis
