module

public import SingularityAnalysis.TaylorUniform
public import SingularityAnalysis.HankelIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 1: the numbers `λ_{k,l}` and the polynomials `e_k`

We define, literally as in the paper,
`λ_{k,l} = [v^k t^l] e^t (1 + v t)^{-1-1/v}`
(`lamGen v t = e^t (1+vt)^{-1-1/v}`, with the removable singularity at `v = 0` filled in by
`dslope`), and `e_k(α) = ∑_{l=k}^{2k} λ_{k,l} (α+1)(α+2)⋯(α+l)`.

Main facts proved here:
* `lamGen_eq`: `lamGen v t = e^t (1+vt)^{-1-1/v}` for `v ≠ 0`, `1 + vt ≠ 0`;
* `coeffV_eq_sum`: `[v^k] lamGen v t = ∑_{l=k}^{2k} λ_{k,l} t^l` for **all** `t`
  (in particular `λ_{k,l} = 0` unless `k ≤ l ≤ 2k`);
* `norm_lamGen_sub_le`: a remainder estimate for the expansion in `v`, uniform in `t`;
* `inv_Gamma_neg_add_nat`: `(-1)^l / Γ(-α-l) = (α+1)⋯(α+l) / Γ(-α)`.

**Note.** The paper writes `e_k(α) = ∑ (-1)^l λ_{k,l} (α+1)⋯(α+l)`; the factor `(-1)^l` is a
misprint (with it one gets `e_1(α) = (α+1)(α+4)/2` instead of `α(α+1)/2`), see
`README.md` and `proposition1_literal_false`.
-/

open Complex Set Filter Topology Metric
open scoped Real NNReal

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- `e^t (1 + v t)^{-1-1/v}`, analytically continued to `v = 0`. -/
def lamGen (v t : ℂ) : ℂ := exp (t - (v + 1) * dslope (fun w => log (1 + t * w)) 0 v)

/-- `λ_{k,l} = [v^k t^l] e^t (1 + v t)^{-1-1/v}`. -/
def lamCoeff (k l : ℕ) : ℂ := coeff (fun t => coeff (fun v => lamGen v t) k) l

/-- The rising factorial `(α+1)(α+2)⋯(α+l)`. -/
def risingFrom (α : ℂ) (l : ℕ) : ℂ := ∏ i ∈ Finset.range l, (α + (i + 1))

/-- `e_k(α) = ∑_{l=k}^{2k} λ_{k,l} (α+1)⋯(α+l)` (corrected sign). -/
def eCoeff (k : ℕ) (α : ℂ) : ℂ := ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * risingFrom α l

/-- The paper's literal formula (2.4), with the factor `(-1)^l`. -/
def eCoeffLit (k : ℕ) (α : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc k (2 * k), (-1) ^ l * lamCoeff k l * risingFrom α l

lemma lamGen_eq {v t : ℂ} (hv : v ≠ 0) (h : 1 + v * t ≠ 0) :
    lamGen v t = exp t * (1 + v * t) ^ (-1 - 1 / v) := by
  unfold lamGen
  rw [dslope_of_ne _ hv, slope_def_field, cpow_def_of_ne_zero h, ← Complex.exp_add]
  congr 1
  simp only [mul_zero, add_zero, log_one, sub_zero]
  rw [mul_comm t v]
  field_simp
  ring

/-- `lamGen (1/n) t = e^t (1 + t/n)^{-n-1}`. -/
lemma lamGen_inv_nat {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (h : 1 + t / n ≠ 0) :
    lamGen ((n : ℂ)⁻¹) t = exp t * ((1 + t / n) ^ (n + 1))⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h' : 1 + (n : ℂ)⁻¹ * t ≠ 0 := by rwa [inv_mul_eq_div]
  rw [lamGen_eq (inv_ne_zero hn0) h', inv_mul_eq_div, one_div, inv_inv,
    show (-1 - (n : ℂ)) = -(((n + 1 : ℕ) : ℂ)) by push_cast; ring, cpow_neg, cpow_natCast]

/-! ### The auxiliary function `A(u) = 1 - log(1+u)/u` -/

/-- `D(u) = log(1+u)/u`, continued by `1` at `0`. -/
def dFun (u : ℂ) : ℂ := dslope (fun w => log (1 + w)) 0 u

/-- `A(u) = 1 - log(1+u)/u`. -/
def aFun (u : ℂ) : ℂ := 1 - dFun u

lemma differentiableOn_log_one_add :
    DifferentiableOn ℂ (fun w : ℂ => log (1 + w)) (ball 0 1) := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hs : 1 + w ∈ slitPlane := by
    left
    have h1 := Complex.abs_re_le_norm w
    have h2 := neg_abs_le w.re
    rw [mem_ball_zero_iff] at hw
    simp only [Complex.add_re, Complex.one_re]
    linarith
  exact ((differentiableAt_const _).add differentiableAt_id).clog hs

lemma differentiableOn_dFun : DifferentiableOn ℂ dFun (ball 0 1) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr differentiableOn_log_one_add

lemma differentiableOn_aFun : DifferentiableOn ℂ aFun (ball 0 1) :=
  (differentiableOn_const 1).sub differentiableOn_dFun

lemma mul_dFun (u : ℂ) : u * dFun u = log (1 + u) := by
  have h := sub_smul_dslope (fun w => log (1 + w)) 0 u
  simp only [sub_zero, smul_eq_mul, add_zero, log_one] at h
  exact h

lemma dFun_zero : dFun 0 = 1 := by
  unfold dFun
  rw [dslope_same]
  have h : HasDerivAt (fun w : ℂ => log (1 + w)) 1 0 := by
    have h1 : HasDerivAt (fun w : ℂ => 1 + w) 1 0 := (hasDerivAt_id 0).const_add 1
    have := h1.clog (by simp)
    simpa using this
  exact h.deriv

lemma aFun_zero : aFun 0 = 0 := by simp [aFun, dFun_zero]

lemma norm_aFun_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖aFun u‖ ≤ ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [aFun_zero]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have heq : aFun u = (u - log (1 + u)) / u := by
    have := mul_dFun u
    unfold aFun
    field_simp
    rw [← this]; ring
  rw [heq, norm_div, div_le_iff₀ hun]
  have h := Complex.norm_log_one_add_sub_self_le (z := u) (by linarith)
  rw [norm_sub_rev] at h
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖u - log (1 + u)‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h
    _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖u‖ * ‖u‖ := by ring

/-- `lamGen v t = exp(t A(tv)) / (1 + tv)`. -/
lemma lamGen_eq_aFun (v t : ℂ) (h : 1 + t * v ≠ 0) :
    lamGen v t = exp (t * aFun (t * v)) * (1 + t * v)⁻¹ := by
  have hd : dslope (fun w => log (1 + t * w)) 0 v = t * dFun (t * v) := by
    have hg : DifferentiableAt ℂ (fun w : ℂ => log (1 + w)) 0 :=
      differentiableOn_log_one_add.differentiableAt (ball_mem_nhds 0 one_pos)
    have := congrFun (swap_dslope_comp_mul hg t) v
    simpa [Function.swap, dFun] using this
  have hl := mul_dFun (t * v)
  unfold lamGen
  rw [hd, show (1 + t * v)⁻¹ = exp (-log (1 + t * v)) by rw [Complex.exp_neg, exp_log h],
    ← Complex.exp_add]
  congr 1
  unfold aFun
  rw [← hl]
  ring

/-! ### Cauchy estimates for coefficients -/

lemma norm_coeff_le_of_sphere {h : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ h (closedBall 0 R)) (hB : ∀ w ∈ sphere (0 : ℂ) R, ‖h w‖ ≤ B)
    (k : ℕ) : ‖coeff h k‖ ≤ B * (R⁻¹) ^ k := by
  set R' : ℝ≥0 := ⟨R, hR.le⟩ with hR'
  have hR'0 : (0 : ℝ≥0) < R' := by rw [hR']; exact_mod_cast hR
  have hcl : DiffContOnCl ℂ h (ball (0 : ℂ) R') := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by simp [hR'] ; exact hR.ne')]
    exact hd
  have hps := hcl.hasFPowerSeriesOnBall hR'0
  set p := cauchyPowerSeries h 0 R' with hp
  rw [coeff_eq_of_hasFPowerSeriesAt hps.hasFPowerSeriesAt k,
    ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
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

/-- If `|h(v)| ≤ M |v|^{k+1}` near `0`, then `[v^j] h = 0` for `j ≤ k`. -/
lemma coeff_eq_zero_of_norm_le_pow {h : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ h (closedBall 0 ρ))
    {k : ℕ} (hb : ∀ v ∈ closedBall (0 : ℂ) ρ, ‖h v‖ ≤ M * ‖v‖ ^ (k + 1))
    {j : ℕ} (hj : j ≤ k) : coeff h j = 0 := by
  have key : ∀ s : ℝ, 0 < s → s ≤ min ρ 1 → ‖coeff h j‖ ≤ M * s := by
    intro s hs hsle
    have hsρ : s ≤ ρ := hsle.trans (min_le_left _ _)
    have hs1 : s ≤ 1 := hsle.trans (min_le_right _ _)
    have hc := norm_coeff_le_of_sphere hs (hd.mono (closedBall_subset_closedBall hsρ))
      (B := M * s ^ (k + 1)) (fun w hw => by
        have hw' : ‖w‖ = s := by rwa [mem_sphere_zero_iff_norm] at hw
        have := hb w (mem_closedBall_zero_iff.mpr (hw'.le.trans hsρ))
        rwa [hw'] at this) j
    refine hc.trans ?_
    have hpow : s ^ (k + 1) * s⁻¹ ^ j = s * s ^ (k - j) := by
      rw [inv_pow, show k + 1 = (k - j + 1) + j by omega, pow_add]
      field_simp
      ring
    calc M * s ^ (k + 1) * s⁻¹ ^ j = M * (s * s ^ (k - j)) := by rw [mul_assoc, hpow]
      _ ≤ M * (s * 1) := by
          gcongr; exact pow_le_one₀ hs.le hs1
      _ = M * s := by ring
  by_contra hne
  have hpos : 0 < ‖coeff h j‖ := norm_pos_iff.mpr hne
  set s := min (min ρ 1) (‖coeff h j‖ / (2 * (M + 1))) with hs
  have hs0 : 0 < s := lt_min (lt_min hρ one_pos) (by positivity)
  have h1 := key s hs0 (min_le_left _ _)
  have h2 : M * s ≤ M * (‖coeff h j‖ / (2 * (M + 1))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hM
  have h3 : M * (‖coeff h j‖ / (2 * (M + 1))) < ‖coeff h j‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Coefficients of monomials -/

lemma coeff_pow (j l : ℕ) : coeff (fun t : ℂ => t ^ j) l = if l = j then 1 else 0 := by
  unfold coeff
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  · simp

/-! ### `[v^k] lamGen v t` is a polynomial in `t` -/

/-- `g_p(u) = A(u)^p / (1+u)`. -/
def gFun (p : ℕ) (u : ℂ) : ℂ := aFun u ^ p * (1 + u)⁻¹

lemma differentiableOn_gFun (p : ℕ) : DifferentiableOn ℂ (gFun p) (ball 0 (1 / 2)) := by
  intro u hu
  have hu' : ‖u‖ < 1 / 2 := mem_ball_zero_iff.mp hu
  have h1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hne : 1 + u ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hu'; norm_num at hu'
  apply DifferentiableAt.differentiableWithinAt
  exact ((differentiableOn_aFun.differentiableAt (isOpen_ball.mem_nhds h1)).pow p).mul
    (((differentiableAt_const _).add differentiableAt_id).inv hne)

lemma analyticAt_gFun (p : ℕ) : AnalyticAt ℂ (gFun p) 0 :=
  (differentiableOn_gFun p).analyticAt (ball_mem_nhds 0 (by norm_num))

lemma analyticAt_gFun_comp (p : ℕ) (t : ℂ) : AnalyticAt ℂ (fun v => gFun p (t * v)) 0 :=
  (analyticAt_gFun p).comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)

/-- The `v`-coefficients of `lamGen`: the explicit polynomial form. -/
theorem coeffV_eq (k : ℕ) (t : ℂ) :
    coeff (fun v => lamGen v t) k =
      ∑ p ∈ Finset.range (k + 1), coeff (gFun p) k / p.factorial * t ^ (k + p) := by
  -- a neighbourhood where everything is defined
  set ρ : ℝ := 1 / (2 * (‖t‖ + 1) ^ 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have ht1 : ‖t‖ * ρ ≤ 1 / 2 := by
    rw [hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg t]
  have ht2 : ‖t‖ ^ 2 * ρ ≤ 1 / 2 := by
    rw [hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg t]
  have hsmall : ∀ v ∈ closedBall (0 : ℂ) ρ, ‖t * v‖ ≤ 1 / 2 ∧ ‖t * (t * v)‖ ≤ 1 / 2 := by
    intro v hv
    have hv' : ‖v‖ ≤ ρ := mem_closedBall_zero_iff.mp hv
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hv' (norm_nonneg t)).trans ht1
    · rw [norm_mul, norm_mul, ← mul_assoc, ← sq]
      exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans ht2
  have hne : ∀ v ∈ closedBall (0 : ℂ) ρ, 1 + t * v ≠ 0 := by
    intro v hv h
    have : t * v = -1 := by linear_combination h
    have h1 := (hsmall v hv).1
    rw [this, norm_neg, norm_one] at h1; norm_num at h1
  -- the function in closed form
  set Φ : ℂ → ℂ := fun v => exp (t * aFun (t * v)) * (1 + t * v)⁻¹ with hΦ
  set P : ℂ → ℂ := fun v => ∑ p ∈ Finset.range (k + 1), t ^ p / p.factorial * gFun p (t * v)
    with hP
  have hball : ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hρ0
  have hev : (fun v => lamGen v t) =ᶠ[𝓝 0] Φ := by
    filter_upwards [hball] with v hv
    exact lamGen_eq_aFun v t (hne v (ball_subset_closedBall hv))
  have hcoeffΦ : coeff (fun v => lamGen v t) k = coeff Φ k := by
    unfold coeff; rw [hev.iteratedDeriv_eq]
  -- differentiability on the closed ball
  have hmaps : ∀ v ∈ closedBall (0 : ℂ) ρ, t * v ∈ ball (0 : ℂ) (1 / 2 + 1 / 4) := by
    intro v hv
    rw [mem_ball_zero_iff]; linarith [(hsmall v hv).1]
  have hdA : ∀ v ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (fun v => aFun (t * v)) v := by
    intro v hv
    have hm : t * v ∈ ball (0 : ℂ) 1 := by
      have := hmaps v hv; rw [mem_ball_zero_iff] at this ⊢; linarith
    exact (differentiableOn_aFun.differentiableAt (isOpen_ball.mem_nhds hm)).comp v
      ((differentiableAt_id).const_mul t)
  have hdΦ : DifferentiableOn ℂ Φ (closedBall 0 ρ) := by
    intro v hv
    apply DifferentiableAt.differentiableWithinAt
    exact (((differentiableAt_const t).mul (hdA v hv)).cexp).mul
      (((differentiableAt_const _).add ((differentiableAt_id).const_mul t)).inv (hne v hv))
  have hdg : ∀ p, ∀ v ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (fun v => gFun p (t * v)) v := by
    intro p v hv
    have hm : t * v ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff]
      have := (hsmall v hv).1
      -- `‖t v‖ ≤ 1/2`; we need strict inequality: use a slightly smaller bound
      have h3 : ‖t‖ * ρ < 1 / 2 := by
        rw [hρ, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg t]
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv)
        (norm_nonneg t)) h3
    exact ((differentiableOn_gFun p).differentiableAt (isOpen_ball.mem_nhds hm)).comp v
      ((differentiableAt_id).const_mul t)
  have hdP : DifferentiableOn ℂ P (closedBall 0 ρ) := by
    intro v hv
    apply DifferentiableAt.differentiableWithinAt
    have : DifferentiableAt ℂ (fun v => ∑ p ∈ Finset.range (k + 1),
        t ^ p / p.factorial * gFun p (t * v)) v := by
      apply DifferentiableAt.fun_sum
      intro p _
      exact (differentiableAt_const _).mul (hdg p v hv)
    exact this
  -- the remainder `Φ - P` is `O(v^{k+1})`
  have hR : ∀ v ∈ closedBall (0 : ℂ) ρ, ‖Φ v - P v‖ ≤
      (2 * (((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹) * (‖t‖ ^ 2) ^ (k + 1)) *
        ‖v‖ ^ (k + 1) := by
    intro v hv
    obtain ⟨h1, h2⟩ := hsmall v hv
    set x := t * aFun (t * v) with hx
    have hxle : ‖x‖ ≤ ‖t‖ ^ 2 * ‖v‖ := by
      rw [hx, norm_mul]
      calc ‖t‖ * ‖aFun (t * v)‖ ≤ ‖t‖ * ‖t * v‖ :=
            mul_le_mul_of_nonneg_left (norm_aFun_le h1) (norm_nonneg t)
        _ = ‖t‖ ^ 2 * ‖v‖ := by rw [norm_mul]; ring
    have hx1 : ‖x‖ ≤ 1 := by
      calc ‖x‖ ≤ ‖t‖ ^ 2 * ‖v‖ := hxle
        _ = ‖t * (t * v)‖ := by rw [norm_mul, norm_mul]; ring
        _ ≤ 1 := by linarith
    have hexp := Complex.exp_bound hx1 (n := k + 1) (by omega)
    have hPv : P v = (∑ p ∈ Finset.range (k + 1), x ^ p / p.factorial) * (1 + t * v)⁻¹ := by
      simp only [hP, gFun, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [hx, mul_pow]; ring
    have hinv : ‖(1 + t * v)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have : 1 / 2 ≤ ‖1 + t * v‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(t * v))
        rw [norm_one, norm_neg, sub_neg_eq_add] at this
        linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [hΦ, hPv, ← sub_mul, norm_mul]
    have hC : 0 ≤ ((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by positivity
    calc ‖exp x - ∑ p ∈ Finset.range (k + 1), x ^ p / p.factorial‖ * ‖(1 + t * v)⁻¹‖ ≤
        (‖x‖ ^ (k + 1) * (((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹)) * 2 :=
          mul_le_mul hexp hinv (norm_nonneg _) (by positivity)
      _ ≤ ((‖t‖ ^ 2 * ‖v‖) ^ (k + 1) *
            (((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹)) * 2 := by gcongr
      _ = _ := by ring
  have hz : coeff (fun v => Φ v - P v) k = 0 :=
    coeff_eq_zero_of_norm_le_pow (h := fun v => Φ v - P v) hρ0 (by positivity) (hdΦ.sub hdP)
      hR le_rfl
  -- assemble
  have haΦ : AnalyticAt ℂ Φ 0 := hdΦ.analyticAt (closedBall_mem_nhds 0 hρ0)
  have haP : AnalyticAt ℂ P 0 := hdP.analyticAt (closedBall_mem_nhds 0 hρ0)
  have hsplit : coeff Φ k = coeff P k + coeff (fun v => Φ v - P v) k := by
    rw [coeff_sub haΦ haP]; ring
  rw [hcoeffΦ, hsplit, hz, add_zero, hP,
    coeff_sum (f := fun p v => t ^ p / p.factorial * gFun p (t * v)) _
      (fun p _ => analyticAt_const.mul (analyticAt_gFun_comp p t))]
  apply Finset.sum_congr rfl; intro p _
  rw [coeff_const_mul _ (fun v => gFun p (t * v)), coeff_comp_mul (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    (differentiableOn_gFun p) t k, pow_add]
  ring

/-- Closed form of `λ_{k,l}`. -/
theorem lamCoeff_eq (k l : ℕ) :
    lamCoeff k l = ∑ p ∈ Finset.range (k + 1),
      coeff (gFun p) k / p.factorial * (if l = k + p then 1 else 0) := by
  unfold lamCoeff
  simp_rw [coeffV_eq]
  rw [coeff_sum (f := fun p t => coeff (gFun p) k / p.factorial * t ^ (k + p)) _
    (fun p _ => analyticAt_const.mul (analyticAt_id.pow _))]
  apply Finset.sum_congr rfl; intro p _
  rw [coeff_const_mul _ (fun t => t ^ (k + p)), coeff_pow]

lemma lamCoeff_eq_zero_of_lt {k l : ℕ} (h : l < k) : lamCoeff k l = 0 := by
  rw [lamCoeff_eq]
  apply Finset.sum_eq_zero; intro p _
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), mul_zero]

lemma lamCoeff_eq_zero_of_gt {k l : ℕ} (h : 2 * k < l) : lamCoeff k l = 0 := by
  rw [lamCoeff_eq]
  apply Finset.sum_eq_zero; intro p hp
  have := Finset.mem_range.mp hp
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), mul_zero]

/-- `[v^k] lamGen v t = ∑_{l=k}^{2k} λ_{k,l} t^l` for every `t`. -/
theorem coeffV_eq_sum (k : ℕ) (t : ℂ) :
    coeff (fun v => lamGen v t) k = ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * t ^ l := by
  rw [coeffV_eq]
  simp_rw [lamCoeff_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  simp_rw [mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq' (Finset.Icc k (2 * k)) (k + p),
    if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

lemma lamCoeff_zero_zero : lamCoeff 0 0 = 1 := by
  rw [lamCoeff_eq]
  simp [gFun, aFun_zero, coeff]

lemma eCoeff_zero (α : ℂ) : eCoeff 0 α = 1 := by
  simp [eCoeff, lamCoeff_zero_zero, risingFrom]

/-- `λ_{1,1} = -1`. -/
lemma lamCoeff_one_one : lamCoeff 1 1 = -1 := by
  rw [lamCoeff_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, if_true,
    show (1 : ℕ) ≠ 1 + 1 by omega, if_false, mul_zero, mul_one]
  have hg : gFun 0 = fun u : ℂ => (1 - (-1) * u) ^ (-1 : ℂ) := by
    funext u; simp [gFun, sub_eq_add_neg, cpow_neg_one]
  rw [hg]
  have h := coeff_comp_mul (h := fun w : ℂ => (1 - w) ^ (-1 : ℂ))
    (U := ball 0 1) (ball_mem_nhds 0 one_pos) ?_ (-1) 1
  · rw [h, coeff_one_sub_cpow]; simp
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have hs : 1 - w ∈ slitPlane := by
      left
      have h1 := Complex.abs_re_le_norm w
      have h2 := le_abs_self w.re
      rw [mem_ball_zero_iff] at hw
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact ((differentiableAt_const _).sub differentiableAt_id).cpow_const hs

/-! ### Uniform remainder in `v` -/

lemma differentiableOn_lamGen (t : ℂ) :
    DifferentiableOn ℂ (fun v => lamGen v t) (ball 0 (1 / (‖t‖ + 1))) := by
  intro v hv
  have hv' : ‖v‖ < 1 / (‖t‖ + 1) := mem_ball_zero_iff.mp hv
  have htv : t * v ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖t‖ * ‖v‖ ≤ (‖t‖ + 1) * ‖v‖ := by gcongr; linarith
      _ < (‖t‖ + 1) * (1 / (‖t‖ + 1)) := by gcongr
      _ = 1 := by field_simp
  have hd : (fun v => lamGen v t) = fun v => exp (t - (v + 1) * (t * dFun (t * v))) := by
    funext v
    have hg : DifferentiableAt ℂ (fun w : ℂ => log (1 + w)) 0 :=
      differentiableOn_log_one_add.differentiableAt (ball_mem_nhds 0 one_pos)
    have := congrFun (swap_dslope_comp_mul hg t) v
    unfold lamGen
    simp only [Function.swap] at this
    rw [this]; rfl
  rw [hd]
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun v => dFun (t * v)) v :=
    (differentiableOn_dFun.differentiableAt (isOpen_ball.mem_nhds htv)).comp v
      ((differentiableAt_id).const_mul t)
  exact ((differentiableAt_const t).sub ((differentiableAt_id.add (differentiableAt_const 1)).mul
    ((differentiableAt_const t).mul h1))).cexp

/-- `|lamGen v t| ≤ 6` for `|v| ≤ 1/(4(1+|t|)²)`. -/
lemma norm_lamGen_le {v t : ℂ} (hv : ‖v‖ ≤ 1 / (4 * (1 + ‖t‖) ^ 2)) : ‖lamGen v t‖ ≤ 6 := by
  have ht0 := norm_nonneg t
  have h1 : ‖t * v‖ ≤ 1 / 4 := by
    rw [norm_mul]
    calc ‖t‖ * ‖v‖ ≤ ‖t‖ * (1 / (4 * (1 + ‖t‖) ^ 2)) := by gcongr
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 : ‖t‖ * ‖t * v‖ ≤ 1 / 4 := by
    rw [norm_mul, ← mul_assoc]
    calc ‖t‖ * ‖t‖ * ‖v‖ ≤ ‖t‖ * ‖t‖ * (1 / (4 * (1 + ‖t‖) ^ 2)) := by gcongr
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hne : 1 + t * v ≠ 0 := by
    intro h
    have : t * v = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at h1; norm_num at h1
  rw [lamGen_eq_aFun v t hne, norm_mul, norm_inv]
  have hA : ‖t * aFun (t * v)‖ ≤ 1 / 4 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_aFun_le (by linarith)) ht0).trans h2
  have he : ‖exp (t * aFun (t * v))‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have := Complex.re_le_norm (t * aFun (t * v))
    calc Real.exp (t * aFun (t * v)).re ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hinv : ‖1 + t * v‖⁻¹ ≤ 2 := by
    have : 1 / 2 ≤ ‖1 + t * v‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(t * v))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖exp (t * aFun (t * v))‖ * ‖1 + t * v‖⁻¹ ≤ 3 * 2 :=
        mul_le_mul he hinv (by positivity) (by norm_num)
    _ = 6 := by norm_num

/-- The expansion of `lamGen v t` in powers of `v`, uniformly in `t`:
`|lamGen v t - ∑_{k<m} c_k(t) v^k| ≤ 12 (4(1+|t|)² |v|)^m` for `|v| ≤ 1/(8(1+|t|)²)`. -/
theorem norm_lamGen_sub_le (t : ℂ) (m : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1 / (8 * (1 + ‖t‖) ^ 2)) :
    ‖lamGen v t - ∑ k ∈ Finset.range m, coeff (fun v => lamGen v t) k * v ^ k‖ ≤
      12 * (4 * (1 + ‖t‖) ^ 2 * ‖v‖) ^ m := by
  set R := 1 / (4 * (1 + ‖t‖) ^ 2) with hR
  have hR0 : 0 < R := by positivity
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (1 / (‖t‖ + 1)) := by
    apply closedBall_subset_ball
    rw [hR, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg t]
  have hvR : ‖v‖ ≤ R / 2 := by
    rw [hR]; convert hv using 1; field_simp; ring
  have h := norm_sub_taylor_le hR0 ((differentiableOn_lamGen t).mono hsub)
    (B := 6) (fun w hw => norm_lamGen_le (by
      rw [mem_sphere_zero_iff_norm] at hw; rw [hw])) m hvR
  refine h.trans (le_of_eq ?_)
  rw [hR, div_div_eq_mul_div, div_one]
  ring

/-! ### Gamma function identity -/

lemma inv_Gamma_neg_add_nat (α : ℂ) (l : ℕ) :
    (-1) ^ l * (Gamma (-(α + l)))⁻¹ = risingFrom α l * (Gamma (-α))⁻¹ := by
  induction l with
  | zero => simp [risingFrom]
  | succ l ih =>
    have h := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(α + (l + 1 : ℕ)))
    have he : -(α + ((l + 1 : ℕ) : ℂ)) + 1 = -(α + l) := by push_cast; ring
    rw [he] at h
    rw [h, risingFrom, Finset.prod_range_succ, ← risingFrom]
    push_cast
    linear_combination (α + ((l : ℂ) + 1)) * ih

/-! ### Monomials times the Hankel integrand -/

lemma pow_mul_hInt {t : ℂ} (ht : t ≠ 0) (α : ℂ) (l : ℕ) :
    t ^ l * hInt α 0 t = (-1) ^ l * hInt (α + l) 0 t := by
  have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
  unfold hInt
  rw [cpow_add _ _ hnt, cpow_natCast]
  have : (-1 : ℂ) ^ l * (-t) ^ l = t ^ l := by
    rw [← mul_pow]; simp
  rw [← this]
  ring

end SingularityAnalysis
