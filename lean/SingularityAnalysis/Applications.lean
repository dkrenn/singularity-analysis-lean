module

public import SingularityAnalysis.PaperForms2
public import SingularityAnalysis.EkPolynomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Section 5.1 (restricted Darboux form) and the transfer steps of Section 6

* `coeff_scale`, `transfer_bigO_scaled`: singularity at `ρ` instead of `1`
  (`[zⁿ] f(z) = ρ^{-n} [zⁿ] f(ρz)`).
* `darboux_form`: (5.1) `f(z) = h(z)(1-z)^β`, `h` analytic in `|z| < 1 + η`, has a full asymptotic
  expansion (via the Taylor expansion of `h` at `1` and (2.27c)).
* `twoRegular_coeff`, `twoRegular_isEquivalent`: the example (1.1) of 2-regular graphs.
* Transfer steps of Section 6, with the singular expansion as hypothesis:
  `height_transfer` (6.4), `kdTree_transfer` (6.5), `dag_transfer` (6.7),
  `longestCycle_transfer` (6.9).  (The 2-3 trees (6.2) are in `InfiniteTransfer.lean`.)
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Scaling -/

/-- `[zⁿ] f(z) = ρ^{-n} [zⁿ] f(ρz)`. -/
lemma coeff_scale {f : ℂ → ℂ} {ρ : ℂ} (hρ : ρ ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hd : DifferentiableOn ℂ (fun z => f (ρ * z)) U) (n : ℕ) :
    coeff f n = (ρ ^ n)⁻¹ * coeff (fun z => f (ρ * z)) n := by
  have h := coeff_comp_mul (h := fun z => f (ρ * z)) hU hd ρ⁻¹ n
  have e : (fun u => (fun z => f (ρ * z)) (ρ⁻¹ * u)) = f := by
    funext u; simp only; rw [mul_inv_cancel_left₀ hρ]
  rw [e] at h
  rw [h, inv_pow]

lemma pow_mul_coeff_scale {f : ℂ → ℂ} {ρ : ℂ} (hρ : ρ ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hd : DifferentiableOn ℂ (fun z => f (ρ * z)) U) (n : ℕ) :
    ρ ^ n * coeff f n = coeff (fun z => f (ρ * z)) n := by
  rw [coeff_scale hρ hU hd, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ), one_mul]

lemma Delta_mem_nhds_zero {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) :
    Delta φ η ∈ 𝓝 (0 : ℂ) :=
  (isOpen_Delta φ η).mem_nhds (zero_mem_Delta hφ (by linarith) hη)

/-- **Theorem 1 at a singularity `ρ`:** if `g(z) = f(ρz)` satisfies the hypotheses of
Theorem 1, then `ρⁿ fₙ = O(n^{-α-1})`. -/
theorem transfer_bigO_scaled {f : ℂ → ℂ} {ρ : ℂ} (hρ : ρ ≠ 0) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ (fun z => f (ρ * z)) (Delta φ η))
    (hO : (fun z => f (ρ * z)) =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => ρ ^ n * coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  have h := transfer_bigO hφ hφ' hη hf hO
  refine h.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  exact (pow_mul_coeff_scale hρ (Delta_mem_nhds_zero hφ hφ' hη) hf n).symm

/-! ### Taylor expansion with `dslope` remainder, any order -/

lemma taylor_iterate_dslope' (g : ℂ → ℂ) (J : ℕ) (s : ℂ) :
    g s = ∑ j ∈ Finset.range J, (Function.swap dslope 0)^[j] g 0 * s ^ j +
      s ^ J * (Function.swap dslope 0)^[J] g s := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h := sub_smul_dslope ((Function.swap dslope 0)^[J] g) 0 s
    simp only [sub_zero, smul_eq_mul] at h
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    have e : Function.swap dslope 0 ((Function.swap dslope 0)^[J] g) =
        dslope ((Function.swap dslope 0)^[J] g) 0 := rfl
    rw [e, ih]
    have h' : (Function.swap dslope 0)^[J] g s =
        (Function.swap dslope 0)^[J] g 0 + s * dslope ((Function.swap dslope 0)^[J] g) 0 s := by
      rw [h]; ring
    rw [h']; ring

/-! ### The restricted Darboux form (5.1) -/

/-- **(5.1): `f(z) = h(z)(1-z)^β` with `h` analytic in `|z| < 1 + η`.**  With
`c_j = [s^j] h(1-s)` (the Taylor coefficients of `h` at `1` in powers of `1-z`), for every `J`,
`fₙ = ∑_{j<J} ∑_{k<J-j} c_j e_k(β+j)/Γ(-β-j) n^{-β-j-k-1} + O(n^{-Re β - J - 1})`. -/
theorem darboux_form {h : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hh : DifferentiableOn ℂ h (ball 0 (1 + η))) (β : ℂ) (J : ℕ) :
    (fun n : ℕ => coeff (fun z => h z * (1 - z) ^ β) n -
        ∑ j : Fin J, ∑ k ∈ Finset.range (J - j),
          coeff (fun s => h (1 - s)) j * eCoeff k (β + (j : ℕ)) / Gamma (-(β + (j : ℕ))) *
            (n : ℂ) ^ (-(β + (j : ℕ)) - k - 1)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(β.re + J) - 1)) := by
  set φ : ℝ := π / 4 with hφdef
  have hφ : 0 < φ := by positivity
  have hφ' : φ < π / 2 := by linarith [Real.pi_pos]
  set H : ℂ → ℂ := fun s => h (1 - s) with hH
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (1 + η) := by
    rw [mem_ball_zero_iff, norm_one]; linarith
  have hHa : AnalyticAt ℂ H 0 := by
    have ha : AnalyticAt ℂ h 1 := hh.analyticAt (isOpen_ball.mem_nhds h1)
    exact ha.comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)
  set T := (Function.swap dslope 0)^[J] H with hT
  have hTa : AnalyticAt ℂ T 0 := analyticAt_iterate_dslope hHa J
  -- differentiability on `Δ`
  have hΔball : Delta φ η ⊆ ball (0 : ℂ) (1 + η) := fun z hz => mem_ball_zero_iff.mpr hz.1
  have hf : DifferentiableOn ℂ (fun z => h z * (1 - z) ^ β) (Delta φ η) :=
    (hh.mono hΔball).mul (differentiableOn_one_sub_cpow hφ (by linarith) β)
  -- the hypothesis of `corollary3_expansion`
  have hO : (fun z => h z * (1 - z) ^ β -
      ∑ j : Fin J, coeff H j * (1 - z) ^ (β + (j : ℕ))) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ (β.re + J)) := by
    -- `T` is bounded near `0`
    have hTb : ∀ᶠ s in 𝓝 (0 : ℂ), ‖T s‖ ≤ ‖T 0‖ + 1 := by
      have := hTa.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖T 0‖))
      filter_upwards [this] with s hs using hs.le
    have hlim : Tendsto (fun z : ℂ => 1 - z) (𝓝[Delta φ η] 1) (𝓝 0) := by
      have : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    refine IsBigO.of_bound (Real.exp (π * |β.im|) * (‖T 0‖ + 1)) ?_
    filter_upwards [hlim.eventually hTb, eventually_mem_nhdsWithin] with z hz hzΔ
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (ne_one_of_mem_Delta hzΔ).symm
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
    have htay := taylor_iterate_dslope' H J (1 - z)
    simp only [hH, sub_sub_cancel] at htay
    have hsum : ∑ j : Fin J, coeff H j * (1 - z) ^ (β + (j : ℕ)) =
        (1 - z) ^ β * ∑ j ∈ Finset.range J, (Function.swap dslope 0)^[j] H 0 * (1 - z) ^ j := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro j _
      rw [coeff_eq_iterate_dslope hHa, Complex.cpow_add _ _ hz1, Complex.cpow_natCast]; ring
    have e : h z * (1 - z) ^ β - ∑ j : Fin J, coeff H j * (1 - z) ^ (β + (j : ℕ)) =
        (1 - z) ^ β * ((1 - z) ^ J * T (1 - z)) := by
      rw [hsum]
      conv_lhs => rw [htay]
      ring
    rw [e, norm_mul, norm_mul, norm_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_add hpos, Real.rpow_natCast]
    calc ‖(1 - z) ^ β‖ * (‖1 - z‖ ^ J * ‖T (1 - z)‖)
        ≤ (Real.exp (π * |β.im|) * ‖1 - z‖ ^ β.re) * (‖1 - z‖ ^ J * (‖T 0‖ + 1)) :=
          mul_le_mul (norm_one_sub_cpow_le_exp β z)
            (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hC := corollary3_expansion (fun j : Fin J => coeff H j) (fun j : Fin J => β + (j : ℕ))
    hφ hφ' hη hf hO
  refine hC.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  simp only
  congr 1
  apply Finset.sum_congr rfl; intro j _
  have hceil : ⌈β.re + J - (β + ((j : ℕ) : ℂ)).re⌉₊ = J - j := by
    have hj := j.isLt
    rw [show β.re + J - (β + ((j : ℕ) : ℂ)).re = ((J - j : ℕ) : ℝ) by
      simp only [Complex.add_re, Complex.natCast_re]; push_cast [hj.le]; ring]
    exact Nat.ceil_natCast _
  rw [hceil]

/-! ### Example (1.1): 2-regular graphs -/

/-- The EGF of 2-regular graphs, `e^{-z/2 - z²/4} / √(1-z)`. -/
def twoRegular (z : ℂ) : ℂ := exp (-z / 2 - z ^ 2 / 4) * (1 - z) ^ (-(1 / 2 : ℂ))

lemma Gamma_neg_one_half : Gamma (-(1 / 2 : ℂ)) = -2 * Gamma (1 / 2) := by
  have h := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at h
  rw [h]; ring

/-- **(1.1b):** `fₙ = e^{-3/4} (n^{-1/2} - (5/8) n^{-3/2}) / √π + O(n^{-5/2})`. -/
theorem twoRegular_coeff :
    (fun n : ℕ => coeff twoRegular n - exp (-3 / 4) *
        ((n : ℂ) ^ (-(1 / 2 : ℂ)) - 5 / 8 * (n : ℂ) ^ (-(3 / 2 : ℂ))) / Gamma (1 / 2))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  set h : ℂ → ℂ := fun z => exp (-z / 2 - z ^ 2 / 4) with hh
  have hd : DifferentiableOn ℂ h (ball 0 (1 + 1)) := by
    intro z _
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  have hD := darboux_form (h := h) one_pos hd (-(1 / 2 : ℂ)) 2
  have e1 : (fun z => h z * (1 - z) ^ (-(1 / 2 : ℂ))) = twoRegular := rfl
  rw [e1] at hD
  -- the Taylor coefficients of `h` at `1`
  set H : ℂ → ℂ := fun s => h (1 - s) with hH
  have hc0 : coeff H 0 = exp (-3 / 4) := by
    rw [coeff_zero_eq]; simp only [hH, hh]; norm_num
  have hderiv : HasDerivAt H (exp (-3 / 4)) 0 := by
    have hH' : H = fun s : ℂ => exp (-3 / 4 + s - s ^ 2 / 4) := by
      funext s; simp only [hH, hh]; congr 1; ring
    have hg : HasDerivAt (fun s : ℂ => -3 / 4 + s - s ^ 2 / 4) 1 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_add (-3 / 4)).sub ((hasDerivAt_pow 2 (0 : ℂ)).div_const 4)
      convert this using 1
      · rfl
      · norm_num
    rw [hH']
    have := hg.cexp
    simpa using this
  have hc1 : coeff H 1 = exp (-3 / 4) := by
    simp only [coeff, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hderiv.deriv
  have hG : Gamma (-(-(1 / 2 : ℂ) + ((1 : ℕ) : ℂ))) = -2 * Gamma (1 / 2) := by
    rw [show -(-(1 / 2 : ℂ) + ((1 : ℕ) : ℂ)) = -(1 / 2) by push_cast; ring, Gamma_neg_one_half]
  have hΓ : Gamma (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.Gamma_one_half_eq]
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (by exact_mod_cast Real.pi_ne_zero)
  have hre : -((-(1 / 2 : ℂ)).re + ((2 : ℕ) : ℝ)) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [hre] at hD
  refine hD.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  congr 1
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
    show (2 : ℕ) - 1 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc0, hc1, eCoeff_one, hG]
  simp only [eCoeff_zero]
  have hx1 : (n : ℂ) ^ (-(-(1 / 2 : ℂ) + ((0 : ℕ) : ℂ)) - ((0 : ℕ) : ℂ) - 1) =
      (n : ℂ) ^ (-(1 / 2 : ℂ)) := by congr 1; push_cast; ring
  have hx2 : (n : ℂ) ^ (-(-(1 / 2 : ℂ) + ((0 : ℕ) : ℂ)) - ((1 : ℕ) : ℂ) - 1) =
      (n : ℂ) ^ (-(3 / 2 : ℂ)) := by congr 1; push_cast; ring
  have hx3 : (n : ℂ) ^ (-(-(1 / 2 : ℂ) + ((1 : ℕ) : ℂ)) - ((0 : ℕ) : ℂ) - 1) =
      (n : ℂ) ^ (-(3 / 2 : ℂ)) := by congr 1; push_cast; ring
  rw [hx1, hx2, hx3]
  have hg1 : -(-(1 / 2 : ℂ) + ((0 : ℕ) : ℂ)) = 1 / 2 := by push_cast; ring
  rw [hg1]
  push_cast
  field_simp
  ring

/-- **(1.1b), leading term:** `fₙ ∼ e^{-3/4} / √(π n)`. -/
theorem twoRegular_isEquivalent :
    (fun n : ℕ => coeff twoRegular n) ~[atTop]
      (fun n : ℕ => exp (-3 / 4) * (n : ℂ) ^ (-(1 / 2 : ℂ)) / Gamma (1 / 2)) := by
  have hΓ : Gamma (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.Gamma_one_half_eq]
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (by exact_mod_cast Real.pi_ne_zero)
  set M : ℕ → ℂ := fun n => exp (-3 / 4) * (n : ℂ) ^ (-(1 / 2 : ℂ)) / Gamma (1 / 2) with hM
  -- `|M n| = c n^{-1/2}`
  have hMn : ∀ n : ℕ, 1 ≤ n → ‖M n‖ = ‖exp (-3 / 4 : ℂ) / Gamma (1 / 2)‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    rw [hM]; simp only
    rw [norm_div, norm_mul, norm_natCast_cpow_of_pos (by omega), norm_div]
    simp; ring
  have hk : 0 < ‖exp (-3 / 4 : ℂ) / Gamma (1 / 2)‖ :=
    norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) hΓ)
  -- the second term and the error are `o(M)`
  have h1 := twoRegular_coeff
  have hsmall : (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) =o[atTop] M := by
    refine IsLittleO.of_bound fun e he => ?_
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < e * ‖exp (-3 / 4 : ℂ) / Gamma (1 / 2)‖
      by positivity)), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [hMn n hn1, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
      show -(5 / 2 : ℝ) = -(2 : ℝ) + -(1 / 2) by norm_num, Real.rpow_add hn0]
    calc (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        e * ‖exp (-3 / 4 : ℂ) / Gamma (1 / 2)‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg hn0.le _)
      _ = _ := by ring
  have h2 : (fun n : ℕ => exp (-3 / 4) * (5 / 8 * (n : ℂ) ^ (-(3 / 2 : ℂ))) / Gamma (1 / 2))
      =o[atTop] M := by
    refine IsLittleO.of_bound fun e he => ?_
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < e * (8 / 5) by positivity)),
      eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [hMn n hn1, norm_div, norm_mul, norm_mul, norm_natCast_cpow_of_pos (by omega)]
    have : ((-(3 / 2 : ℂ)).re) = -(1 : ℝ) + -(1 / 2) := by norm_num
    rw [this, Real.rpow_add hn0, norm_div]
    have hn58 : ‖(5 : ℂ)‖ / ‖(8 : ℂ)‖ = 5 / 8 := by norm_num
    rw [hn58]
    have hp := Real.rpow_nonneg hn0.le (-(1 / 2 : ℝ))
    have hq : 0 ≤ ‖exp (-3 / 4 : ℂ)‖ / ‖Gamma (1 / 2 : ℂ)‖ := by positivity
    calc ‖exp (-3 / 4 : ℂ)‖ * (5 / 8 * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) /
          ‖Gamma (1 / 2 : ℂ)‖ =
        5 / 8 * (n : ℝ) ^ (-(1 : ℝ)) * (‖exp (-3 / 4 : ℂ)‖ / ‖Gamma (1 / 2 : ℂ)‖ *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 5 / 8 * (e * (8 / 5)) * (‖exp (-3 / 4 : ℂ)‖ / ‖Gamma (1 / 2 : ℂ)‖ *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = _ := by rw [norm_div]; ring
  have hdiff : (fun n : ℕ => coeff twoRegular n - M n) =o[atTop] M := by
    have := (h1.trans_isLittleO hsmall).sub h2
    refine this.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    simp only [hM]; ring
  exact hdiff

/-! ### Transfer steps of Section 6 -/

lemma coeff_neg_log_one_sub {n : ℕ} (hn : 1 ≤ n) :
    coeff (fun z : ℂ => -log (1 - z)) n = 1 / n := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => log (1 + w)) (ball 0 1) := fun w hw =>
    (((differentiableAt_const _).add differentiableAt_id).clog
      (one_add_mem_slitPlane (mem_ball_zero_iff.mp hw))).differentiableWithinAt
  have h := coeff_comp_mul (ball_mem_nhds 0 one_pos) hd (-1) n
  have e : (fun z : ℂ => -log (1 - z)) =
      fun z => (-1) * (fun u => (fun w : ℂ => log (1 + w)) ((-1) * u)) z := by
    funext z
    show -log (1 - z) = -1 * log (1 + -1 * z)
    rw [show (1 : ℂ) + -1 * z = 1 - z by ring]; ring
  rw [e, coeff_const_mul, h, coeff_log_one_add]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsq : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination hsq

lemma analyticAt_neg_log_one_sub : AnalyticAt ℂ (fun z : ℂ => -log (1 - z)) 0 :=
  analyticAt_ell.neg

lemma differentiableOn_neg_log_one_sub_Delta {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π) :
    DifferentiableOn ℂ (fun z : ℂ => -log (1 - z)) (Delta φ η) := fun z hz =>
  (((differentiableAt_const _).sub differentiableAt_id).clog
    (one_sub_mem_slitPlane_of_mem_Delta hφ hφ' hz)).neg.differentiableWithinAt

/-- **(6.4) Height of binary trees, transfer step.**  If (with `w = 4z`)
`f(w/4) = c log(1/(1-w)) + c₀ + O(|1-w|^a)` in a `Δ`-domain, then
`4^{-n} fₙ = c/n + O(n^{-a-1})`.  (The paper has `a = 1/4 + ε` in (6.4a) but
`O(n^{-5/4+ε})` in (6.4b); the latter corresponds to `a = 1/4 - ε`.) -/
theorem height_transfer {f : ℂ → ℂ} {c c0 : ℂ} {φ η a : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ (fun z => f ((1 / 4 : ℂ) * z)) (Delta φ η))
    (hO : (fun z => f ((1 / 4 : ℂ) * z) - c * -log (1 - z) - c0) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ a)) :
    (fun n : ℕ => (1 / 4 : ℂ) ^ n * coeff f n - c / n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-a - 1)) := by
  set g : ℂ → ℂ := fun z => f ((1 / 4 : ℂ) * z) with hg
  have hΔ := Delta_mem_nhds_zero hφ hφ' hη
  have hga : AnalyticAt ℂ g 0 := hf.analyticAt hΔ
  have hR : DifferentiableOn ℂ (fun z => g z - c * -log (1 - z) - c0) (Delta φ η) :=
    (hf.sub ((differentiableOn_neg_log_one_sub_Delta hφ (by linarith)).const_mul c)).sub
      (differentiableOn_const _)
  have hT := transfer_bigO hφ hφ' hη hR hO
  refine hT.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcl : AnalyticAt ℂ (fun z : ℂ => c * -log (1 - z)) 0 :=
    analyticAt_const.mul analyticAt_neg_log_one_sub
  rw [coeff_sub (f := fun z => g z - c * -log (1 - z)) (hga.sub hcl) analyticAt_const,
    coeff_sub (f := g) hga hcl, coeff_const_mul, coeff_neg_log_one_sub hn, coeff_const_fun,
    if_neg (by omega), pow_mul_coeff_scale (by norm_num) hΔ hf]
  ring

/-- **(6.5) k-d trees, transfer step.**  If `f(z) = c(1-z)^{-β} + O(|1-z|^{-2})` in `Δ` with
`β < 3` (in the paper `2 < β < 3`), then `fₙ = c n^{β-1}/Γ(β) + O(n)`. -/
theorem kdTree_transfer {f : ℂ → ℂ} {c : ℂ} {φ η β : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hβ : β < 3) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - c * (1 - z) ^ (-(β : ℂ))) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ (-2 : ℝ))) :
    (fun n : ℕ => coeff f n - c * (n : ℂ) ^ ((β : ℂ) - 1) / Gamma β) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have hΔ := Delta_mem_nhds_zero hφ hφ' hη
  have hR : DifferentiableOn ℂ (fun z => f z - c * (1 - z) ^ (-(β : ℂ))) (Delta φ η) :=
    hf.sub ((differentiableOn_one_sub_cpow hφ (by linarith) _).const_mul c)
  have hT := transfer_bigO hφ hφ' hη hR hO
  have hP := (proposition1 (-(β : ℂ)) 1).const_mul_left c
  have hexp : (fun n : ℕ => (n : ℝ) ^ (-(-(β : ℂ)).re - 1 - (1 : ℕ))) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (by linarith),
      one_mul]
    calc (n : ℝ) ^ (-(-(β : ℂ)).re - 1 - (1 : ℕ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by simp; linarith)
      _ = n := Real.rpow_one _
  have hT' : (fun n : ℕ => coeff (fun z => f z - c * (1 - z) ^ (-(β : ℂ))) n) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    refine hT.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (by linarith),
      one_mul, show (-(-2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
  refine (hT'.add (hP.trans hexp)).congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  simp only
  rw [coeff_sub (f := f) (g := fun z => c * (1 - z) ^ (-(β : ℂ))) (hf.analyticAt hΔ)
    (by exact analyticAt_const.mul (analyticAt_one_sub_cpow _)), coeff_const_mul]
  simp only [Finset.sum_range_one, eCoeff_zero, pow_zero, div_one, mul_one, neg_neg]
  ring

/-- **(6.9) Longest cycle in permutations, transfer step.**  If
`f(z) = G (1-z)^{-2} + o(|1-z|^{-2})` in `Δ`, then `fₙ = G n + o(n)`. -/
theorem longestCycle_transfer {f : ℂ → ℂ} {G : ℂ} {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : (fun z => f z - G * (1 - z) ^ (-2 : ℂ)) =o[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ (-2 : ℝ))) :
    (fun n : ℕ => coeff f n - G * n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have h := transfer_sim_littleO hφ hφ' hη hf G (α := -2) (by simpa using ho)
  have e1 : ((-(-2 : ℝ) - 1 : ℝ) : ℂ) = 1 := by norm_num
  have e2 : Gamma (-((-2 : ℝ) : ℂ)) = 1 := by
    rw [show -((-2 : ℝ) : ℂ) = 1 + 1 by push_cast; ring, Complex.Gamma_add_one _ one_ne_zero,
      Complex.Gamma_one, mul_one]
  rw [e1, e2] at h
  simp only [Complex.cpow_one, div_one] at h
  refine h.congr' EventuallyEq.rfl (Eventually.of_forall fun n => ?_)
  simp only; norm_num

/-- **(6.7) Common subexpressions (dags), transfer step.**  With `L = log(1/(1-w))` and
`w = 4z`: if `f(w/4) = (1-w)^{-1/2} L^{-1/2} (c + r(w))` with `r(w) = O(1/|L|)` in `Δ`, then
`4^{-n} fₙ = n^{-1/2} (log n)^{-1/2} (c/Γ(1/2) + O(1/log n))`, i.e.
`4^{-n} fₙ = c/√(π n log n) [1 + O(1/log n)]` for `c ≠ 0`. -/
theorem dag_transfer {f : ℂ → ℂ} {c : ℂ} {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ (fun z => f ((1 / 4 : ℂ) * z)) (Delta φ η))
    (r : ℂ → ℂ) (hr : r =O[𝓝[Delta φ η] 1] (fun z => ‖-log (1 - z)‖ ^ (-(1 : ℝ))))
    (hfr : ∀ᶠ z in 𝓝[Delta φ η] 1, f ((1 / 4 : ℂ) * z) =
      (1 - z) ^ (-(1 / 2 : ℂ)) * (-log (1 - z)) ^ (-(1 / 2 : ℂ)) * (c + r z)) :
    ∃ h : ℕ → ℂ, h =O[atTop] (fun n : ℕ => Real.log n ^ (-(1 : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop, (1 / 4 : ℂ) ^ n * coeff f n =
        (n : ℂ) ^ (-(1 / 2 : ℂ)) * ((Real.log n : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
          (c / Gamma (1 / 2) + h n) := by
  have hΔ := Delta_mem_nhds_zero hφ hφ' hη
  obtain ⟨h, hh, hev⟩ := corollary5_paperForm (m := 1) (α := -(1 / 2 : ℂ)) (γ := -(1 / 2 : ℂ))
    (fun _ => c) hφ hφ' hη hf r (by simpa using hr) (by
      filter_upwards [hfr] with z hz
      rw [hz]; simp)
  refine ⟨h, by simpa using hh, ?_⟩
  filter_upwards [hev] with n hn
  rw [pow_mul_coeff_scale (by norm_num) hΔ hf, hn]
  simp only [Finset.sum_range_one, zero_add, Nat.sub_self,
    pow_zero, mul_one, cchoose, Finset.prod_range_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, CharP.cast_eq_zero, sub_zero, gammaDerivCoeff_zero, neg_neg]
  congr 2 <;> first | (congr 1; ring) | (rw [div_eq_mul_inv]; done) | ring | rfl

end SingularityAnalysis
