module

public import SingularityAnalysis.Proposition1
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The explicit coefficients `e₁, e₂, e₃` of (2.2)

We compute `λ_{k,l}` for `k ≤ 3` from the closed form `lamCoeff_eq`
(`λ_{k,l} = [u^k] A(u)^{l-k} (1+u)^{-1} / (l-k)!`, `A(u) = 1 - log(1+u)/u`), using a Cauchy
product formula for `coeff` (proved via `dslope`).  This gives (2.2):
`e₁ = α(α+1)/2`, `e₂ = α(α+1)(α+2)(3α+1)/24`, `e₃ = α²(α+1)²(α+2)(α+3)/48`.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Cauchy product for `coeff` -/

lemma coeff_zero_eq (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]

lemma analyticAt_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

lemma coeff_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (dslope f 0) n = coeff f (n + 1) := by
  rw [coeff_eq_iterate_dslope (analyticAt_dslope hf), coeff_eq_iterate_dslope hf,
    Function.iterate_succ_apply]

lemma dslope_mul_eq {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) :
    dslope (fun u => f u * g u) 0 = fun u => dslope f 0 u * g u + f 0 * dslope g 0 u := by
  funext u
  rcases eq_or_ne u 0 with rfl | hu
  · rw [dslope_same, dslope_same, dslope_same, deriv_fun_mul hf hg]
  · rw [dslope_of_ne _ hu, dslope_of_ne _ hu, dslope_of_ne _ hu]
    simp only [slope_def_field, sub_zero]
    field_simp
    ring

/-- Cauchy product: `[uⁿ](f g) = ∑_{i ≤ n} [uⁱ]f · [u^{n-i}]g`. -/
theorem coeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun u => f u * g u) n =
      ∑ i ∈ Finset.range (n + 1), coeff f i * coeff g (n - i) := by
  induction n generalizing f with
  | zero => simp [coeff_zero_eq]
  | succ n ih =>
    have hfg : AnalyticAt ℂ (fun u => f u * g u) 0 := hf.mul hg
    rw [← coeff_dslope hfg, dslope_mul_eq hf.differentiableAt hg.differentiableAt]
    have h1 : AnalyticAt ℂ (fun u => dslope f 0 u * g u) 0 := by
      exact (analyticAt_dslope hf).mul hg
    have h2 : AnalyticAt ℂ (fun u => f 0 * dslope g 0 u) 0 := by
      exact analyticAt_const.mul (analyticAt_dslope hg)
    rw [coeff_add (f := fun u => dslope f 0 u * g u) (g := fun u => f 0 * dslope g 0 u) h1 h2,
      ih (analyticAt_dslope hf), coeff_const_mul, coeff_dslope hg, Finset.sum_range_succ' _ (n + 1)]
    simp only [coeff_dslope hf, coeff_zero_eq, Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    have := Finset.mem_range.mp hi
    omega

/-! ### The building blocks -/

lemma coeff_const_fun (c : ℂ) (n : ℕ) :
    coeff (fun _ : ℂ => c) n = if n = 0 then c else 0 := by
  rcases n with _ | n
  · simp [coeff]
  · simp [coeff, iteratedDeriv_const]

lemma coeff_log_one_add (n : ℕ) :
    coeff (fun w : ℂ => log (1 + w)) n = -(-1 : ℂ) ^ n / n := by
  rw [coeff_eq_of_hasFPowerSeriesAt hasFPowerSeriesAt_clog_one_add,
    FormalMultilinearSeries.coeff_ofScalars]

lemma analyticAt_log_one_add : AnalyticAt ℂ (fun w : ℂ => log (1 + w)) 0 :=
  ⟨_, hasFPowerSeriesAt_clog_one_add⟩

lemma coeff_dFun (j : ℕ) : coeff dFun j = (-1 : ℂ) ^ j / (j + 1) := by
  unfold dFun
  rw [coeff_dslope analyticAt_log_one_add, coeff_log_one_add]
  push_cast; ring

lemma analyticAt_dFun : AnalyticAt ℂ dFun 0 := analyticAt_dslope analyticAt_log_one_add

lemma analyticAt_aFun : AnalyticAt ℂ aFun 0 := analyticAt_const.sub analyticAt_dFun

lemma coeff_aFun (j : ℕ) :
    coeff aFun j = if j = 0 then 0 else -(-1 : ℂ) ^ j / (j + 1) := by
  have : aFun = fun u => (fun _ : ℂ => (1 : ℂ)) u - dFun u := rfl
  rw [this, coeff_sub analyticAt_const analyticAt_dFun, coeff_const_fun, coeff_dFun]
  split_ifs with h
  · subst h; norm_num
  · ring

lemma analyticAt_inv_one_add : AnalyticAt ℂ (fun u : ℂ => (1 + u)⁻¹) 0 :=
  (analyticAt_const.add analyticAt_id).inv (by norm_num)

lemma coeff_inv_one_add (j : ℕ) : coeff (fun u : ℂ => (1 + u)⁻¹) j = (-1 : ℂ) ^ j := by
  have hg : (fun u : ℂ => (1 + u)⁻¹) = fun u => (fun w : ℂ => (1 - w) ^ (-1 : ℂ)) ((-1) * u) := by
    funext u; simp [sub_eq_add_neg, cpow_neg_one]
  rw [hg]
  have h := coeff_comp_mul (h := fun w : ℂ => (1 - w) ^ (-1 : ℂ))
    (U := ball 0 1) (ball_mem_nhds 0 one_pos) ?_ (-1) j
  · rw [h, coeff_one_sub_cpow]
    have : ∏ i ∈ Finset.range j, ((i : ℂ) - -1) = j.factorial := by
      rw [← Finset.prod_range_add_one_eq_factorial]; push_cast
      apply Finset.prod_congr rfl; intro i _; ring
    rw [this, div_self (by exact_mod_cast j.factorial_ne_zero), mul_one]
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

/-! ### `[u^k] gFun p` for `p ≤ k ≤ 3` -/

lemma gFun_zero_eq : gFun 0 = fun u => (1 + u)⁻¹ := by funext u; simp [gFun]
lemma gFun_one_eq : gFun 1 = fun u => aFun u * (1 + u)⁻¹ := by funext u; simp [gFun]
lemma gFun_two_eq : gFun 2 = fun u => (fun v => aFun v * aFun v) u * (1 + u)⁻¹ := by
  funext u; simp [gFun, sq]
lemma gFun_three_eq :
    gFun 3 = fun u => (fun v => (fun w => aFun w * aFun w) v * aFun v) u * (1 + u)⁻¹ := by
  funext u; simp [gFun, pow_succ]

lemma coeff_aa (n : ℕ) : coeff (fun v => aFun v * aFun v) n =
    ∑ i ∈ Finset.range (n + 1), coeff aFun i * coeff aFun (n - i) :=
  coeff_mul analyticAt_aFun analyticAt_aFun n

lemma coeff_aaa (n : ℕ) : coeff (fun v => (fun w => aFun w * aFun w) v * aFun v) n =
    ∑ i ∈ Finset.range (n + 1), coeff (fun v => aFun v * aFun v) i * coeff aFun (n - i) :=
  coeff_mul (f := fun v => aFun v * aFun v) (by exact analyticAt_aFun.mul analyticAt_aFun)
    analyticAt_aFun n

lemma coeff_g0 (k : ℕ) : coeff (gFun 0) k = (-1 : ℂ) ^ k := by
  rw [gFun_zero_eq, coeff_inv_one_add]

lemma coeff_g1 (k : ℕ) : coeff (gFun 1) k =
    ∑ i ∈ Finset.range (k + 1), coeff aFun i * (-1 : ℂ) ^ (k - i) := by
  rw [gFun_one_eq, coeff_mul analyticAt_aFun analyticAt_inv_one_add]
  simp_rw [coeff_inv_one_add]

lemma coeff_g2 (k : ℕ) : coeff (gFun 2) k =
    ∑ i ∈ Finset.range (k + 1), coeff (fun v => aFun v * aFun v) i * (-1 : ℂ) ^ (k - i) := by
  rw [gFun_two_eq, coeff_mul (f := fun v => aFun v * aFun v) (g := fun u => (1 + u)⁻¹)
    (by exact analyticAt_aFun.mul analyticAt_aFun) analyticAt_inv_one_add]
  simp_rw [coeff_inv_one_add]

lemma coeff_g3 (k : ℕ) : coeff (gFun 3) k =
    ∑ i ∈ Finset.range (k + 1),
      coeff (fun v => (fun w => aFun w * aFun w) v * aFun v) i * (-1 : ℂ) ^ (k - i) := by
  rw [gFun_three_eq, coeff_mul (f := fun v => (fun w => aFun w * aFun w) v * aFun v)
    (g := fun u => (1 + u)⁻¹)
    (by exact (analyticAt_aFun.mul analyticAt_aFun).mul analyticAt_aFun) analyticAt_inv_one_add]
  simp_rw [coeff_inv_one_add]

/-! ### The numbers `λ_{k,l}` for `k ≤ 3` -/

lemma lamCoeff_of_le {k l : ℕ} (h1 : k ≤ l) (h2 : l ≤ 2 * k) :
    lamCoeff k l = coeff (gFun (l - k)) k / (l - k).factorial := by
  rw [lamCoeff_eq, Finset.sum_eq_single (l - k)]
  · rw [if_pos (by omega), mul_one]
  · intro p _ hp; rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma lamCoeff_one_two : lamCoeff 1 2 = 1 / 2 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g1]
  simp [Finset.sum_range_succ, coeff_aFun]; norm_num

lemma lamCoeff_two_two : lamCoeff 2 2 = 1 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g0]; norm_num

lemma lamCoeff_two_three : lamCoeff 2 3 = -5 / 6 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g1]
  simp [Finset.sum_range_succ, coeff_aFun]; norm_num

lemma lamCoeff_two_four : lamCoeff 2 4 = 1 / 8 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g2]
  simp [Finset.sum_range_succ, coeff_aa, coeff_aFun]; norm_num

lemma lamCoeff_three_three : lamCoeff 3 3 = -1 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g0]; norm_num

lemma lamCoeff_three_four : lamCoeff 3 4 = 13 / 12 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g1]
  simp [Finset.sum_range_succ, coeff_aFun]; norm_num

lemma lamCoeff_three_five : lamCoeff 3 5 = -7 / 24 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g2]
  simp [Finset.sum_range_succ, coeff_aa, coeff_aFun]; norm_num

lemma lamCoeff_three_six : lamCoeff 3 6 = 1 / 48 := by
  rw [lamCoeff_of_le (by norm_num) (by norm_num), coeff_g3]
  simp [Finset.sum_range_succ, coeff_aaa, coeff_aa, coeff_aFun]; norm_num

/-! ### `e₁, e₂, e₃` -/

theorem eCoeff_one (α : ℂ) : eCoeff 1 α = α * (α + 1) / 2 := by
  rw [eCoeff, show Finset.Icc 1 (2 * 1) = {1, 2} by decide]
  simp [Finset.sum_insert, lamCoeff_one_one, lamCoeff_one_two, risingFrom,
    Finset.prod_range_succ]
  ring

theorem eCoeff_two (α : ℂ) : eCoeff 2 α = α * (α + 1) * (α + 2) * (3 * α + 1) / 24 := by
  rw [eCoeff, show Finset.Icc 2 (2 * 2) = {2, 3, 4} by decide]
  simp [Finset.sum_insert, lamCoeff_two_two, lamCoeff_two_three, lamCoeff_two_four, risingFrom,
    Finset.prod_range_succ]
  ring

theorem eCoeff_three (α : ℂ) :
    eCoeff 3 α = α ^ 2 * (α + 1) ^ 2 * (α + 2) * (α + 3) / 48 := by
  rw [eCoeff, show Finset.Icc 3 (2 * 3) = {3, 4, 5, 6} by decide]
  simp [Finset.sum_insert, lamCoeff_three_three, lamCoeff_three_four, lamCoeff_three_five,
    lamCoeff_three_six, risingFrom, Finset.prod_range_succ]
  ring

/-- **Equation (2.2)** of the paper, for all `α ∈ ℂ`:
`[zⁿ](1-z)^α = n^{-α-1}/Γ(-α) (1 + α(α+1)/(2n) + α(α+1)(α+2)(3α+1)/(24n²)
  + α²(α+1)²(α+2)(α+3)/(48n³) + O(n^{-4}))`. -/
theorem eq2_2 (α : ℂ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α) n -
        (n : ℂ) ^ (-α - 1) / Gamma (-α) *
          (1 + α * (α + 1) / 2 / n + α * (α + 1) * (α + 2) * (3 * α + 1) / 24 / (n : ℂ) ^ 2 +
            α ^ 2 * (α + 1) ^ 2 * (α + 2) * (α + 3) / 48 / (n : ℂ) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1 - 4)) := by
  have h := proposition1 α 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eCoeff_zero, eCoeff_one,
    eCoeff_two, eCoeff_three, pow_zero, pow_one, div_one] at h
  push_cast at h
  exact h

end SingularityAnalysis
