module

public import SingularityAnalysis.Transfer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The standard scale `(1 - z)^α` (formulas (2.1)–(2.2), Proposition 1)

* `coeff_one_sub_cpow` — the exact formula (2.1):
  `[zⁿ] (1 - z)^α = ∏_{j<n} (j - α) / n!` (`= (-1)ⁿ (α choose n)`).
* `tendsto_coeff_one_sub_cpow` — the leading term of (2.2) / Proposition 1:
  `[zⁿ] (1 - z)^α · n^{α+1} → 1/Γ(-α)` for every complex `α`
  (for `α ∈ ℕ` both sides are `0`, since Mathlib's `Γ` vanishes at the poles).
* linearity of `coeff`.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Linearity of the coefficient map -/

lemma coeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z => f z + g z) n = coeff f n + coeff g n := by
  unfold coeff
  rw [show (fun z => f z + g z) = f + g from rfl,
    iteratedDeriv_add (hf.contDiffAt) (hg.contDiffAt), add_div]

lemma coeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z => f z - g z) n = coeff f n - coeff g n := by
  unfold coeff
  rw [show (fun z => f z - g z) = f - g from rfl,
    iteratedDeriv_sub (hf.contDiffAt) (hg.contDiffAt), sub_div]

lemma coeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    coeff (fun z => c * f z) n = c * coeff f n := by
  unfold coeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

lemma coeff_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0)
    (n : ℕ) : coeff (fun z => ∑ i ∈ s, f i z) n = ∑ i ∈ s, coeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | insert a s ha ih =>
    have hs : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) 0 :=
      Finset.analyticAt_fun_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [coeff_add (hf a (Finset.mem_insert_self a s)) hs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### `(1 - z)^α` -/

lemma one_sub_mem_slitPlane_of_mem_Delta {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π) {z : ℂ}
    (hz : z ∈ Delta φ η) : 1 - z ∈ slitPlane := by
  rcases eq_or_ne z.im 0 with h | h
  · left
    have hs := Real.sin_pos_of_pos_of_lt_pi hφ hφ'
    have := hz.2
    rw [h, abs_zero, zero_mul] at this
    have : z.re - 1 < 0 := by
      by_contra hc; push Not at hc; nlinarith
    simp; linarith
  · right; simpa using h

lemma differentiableOn_one_sub_cpow {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π) (α : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z) ^ α) (Delta φ η) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact ((differentiableAt_const _).sub differentiableAt_id).cpow_const
    (one_sub_mem_slitPlane_of_mem_Delta hφ hφ' hz)

lemma analyticAt_one_sub_cpow (α : ℂ) : AnalyticAt ℂ (fun z : ℂ => (1 - z) ^ α) 0 := by
  apply DifferentiableOn.analyticAt (s := ball 0 1)
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply ((differentiableAt_const _).sub differentiableAt_id).cpow_const
    left
    have : ‖z‖ < 1 := by simpa using hz
    have := Complex.re_le_norm z
    simp; linarith
  · exact ball_mem_nhds 0 one_pos

/-- Iterated derivatives of `(1 - z)^α` on the unit disc. -/
lemma iteratedDeriv_one_sub_cpow (α : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv n (fun z : ℂ => (1 - z) ^ α) z =
      (∏ j ∈ Finset.range n, ((j : ℂ) - α)) * (1 - z) ^ (α - n) := by
  have hslit : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ∈ slitPlane := by
    intro w hw
    left
    have : ‖w‖ < 1 := by simpa using hw
    have := Complex.re_le_norm w
    simp; linarith
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun z : ℂ => (1 - z) ^ α) =ᶠ[𝓝 z]
        fun w => (∏ j ∈ Finset.range n, ((j : ℂ) - α)) * (1 - w) ^ (α - n) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using ih hw
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun w : ℂ => (1 - w) ^ (α - n))
        ((α - n) * (1 - z) ^ (α - n - 1) * (-1)) z := by
      have := ((hasDerivAt_id z).const_sub 1).cpow_const (c := α - n) (hslit z hz)
      simpa using this
    rw [(hd.const_mul _).deriv, Finset.prod_range_succ]
    push_cast
    rw [show α - (n + 1 : ℂ) = α - n - 1 by ring]
    ring

/-- Formula (2.1): `[zⁿ] (1 - z)^α = ∏_{j<n} (j - α) / n!`. -/
theorem coeff_one_sub_cpow (α : ℂ) (n : ℕ) :
    coeff (fun z : ℂ => (1 - z) ^ α) n = (∏ j ∈ Finset.range n, ((j : ℂ) - α)) / n.factorial := by
  unfold coeff
  rw [iteratedDeriv_one_sub_cpow α n (mem_ball_self one_pos)]
  simp

/-- **Leading term of (2.1)**, via Euler's limit formula (independent of Proposition 1).
For every complex `α`, `[zⁿ](1 - z)^α · n^{α+1} → 1/Γ(-α)`; i.e.
`[zⁿ](1 - z)^α ∼ n^{-α-1}/Γ(-α)` for `α ∉ ℕ`, while for `α ∈ ℕ` the coefficients eventually
vanish (and `1/Γ(-α) = 0`). Proof: the exact formula `coeff_one_sub_cpow` and
`GammaSeq_tendsto_Gamma`. This limit identifies the Hankel integral `hankel α 0`
(`hankel_zero_eq`), on which Proposition 1 and (2.2) rest. -/
theorem tendsto_coeff_one_sub_cpow (α : ℂ) :
    Tendsto (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ α) n * (n : ℂ) ^ (α + 1)) atTop
      (𝓝 (Gamma (-α))⁻¹) := by
  simp_rw [coeff_one_sub_cpow]
  set β := -α with hβ
  by_cases hpole : ∃ m : ℕ, β = -m
  · -- `α = m ∈ ℕ`: the coefficients vanish for `n > m`
    obtain ⟨m, hm⟩ := hpole
    rw [hm, Gamma_neg_nat_eq_zero, inv_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    have : ∏ j ∈ Finset.range n, ((j : ℂ) - α) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
      have : α = m := by rw [← neg_neg α, ← hβ, hm, neg_neg]
      rw [this, sub_self]
    rw [this, zero_div, zero_mul]
  · push Not at hpole
    have hG : Gamma β ≠ 0 := Gamma_ne_zero hpole
    have hlim := GammaSeq_tendsto_Gamma β
    -- `n / (β + n) → 1`
    have hfrac : Tendsto (fun n : ℕ => (n : ℂ) / (β + n)) atTop (𝓝 1) := by
      simpa [add_comm] using tendsto_natCast_div_add_atTop β
    have hmain := hfrac.div hlim hG
    refine (hmain.congr' ?_).trans (by simp)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hprod : ∏ j ∈ Finset.range (n + 1), (β + j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h
      exact hpole j (by rw [← sub_eq_zero, sub_neg_eq_add]; exact h)
    have hβn : β + n ≠ 0 := by
      intro h; exact hpole n (by rw [← sub_eq_zero, sub_neg_eq_add]; exact h)
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hpow : (n : ℂ) ^ β ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; tauto
    have hsplit : ∏ j ∈ Finset.range n, ((j : ℂ) - α) = ∏ j ∈ Finset.range n, (β + j) := by
      apply Finset.prod_congr rfl; intro j _; rw [hβ]; ring
    have hprod' : ∏ j ∈ Finset.range n, (β + j) ≠ 0 := by
      rw [Finset.prod_range_succ] at hprod; exact left_ne_zero_of_mul hprod
    simp only [Pi.div_apply, GammaSeq]
    rw [hsplit, show α + 1 = 1 - β by rw [hβ]; ring, cpow_sub _ _ hn', cpow_one,
      Finset.prod_range_succ]
    field_simp

end SingularityAnalysis
