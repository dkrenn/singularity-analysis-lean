module

public import SingularityAnalysis.Corollary5
public import SingularityAnalysis.Corollary6
public import SingularityAnalysis.ComplexAlpha
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Corollaries 5 and 6 in the literal form (3.22), (3.23) of the paper

`corollary5` and `corollary6` state hypothesis and conclusion as `f - main = O(error)`.
Here both are stated exactly as in the paper, with the `O`-term inside the bracket:

* (3.22a) `f(z) = (1-z)^α L^γ [∑_{j<m} c_j L^{-j} + O(L^{-m})]`, `L = log(1/(1-z))`;
  (3.22b) `f_n = n^{-α-1} (log n)^γ [∑_{l<m} c'_l (log n)^{-l} + O((log n)^{-m})]`.
* (3.23a) `f(z) = (1-z)^α L^γ Λ^δ [∑_{j<m} c_j Λ^{-j} + O(Λ^{-m})]`, `Λ = log L`;
  (3.23b) `f_n = n^{-α-1}/Γ(-α) (log n)^γ (log log n)^δ [∑_{j<m} c_j (log log n)^{-j}
  + O((log log n)^{-m})]`, for `α ∉ ℕ` as in the paper (for `α ∈ ℕ` the prefactor vanishes and
  (3.23b) cannot hold in this form; `corollary6` covers that case).

"`g = O(L^{-m})`" is formalized as `g =O[𝓝[Δ] 1] (fun z => ‖L z‖ ^ (-m))`, and
"`f(z) = …`" as an equality for all `z ∈ Δ` near `1`.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Generic lemmas -/

/-- From `f = P (S + g)` with `g = O(G)` and `|P| |G| ≤ K W` to `f - P S = O(W)`. -/
lemma isBigO_sub_of_eq_mul_add {l : Filter ℂ} {f P S g : ℂ → ℂ} {G W : ℂ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hfg : ∀ᶠ z in l, f z = P z * (S z + g z)) (hg : g =O[l] G)
    (hPW : ∀ᶠ z in l, ‖P z‖ * ‖G z‖ ≤ K * W z) :
    (fun z => f z - P z * S z) =O[l] W := by
  obtain ⟨c, hc, hgc⟩ := hg.exists_pos
  refine IsBigO.of_bound (c * K) ?_
  filter_upwards [hfg, hgc.bound, hPW] with z h1 h2 h3
  rw [h1, mul_add, add_sub_cancel_left, norm_mul]
  calc ‖P z‖ * ‖g z‖ ≤ ‖P z‖ * (c * ‖G z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = c * (‖P z‖ * ‖G z‖) := by ring
    _ ≤ c * (K * W z) := mul_le_mul_of_nonneg_left h3 hc.le
    _ ≤ c * K * ‖W z‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hK) hc.le

/-- From `D = O(u w)` and `|B| = k u` (`k, u > 0`) to `D / B = O(w)`. -/
lemma isBigO_div_of_norm_eq {D B : ℕ → ℂ} {u w : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hD : D =O[atTop] (fun n => u n * w n)) (hB : ∀ᶠ n in atTop, ‖B n‖ = k * u n ∧ 0 < u n) :
    (fun n => D n / B n) =O[atTop] w := by
  obtain ⟨c, hc, hDc⟩ := hD.exists_pos
  refine IsBigO.of_bound (c / k) ?_
  filter_upwards [hDc.bound, hB] with n h1 ⟨h2, h3⟩
  rw [norm_div, h2, div_le_iff₀ (mul_pos hk h3)]
  calc ‖D n‖ ≤ c * ‖u n * w n‖ := h1
    _ = c / k * ‖w n‖ * (k * u n) := by
        rw [norm_mul, Real.norm_of_nonneg h3.le]; field_simp

/-- Paper form of the conclusion: `A = B (S + h)` with `h = O(w)`. -/
lemma exists_paper_form {A B S : ℕ → ℂ} {u w : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hD : (fun n => A n - B n * S n) =O[atTop] (fun n => u n * w n))
    (hB : ∀ᶠ n in atTop, ‖B n‖ = k * u n ∧ 0 < u n) :
    ∃ h : ℕ → ℂ, h =O[atTop] w ∧ ∀ᶠ n in atTop, A n = B n * (S n + h n) := by
  refine ⟨fun n => (A n - B n * S n) / B n, isBigO_div_of_norm_eq hk hD hB, ?_⟩
  filter_upwards [hB] with n ⟨h1, h2⟩
  have hB0 : B n ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; nlinarith [mul_pos hk h2]
  field_simp
  ring

lemma norm_cpow_mul_rpow_neg {Λ : ℂ} (hΛ : Λ ≠ 0) (γ : ℂ) (m : ℕ) :
    ‖Λ ^ γ‖ * ‖Λ‖ ^ (-(m : ℝ)) = ‖Λ ^ (γ - m)‖ := by
  rw [Complex.cpow_sub _ _ hΛ, norm_div, Complex.cpow_natCast, norm_pow,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_eq_mul_inv]

/-- Near `1` in `Δ`: `L = -log(1-z)` has real part `> 2`; hence `L ≠ 0` and `log L ≠ 0`. -/
lemma eventually_log_facts {φ η : ℝ} :
    ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), 1 - z ≠ 0 ∧ -log (1 - z) ≠ 0 ∧ log (-log (1 - z)) ≠ 0 := by
  have hb : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧ z ∈ ball (1 : ℂ) (Real.exp (-2)) :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds 1 (Real.exp_pos _)))
  filter_upwards [hb] with z ⟨h1, h2⟩
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (ne_one_of_mem_Delta h1).symm
  have hn : ‖1 - z‖ < Real.exp (-2) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact mem_ball.mp h2
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
  have hre : 2 < (-log (1 - z)).re := by
    rw [Complex.neg_re, Complex.log_re]
    have := Real.log_lt_log hpos hn
    rw [Real.log_exp] at this; linarith
  refine ⟨hz1, fun h => by rw [h] at hre; norm_num at hre, fun h => ?_⟩
  have hL0 : -log (1 - z) ≠ 0 := fun h' => by rw [h'] at hre; norm_num at hre
  have : -log (1 - z) = 1 := by
    rw [← Complex.exp_log hL0, h, Complex.exp_zero]
  rw [this] at hre; norm_num at hre

/-! ### Corollary 5 in the form (3.22) -/

/-- **Corollary 5**, literally in the form (3.22a) ⇒ (3.22b) (with explicit `c'_l`),
for all `α, γ ∈ ℂ`. -/
theorem corollary5_paperForm {f : ℂ → ℂ} {φ η : ℝ} {α γ : ℂ} {m : ℕ} (c : ℕ → ℂ)
    (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (g : ℂ → ℂ) (hg : g =O[𝓝[Delta φ η] 1] (fun z => ‖-log (1 - z)‖ ^ (-(m : ℝ))))
    (hfg : ∀ᶠ z in 𝓝[Delta φ η] 1, f z = (1 - z) ^ α * (-log (1 - z)) ^ γ *
      (∑ j ∈ Finset.range m, c j * (-log (1 - z)) ^ (-(j : ℂ)) + g z)) :
    ∃ h : ℕ → ℂ, h =O[atTop] (fun n : ℕ => Real.log n ^ (-(m : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop, coeff f n = (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        (∑ l ∈ Finset.range m,
          (∑ j ∈ Finset.range (l + 1), c j * (-1) ^ (l - j) * cchoose (γ - j) (l - j) *
            gammaDerivCoeff (l - j) α) / ((Real.log n : ℝ) : ℂ) ^ l + h n) := by
  -- the hypothesis of `corollary5`
  have hO := isBigO_sub_of_eq_mul_add (P := fun z => (1 - z) ^ α * (-log (1 - z)) ^ γ)
    (S := fun z => ∑ j ∈ Finset.range m, c j * (-log (1 - z)) ^ (-(j : ℂ)))
    (W := fun z => ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ (γ - m)‖)
    (Real.exp_pos (π * |α.im|)).le hfg hg (by
      filter_upwards [eventually_log_facts] with z ⟨_, hL, _⟩
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc, norm_cpow_mul_rpow_neg hL, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_one_sub_cpow_le_exp α z) (norm_nonneg _))
  have hC := corollary5 c hφ hφ' hη hf hO
  -- the conclusion in paper form
  refine exists_paper_form (u := fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re)
    (k := 1) one_pos (hC.congr' (EventuallyEq.refl _ _) ?_) ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [mul_assoc, ← Real.rpow_add hl]; ring_nf
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    refine ⟨?_, mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hl _)⟩
    rw [one_mul, norm_mul, norm_natCast_cpow_of_pos (by omega),
      Complex.norm_cpow_eq_rpow_re_of_pos hl]
    simp

/-! ### Corollary 6 in the form (3.23) -/

/-- **Corollary 6**, literally in the form (3.23a) ⇒ (3.23b), for `α ∉ ℕ` (as in the paper)
and all `γ, δ ∈ ℂ`. -/
theorem corollary6_paperForm {f : ℂ → ℂ} {φ η : ℝ} {α γ δ : ℂ} {m : ℕ} (c : ℕ → ℂ)
    (hα : ∀ k : ℕ, α ≠ k)
    (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (g : ℂ → ℂ) (hg : g =O[𝓝[Delta φ η] 1] (fun z => ‖log (-log (1 - z))‖ ^ (-(m : ℝ))))
    (hfg : ∀ᶠ z in 𝓝[Delta φ η] 1, f z = (1 - z) ^ α * (-log (1 - z)) ^ γ *
      log (-log (1 - z)) ^ δ *
      (∑ j ∈ Finset.range m, c j * log (-log (1 - z)) ^ (-(j : ℂ)) + g z)) :
    ∃ h : ℕ → ℂ, h =O[atTop] (fun n : ℕ => Real.log (Real.log n) ^ (-(m : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop, coeff f n = (n : ℂ) ^ (-α - 1) / Gamma (-α) *
        ((Real.log n : ℝ) : ℂ) ^ γ * ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        (∑ j ∈ Finset.range m, c j / ((Real.log (Real.log n) : ℝ) : ℂ) ^ j + h n) := by
  have hO := isBigO_sub_of_eq_mul_add
    (P := fun z => (1 - z) ^ α * (-log (1 - z)) ^ γ * log (-log (1 - z)) ^ δ)
    (S := fun z => ∑ j ∈ Finset.range m, c j * log (-log (1 - z)) ^ (-(j : ℂ)))
    (W := fun z => ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ γ‖ * ‖log (-log (1 - z)) ^ (δ - m)‖)
    (Real.exp_pos (π * |α.im|)).le hfg hg (by
      filter_upwards [eventually_log_facts] with z ⟨_, _, hΛ⟩
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc, norm_cpow_mul_rpow_neg hΛ, norm_mul, ← mul_assoc,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (norm_one_sub_cpow_le_exp α z) (norm_nonneg _)) (norm_nonneg _))
  have hC := corollary6 c hφ hφ' hη hf hO
  have hΓ : Gamma (-α) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k hk; apply hα k; linear_combination -hk
  have hk : 0 < ‖(Gamma (-α))⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hΓ)
  refine exists_paper_form (u := fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re *
      Real.log (Real.log n) ^ δ.re) (k := ‖(Gamma (-α))⁻¹‖) hk
    (hC.congr' (EventuallyEq.refl _ _) ?_) ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hl : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn0]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_three]
    have hll : 0 < Real.log (Real.log n) := Real.log_pos hl
    rw [mul_assoc _ (Real.log (Real.log n) ^ δ.re), ← Real.rpow_add hll]; ring_nf
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hl : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn0]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_three]
    have hll : 0 < Real.log (Real.log n) := Real.log_pos hl
    refine ⟨?_, mul_pos (mul_pos (Real.rpow_pos_of_pos hn0 _)
      (Real.rpow_pos_of_pos (by linarith) _)) (Real.rpow_pos_of_pos hll _)⟩
    rw [norm_mul, norm_mul, norm_div, norm_natCast_cpow_of_pos (by omega),
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Complex.norm_cpow_eq_rpow_re_of_pos hll, norm_inv]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    ring

end SingularityAnalysis
