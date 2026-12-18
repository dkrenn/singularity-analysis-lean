module

public import SingularityAnalysis.Theorem3A
public import SingularityAnalysis.LogScale

/-!
# Corollary 5

If `f` is analytic in `Δ` and, as `z → 1` in `Δ`,
`f(z) = (1-z)^α L^γ [∑_{j<m} c_j L^{-j} + O(L^{-m})]`, `L = log(1/(1-z))`, then
`fₙ = n^{-α-1} (log n)^γ [∑_{l<m} c'_l log^{-l} n + O(log^{-m} n)]` with
`c'_l = ∑_{j+k=l} c_j (-1)^k (γ-j choose k) G_k(α)`.

Proof as in the paper: replace `L^{γ-j}` by `((1/z) L)^{γ-j}` (error `O(|1-z|^{Re α+1} |L|^{Re γ-j})`),
transfer the remainder with Theorem 2 and expand each `(1-z)^α ((1/z)L)^{γ-j}` with Theorem 3A.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- `r (log(1/r) + π)^p ≤ C` for `0 < r ≤ 1`. -/
lemma exists_mul_neg_log_rpow_le (p : ℝ) (hp : 0 ≤ p) :
    ∃ C, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → r * (-Real.log r + π) ^ p ≤ C := by
  obtain ⟨C, hC, hCb⟩ := one_add_rpow_le_exp hp (ε := 1) one_pos
  refine ⟨4 ^ p * C, by positivity, fun r hr0 hr1 => ?_⟩
  set s := -Real.log r with hs
  have hs0 : 0 ≤ s := by rw [hs]; have := Real.log_nonpos hr0.le hr1; linarith
  have hr : r = Real.exp (-s) := by rw [hs, neg_neg, Real.exp_log hr0]
  have h1 : (s + π) ^ p ≤ 4 ^ p * (1 + s) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_le_four]) hp
  calc r * (s + π) ^ p ≤ Real.exp (-s) * (4 ^ p * (C * Real.exp (1 * s))) := by
        rw [hr]; gcongr; exact h1.trans (by gcongr; exact hCb s hs0)
    _ = 4 ^ p * C * (Real.exp (-s) * Real.exp s) := by ring_nf
    _ = 4 ^ p * C := by rw [← Real.exp_add]; simp

section NearOne

variable {z : ℂ}

lemma norm_neg_log_one_sub_le (hz : z ∈ slitRegion) (h1 : ‖1 - z‖ ≤ 1) :
    ‖-log (1 - z)‖ ≤ -Real.log ‖1 - z‖ + π := by
  have h := norm_log_le_abs_log_norm_add_pi (1 - z)
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  rw [norm_neg, abs_of_nonpos (Real.log_nonpos hpos.le h1)] at *
  exact h

/-- `|L^w - logFactor(z)^w| ≤ 3 e^{π|Im w|} |w| |L|^{Re w} |1-z|` near `1`. -/
lemma norm_cpow_L_sub_logFactor_cpow (w : ℂ) (hz : z ∈ slitRegion) (h1 : ‖1 - z‖ ≤ 1 / 2)
    (h2 : 3 / 2 * ‖w‖ * ‖1 - z‖ ≤ 1) :
    ‖(-log (1 - z)) ^ w - logFactor z ^ w‖ ≤
      Real.exp (π * |w.im|) * 3 * ‖w‖ * ‖-log (1 - z)‖ ^ w.re * ‖1 - z‖ := by
  set L := -log (1 - z) with hL
  have hw0 : 1 - z ≠ 0 := slitPlane_ne_zero hz
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hw0
  have hz0 : z ≠ 0 := by intro h; rw [h, sub_zero, norm_one] at h1; norm_num at h1
  have hzre : 0 < z.re := by
    have := Complex.abs_re_le_norm (1 - z)
    rw [Complex.sub_re, Complex.one_re] at this
    have := abs_le.mp (this.trans h1); linarith [this.1]
  have hLre : 0 < L.re := by
    rw [hL, Complex.neg_re, Complex.log_re]
    have := Real.log_neg hpos (by linarith); linarith
  have hL0 : L ≠ 0 := fun h => by rw [h] at hLre; simp at hLre
  have hargz := arg_lt_of_re_pos hzre
  have hargL := arg_lt_of_re_pos hLre
  have hzπ : arg z ≠ π := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at hargz; linarith [Real.pi_pos]
  have hlf : logFactor z = L * z⁻¹ := by rw [logFactor_of_ne hz0, hL, div_eq_mul_inv]
  have hlog : log (L * z⁻¹) = log L - log z := by
    rw [(log_mul_eq_add_log_iff hL0 (inv_ne_zero hz0)).mpr, log_inv z hzπ, sub_eq_add_neg]
    rw [arg_inv, ite_eq_right_iff.mpr (fun h => absurd h hzπ)]
    constructor <;> linarith [abs_lt.mp hargz, abs_lt.mp hargL]
  have hcp : logFactor z ^ w = L ^ w * exp (-(w * log z)) := by
    rw [hlf, cpow_def_of_ne_zero (mul_ne_zero hL0 (inv_ne_zero hz0)), hlog,
      cpow_def_of_ne_zero hL0, ← Complex.exp_add]
    congr 1; ring
  rw [hcp, show L ^ w - L ^ w * exp (-(w * log z)) = -(L ^ w * (exp (-(w * log z)) - 1)) by
    ring, norm_neg, norm_mul]
  have hlogz : ‖log z‖ ≤ 3 / 2 * ‖1 - z‖ := by
    have := Complex.norm_log_one_add_half_le_self (z := z - 1) (by rw [norm_sub_rev]; exact h1)
    rwa [show 1 + (z - 1) = z by ring, norm_sub_rev] at this
  have hu : ‖-(w * log z)‖ ≤ 3 / 2 * ‖w‖ * ‖1 - z‖ := by
    rw [norm_neg, norm_mul]
    calc ‖w‖ * ‖log z‖ ≤ ‖w‖ * (3 / 2 * ‖1 - z‖) := by gcongr
      _ = 3 / 2 * ‖w‖ * ‖1 - z‖ := by ring
  have he := Complex.norm_exp_sub_one_le (hu.trans h2)
  have hLw := norm_cpow_le_exp L w
  calc ‖L ^ w‖ * ‖exp (-(w * log z)) - 1‖ ≤
        (‖L‖ ^ w.re * Real.exp (π * |w.im|)) * (2 * (3 / 2 * ‖w‖ * ‖1 - z‖)) := by
        gcongr
        exact he.trans (by gcongr)
    _ = _ := by ring

end NearOne

lemma norm_Lc_zero (a : ℝ) {z : ℂ} (hz : z ∈ slitRegion) :
    ‖Lc a 0 (1 / (1 - z))‖ = ‖-log (1 - z)‖ ^ a := by
  have hπ : arg (1 - z) ≠ π := slitPlane_arg_ne_pi hz
  unfold Lc
  rw [one_div, log_inv _ hπ]
  simp

/-- The coefficients of Corollary 5 (reindexing `l = j + k`). -/
lemma cor5_sum_identity (c : ℕ → ℂ) (α γ Λ : ℂ) (hΛ : Λ ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range m, c j * (Λ ^ (γ - j) * ∑ k ∈ Finset.range (m - j),
        (-1) ^ k * cchoose (γ - j) k * gammaDerivCoeff k α / Λ ^ k) =
      Λ ^ γ * ∑ l ∈ Finset.range m, (∑ j ∈ Finset.range (l + 1), c j * (-1) ^ (l - j) *
        cchoose (γ - j) (l - j) * gammaDerivCoeff (l - j) α) / Λ ^ l := by
  set F : ℕ → ℕ → ℂ := fun j k => Λ ^ γ * (c j * (-1) ^ k * cchoose (γ - j) k *
    gammaDerivCoeff k α) / Λ ^ (j + k) with hF
  have hL : ∀ j k, c j * (Λ ^ (γ - j) * ((-1) ^ k * cchoose (γ - j) k * gammaDerivCoeff k α /
      Λ ^ k)) = F j k := by
    intro j k
    rw [hF]; simp only
    rw [cpow_sub _ _ hΛ, cpow_natCast, pow_add]
    field_simp
  have hR : ∀ l j, j ∈ Finset.range (l + 1) → Λ ^ γ * (c j * (-1) ^ (l - j) *
      cchoose (γ - j) (l - j) * gammaDerivCoeff (l - j) α) / Λ ^ l = F j (l - j) := by
    intro l j hj
    have : j + (l - j) = l := by have := Finset.mem_range.mp hj; omega
    rw [hF]; simp only; rw [this]
  calc ∑ j ∈ Finset.range m, c j * (Λ ^ (γ - j) * ∑ k ∈ Finset.range (m - j),
        (-1) ^ k * cchoose (γ - j) k * gammaDerivCoeff k α / Λ ^ k)
      = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - j), F j k := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; exact hL j k
    _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range (l + 1), F j (l - j) :=
        (Finset.sum_range_diag_flip m F).symm
    _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        rw [← hR l j hj]; ring

/-- **Corollary 5.** -/
theorem corollary5 {f : ℂ → ℂ} {φ η : ℝ} {α γ : ℂ} {m : ℕ} (c : ℕ → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - (1 - z) ^ α * (-log (1 - z)) ^ γ *
        ∑ j ∈ Finset.range m, c j * (-log (1 - z)) ^ (-(j : ℂ)))
      =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ (γ - m)‖)) :
    (fun n : ℕ => coeff f n - (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ∑ l ∈ Finset.range m,
          (∑ j ∈ Finset.range (l + 1), c j * (-1) ^ (l - j) * cchoose (γ - j) (l - j) *
            gammaDerivCoeff (l - j) α) / ((Real.log n : ℝ) : ℂ) ^ l)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - m)) := by
  have hΔ : Delta φ η ⊆ slitRegion := fun z hz =>
    one_sub_mem_slitPlane_of_mem_Delta hφ (by linarith) hz
  set g : ℕ → ℂ → ℂ := fun j => f3A α (γ - j) with hg
  set F : ℂ → ℂ := fun z => f z - ∑ j ∈ Finset.range m, c j * g j z with hF
  -- (1) the remainder `F` is `O(|1-z|^{Re α} |L|^{Re γ - m})`
  set W : ℂ → ℝ := fun z => ‖1 - z‖ ^ α.re * ‖Lc (γ.re - m) 0 (1 / (1 - z))‖ with hW
  have hnear : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ slitRegion ∧ ‖1 - z‖ ≤ 1 / 2 := by
    have : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧ z ∈ ball (1 : ℂ) (1 / 2) :=
      eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [this] with z ⟨h1, h2⟩
    exact ⟨hΔ h1, by rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp h2).le⟩
  have hO1 : (fun z => f z - (1 - z) ^ α * (-log (1 - z)) ^ γ *
        ∑ j ∈ Finset.range m, c j * (-log (1 - z)) ^ (-(j : ℂ))) =O[𝓝[Delta φ η] 1] W := by
    refine hO.trans (IsBigO.of_bound (Real.exp (π * |γ.im|)) ?_)
    filter_upwards [hnear] with z ⟨hz, _⟩
    rw [hW]; simp only
    rw [norm_Lc_zero _ hz, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (norm_nonneg _)), Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    have := norm_cpow_le_exp (-log (1 - z)) (γ - m)
    have hre : (γ - m).re = γ.re - m := by simp
    have him : (γ - m).im = γ.im := by simp
    rw [hre, him] at this
    calc ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ (γ - m)‖ ≤ ‖1 - z‖ ^ α.re *
          (‖-log (1 - z)‖ ^ (γ.re - m) * Real.exp (π * |γ.im|)) := by gcongr
      _ = _ := by ring
  have hO2 : ∀ j ∈ Finset.range m, (fun z => c j * ((1 - z) ^ α *
      ((-log (1 - z)) ^ (γ - j) - logFactor z ^ (γ - j)))) =O[𝓝[Delta φ η] 1] W := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    refine IsBigO.const_mul_left ?_ _
    obtain ⟨Cj, hCj, hCjb⟩ := exists_mul_neg_log_rpow_le ((m : ℝ) - j)
      (by have : (j : ℝ) < m := by exact_mod_cast hjm
          linarith)
    set w : ℂ := γ - j with hw
    have hδ : 0 < min (1 / 2) (2 / (3 * (‖w‖ + 1))) := lt_min (by norm_num) (by positivity)
    have hev : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ slitRegion ∧
        ‖1 - z‖ ≤ min (1 / 2) (2 / (3 * (‖w‖ + 1))) := by
      have : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧
          z ∈ ball (1 : ℂ) (min (1 / 2) (2 / (3 * (‖w‖ + 1)))) :=
        eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 1 hδ))
      filter_upwards [this] with z ⟨h1, h2⟩
      exact ⟨hΔ h1, by rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp h2).le⟩
    refine IsBigO.of_bound (Real.exp (π * |α.im|) * (Real.exp (π * |w.im|) * 3 * ‖w‖ * Cj)) ?_
    filter_upwards [hev] with z ⟨hz, hzr⟩
    have hr1 : ‖1 - z‖ ≤ 1 / 2 := hzr.trans (min_le_left _ _)
    have hr2 : 3 / 2 * ‖w‖ * ‖1 - z‖ ≤ 1 := by
      have h := hzr.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [norm_nonneg w, norm_nonneg (1 - z)]
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
    have hdiff := norm_cpow_L_sub_logFactor_cpow w hz hr1 hr2
    have hL := norm_neg_log_one_sub_le hz (by linarith)
    have hLpos : 0 < ‖-log (1 - z)‖ := by
      have hre : 0 < (-log (1 - z)).re := by
        rw [Complex.neg_re, Complex.log_re]
        have := Real.log_neg hpos (by linarith); linarith
      exact lt_of_lt_of_le hre (Complex.re_le_norm _)
    have hwre : w.re = (γ.re - m) + ((m : ℝ) - j) := by rw [hw]; simp
    have hsplit : ‖-log (1 - z)‖ ^ w.re =
        ‖-log (1 - z)‖ ^ (γ.re - m) * ‖-log (1 - z)‖ ^ ((m : ℝ) - j) := by
      rw [hwre, Real.rpow_add hLpos]
    have hCz : ‖-log (1 - z)‖ ^ ((m : ℝ) - j) * ‖1 - z‖ ≤ Cj := by
      have hmj : (0 : ℝ) ≤ (m : ℝ) - j := by
        have : (j : ℝ) < m := by exact_mod_cast hjm
        linarith
      calc ‖-log (1 - z)‖ ^ ((m : ℝ) - j) * ‖1 - z‖ ≤
            (-Real.log ‖1 - z‖ + π) ^ ((m : ℝ) - j) * ‖1 - z‖ := by
            gcongr
        _ = ‖1 - z‖ * (-Real.log ‖1 - z‖ + π) ^ ((m : ℝ) - j) := by ring
        _ ≤ Cj := hCjb _ hpos (by linarith)
    rw [hW]; simp only
    rw [norm_Lc_zero _ hz, norm_mul, Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
    have hα := norm_cpow_le_exp (1 - z) α
    calc ‖(1 - z) ^ α‖ * ‖(-log (1 - z)) ^ w - logFactor z ^ w‖ ≤
          (‖1 - z‖ ^ α.re * Real.exp (π * |α.im|)) *
            (Real.exp (π * |w.im|) * 3 * ‖w‖ * ‖-log (1 - z)‖ ^ w.re * ‖1 - z‖) := by
          gcongr
      _ = Real.exp (π * |α.im|) * (Real.exp (π * |w.im|) * 3 * ‖w‖) *
            (‖-log (1 - z)‖ ^ ((m : ℝ) - j) * ‖1 - z‖) *
            (‖1 - z‖ ^ α.re * ‖-log (1 - z)‖ ^ (γ.re - m)) := by rw [hsplit]; ring
      _ ≤ Real.exp (π * |α.im|) * (Real.exp (π * |w.im|) * 3 * ‖w‖) * Cj *
            (‖1 - z‖ ^ α.re * ‖-log (1 - z)‖ ^ (γ.re - m)) := by
          gcongr
      _ = _ := by ring
  -- `F = (hypothesis) + ∑ (corrections)` near `1`
  have hFO : F =O[𝓝[Delta φ η] 1] W := by
    have hsum := (hO1.add (IsBigO.sum hO2))
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [hnear] with z ⟨hz, hzr⟩
    have hz0 : z ≠ 0 := by intro h; rw [h, sub_zero, norm_one] at hzr; norm_num at hzr
    have hL0 : -log (1 - z) ≠ 0 := by
      intro h
      have h2 : log (1 - z) = 0 := by simpa using h
      have := Complex.exp_log (slitPlane_ne_zero hz)
      rw [h2, Complex.exp_zero] at this
      exact hz0 (by linear_combination this)
    have : ∀ j ∈ Finset.range m, (1 - z) ^ α * (-log (1 - z)) ^ γ *
        (c j * (-log (1 - z)) ^ (-(j : ℂ))) = c j * ((1 - z) ^ α * (-log (1 - z)) ^ (γ - j)) := by
      intro j _
      rw [show γ - (j : ℂ) = γ + -(j : ℂ) by ring, cpow_add _ _ hL0]; ring
    simp only [hF, hg, f3A, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl this]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  -- (2) transfer of the remainder by Theorem 2
  have hgd : ∀ j, DifferentiableOn ℂ (g j) (Delta φ η) := fun j =>
    (differentiableOn_f3A α (γ - j)).mono hΔ
  have hFd : DifferentiableOn ℂ F (Delta φ η) := by
    apply hf.sub
    intro z hz
    have : DifferentiableWithinAt ℂ (∑ j ∈ Finset.range m, fun z => c j * g j z)
        (Delta φ η) z :=
      DifferentiableWithinAt.sum fun j _ => ((hgd j).const_mul (c j)) z hz
    rw [Finset.sum_fn] at this
    exact this
  have hT2 := theorem2 (f := F) (α := α.re) (γ := γ.re - m) (δ := 0) hφ hφ' hη hFd hFO
  have hLr : ∀ n : ℕ, Lr (γ.re - m) 0 n = Real.log n ^ (γ.re - m) := by
    intro n; simp [Lr]
  simp only [hLr] at hT2
  have hre : -α.re - 1 = -α.re - 1 := rfl
  -- (3) Theorem 3A for every term
  have h3A : ∀ j ∈ Finset.range m, (fun n : ℕ => c j * (coeff (g j) n -
      (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ (γ - j) *
        ∑ k ∈ Finset.range (m - j), (-1) ^ k * cchoose (γ - j) k * gammaDerivCoeff k α /
          ((Real.log n : ℝ) : ℂ) ^ k)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - m)) := by
    intro j hj
    have hjm : j ≤ m := (Finset.mem_range.mp hj).le
    have h := theorem3A α (γ - j) (m - j)
    have he : (γ - (j : ℂ)).re - ((m - j : ℕ) : ℝ) = γ.re - m := by
      rw [Nat.cast_sub hjm]; simp
    rw [he] at h
    exact h.const_mul_left (c j)
  -- (4) collecting
  have hfa : AnalyticAt ℂ f 0 := analyticAt_zero_of_differentiableOn_Delta hφ hφ' hη hf
  have hga : ∀ j, AnalyticAt ℂ (g j) 0 := fun j =>
    (differentiableOn_f3A α (γ - j)).analyticAt (isOpen_slitRegion.mem_nhds zero_mem_slitRegion)
  refine (hT2.add (IsBigO.sum h3A)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hΛ : ((Real.log n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlog.ne'
  have hcoeff : coeff F n = coeff f n - ∑ j ∈ Finset.range m, c j * coeff (g j) n := by
    have hsa : AnalyticAt ℂ (fun z => ∑ j ∈ Finset.range m, c j * g j z) 0 :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hga j)
    rw [hF, coeff_sub hfa hsa, coeff_sum (f := fun j z => c j * g j z) _
      (fun j _ => analyticAt_const.mul (hga j))]
    simp only [coeff_const_mul]
  have hid := cor5_sum_identity c α γ ((Real.log n : ℝ) : ℂ) hΛ m
  rw [hcoeff]
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ j ∈ Finset.range m, c j * ((n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ (γ - j) *
      ∑ k ∈ Finset.range (m - j), (-1) ^ k * cchoose (γ - j) k * gammaDerivCoeff k α /
        ((Real.log n : ℝ) : ℂ) ^ k) = (n : ℂ) ^ (-α - 1) * ∑ j ∈ Finset.range m, c j *
      (((Real.log n : ℝ) : ℂ) ^ (γ - j) * ∑ k ∈ Finset.range (m - j), (-1) ^ k *
        cchoose (γ - j) k * gammaDerivCoeff k α / ((Real.log n : ℝ) : ℂ) ^ k) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring, hid]
  ring

end SingularityAnalysis
