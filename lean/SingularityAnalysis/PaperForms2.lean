module

public import SingularityAnalysis.PaperForms
public import SingularityAnalysis.LargeFunctions
public import SingularityAnalysis.Proposition1

/-!
# Further literal forms

* `transfer_large_local`: **Theorem 4** with the local hypothesis of the paper
  (`f = O(|1-z|^α)` only as `z → 1` in `|z| < 1`), under the additional assumption that `1` is
  the only singularity on the unit circle (`f` analytic on a set containing `|z| ≤ 1, z ≠ 1`).
* `theorem3A_paperForm`, `theorem3B_paperForm`: Theorems 3A, 3B in the form of the paper,
  `f_n = n^{-α-1}/Γ(-α) (log n)^γ [1 + ∑_{1 ≤ k < M} C_k / log^k n + O(log^{-M} n)]` etc.,
  for `α ∉ ℕ`, together with the `∼`-statements.
* `corollary3_expansion`: the expansion (2.27c).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Theorem 4 with a single singularity on the unit circle -/

/-- **Theorem 4, local form.** If `f` is analytic on a set containing the closed unit disc
except `1` (so `1` is the only singularity on `|z| = 1`) and `f = O(|1-z|^α)` as `z → 1` in
`|z| < 1`, with `α < -1`, then `[zⁿ] f = O(n^{-α-1})`. -/
theorem transfer_large_local {f : ℂ → ℂ} {α : ℝ} (hα : α < -1) {U : Set ℂ}
    (hU : closedBall (0 : ℂ) 1 \ {1} ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hO : f =O[𝓝[ball (0 : ℂ) 1] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  have hball : ball (0 : ℂ) 1 ⊆ U := fun z hz => hU ⟨ball_subset_closedBall hz, fun h => by
    rw [mem_singleton_iff.mp h, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl _ hz⟩
  refine transfer_large hα (hf.mono hball) ?_
  -- near `1`
  obtain ⟨C1, hC1⟩ := hO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC1
  obtain ⟨δ, hδ, hC1⟩ := hC1
  -- away from `1`: compactness
  set K := closedBall (0 : ℂ) 1 ∩ {z | δ ≤ ‖1 - z‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 1).inter_right
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have hKU : K ⊆ U := fun z hz => hU ⟨hz.1, fun h => by
    have := hz.2; rw [mem_singleton_iff.mp h] at this; simp at this; linarith⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  refine IsBigO.of_bound (max C1 0 + max M 0 * 2 ^ (-α)) ?_
  rw [eventually_principal]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by
    rw [← h, norm_one] at hz1; exact lt_irrefl _ hz1))
  have hr : 0 ≤ ‖1 - z‖ ^ α := Real.rpow_nonneg hpos.le _
  rw [Real.norm_of_nonneg hr]
  have h2 : 0 ≤ max M 0 * 2 ^ (-α) * ‖1 - z‖ ^ α :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) hr
  rcases lt_or_ge (dist z 1) δ with hd | hd
  · have h := hC1 hd hz
    rw [Real.norm_of_nonneg hr] at h
    calc ‖f z‖ ≤ C1 * ‖1 - z‖ ^ α := h
      _ ≤ max C1 0 * ‖1 - z‖ ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _) hr
      _ ≤ _ := by nlinarith
  · have hzK : z ∈ K := ⟨ball_subset_closedBall hz, by
      rw [dist_eq_norm, norm_sub_rev] at hd; exact hd⟩
    have h := hM z hzK
    have hle2 : ‖1 - z‖ ≤ 2 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have hpow : (2 : ℝ) ^ α ≤ ‖1 - z‖ ^ α := Real.rpow_le_rpow_of_nonpos hpos hle2 (by linarith)
    have hone : 1 ≤ 2 ^ (-α) * ‖1 - z‖ ^ α := by
      calc (1 : ℝ) = 2 ^ (-α) * 2 ^ α := by
            rw [← Real.rpow_add (by norm_num)]; simp
        _ ≤ 2 ^ (-α) * ‖1 - z‖ ^ α := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ‖f z‖ ≤ max M 0 := h.trans (le_max_left _ _)
      _ ≤ max M 0 * (2 ^ (-α) * ‖1 - z‖ ^ α) := le_mul_of_one_le_right (le_max_right _ _) hone
      _ ≤ _ := by
        have : 0 ≤ max C1 0 * ‖1 - z‖ ^ α := mul_nonneg (le_max_right _ _) hr
        nlinarith

/-! ### Theorems 3A and 3B in the form of the paper -/

lemma Gamma_neg_ne_zero {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) : Gamma (-α) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro k hk; apply hα k; linear_combination -hk

/-- The coefficients `C_k = (-1)^k (γ choose k) Γ(-α) G_k(α)` of Theorem 3A. -/
def C3A (α γ : ℂ) (k : ℕ) : ℂ := (-1) ^ k * cchoose γ k * Gamma (-α) * gammaDerivCoeff k α

/-- The functions `e_k(x) = Γ(-α) G_k(α) E_k(x)` of Theorem 3B. -/
def e3B (α γ δ : ℂ) (k : ℕ) (x : ℂ) : ℂ := Gamma (-α) * gammaDerivCoeff k α * E3B γ δ k x

lemma C3A_zero {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) (γ : ℂ) : C3A α γ 0 = 1 := by
  simp [C3A, cchoose, gammaDerivCoeff_zero, Gamma_neg_ne_zero hα]

lemma e3B_zero {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) (γ δ x : ℂ) : e3B α γ δ 0 x = 1 := by
  simp [e3B, E3B_zero, gammaDerivCoeff_zero, Gamma_neg_ne_zero hα]

lemma log_gt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.lt_log_iff_exp_lt hn0]
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_three]

/-- **Theorem 3A** in the form of the paper (`α ∉ ℕ`):
`f_n = n^{-α-1}/Γ(-α) (log n)^γ [∑_{k<M} C_k / log^k n + O(log^{-M} n)]`, `C_0 = 1`. -/
theorem theorem3A_paperForm {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) (γ : ℂ) (M : ℕ) :
    ∃ h : ℕ → ℂ, h =O[atTop] (fun n : ℕ => Real.log n ^ (-(M : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop, coeff (fun z => (1 - z) ^ α * logFactor z ^ γ) n =
        (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ *
          (∑ k ∈ Finset.range M, C3A α γ k / ((Real.log n : ℝ) : ℂ) ^ k + h n) := by
  have hΓ := Gamma_neg_ne_zero hα
  have hT := theorem3A α γ M
  have hk : 0 < ‖(Gamma (-α))⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hΓ)
  refine exists_paper_form (u := fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re)
    (k := ‖(Gamma (-α))⁻¹‖) hk ?_ ?_
  · refine (hT.congr' ?_ ?_)
    · filter_upwards with n
      beta_reduce
      rw [sub_right_inj]
      have e : ∀ k ∈ Finset.range M, C3A α γ k / ((Real.log n : ℝ) : ℂ) ^ k = Gamma (-α) *
          ((-1) ^ k * cchoose γ k * gammaDerivCoeff k α / ((Real.log n : ℝ) : ℂ) ^ k) :=
        fun k _ => by unfold C3A; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      linear_combination (-((n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ∑ k ∈ Finset.range M, (-1) ^ k * cchoose γ k * gammaDerivCoeff k α /
          ((Real.log n : ℝ) : ℂ) ^ k)) * mul_inv_cancel₀ hΓ
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      rw [show γ.re - M = γ.re + (-(M : ℝ)) by ring, Real.rpow_add hl]; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    refine ⟨?_, mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hl _)⟩
    rw [norm_mul, norm_div, norm_natCast_cpow_of_pos (by omega),
      Complex.norm_cpow_eq_rpow_re_of_pos hl, norm_inv]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    ring

/-- **Theorem 3B** in the form of the paper (`α ∉ ℕ`):
`f_n = n^{-α-1}/Γ(-α) (log n)^γ (log log n)^δ
  [∑_{k<M} e_k(log log n)/(log n log log n)^k + O(log^{-M} n)]`, `e_0 = 1`. -/
theorem theorem3B_paperForm {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) (γ δ : ℂ) (M : ℕ) :
    ∃ h : ℕ → ℂ, h =O[atTop] (fun n : ℕ => Real.log n ^ (-(M : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop,
        coeff (fun z => (1 - z) ^ α * logFactor z ^ γ * logLogFactor z ^ δ) n =
          (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ *
            ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
            (∑ k ∈ Finset.range M, e3B α γ δ k ((Real.log (Real.log n) : ℝ) : ℂ) /
              (((Real.log n * Real.log (Real.log n) : ℝ)) : ℂ) ^ k + h n) := by
  have hΓ := Gamma_neg_ne_zero hα
  have hT := theorem3B α γ δ M
  have hk : 0 < ‖(Gamma (-α))⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hΓ)
  refine exists_paper_form (u := fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re *
      Real.log (Real.log n) ^ δ.re) (k := ‖(Gamma (-α))⁻¹‖) hk ?_ ?_
  · refine (hT.congr' ?_ ?_)
    · filter_upwards with n
      beta_reduce
      rw [sub_right_inj]
      have e : ∀ k ∈ Finset.range M, e3B α γ δ k ((Real.log (Real.log n) : ℝ) : ℂ) /
          (((Real.log n * Real.log (Real.log n) : ℝ)) : ℂ) ^ k = Gamma (-α) *
          (gammaDerivCoeff k α * E3B γ δ k ((Real.log (Real.log n) : ℝ) : ℂ) /
            (((Real.log n * Real.log (Real.log n) : ℝ)) : ℂ) ^ k) :=
        fun k _ => by unfold e3B; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      linear_combination (-((n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        ∑ k ∈ Finset.range M, gammaDerivCoeff k α * E3B γ δ k ((Real.log (Real.log n) : ℝ) : ℂ) /
            (((Real.log n * Real.log (Real.log n) : ℝ)) : ℂ) ^ k)) * mul_inv_cancel₀ hΓ
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      rw [show γ.re - M = γ.re + (-(M : ℝ)) by ring, Real.rpow_add hl]; ring
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hl1 := log_gt_one_of_three_le hn
    have hll : 0 < Real.log (Real.log n) := Real.log_pos hl1
    refine ⟨?_, mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by linarith) _)) (Real.rpow_pos_of_pos hll _)⟩
    rw [norm_mul, norm_mul, norm_div, norm_natCast_cpow_of_pos (by omega),
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Complex.norm_cpow_eq_rpow_re_of_pos hll, norm_inv]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    ring

lemma isLittleO_one_of_isBigO_log_rpow {h : ℕ → ℂ} {M : ℕ} (hM : 1 ≤ M)
    (hh : h =O[atTop] (fun n : ℕ => Real.log n ^ (-(M : ℝ)))) :
    h =o[atTop] (fun _ => (1 : ℂ)) := by
  refine hh.trans_isLittleO ?_
  rw [isLittleO_one_iff]
  have : Tendsto (fun x : ℝ => x ^ (-(M : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by exact_mod_cast hM)
  exact this.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma isEquivalent_of_paper_form {A B : ℕ → ℂ} {h : ℕ → ℂ} (hh : h =o[atTop] (fun _ => (1 : ℂ)))
    (hA : ∀ᶠ n in atTop, A n = B n * (1 + h n)) : A ~[atTop] B := by
  have : (fun n => A n - B n) =o[atTop] B := by
    have h1 : (fun n => B n * h n) =o[atTop] (fun n => B n * 1) :=
      (isBigO_refl B atTop).mul_isLittleO hh
    simp only [mul_one] at h1
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [hA] with n hn
    rw [hn]; ring
  exact this

/-- **Theorem 3A**, `∼`-part: `f_n ∼ n^{-α-1}/Γ(-α) (log n)^γ` for `α ∉ ℕ`. -/
theorem theorem3A_isEquivalent {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) (γ : ℂ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α * logFactor z ^ γ) n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ) := by
  obtain ⟨h, hh, hA⟩ := theorem3A_paperForm hα γ 1
  refine isEquivalent_of_paper_form (isLittleO_one_of_isBigO_log_rpow le_rfl hh) ?_
  filter_upwards [hA] with n hn
  rw [hn]; simp [C3A_zero hα]

/-- **Theorem 3B**, `∼`-part: `f_n ∼ n^{-α-1}/Γ(-α) (log n)^γ (log log n)^δ` for `α ∉ ℕ`. -/
theorem theorem3B_isEquivalent {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) (γ δ : ℂ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α * logFactor z ^ γ * logLogFactor z ^ δ) n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ) := by
  obtain ⟨h, hh, hA⟩ := theorem3B_paperForm hα γ δ 1
  refine isEquivalent_of_paper_form (isLittleO_one_of_isBigO_log_rpow le_rfl hh) ?_
  filter_upwards [hA] with n hn
  rw [hn]; simp [e3B_zero hα]

/-! ### Corollary 3, form (2.27c) -/

/-- **Corollary 3, expansion (2.27c):** under the hypothesis of `transfer_sum`,
`f_n = ∑_j ∑_{k : Re(α_j) + k < A} c_j e_k(α_j)/Γ(-α_j) · n^{-α_j-k-1} + O(n^{-A-1})`,
i.e. a sum of terms `c'_i n^{-α'_i - 1}` with `α'_i ∈ {α_j} + ℕ`, `Re α'_i < A`. -/
theorem corollary3_expansion {f : ℂ → ℂ} {φ η A : ℝ} {m : ℕ} (c α : Fin m → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - ∑ j, c j * (1 - z) ^ α j) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ A)) :
    (fun n : ℕ => coeff f n - ∑ j, ∑ k ∈ Finset.range ⌈A - (α j).re⌉₊,
        c j * eCoeff k (α j) / Gamma (-α j) * (n : ℂ) ^ (-α j - k - 1)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
  have hT := transfer_sum c α hφ hφ' hη hf hO
  -- each binomial coefficient
  have hP : ∀ j, (fun n : ℕ => c j * coeff (fun z : ℂ => (1 - z) ^ α j) n -
      ∑ k ∈ Finset.range ⌈A - (α j).re⌉₊,
        c j * eCoeff k (α j) / Gamma (-α j) * (n : ℂ) ^ (-α j - k - 1)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
    intro j
    set K := ⌈A - (α j).re⌉₊ with hK
    have h1 := (proposition1 (α j) K).const_mul_left (c j)
    have hexp : -(α j).re - 1 - K ≤ -A - 1 := by
      have := Nat.le_ceil (A - (α j).re); rw [← hK] at this; linarith
    have h2 : (fun n : ℕ => (n : ℝ) ^ (-(α j).re - 1 - K)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
    refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [show -α j - k - 1 = -α j - 1 - k by ring,
      show (n : ℂ) ^ (-α j - 1) / Gamma (-α j) * (eCoeff k (α j) / (n : ℂ) ^ k) =
        eCoeff k (α j) / Gamma (-α j) * ((n : ℂ) ^ (-α j - 1) / (n : ℂ) ^ k) by ring,
      ← Complex.cpow_natCast (n : ℂ) k, ← Complex.cpow_sub _ _ hn0]
    ring
  have hS := IsBigO.sum (s := Finset.univ) (fun j _ => hP j)
  refine (hT.add hS).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  ring

end SingularityAnalysis
