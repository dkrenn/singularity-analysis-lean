module

public import SingularityAnalysis.Theorem5Setup
public import SingularityAnalysis.Corollaries

/-!
# Theorem 5 (slowly varying functions)

`O`-, `o`- and `∼`-transfer for the scale `(1-z)^α L(1/(1-z))`, `L` slowly varying in the sense
of (V1), (V2).  The `O`- and `o`-parts are reduced to the weighted transfer theorems (the weight
`x ↦ |L(max x X)|` is a Potter weight by `SVData.potterWeight`), the `∼`-part uses the uniform
master bound `norm_coeff_le_split` for the `n`-dependent functions `f(z) - L(n)(1-z)^α`.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

namespace SVData

variable {L : ℂ → ℂ} {u0 φL : ℝ} {ε : ℝ → ℝ} (hS : SVData L u0 φL ε)
include hS

/-- Near `1` in `Δ(φ', ·)` (`φ' ≥ φ_L`): `|L(1/(1-z))| ≤ 2 |L(max (1/|1-z|) X)|`. -/
lemma eventually_norm_L_le {φ' η : ℝ} (hφ' : φL ≤ φ') (hφ'' : φ' < π) {X : ℝ} (hX : 0 < X) :
    ∀ᶠ z in 𝓝[Delta φ' η] (1 : ℂ),
      ‖L (1 / (1 - z))‖ ≤ 2 * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖ := by
  obtain ⟨U, hU0, hU⟩ := hS.exists_ratio_le (η := 1) one_pos
  have hU1 : 0 < max U X := lt_of_lt_of_le hX (le_max_right _ _)
  have : ∀ᶠ z in 𝓝[Delta φ' η] (1 : ℂ), z ∈ Delta φ' η ∧ z ∈ ball (1 : ℂ) (max U X)⁻¹ :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds 1 (inv_pos.mpr hU1)))
  filter_upwards [this] with z ⟨hz, hzb⟩
  have hr0 : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
  have hr : ‖1 - z‖ < (max U X)⁻¹ := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb; exact hzb
  have hinv : max U X < ‖1 - z‖⁻¹ := by
    rw [lt_inv_comm₀ hU1 hr0]; exact hr
  have hm : max ‖1 - z‖⁻¹ X = ‖1 - z‖⁻¹ :=
    max_eq_left (le_trans (le_max_right _ _) hinv.le)
  rw [hm]
  have h := hS.norm_L_inv_one_sub hU0 hU hφ' hφ'' hz (le_trans (le_max_left _ _) hinv.le)
  have := norm_le_norm_add_norm_sub' (L (1 / (1 - z))) (L ((‖1 - z‖⁻¹ : ℝ) : ℂ))
  linarith

end SVData

lemma natCast_max_eq {X : ℝ} {n : ℕ} (hn : X ≤ n) : (((max (n : ℝ) X : ℝ)) : ℂ) = (n : ℂ) := by
  rw [max_eq_left hn]; push_cast; rfl

/-- **Theorem 5**, `O`-part. -/
theorem theorem5_bigO_weak {f L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
  obtain ⟨u0, φL, ε, hS⟩ := hL.svData
  set φ' := max φ φL with hφ'def
  have hφ'0 : 0 < φ' := lt_of_lt_of_le hφ (le_max_left _ _)
  have hφ'1 : φ' < π / 2 := max_lt hφ' hS.φ_lt
  have hsub : Delta φ' η ⊆ Delta φ η := fun z hz =>
    Delta_subset hφ (le_max_left _ _) hφ'1 le_rfl hz
  obtain ⟨X, hX1, hXu, hG⟩ := hS.exists_gronwall one_pos
  have hw := hS.potterWeight one_pos hX1 hXu hG
  have hev := hS.eventually_norm_L_le (η := η) (le_max_right φ φL) (by linarith)
    (by linarith : (0 : ℝ) < X)
  have hO' : f =O[𝓝[Delta φ' η] 1]
      (fun z => ‖1 - z‖ ^ α * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) := by
    refine (hO.mono (nhdsWithin_mono _ hsub)).trans (IsBigO.of_bound 2 ?_)
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzΔ
    have hr0 : 0 ≤ ‖1 - z‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖ ≤ ‖1 - z‖ ^ α * (2 * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hr0 _)
      _ = 2 * (‖1 - z‖ ^ α * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) := by ring
  have h := transfer_bigO_weighted hw hφ'0 hφ'1 hη (hf.mono hsub) hO'
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)] with n hn
  rw [natCast_max_eq hn]

/-- **Theorem 5**, `o`-part. -/
theorem theorem5_littleO_weak {f L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
  obtain ⟨u0, φL, ε, hS⟩ := hL.svData
  set φ' := max φ φL with hφ'def
  have hφ'0 : 0 < φ' := lt_of_lt_of_le hφ (le_max_left _ _)
  have hφ'1 : φ' < π / 2 := max_lt hφ' hS.φ_lt
  have hsub : Delta φ' η ⊆ Delta φ η := fun z hz =>
    Delta_subset hφ (le_max_left _ _) hφ'1 le_rfl hz
  obtain ⟨X, hX1, hXu, hG⟩ := hS.exists_gronwall one_pos
  have hw := hS.potterWeight one_pos hX1 hXu hG
  have hev := hS.eventually_norm_L_le (η := η) (le_max_right φ φL) (by linarith)
    (by linarith : (0 : ℝ) < X)
  have ho' : f =o[𝓝[Delta φ' η] 1]
      (fun z => ‖1 - z‖ ^ α * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) := by
    refine (ho.mono (nhdsWithin_mono _ hsub)).trans_isBigO (IsBigO.of_bound 2 ?_)
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzΔ
    have hr0 : 0 ≤ ‖1 - z‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖ ≤ ‖1 - z‖ ^ α * (2 * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hr0 _)
      _ = 2 * (‖1 - z‖ ^ α * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) := by ring
  have h := transfer_littleO_weighted hw hφ'0 hφ'1 hη (hf.mono hsub) ho'
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)] with n hn
  rw [natCast_max_eq hn]

namespace SVData

variable {L : ℂ → ℂ} {u0 φL : ℝ} {ε : ℝ → ℝ} (hS : SVData L u0 φL ε)
include hS

/-- Uniform closeness of `L(1/(1-z))` to `L(n)` in the range relevant for `[zⁿ]`:
`|L(1/(1-z)) - L(n)| ≤ e |L(n)| (n r + 1/(n r))`, `r = |1 - z|`. -/
theorem exists_near_diff {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) {φ' : ℝ} (hφ' : φL ≤ φ')
    (hφ'' : φ' < π) :
    ∃ δ0 > 0, ∃ N : ℝ, ∀ n : ℕ, N ≤ n → ∀ η' : ℝ, ∀ z ∈ Delta φ' η', ‖1 - z‖ < δ0 →
      ‖L (1 / (1 - z)) - L n‖ ≤
        e * ‖L n‖ * ((n : ℝ) * ‖1 - z‖ + ((n : ℝ) * ‖1 - z‖)⁻¹) := by
  set H := (2 / e) ^ 2 + 1 with hH
  have hH1 : 1 < H := by have : 0 < (2 / e) ^ 2 := by positivity
                         linarith
  have hlogH : 0 < Real.log H := Real.log_pos hH1
  have hloga : 0 < Real.log (1 + e / 2) := Real.log_pos (by linarith)
  set κ := min (1 / 2) (Real.log (1 + e / 2) / Real.log H) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hloga hlogH)
  have hκ2 : κ ≤ 1 / 2 := min_le_left _ _
  have hHκ : H ^ κ ≤ 1 + e / 2 := by
    calc H ^ κ ≤ H ^ (Real.log (1 + e / 2) / Real.log H) :=
          Real.rpow_le_rpow_of_exponent_le hH1.le (min_le_right _ _)
      _ = 1 + e / 2 := by
          rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogH.ne',
            Real.exp_log (by linarith)]
  obtain ⟨X, hX1, hXu, hG⟩ := hS.exists_gronwall hκ0
  obtain ⟨U, hU0, hU⟩ := hS.exists_ratio_le (η := e / 4) (by positivity)
  have hUX : 0 < max U X := lt_of_lt_of_le (by linarith) (le_max_right U X)
  refine ⟨(max U X)⁻¹, inv_pos.mpr hUX, X, fun n hn η' z hz hzr => ?_⟩
  have hr0 : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
  set r := ‖1 - z‖ with hr
  have hn0 : (0 : ℝ) < n := by linarith
  have hinv : max U X < r⁻¹ := by rw [lt_inv_comm₀ hUX hr0]; exact hzr
  have hrU : U ≤ r⁻¹ := (le_max_left _ _).trans hinv.le
  have hrX : X ≤ r⁻¹ := (le_max_right _ _).trans hinv.le
  have h1 := hS.norm_L_inv_one_sub hU0 hU hφ' hφ'' hz hrU
  have h2 := hG n r⁻¹ hn hrX
  simp only [Complex.ofReal_natCast] at h2
  set M := max (r⁻¹ / n) (n / r⁻¹) with hM
  have hnr : (0 : ℝ) < n * r := mul_pos hn0 hr0
  have hMe : M = max (n * r)⁻¹ (n * r) := by
    rw [hM]; congr 1
    · field_simp
    · field_simp
  have hM1 : 1 ≤ M := by
    rw [hMe]
    rcases le_total (n * r) 1 with h | h
    · exact le_max_of_le_left (one_le_inv_iff₀.mpr ⟨hnr, h⟩)
    · exact le_max_of_le_right h
  have hMS : M ≤ n * r + (n * r)⁻¹ := by
    rw [hMe]; apply max_le <;> linarith [inv_pos.mpr hnr]
  have hLn := norm_nonneg (L n)
  have h3 : ‖L ((r⁻¹ : ℝ) : ℂ)‖ ≤ ‖L n‖ * M ^ κ := by
    have := norm_le_norm_add_norm_sub' (L ((r⁻¹ : ℝ) : ℂ)) (L n)
    linarith
  have hMκ : 1 ≤ M ^ κ := Real.one_le_rpow hM1 hκ0.le
  have htot : ‖L (1 / (1 - z)) - L n‖ ≤ ‖L n‖ * ((e / 4 + 1) * M ^ κ - 1) := by
    calc ‖L (1 / (1 - z)) - L n‖ ≤ ‖L (1 / (1 - z)) - L ((r⁻¹ : ℝ) : ℂ)‖ +
          ‖L ((r⁻¹ : ℝ) : ℂ) - L n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e / 4 * ‖L ((r⁻¹ : ℝ) : ℂ)‖ + ‖L n‖ * (M ^ κ - 1) := add_le_add h1 h2
      _ ≤ e / 4 * (‖L n‖ * M ^ κ) + ‖L n‖ * (M ^ κ - 1) := by gcongr
      _ = ‖L n‖ * ((e / 4 + 1) * M ^ κ - 1) := by ring
  have hkey : (e / 4 + 1) * M ^ κ - 1 ≤ e * M := by
    rcases le_total M H with hMH | hMH
    · have h4 : M ^ κ ≤ 1 + e / 2 := (Real.rpow_le_rpow (by linarith) hMH hκ0.le).trans hHκ
      have hb : (e / 4 + 1) * M ^ κ ≤ (e / 4 + 1) * (1 + e / 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h5 : (e / 4 + 1) * (1 + e / 2) - 1 ≤ e := by nlinarith
      have h6 : e ≤ e * M := le_mul_of_one_le_right he.le hM1
      linarith
    · have hs : M ^ κ ≤ M ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hκ2
      set s := M ^ (1 / 2 : ℝ) with hsdef
      have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
      have hs2 : s ^ 2 = M := by
        rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hsH : 2 / e ≤ s := by
        have : (2 / e) ^ 2 ≤ s ^ 2 := by rw [hs2]; linarith
        exact le_of_sq_le_sq this hs0 |>.trans (le_abs_self s) |>.trans (by rw [abs_of_nonneg hs0])
      have hes : 2 ≤ e * s := by
        rw [div_le_iff₀ he] at hsH; linarith
      have h5 : (e / 4 + 1) * M ^ κ ≤ 2 * s := by
        have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ e / 4 + 1)
        have h7 : (e / 4 + 1) * s ≤ 2 * s := mul_le_mul_of_nonneg_right (by linarith) hs0
        linarith
      have h6 : 2 * s ≤ e * M := by
        rw [← hs2]
        have := mul_le_mul_of_nonneg_right hes hs0
        nlinarith
      linarith
  calc ‖L (1 / (1 - z)) - L n‖ ≤ ‖L n‖ * ((e / 4 + 1) * M ^ κ - 1) := htot
    _ ≤ ‖L n‖ * (e * M) := mul_le_mul_of_nonneg_left hkey hLn
    _ ≤ ‖L n‖ * (e * (n * r + (n * r)⁻¹)) := by gcongr
    _ = e * ‖L n‖ * ((n : ℝ) * r + ((n : ℝ) * r)⁻¹) := by ring

end SVData

set_option maxHeartbeats 4000000 in
/-- **Theorem 5**, `∼`-part (`α ∉ ℕ`). -/
theorem theorem5_isEquivalent_weak {f L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ (α : ℂ) * L (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)) * L n) := by
  obtain ⟨u0, φL, ε, hS⟩ := hL.svData
  set φ' := max φ φL with hφ'def
  have hφ'0 : 0 < φ' := lt_of_lt_of_le hφ (le_max_left _ _)
  have hφ'1 : φ' < π / 2 := max_lt hφ' hS.φ_lt
  have hφ'π : φ' < π := by linarith [Real.pi_pos]
  have hsub : Delta φ' η ⊆ Delta φ η := fun z hz =>
    Delta_subset hφ (le_max_left _ _) hφ'1 le_rfl hz
  have hf' : DifferentiableOn ℂ f (Delta φ' η) := hf.mono hsub
  have hΓ : (Gamma (-(α : ℂ)))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply Complex.Gamma_ne_zero
    intro m hm
    apply hα m
    have := congrArg Complex.re hm
    simpa using this
  -- Grönwall with exponent `1/2`
  obtain ⟨X, hX1, hXu, hG⟩ := hS.exists_gronwall (κ := 1 / 2) (by norm_num)
  have hX0 : (0 : ℝ) < X := by linarith
  have hw := hS.potterWeight (by norm_num) hX1 hXu hG
  have hLX : 0 < ‖L X‖ := norm_pos_iff.mpr (hS.good (w := (X : ℂ)) (by
    rw [Complex.ofReal_re]; linarith)).1
  have hLlow : ∀ n : ℕ, X ≤ n → ‖L X‖ * X ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖L n‖ := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h := hG n X hn le_rfl
    have hm : max (X / n) (n / X) = n / X := by
      apply max_eq_right; rw [div_le_div_iff₀ hn0 hX0]; nlinarith
    rw [hm] at h
    have h1 : ‖L X‖ ≤ ‖L ((n : ℝ) : ℂ)‖ * (n / X) ^ (1 / 2 : ℝ) := by
      have := norm_le_norm_add_norm_sub' (L X) (L ((n : ℝ) : ℂ))
      linarith
    push_cast at h1
    rw [Real.div_rpow hn0.le hX0.le] at h1
    have hX2 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have hn2 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
    rw [Real.rpow_neg hn0.le]
    rw [mul_div_assoc', le_div_iff₀ hX2] at h1
    rw [mul_inv_le_iff₀ hn2]
    linarith
  -- the comparison function `L(n) [zⁿ](1-z)^α`
  set cα : ℕ → ℂ := fun n => coeff (fun z : ℂ => (1 - z) ^ (α : ℂ)) n with hcα
  -- (1) `f(z) = O(|1-z|^{α - 1/2})` near `1`, hence a global bound on the contour
  have hev2 := hS.eventually_norm_L_le (η := η) (le_max_right φ φL) hφ'π hX0
  have hOw : f =O[𝓝[Delta φ' η] 1]
      (fun z => ‖1 - z‖ ^ α * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) := by
    refine ((hsim.isBigO).mono (nhdsWithin_mono _ hsub)).trans (IsBigO.of_bound 2 ?_)
    filter_upwards [hev2] with z hz
    have hr0 : 0 ≤ ‖1 - z‖ := norm_nonneg _
    rw [norm_mul, Complex.norm_cpow_real, Real.norm_of_nonneg (by positivity)]
    calc ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖ ≤ ‖1 - z‖ ^ α * (2 * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hr0 _)
      _ = 2 * (‖1 - z‖ ^ α * ‖L ((max ‖1 - z‖⁻¹ X : ℝ) : ℂ)‖) := by ring
  have hOr := isBigO_rpow_of_weighted hw hOw
  obtain ⟨φ1, η1, P, hφφ1, hφ1, hη1, hη1η, hPre, hPre1, hPim, hP⟩ :=
    exists_contour_data hφ'0 hφ'1 hη
  obtain ⟨K', hK'0, hK'⟩ := exists_global_bound hφ'0 hφφ1 hφ1 hη1 hη1η hf' hOr
  -- (2) the main estimate
  have hfa : AnalyticAt ℂ f 0 := analyticAt_zero_of_differentiableOn_Delta hφ'0 hφ'1 hη hf'
  have hga : AnalyticAt ℂ (fun z : ℂ => (1 - z) ^ (α : ℂ)) 0 := analyticAt_one_sub_cpow _
  have hmain : (fun n : ℕ => coeff f n - L n * cα n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
    rw [isLittleO_iff]
    intro c hc
    set D := splitD P (α + 1) + splitD P (α - 1) with hD
    have hD0 : 0 ≤ D := add_nonneg (splitD_nonneg hPre hPim _) (splitD_nonneg hPre hPim _)
    set e := min (c / (8 * (D + 1))) 1 with he
    have he0 : 0 < e := lt_min (by positivity) one_pos
    have he1 : e ≤ 1 := min_le_right _ _
    have heD : 3 * e * D ≤ c / 2 := by
      have : e ≤ c / (8 * (D + 1)) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    -- (i) from `f ∼ g`
    have hsim' := (hsim.isLittleO.mono (nhdsWithin_mono _ hsub)).def he0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsim'
    obtain ⟨δ1, hδ1, hsim'⟩ := hsim'
    obtain ⟨δ2, hδ2, N2, hnear2⟩ := hS.exists_near_diff he0 he1 (le_max_right φ φL) hφ'π
    obtain ⟨δ3, hδ3, N3, hnear3⟩ := hS.exists_near_diff one_pos le_rfl (le_max_right φ φL) hφ'π
    set δ := min (min δ1 δ2) (min δ3 (P.re - 1)) with hδ
    have hδ0 : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (by linarith))
    have hδP : δ ≤ P.re - 1 := (min_le_right _ _).trans (min_le_right _ _)
    -- far constants
    set A := K' * max (δ ^ (α - 1 / 2)) ((2 + η1) ^ (α - 1 / 2)) with hA
    set B := max (δ ^ α) ((2 + η1) ^ α) with hB
    have hA0 : 0 ≤ A := mul_nonneg hK'0 (le_max_of_le_left (Real.rpow_nonneg hδ0.le _))
    have hB0 : 0 ≤ B := le_max_of_le_left (Real.rpow_nonneg hδ0.le _)
    have hR1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
    set q := (P.re - 1) * (δ / (4 * (‖P‖ + 1))) / 2 with hq
    have hq0 : 0 < q := by
      have : 0 < P.re - 1 := by linarith
      positivity
    have hlP : 0 < Real.log ‖P‖ := Real.log_pos hR1
    set c0 := ‖L X‖ * X ^ (1 / 2 : ℝ) with hc0
    have hc00 : 0 < c0 := by positivity
    -- exponentially small terms
    have hE1 := (exp_neg_mul_isLittleO hq0 (-α - 1 - 1 / 2)).def
      (show 0 < c / 16 * c0 / ((‖P‖ + 1) * Real.exp 3 * A / π + 1) by positivity)
    have hE2 := (exp_neg_mul_isLittleO hlP (-α - 1 - 1 / 2)).def
      (show 0 < c / 16 * c0 / (A + 1) by positivity)
    have hE3 := (exp_neg_mul_isLittleO hq0 (-α - 1)).def
      (show 0 < c / 16 / ((‖P‖ + 1) * Real.exp 3 * B / π + 1) by positivity)
    have hE4 := (exp_neg_mul_isLittleO hlP (-α - 1)).def
      (show 0 < c / 16 / (B + 1) by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (‖P‖ + 1) / δ)
    filter_upwards [hE1, hE2, hE3, hE4, eventually_ge_atTop (max N 2),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (max N2 N3) X))]
      with n hn1 hn2 hn3 hn4 hnN hnX
    have hn2' : 2 ≤ n := le_of_max_le_right hnN
    have hnN' : N ≤ n := le_of_max_le_left hnN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnN2 : N2 ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hnX)
    have hnN3 : N3 ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hnX)
    have hnXX : X ≤ (n : ℝ) := (le_max_right _ _).trans hnX
    have hnδ : 1 / (n : ℝ) ≤ δ / (4 * (‖P‖ + 1)) := by
      rw [div_le_div_iff₀ hnpos (by positivity)]
      have : 4 * (‖P‖ + 1) / δ < n := lt_of_lt_of_le hN (by exact_mod_cast hnN')
      rw [div_lt_iff₀ hδ0] at this
      linarith
    set Ln := ‖L n‖ with hLn
    have hLn0 : 0 ≤ Ln := norm_nonneg _
    have hLnlow : c0 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Ln := hLlow n hnXX
    -- the function `F_n`
    set F : ℂ → ℂ := fun z => f z - L n * (1 - z) ^ (α : ℂ) with hF
    have hFd : DifferentiableOn ℂ F (Delta φ' η) :=
      hf'.sub ((differentiableOn_one_sub_cpow hφ'0 hφ'π (α : ℂ)).const_mul _)
    have hK1 : 0 ≤ 3 * e * Ln * (n : ℝ) ^ (1 : ℝ) := by positivity
    have hK2 : 0 ≤ 3 * e * Ln * (n : ℝ) ^ (-(1 : ℝ)) := by positivity
    have hMn : 0 ≤ A + Ln * B := by positivity
    have hnear : ∀ z ∈ Delta φ1 η1, ‖1 - z‖ < δ →
        ‖F z‖ ≤ (3 * e * Ln * (n : ℝ) ^ (1 : ℝ)) * ‖1 - z‖ ^ (α + 1) +
          (3 * e * Ln * (n : ℝ) ^ (-(1 : ℝ))) * ‖1 - z‖ ^ (α - 1) := by
      intro z hz hzδ
      have hzΔ : z ∈ Delta φ' η := Delta_subset hφ'0 hφφ1.le hφ1 hη1η.le hz
      have hzΔ0 : z ∈ Delta φ η := hsub hzΔ
      set r := ‖1 - z‖ with hr
      have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
      have hnr : 0 < (n : ℝ) * r := mul_pos hnpos hr0
      set S := (n : ℝ) * r + ((n : ℝ) * r)⁻¹ with hS'
      have hS2 : 1 ≤ S := by
        have : 0 < ((n : ℝ) * r)⁻¹ := inv_pos.mpr hnr
        rcases le_total ((n : ℝ) * r) 1 with h | h
        · have : 1 ≤ ((n : ℝ) * r)⁻¹ := one_le_inv_iff₀.mpr ⟨hnr, h⟩
          linarith
        · linarith
      have hδ1' : r < δ1 := lt_of_lt_of_le hzδ ((min_le_left _ _).trans (min_le_left _ _))
      have hδ2' : r < δ2 := lt_of_lt_of_le hzδ ((min_le_left _ _).trans (min_le_right _ _))
      have hδ3' : r < δ3 := lt_of_lt_of_le hzδ ((min_le_right _ _).trans (min_le_left _ _))
      have hfg := hsim' (by rw [dist_eq_norm, norm_sub_rev]; exact hδ1') hzΔ
      have hd2 := hnear2 n hnN2 η z hzΔ hδ2'
      have hd3 := hnear3 n hnN3 η z hzΔ hδ3'
      have hcp : ‖(1 - z) ^ (α : ℂ)‖ = r ^ α := Complex.norm_cpow_real _ _
      have hLw : ‖L (1 / (1 - z))‖ ≤ 2 * Ln * S := by
        have := norm_le_norm_add_norm_sub' (L (1 / (1 - z))) (L n)
        nlinarith
      have hsplit : F z = (f z - (1 - z) ^ (α : ℂ) * L (1 / (1 - z))) +
          (1 - z) ^ (α : ℂ) * (L (1 / (1 - z)) - L n) := by simp only [hF]; ring
      have hrS : r ^ α * S = (n : ℝ) ^ (1 : ℝ) * r ^ (α + 1) + (n : ℝ) ^ (-(1 : ℝ)) * r ^ (α - 1) := by
        rw [hS', Real.rpow_one, Real.rpow_neg_one, Real.rpow_add hr0, Real.rpow_sub hr0,
          Real.rpow_one, mul_inv]
        field_simp
      rw [hsplit]
      calc ‖(f z - (1 - z) ^ (α : ℂ) * L (1 / (1 - z))) +
            (1 - z) ^ (α : ℂ) * (L (1 / (1 - z)) - L n)‖ ≤
          ‖f z - (1 - z) ^ (α : ℂ) * L (1 / (1 - z))‖ +
            ‖(1 - z) ^ (α : ℂ) * (L (1 / (1 - z)) - L n)‖ := norm_add_le _ _
        _ ≤ e * (r ^ α * (2 * Ln * S)) + r ^ α * (e * Ln * S) := by
            apply add_le_add
            · refine hfg.trans ?_
              rw [norm_mul, hcp]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hLw (Real.rpow_nonneg hr0.le _)) he0.le
            · rw [norm_mul, hcp]
              exact mul_le_mul_of_nonneg_left hd2 (Real.rpow_nonneg hr0.le _)
        _ = 3 * e * Ln * (r ^ α * S) := by ring
        _ = _ := by rw [hrS]; ring
    have hfar : ∀ z ∈ Delta φ1 η1, δ ≤ ‖1 - z‖ → ‖F z‖ ≤ A + Ln * B := by
      intro z hz hzδ
      have hup : ‖1 - z‖ ≤ 2 + η1 := by
        calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ 2 + η1 := by rw [norm_one]; linarith [hz.1]
      have h1 : ‖f z‖ ≤ A :=
        (hK' z hz).trans (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem hδ0 hzδ hup) hK'0)
      have h2 : ‖(1 - z) ^ (α : ℂ)‖ ≤ B := by
        rw [Complex.norm_cpow_real]; exact rpow_le_max_of_mem hδ0 hzδ hup
      calc ‖F z‖ ≤ ‖f z‖ + ‖L n * (1 - z) ^ (α : ℂ)‖ := norm_sub_le _ _
        _ ≤ A + Ln * B := by
            rw [norm_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hLn0)
    have h := norm_coeff_le_split hφ'0 hφφ1.le hφ1 hη1 hη1η.le hPre hPre1 hPim hP hFd hδ0 hδP
      hn2' hnδ hK1 hK2 hMn hnear hfar
    have hcoeffF : coeff F n = coeff f n - L n * cα n := by
      rw [hF, coeff_sub (f := f) (g := fun z => L n * (1 - z) ^ (α : ℂ)) hfa
        (analyticAt_const.mul hga), coeff_const_mul (L n) (fun z => (1 - z) ^ (α : ℂ))]
    rw [← hcoeffF]
    have hg0 : 0 ≤ (n : ℝ) ^ (-α - 1) * Ln := by positivity
    rw [Real.norm_of_nonneg hg0]
    -- main part
    have e1 : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 1) - 1) = (n : ℝ) ^ (-α - 1) := by
      rw [← Real.rpow_add hnpos]; ring_nf
    have e2 : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(α - 1) - 1) = (n : ℝ) ^ (-α - 1) := by
      rw [← Real.rpow_add hnpos]; ring_nf
    have hmainpart : splitD P (α + 1) * (3 * e * Ln * (n : ℝ) ^ (1 : ℝ)) *
        (n : ℝ) ^ (-(α + 1) - 1) + splitD P (α - 1) * (3 * e * Ln * (n : ℝ) ^ (-(1 : ℝ))) *
        (n : ℝ) ^ (-(α - 1) - 1) = 3 * e * D * ((n : ℝ) ^ (-α - 1) * Ln) := by
      calc _ = 3 * e * Ln * (splitD P (α + 1) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 1) - 1)) +
            splitD P (α - 1) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(α - 1) - 1))) := by ring
        _ = _ := by rw [e1, e2, hD]; ring
    -- exponential parts
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg
      hnpos.le _)] at hn1 hn2 hn3 hn4
    have hlow2 : c0 * (n : ℝ) ^ (-α - 1 - 1 / 2) ≤ (n : ℝ) ^ (-α - 1) * Ln := by
      have : (n : ℝ) ^ (-α - 1 - 1 / 2) = (n : ℝ) ^ (-α - 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hnpos]; ring_nf
      rw [this]
      have := mul_le_mul_of_nonneg_left hLnlow (Real.rpow_nonneg hnpos.le (-α - 1))
      linarith
    set E1 := Real.exp (-q * n)
    set E2 := Real.exp (-Real.log ‖P‖ * n)
    have hE1n := (Real.exp_pos (-q * n)).le
    have hE2n := (Real.exp_pos (-Real.log ‖P‖ * n)).le
    set W := (n : ℝ) ^ (-α - 1) * Ln with hW
    have hX1' : (‖P‖ + 1) * Real.exp 3 * A / π * E1 ≤ c / 16 * W := by
      have h0 : 0 ≤ (‖P‖ + 1) * Real.exp 3 * A / π := by positivity
      have := mul_le_mul_of_nonneg_left hn1 h0
      calc (‖P‖ + 1) * Real.exp 3 * A / π * E1 ≤ ((‖P‖ + 1) * Real.exp 3 * A / π) *
            (c / 16 * c0 / ((‖P‖ + 1) * Real.exp 3 * A / π + 1) * (n : ℝ) ^ (-α - 1 - 1 / 2)) :=
            this
        _ ≤ c / 16 * (c0 * (n : ℝ) ^ (-α - 1 - 1 / 2)) := by
            rw [show ((‖P‖ + 1) * Real.exp 3 * A / π) * (c / 16 * c0 /
              ((‖P‖ + 1) * Real.exp 3 * A / π + 1) * (n : ℝ) ^ (-α - 1 - 1 / 2)) =
              (((‖P‖ + 1) * Real.exp 3 * A / π) / ((‖P‖ + 1) * Real.exp 3 * A / π + 1)) *
              (c / 16 * (c0 * (n : ℝ) ^ (-α - 1 - 1 / 2))) by ring]
            have : ((‖P‖ + 1) * Real.exp 3 * A / π) / ((‖P‖ + 1) * Real.exp 3 * A / π + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have hpos : 0 ≤ c / 16 * (c0 * (n : ℝ) ^ (-α - 1 - 1 / 2)) := by positivity
            nlinarith
        _ ≤ c / 16 * W := by gcongr
    have hX2' : A * E2 ≤ c / 16 * W := by
      have := mul_le_mul_of_nonneg_left hn2 hA0
      calc A * E2 ≤ A * (c / 16 * c0 / (A + 1) * (n : ℝ) ^ (-α - 1 - 1 / 2)) := this
        _ ≤ c / 16 * (c0 * (n : ℝ) ^ (-α - 1 - 1 / 2)) := by
            rw [show A * (c / 16 * c0 / (A + 1) * (n : ℝ) ^ (-α - 1 - 1 / 2)) =
              (A / (A + 1)) * (c / 16 * (c0 * (n : ℝ) ^ (-α - 1 - 1 / 2))) by ring]
            have : A / (A + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have hpos : 0 ≤ c / 16 * (c0 * (n : ℝ) ^ (-α - 1 - 1 / 2)) := by positivity
            nlinarith
        _ ≤ c / 16 * W := by gcongr
    have hX3' : (‖P‖ + 1) * Real.exp 3 * (Ln * B) / π * E1 ≤ c / 16 * W := by
      have h0 : 0 ≤ (‖P‖ + 1) * Real.exp 3 * B / π := by positivity
      have := mul_le_mul_of_nonneg_left hn3 h0
      have h3 : (‖P‖ + 1) * Real.exp 3 * B / π * E1 ≤ c / 16 * (n : ℝ) ^ (-α - 1) := by
        calc (‖P‖ + 1) * Real.exp 3 * B / π * E1 ≤ ((‖P‖ + 1) * Real.exp 3 * B / π) *
              (c / 16 / ((‖P‖ + 1) * Real.exp 3 * B / π + 1) * (n : ℝ) ^ (-α - 1)) := this
          _ ≤ c / 16 * (n : ℝ) ^ (-α - 1) := by
              rw [show ((‖P‖ + 1) * Real.exp 3 * B / π) * (c / 16 /
                ((‖P‖ + 1) * Real.exp 3 * B / π + 1) * (n : ℝ) ^ (-α - 1)) =
                (((‖P‖ + 1) * Real.exp 3 * B / π) / ((‖P‖ + 1) * Real.exp 3 * B / π + 1)) *
                (c / 16 * (n : ℝ) ^ (-α - 1)) by ring]
              have : ((‖P‖ + 1) * Real.exp 3 * B / π) /
                  ((‖P‖ + 1) * Real.exp 3 * B / π + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              have hpos : 0 ≤ c / 16 * (n : ℝ) ^ (-α - 1) := by positivity
              nlinarith
      calc (‖P‖ + 1) * Real.exp 3 * (Ln * B) / π * E1 =
            Ln * ((‖P‖ + 1) * Real.exp 3 * B / π * E1) := by ring
        _ ≤ Ln * (c / 16 * (n : ℝ) ^ (-α - 1)) := mul_le_mul_of_nonneg_left h3 hLn0
        _ = c / 16 * W := by rw [hW]; ring
    have hX4' : Ln * B * E2 ≤ c / 16 * W := by
      have := mul_le_mul_of_nonneg_left hn4 hB0
      have h4 : B * E2 ≤ c / 16 * (n : ℝ) ^ (-α - 1) := by
        calc B * E2 ≤ B * (c / 16 / (B + 1) * (n : ℝ) ^ (-α - 1)) := this
          _ ≤ c / 16 * (n : ℝ) ^ (-α - 1) := by
              rw [show B * (c / 16 / (B + 1) * (n : ℝ) ^ (-α - 1)) =
                (B / (B + 1)) * (c / 16 * (n : ℝ) ^ (-α - 1)) by ring]
              have : B / (B + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              have hpos : 0 ≤ c / 16 * (n : ℝ) ^ (-α - 1) := by positivity
              nlinarith
      calc Ln * B * E2 = Ln * (B * E2) := by ring
        _ ≤ Ln * (c / 16 * (n : ℝ) ^ (-α - 1)) := mul_le_mul_of_nonneg_left h4 hLn0
        _ = c / 16 * W := by rw [hW]; ring
    have hsplitexp : (‖P‖ + 1) * Real.exp 3 * (A + Ln * B) / π * E1 + (A + Ln * B) * E2 =
        (‖P‖ + 1) * Real.exp 3 * A / π * E1 + A * E2 +
        ((‖P‖ + 1) * Real.exp 3 * (Ln * B) / π * E1 + Ln * B * E2) := by ring
    have hW0 : 0 ≤ W := hg0
    calc ‖coeff F n‖ ≤ _ := h
      _ = 3 * e * D * W + ((‖P‖ + 1) * Real.exp 3 * (A + Ln * B) / π * E1 +
            (A + Ln * B) * E2) := by rw [hmainpart]; ring
      _ ≤ c / 2 * W + (c / 16 * W + c / 16 * W + (c / 16 * W + c / 16 * W)) := by
          rw [hsplitexp]
          gcongr
      _ ≤ c * W := by nlinarith
  -- (3) the comparison `L(n) [zⁿ](1-z)^α ∼ n^{-α-1} L(n)/Γ(-α)`
  set T : ℕ → ℂ := fun n => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)) * L n with hT
  have hLne : ∀ᶠ n : ℕ in atTop, L n ≠ 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)] with n hn
    have := (hS.good (w := ((n : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)).1
    simpa using this
  have hcomp : (fun n : ℕ => L n * cα n) ~[atTop] T := by
    apply isEquivalent_of_tendsto_one
    have h1 := tendsto_coeff_one_sub_cpow (α : ℂ)
    have h2 : Tendsto (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ (α : ℂ)) n *
        (n : ℂ) ^ ((α : ℂ) + 1) * Gamma (-(α : ℂ))) atTop (𝓝 1) := by
      have hΓ' : Gamma (-(α : ℂ)) ≠ 0 := fun h => hΓ (by rw [h, inv_zero])
      have := h1.mul_const (Gamma (-(α : ℂ)))
      rwa [inv_mul_cancel₀ hΓ'] at this
    refine h2.congr' ?_
    filter_upwards [hLne, eventually_ge_atTop 1] with n hLn hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hΓ' : Gamma (-(α : ℂ)) ≠ 0 := fun h => hΓ (by rw [h, inv_zero])
    have hpow : (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) * (n : ℂ) ^ ((α : ℂ) + 1) = 1 := by
      rw [← cpow_add _ _ hn0]; push_cast; ring_nf; exact cpow_zero _
    have hpow0 : (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hpow; exact zero_ne_one hpow
    have hTne : T n ≠ 0 := by
      simp only [hT]
      exact mul_ne_zero (div_ne_zero hpow0 hΓ') hLn
    have hΓinv : Gamma (-(α : ℂ)) * (Gamma (-(α : ℂ)))⁻¹ = 1 := mul_inv_cancel₀ hΓ'
    show coeff (fun z : ℂ => (1 - z) ^ (α : ℂ)) n * (n : ℂ) ^ ((α : ℂ) + 1) * Gamma (-(α : ℂ)) =
      L n * cα n / T n
    rw [eq_div_iff hTne]
    simp only [hT, hcα, div_eq_mul_inv]
    set c := coeff (fun z : ℂ => (1 - z) ^ (α : ℂ)) n
    linear_combination (c * L n * Gamma (-(α : ℂ)) * (Gamma (-(α : ℂ)))⁻¹) * hpow +
      (c * L n) * hΓinv
  -- (4) conclusion
  have hTnorm : (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) =O[atTop] T := by
    refine IsBigO.of_bound ‖Gamma (-(α : ℂ))‖ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hΓ' : Gamma (-(α : ℂ)) ≠ 0 := fun h => hΓ (by rw [h, inv_zero])
    simp only [hT]
    rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_div,
      norm_natCast_cpow_of_pos (by omega)]
    simp only [Complex.ofReal_re]
    field_simp
    rfl
  have hfo : (fun n : ℕ => coeff f n - L n * cα n) =o[atTop] (fun n : ℕ => L n * cα n) :=
    (hmain.trans_isBigO hTnorm).trans_isBigO hcomp.symm.isBigO
  have hfe : (fun n : ℕ => coeff f n) ~[atTop] (fun n : ℕ => L n * cα n) := hfo
  exact hfe.trans hcomp

/-! ### Theorem 5 with the hypotheses (V1), (V2) of the paper

These follow from the `_weak` versions, which only use (V1) and the first half of (V2). -/

/-- **Theorem 5**, `O`-part, with (V1), (V2) as in the paper. -/
theorem theorem5_bigO {f L : ℂ → ℂ} (hL : SlowlyVarying L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) :=
  theorem5_bigO_weak hL.toWeak hφ hφ' hη hf hO

/-- **Theorem 5**, `o`-part, with (V1), (V2) as in the paper. -/
theorem theorem5_littleO {f L : ℂ → ℂ} (hL : SlowlyVarying L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) :=
  theorem5_littleO_weak hL.toWeak hφ hφ' hη hf ho

/-- **Theorem 5**, `∼`-part (`α ∉ ℕ`), with (V1), (V2) as in the paper. -/
theorem theorem5_isEquivalent {f L : ℂ → ℂ} (hL : SlowlyVarying L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ (α : ℂ) * L (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)) * L n) :=
  theorem5_isEquivalent_weak hL.toWeak hφ hφ' hη hf hα hsim

end SingularityAnalysis
