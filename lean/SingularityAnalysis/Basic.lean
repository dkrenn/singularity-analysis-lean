module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Singularity analysis (Flajolet–Odlyzko 1990): basic definitions

This file sets up the objects used throughout the formalization of

  P. Flajolet, A. Odlyzko, *Singularity analysis of generating functions*,
  SIAM J. Discrete Math. 3 (1990), 216–240.

* `SingularityAnalysis.Delta φ η` : the (open) Δ-domain
  `Δ(φ, η) = {z : |z| < 1 + η, z ≠ 1, |Arg(z - 1)| > φ}` of (2.5).
  We encode the angular condition by the equivalent *linear-trigonometric* inequality
  `(Re z - 1) sin φ < |Im z| cos φ`, see `mem_Delta_iff_arg` for the equivalence with the
  formulation via `Complex.arg` used in the paper.
* `SingularityAnalysis.coeff f n = [zⁿ] f(z)`, the `n`-th Taylor coefficient at `0`.

We also prove the elementary geometric facts needed later:
`Delta` is open, star-convex with respect to `0`, monotone in its parameters, and an
`O`-hypothesis near `1` upgrades to a global bound on a slightly smaller Δ-domain
(first paragraph of the proof of Theorem 1).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The open Δ-domain `Δ(φ, η) = {z : |z| < 1 + η, z ≠ 1, |Arg(z-1)| > φ}`, written with the
equivalent condition `(Re z - 1) sin φ < |Im z| cos φ` (valid for `0 < φ < π`, see
`mem_Delta_iff_arg`). -/
def Delta (φ η : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 + η ∧ (z.re - 1) * Real.sin φ < |z.im| * Real.cos φ}

/-- The `n`-th Taylor coefficient `[zⁿ] f(z)` of `f` at the origin. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

lemma isOpen_Delta (φ η : ℝ) : IsOpen (Delta φ η) := by
  have h1 : IsOpen {z : ℂ | ‖z‖ < 1 + η} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {z : ℂ | (z.re - 1) * Real.sin φ < |z.im| * Real.cos φ} :=
    isOpen_lt ((continuous_re.sub continuous_const).mul continuous_const)
      ((continuous_abs.comp continuous_im).mul continuous_const)
  exact h1.inter h2

lemma mem_Delta {φ η : ℝ} {z : ℂ} :
    z ∈ Delta φ η ↔ ‖z‖ < 1 + η ∧ (z.re - 1) * Real.sin φ < |z.im| * Real.cos φ := Iff.rfl

lemma one_notMem_Delta (φ η : ℝ) : (1 : ℂ) ∉ Delta φ η := by
  intro h; simp [mem_Delta] at h

lemma ne_one_of_mem_Delta {φ η : ℝ} {z : ℂ} (hz : z ∈ Delta φ η) : z ≠ 1 := by
  rintro rfl; exact one_notMem_Delta φ η hz

lemma zero_mem_Delta {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π) (hη : 0 < η) :
    (0 : ℂ) ∈ Delta φ η := by
  have := Real.sin_pos_of_pos_of_lt_pi hφ hφ'
  refine ⟨by simp; linarith, ?_⟩
  simp; linarith

lemma conj_mem_Delta {φ η : ℝ} {z : ℂ} : (starRingEnd ℂ) z ∈ Delta φ η ↔ z ∈ Delta φ η := by
  simp [mem_Delta, abs_neg]

/-- Comparison of the angular conditions for two angles `φ < φ'`. -/
lemma cone_strict {u v φ φ' : ℝ} (hφ : 0 < φ) (hφφ' : φ < φ') (hφ' : φ' < π / 2)
    (h : u * Real.sin φ' ≤ |v| * Real.cos φ') (hne : u ≠ 0 ∨ v ≠ 0) :
    u * Real.sin φ < |v| * Real.cos φ := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc' : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsub : 0 < Real.sin φ' * Real.cos φ - Real.cos φ' * Real.sin φ := by
    rw [← Real.sin_sub]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have : u * Real.sin φ < 0 := mul_neg_of_neg_of_pos hu hs
    nlinarith [abs_nonneg v]
  · subst hu
    have hv : v ≠ 0 := hne.resolve_left (fun h => h rfl)
    have : 0 < |v| := abs_pos.mpr hv
    simpa using mul_pos this hc
  · have key : u * Real.sin φ * Real.cos φ' < u * Real.sin φ' * Real.cos φ := by
      nlinarith [mul_pos hu hsub]
    have h2 : u * Real.sin φ' * Real.cos φ ≤ |v| * Real.cos φ' * Real.cos φ :=
      mul_le_mul_of_nonneg_right h hc.le
    have h3 : u * Real.sin φ * Real.cos φ' < |v| * Real.cos φ * Real.cos φ' := by linarith
    exact lt_of_mul_lt_mul_right h3 hc'.le

/-- `Δ(φ', η') ⊆ Δ(φ, η)` whenever `φ ≤ φ'` and `η' ≤ η`. -/
lemma Delta_subset {φ η φ' η' : ℝ} (hφ : 0 < φ) (hφφ' : φ ≤ φ') (hφ' : φ' < π / 2)
    (hηη' : η' ≤ η) : Delta φ' η' ⊆ Delta φ η := by
  intro z ⟨h1, h2⟩
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le hφφ' with rfl | hlt
  · exact h2
  · refine cone_strict hφ hlt hφ' h2.le ?_
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at h2
    simp at h2

/-- `Δ(φ, η)` is star-convex with respect to the origin. -/
lemma starConvex_Delta {φ η : ℝ} (hφ : 0 < φ) (hφ2 : φ < π / 2) (hη : 0 < η) :
    StarConvex ℝ 0 (Delta φ η) := by
  intro z hz a b ha hb hab
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  simp only [smul_zero, zero_add]
  obtain ⟨h1, h2⟩ := hz
  have hb1 : b ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hb]
    calc b * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ < 1 + η := by linarith
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero, abs_mul, abs_of_nonneg hb]
    rcases eq_or_lt_of_le hb1 with rfl | hb1'
    · simpa using h2
    · nlinarith [mul_le_mul_of_nonneg_left h2.le hb, mul_pos (sub_pos.2 hb1') hs]

/-! ### Elementary rpow bounds -/

lemma rpow_le_max_of_mem {x a b α : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with h | h
  · exact le_max_of_le_right (Real.rpow_le_rpow (by linarith) hxb h)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha hax h)

lemma min_le_rpow_of_mem {x a b α : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (a ^ α) (b ^ α) ≤ x ^ α := by
  rcases le_total 0 α with h | h
  · exact min_le_of_left_le (Real.rpow_le_rpow ha.le hax h)
  · exact min_le_of_right_le (Real.rpow_le_rpow_of_nonpos (by linarith) hxb h)

/-- If `c X ≤ Y ≤ C X` with `X, c > 0`, then `Y ^ α ≤ max (c ^ α) (C ^ α) * X ^ α`. -/
lemma rpow_le_of_two_sided {X Y c C α : ℝ} (hX : 0 < X) (hc : 0 < c)
    (h1 : c * X ≤ Y) (h2 : Y ≤ C * X) : Y ^ α ≤ max (c ^ α) (C ^ α) * X ^ α := by
  have hcX : 0 < c * X := mul_pos hc hX
  have hC : 0 ≤ C := by
    by_contra hneg; push Not at hneg; nlinarith
  calc Y ^ α ≤ max ((c * X) ^ α) ((C * X) ^ α) := rpow_le_max_of_mem hcX h1 h2
    _ = max (c ^ α) (C ^ α) * X ^ α := by
      rw [Real.mul_rpow hc.le hX.le, Real.mul_rpow hC hX.le, max_mul_of_nonneg _ _
        (Real.rpow_nonneg hX.le _)]

/-! ### From a local `O`-estimate to a global bound -/

/-- First step of the proof of Theorem 1: if `f` is analytic in `Δ(φ, η)` and
`f(z) = O(|1 - z|^α)` as `z → 1` in `Δ(φ, η)`, then on every smaller domain
`Δ(φ', η')` (`φ < φ' < π/2`, `η' < η`) we have the global bound `|f(z)| ≤ K |1-z|^α`. -/
theorem exists_global_bound {f : ℂ → ℂ} {φ η φ' η' α : ℝ}
    (hφ : 0 < φ) (hφφ' : φ < φ') (hφ' : φ' < π / 2) (hη' : 0 < η') (hηη' : η' < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ Delta φ' η', ‖f z‖ ≤ K * ‖1 - z‖ ^ α := by
  obtain ⟨C, hC⟩ := hO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hC⟩ := hC
  -- the compact part away from `1`
  set S : Set ℂ := {z | ‖z‖ ≤ 1 + η' ∧ (z.re - 1) * Real.sin φ' ≤ |z.im| * Real.cos φ'
    ∧ δ / 2 ≤ ‖z - 1‖} with hS
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · refine (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le ((continuous_re.sub continuous_const).mul continuous_const)
          ((continuous_abs.comp continuous_im).mul continuous_const)).inter
          (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + η')).subset
        (fun z hz => by simpa using hz.1)
  have hSsub : S ⊆ Delta φ η := by
    intro z ⟨h1, h2, h3⟩
    refine ⟨by linarith, cone_strict hφ hφφ' hφ' h2 ?_⟩
    by_contra hcon
    push Not at hcon
    have : z - 1 = 0 := by
      apply Complex.ext <;> simp [hcon.1, hcon.2]
    rw [this, norm_zero] at h3
    linarith
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn (hf.continuousOn.mono hSsub)
  set m : ℝ := min ((δ / 2) ^ α) ((2 + η') ^ α) with hm
  have hm0 : 0 < m := lt_min (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨max C (max M 0 / m), le_max_of_le_right (div_nonneg (le_max_right _ _) hm0.le), ?_⟩
  intro z hz
  have hzΔ : z ∈ Delta φ η := Delta_subset hφ hφφ'.le hφ' hηη'.le hz
  have hpow : 0 ≤ ‖1 - z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hnear : dist z 1 < δ
  · have := hC hnear hzΔ
    rw [Real.norm_of_nonneg hpow] at this
    calc ‖f z‖ ≤ C * ‖1 - z‖ ^ α := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
  · push Not at hnear
    rw [dist_eq_norm] at hnear
    have hzS : z ∈ S := by
      refine ⟨hz.1.le, hz.2.le, by linarith⟩
    have hlow : m ≤ ‖1 - z‖ ^ α := by
      apply min_le_rpow_of_mem (by linarith)
      · rw [norm_sub_rev]; linarith
      · calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ 2 + η' := by simp; linarith [hz.1]
    calc ‖f z‖ ≤ max M 0 := (hM z hzS).trans (le_max_left _ _)
      _ = max M 0 / m * m := by rw [div_mul_cancel₀ _ hm0.ne']
      _ ≤ max M 0 / m * ‖1 - z‖ ^ α :=
          mul_le_mul_of_nonneg_left hlow (div_nonneg (le_max_right _ _) hm0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow

/-! ### Relation with the formulation via `Complex.arg` -/

/-- Our `Delta` coincides with the paper's `{ |z| < 1 + η, z ≠ 1, |Arg (z - 1)| > φ }`. -/
theorem mem_Delta_iff_arg {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π) {z : ℂ} :
    z ∈ Delta φ η ↔ ‖z‖ < 1 + η ∧ z ≠ 1 ∧ φ < |arg (z - 1)| := by
  rw [mem_Delta]
  refine and_congr_right fun _ => ?_
  by_cases hz : z = 1
  · subst hz; simp
  · have hw : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hn : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    set θ := arg (z - 1) with hθ
    have hre : z.re - 1 = ‖z - 1‖ * Real.cos θ := by
      rw [hθ, Complex.norm_mul_cos_arg]; simp
    have him : z.im = ‖z - 1‖ * Real.sin θ := by
      rw [hθ, Complex.norm_mul_sin_arg]; simp
    have hcos : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
    have hsin : |Real.sin θ| = Real.sin |θ| := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (arg_le_pi _))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (le_of_lt (neg_pi_lt_arg _))
    have hθ1 : |θ| ≤ π := abs_le.mpr ⟨le_of_lt (neg_pi_lt_arg _), arg_le_pi _⟩
    simp only [hz, ne_eq, not_false_eq_true, true_and]
    rw [hre, him, abs_mul, abs_of_pos hn, hsin, hcos]
    have key : (‖z - 1‖ * Real.cos |θ|) * Real.sin φ < ‖z - 1‖ * Real.sin |θ| * Real.cos φ ↔
        0 < Real.sin (|θ| - φ) := by
      rw [Real.sin_sub]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [key]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have : Real.sin (|θ| - φ) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [abs_nonneg θ])
      linarith
    · intro h
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

end SingularityAnalysis
