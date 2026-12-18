module

public import SingularityAnalysis.Contour
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary estimates for the Δ-contour

We fix the concrete contour used for the transfer theorems: apex `a = 1 - 1/n` and a corner
`P` with `Re P > 1`, `Im P > 0`, `P ∈ Δ(φ₁, η₁)`.  Along the edge
`w(s) = a + s (P - a)`, `s ∈ [0,1]`, we show

* `w(s) ∈ Δ(φ₁, η₁)`,
* `c (1/n + s) ≤ |1 - w(s)| ≤ (|P| + 1)(1/n + s)`,
* `|w(s)|^{-(n+1)} ≤ e³ · exp(-n ε s / 2)` with `ε = Re P - 1`,

which replace the estimates (2.9)–(2.12) of the paper; then
`∫₀¹ (1/n + s)^α e^{-n ε s/2} ds ≤ J · n^{-α-1}` replaces (2.12)–(2.13).
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real ComplexConjugate Nat

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The apex `a = 1 - 1/n` of the contour. -/
def apex (n : ℕ) : ℝ := 1 - 1 / (n : ℝ)

/-- The point with parameter `s` on the upper edge of the contour. -/
def edgePt (n : ℕ) (P : ℂ) (s : ℝ) : ℂ := (apex n : ℂ) + s * (P - apex n)

/-- The constant `c` in the lower bound `c (1/n + s) ≤ |1 - w(s)|`. -/
def edgeC (P : ℂ) : ℝ := min P.im (P.im / (P.im + P.re)) / 2

lemma apex_pos {n : ℕ} (hn : 2 ≤ n) : 0 < apex n := by
  unfold apex
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma apex_lt_one {n : ℕ} (hn : 1 ≤ n) : apex n < 1 := by
  unfold apex
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < 1 / (n : ℝ) := by positivity
  linarith

lemma edgePt_re (n : ℕ) (P : ℂ) (s : ℝ) :
    (edgePt n P s).re = apex n + s * (P.re - apex n) := by
  simp [edgePt]

lemma edgePt_im (n : ℕ) (P : ℂ) (s : ℝ) : (edgePt n P s).im = s * P.im := by
  simp [edgePt]

lemma one_sub_edgePt (n : ℕ) (P : ℂ) (s : ℝ) :
    1 - edgePt n P s = ((1 / (n : ℝ) : ℝ) : ℂ) - s * (P - apex n) := by
  simp only [edgePt, apex]; push_cast; ring

lemma conj_edgePt (n : ℕ) (P : ℂ) (s : ℝ) :
    conj (edgePt n P s) = (apex n : ℂ) + s * (conj P - apex n) := by
  simp [edgePt, map_add, map_mul, map_sub, Complex.conj_ofReal]

lemma edgePt_mem_segment (n : ℕ) (P : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgePt n P s ∈ segment ℝ (apex n : ℂ) P := seg_mem hs

lemma edgeC_pos {P : ℂ} (hPre : 0 < P.re) (hPim : 0 < P.im) : 0 < edgeC P := by
  unfold edgeC
  have : 0 < P.im / (P.im + P.re) := div_pos hPim (by linarith)
  have := lt_min hPim this
  linarith

/-- Geometry of the upper edge. -/
theorem edge_bounds {φ1 η1 : ℝ} {P : ℂ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2) (hη1 : 0 < η1)
    (hPre : 1 < P.re) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgePt n P s ∈ Delta φ1 η1 ∧
      1 - 1 / (n : ℝ) + (P.re - 1) * s ≤ ‖edgePt n P s‖ ∧
      edgeC P * (1 / n + s) ≤ ‖1 - edgePt n P s‖ ∧
      ‖1 - edgePt n P s‖ ≤ (‖P‖ + 1) * (1 / n + s) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have hinv2 : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have ha0 := apex_pos hn
  have ha1 := apex_lt_one (n := n) (by omega)
  have hapex : apex n = 1 - 1 / (n : ℝ) := rfl
  have hsin : 0 < Real.sin φ1 := Real.sin_pos_of_pos_of_lt_pi hφ1 (by linarith)
  have hcos : 0 < Real.cos φ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨hPn, hPang⟩ := hP
  rw [abs_of_pos hPim] at hPang
  have hre := edgePt_re n P s
  have him := edgePt_im n P s
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- norm bound: convex combination
    have heq : edgePt n P s = ((1 - s : ℝ) : ℂ) * (apex n : ℂ) + (s : ℂ) * P := by
      simp only [edgePt]; push_cast; ring
    rw [heq]
    calc ‖((1 - s : ℝ) : ℂ) * (apex n : ℂ) + (s : ℂ) * P‖
        ≤ ‖((1 - s : ℝ) : ℂ) * (apex n : ℂ)‖ + ‖(s : ℂ) * P‖ := norm_add_le _ _
      _ = (1 - s) * apex n + s * ‖P‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - s by linarith),
            Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * max (apex n) ‖P‖ + s * max (apex n) ‖P‖ := by
          nlinarith [mul_le_mul_of_nonneg_left (le_max_left (apex n) ‖P‖)
            (show (0 : ℝ) ≤ 1 - s by linarith),
            mul_le_mul_of_nonneg_left (le_max_right (apex n) ‖P‖) hs0]
      _ = max (apex n) ‖P‖ := by ring
      _ < 1 + η1 := max_lt (by linarith) hPn
  · rw [hre, him, abs_mul, abs_of_nonneg hs0, abs_of_pos hPim]
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; rw [hapex]; nlinarith [mul_pos hinv hsin]
    · rw [hapex]
      nlinarith [mul_lt_mul_of_pos_left hPang h,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) hinv.le) hsin.le]
  · calc 1 - 1 / (n : ℝ) + (P.re - 1) * s ≤ (edgePt n P s).re := by
          rw [hre, hapex]; nlinarith [mul_nonneg hs0 hinv.le]
      _ ≤ ‖edgePt n P s‖ := Complex.re_le_norm _
  · -- lower bound for `|1 - w|`
    set L := ‖1 - edgePt n P s‖ with hL
    have h1 : s * P.im ≤ L := by
      have := Complex.abs_im_le_norm (1 - edgePt n P s)
      rw [Complex.sub_im, Complex.one_im, him, zero_sub, abs_neg, abs_mul, abs_of_nonneg hs0,
        abs_of_pos hPim] at this
      exact this
    have h2 : 1 / (n : ℝ) - s * P.re ≤ L := by
      have := Complex.re_le_norm (1 - edgePt n P s)
      rw [Complex.sub_re, Complex.one_re, hre, hapex] at this
      have h1n : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
      nlinarith [mul_nonneg hs0 h1n]
    have h3 : P.im / (P.im + P.re) * (1 / n) ≤ L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hPim.le,
        mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ P.re by linarith)]
    unfold edgeC
    have hm1 : min P.im (P.im / (P.im + P.re)) ≤ P.im := min_le_left _ _
    have hm2 : min P.im (P.im / (P.im + P.re)) ≤ P.im / (P.im + P.re) := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hm2 hinv.le, mul_le_mul_of_nonneg_right hm1 hs0]
  · rw [one_sub_edgePt]
    calc ‖((1 / (n : ℝ) : ℝ) : ℂ) - s * (P - apex n)‖
        ≤ ‖((1 / (n : ℝ) : ℝ) : ℂ)‖ + ‖(s : ℂ) * (P - apex n)‖ := norm_sub_le _ _
      _ ≤ 1 / n + s * (‖P‖ + 1) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hinv.le, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0]
          gcongr
          calc ‖P - (apex n : ℂ)‖ ≤ ‖P‖ + ‖(apex n : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖P‖ + 1 := by
                rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]; linarith
      _ ≤ (‖P‖ + 1) * (1 / n + s) := by nlinarith [mul_nonneg (norm_nonneg P) hinv.le]

/-- Points of the arc `|z| = |P|`, `arg P ≤ θ ≤ 2π - arg P` lie in `Δ(φ₁, η₁)`. -/
theorem arc_mem_Delta {φ1 η1 : ℝ} {P : ℂ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2)
    (hPre : 0 < P.re) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1) {θ : ℝ}
    (hθ : θ ∈ Icc (arg P) (2 * π - arg P)) : circleMap 0 ‖P‖ θ ∈ Delta φ1 η1 := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hPre
  have hR : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hsin : 0 < Real.sin φ1 := Real.sin_pos_of_pos_of_lt_pi hφ1 (by linarith)
  have hcos : 0 < Real.cos φ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨hPn, hPang⟩ := hP
  rw [abs_of_pos hPim] at hPang
  set θ0 := arg P with hθ0
  have hθ0pos : 0 ≤ θ0 := Complex.arg_nonneg_iff.mpr hPim.le
  have hθ0le : θ0 ≤ π / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hPre.le)
  have hPre' : P.re = ‖P‖ * Real.cos θ0 := (Complex.norm_mul_cos_arg P).symm
  have hPim' : P.im = ‖P‖ * Real.sin θ0 := (Complex.norm_mul_sin_arg P).symm
  -- key inequality for angles in `[θ0, π]`
  have key : ∀ ψ ∈ Icc θ0 π,
      (‖P‖ * Real.cos ψ - 1) * Real.sin φ1 < ‖P‖ * Real.sin ψ * Real.cos φ1 := by
    intro ψ ⟨hψ1, hψ2⟩
    have hrw : ‖P‖ * Real.sin ψ * Real.cos φ1 - ‖P‖ * Real.cos ψ * Real.sin φ1 =
        ‖P‖ * Real.sin (ψ - φ1) := by rw [Real.sin_sub]; ring
    rcases le_or_gt φ1 ψ with h | h
    · have : 0 ≤ Real.sin (ψ - φ1) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith [mul_nonneg hR.le this]
    · have hmono : Real.sin (θ0 - φ1) ≤ Real.sin (ψ - φ1) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hP2 : ‖P‖ * Real.sin (θ0 - φ1) =
          P.im * Real.cos φ1 - P.re * Real.sin φ1 := by
        rw [Real.sin_sub, hPre', hPim']; ring
      nlinarith [mul_le_mul_of_nonneg_left hmono hR.le]
  have hre : (circleMap 0 ‖P‖ θ).re = ‖P‖ * Real.cos θ := by simp [circleMap]
  have him : (circleMap 0 ‖P‖ θ).im = ‖P‖ * Real.sin θ := by simp [circleMap]
  refine ⟨by simpa [norm_circleMap_zero] using hPn, ?_⟩
  rw [hre, him, abs_mul, abs_of_pos hR]
  obtain ⟨hθ1, hθ2⟩ := hθ
  rcases le_or_gt θ π with h | h
  · have := key θ ⟨hθ1, h⟩
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h)]
    exact this
  · -- reflect `θ ↦ 2π - θ`
    have := key (2 * π - θ) ⟨by linarith, by linarith⟩
    have hc : Real.cos (2 * π - θ) = Real.cos θ := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    have hs : Real.sin (2 * π - θ) = - Real.sin θ := by
      rw [Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    have hsn : Real.sin θ ≤ 0 := by
      have : 0 ≤ Real.sin (2 * π - θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    rw [hc, hs] at this
    rw [abs_of_nonpos hsn]
    linarith

/-- The contour lies in `Δ(φ₁, η₁)`. -/
theorem deltaContour_subset {φ1 η1 : ℝ} {P : ℂ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2)
    (hη1 : 0 < η1) (hPre : 1 < P.re) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    {n : ℕ} (hn : 2 ≤ n) : deltaContour (apex n) P ⊆ Delta φ1 η1 := by
  rintro z ((hz | ⟨θ, hθ, rfl⟩) | hz)
  · rw [segment_eq_image'] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have := (edge_bounds hφ1 hφ1' hη1 hPre hPim hP hn hs).1
    simpa [edgePt, Complex.real_smul] using this
  · exact arc_mem_Delta hφ1 hφ1' (by linarith) hPim hP hθ
  · rw [segment_eq_image'] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have := (edge_bounds hφ1 hφ1' hη1 hPre hPim hP hn hs).1
    rw [← conj_mem_Delta, conj_edgePt] at this
    simpa [Complex.real_smul] using this

/-! ### Decay of `|z|^{-(n+1)}` along the edge -/

/-- `1 / (1 - 1/n + x)^{n+1} ≤ e³ e^{-n x / 2}` for `n ≥ 2`, `0 ≤ x ≤ 1`. -/
lemma one_div_pow_le_exp {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / (1 - 1 / (n : ℝ) + x) ^ (n + 1) ≤ Real.exp 3 * Real.exp (-(n * x) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := 1 - 1 / (n : ℝ) with hA
  have hA0 : 0 < A := apex_pos hn
  have hA1 : A ≤ 1 := (apex_lt_one (n := n) (by omega)).le
  -- `log A ≥ -1/(n-1)`
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hlogA : -(1 / ((n : ℝ) - 1)) ≤ Real.log A := by
    have := Real.one_sub_inv_le_log_of_pos hA0
    have hA' : A = ((n : ℝ) - 1) / n := by rw [hA]; field_simp
    have heq : 1 - A⁻¹ = -(1 / ((n : ℝ) - 1)) := by
      rw [hA', inv_div]; field_simp; ring
    linarith
  have hApow : Real.exp (-3) ≤ A ^ (n + 1) := by
    have h1 : A ^ (n + 1) = Real.exp ((n + 1 : ℕ) * Real.log A) := by
      rw [Real.exp_nat_mul, Real.exp_log hA0]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 : ((n + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) - 1))) ≥ -3 := by
      push_cast
      rw [ge_iff_le, mul_neg, neg_le_neg_iff, mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    calc -3 ≤ ((n + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) - 1))) := h2
      _ ≤ ((n + 1 : ℕ) : ℝ) * Real.log A := by
          apply mul_le_mul_of_nonneg_left hlogA (by positivity)
  -- `1 + x ≥ e^{x/2}`
  have hx : Real.exp (x / 2) ≤ 1 + x := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
    have h1x : (1 : ℝ) + x ≠ 0 := (show (0 : ℝ) < 1 + x by linarith).ne'
    have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    calc Real.exp (x / 2) ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 + x := Real.exp_log (by linarith)
  have hx' : Real.exp (n * x / 2) ≤ (1 + x) ^ (n + 1) := by
    calc Real.exp (n * x / 2) = Real.exp (x / 2) ^ n := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 + x) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hx n
      _ ≤ (1 + x) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hprod : A * (1 + x) ≤ A + x := by nlinarith
  have hlow : Real.exp (-3) * Real.exp (n * x / 2) ≤ (A + x) ^ (n + 1) := by
    calc Real.exp (-3) * Real.exp (n * x / 2) ≤ A ^ (n + 1) * (1 + x) ^ (n + 1) :=
          mul_le_mul hApow hx' (Real.exp_pos _).le (pow_nonneg hA0.le _)
      _ = (A * (1 + x)) ^ (n + 1) := (mul_pow _ _ _).symm
      _ ≤ (A + x) ^ (n + 1) :=
          pow_le_pow_left₀ (mul_nonneg hA0.le (by linarith)) hprod _
  calc 1 / (A + x) ^ (n + 1) ≤ 1 / (Real.exp (-3) * Real.exp (n * x / 2)) :=
        one_div_le_one_div_of_le (by positivity) hlow
    _ = Real.exp 3 * Real.exp (-(n * x) / 2) := by
        rw [one_div, mul_inv, ← Real.exp_neg, ← Real.exp_neg]; ring_nf

/-! ### The edge integral -/

/-- The constant `J(α, ε)` bounding the edge integral. -/
def edgeJ (α ε : ℝ) : ℝ :=
  4 * ((⌈max α 0⌉₊).factorial * (4 / ε) ^ ⌈max α 0⌉₊ * Real.exp (ε / 4)) / ε

lemma edgeJ_nonneg (α : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ edgeJ α ε := by
  unfold edgeJ; positivity

lemma integral_exp_neg_mul_le {k : ℝ} (hk : 0 < k) :
    ∫ s in (0 : ℝ)..1, Real.exp (-k * s) ≤ 1 / k := by
  have hk0 : k ≠ 0 := hk.ne'
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => -Real.exp (-k * s) / k) (f' := fun s => Real.exp (-k * s)) ?_ ?_
  · rw [h]
    have h1 : 0 ≤ Real.exp (-k * 1) / k := by positivity
    have h2 : -Real.exp (-k * 1) / k - -Real.exp (-k * 0) / k = 1 / k - Real.exp (-k * 1) / k := by
      rw [mul_zero, Real.exp_zero]; ring
    rw [h2]; linarith
  · intro s _
    have h1 : HasDerivAt (fun s => Real.exp (-k * s)) (Real.exp (-k * s) * (-k)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-k)).exp
    exact (h1.neg.div_const k).congr_deriv (by field_simp)
  · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-k * s)).intervalIntegrable _ _

/-- `∫₀¹ (1/n + s)^α e^{-n ε s/2} ds ≤ J(α, ε) n^{-α-1}`, the analogue of (2.12)–(2.13). -/
theorem integral_edge_le (α : ℝ) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∫ s in (0 : ℝ)..1, (1 / (n : ℝ) + s) ^ α * Real.exp (-(n * (ε * s)) / 2)
      ≤ edgeJ α ε * (n : ℝ) ^ (-α - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hε0' : ε ≠ 0 := hε.ne'
  set m := ⌈max α 0⌉₊ with hm
  set D : ℝ := m.factorial * (4 / ε) ^ m * Real.exp (ε / 4) with hD
  have hαm : α ≤ (m : ℝ) := (le_max_left α 0).trans (Nat.le_ceil _)
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, (1 / (n : ℝ) + s) ^ α * Real.exp (-(n * (ε * s)) / 2) ≤
      (n : ℝ) ^ (-α) * D * Real.exp (-(ε * n / 4) * s) := by
    intro s ⟨hs0, hs1⟩
    have hu : 1 ≤ 1 + n * s := by nlinarith
    have h1 : (1 / (n : ℝ) + s) ^ α = (1 + n * s) ^ α * (n : ℝ) ^ (-α) := by
      rw [show 1 / (n : ℝ) + s = (1 + n * s) / n by rw [add_div, mul_div_cancel_left₀ _ hn0'],
        Real.div_rpow (by linarith) hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]
    have h2 : (1 + n * s) ^ α ≤ (1 + n * s) ^ m := by
      calc (1 + n * s) ^ α ≤ (1 + n * s) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hu hαm
        _ = (1 + n * s) ^ m := Real.rpow_natCast _ _
    have h3 : (1 + n * s) ^ m ≤ m.factorial * (4 / ε) ^ m * Real.exp (ε * (1 + n * s) / 4) := by
      have := Real.pow_div_factorial_le_exp _ (show 0 ≤ ε * (1 + n * s) / 4 by positivity) m
      rw [div_le_iff₀ (show (0 : ℝ) < m.factorial by exact_mod_cast m.factorial_pos)] at this
      calc (1 + n * s) ^ m = (4 / ε) ^ m * (ε * (1 + n * s) / 4) ^ m := by
            rw [← mul_pow]; congr 1; field_simp
        _ ≤ (4 / ε) ^ m * (Real.exp (ε * (1 + n * s) / 4) * m.factorial) := by gcongr
        _ = _ := by ring
    have h4 : Real.exp (ε * (1 + n * s) / 4) * Real.exp (-(n * (ε * s)) / 2) =
        Real.exp (ε / 4) * Real.exp (-(ε * n / 4) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1]
    calc (1 + n * s) ^ α * (n : ℝ) ^ (-α) * Real.exp (-(n * (ε * s)) / 2)
        ≤ (m.factorial * (4 / ε) ^ m * Real.exp (ε * (1 + n * s) / 4)) * (n : ℝ) ^ (-α) *
            Real.exp (-(n * (ε * s)) / 2) := by
          gcongr
          exact h2.trans h3
      _ = (n : ℝ) ^ (-α) * D * Real.exp (-(ε * n / 4) * s) := by
          rw [hD]
          calc _ = (m.factorial * (4 / ε) ^ m) * (n : ℝ) ^ (-α) *
                (Real.exp (ε * (1 + n * s) / 4) * Real.exp (-(n * (ε * s)) / 2)) := by ring
            _ = _ := by rw [h4]; ring
  have hint1 : IntervalIntegrable
      (fun s : ℝ => (1 / (n : ℝ) + s) ^ α * Real.exp (-(n * (ε * s)) / 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.rpow_const (by fun_prop) (fun s hs => Or.inl ?_)
    have : (0 : ℝ) < 1 / n := by positivity
    linarith [hs.1]
  have hint2 : IntervalIntegrable
      (fun s : ℝ => (n : ℝ) ^ (-α) * D * Real.exp (-(ε * n / 4) * s)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => (n : ℝ) ^ (-α) * D * Real.exp (-(ε * n / 4) * s))
      |>.intervalIntegrable _ _
  calc _ ≤ ∫ s in (0 : ℝ)..1, (n : ℝ) ^ (-α) * D * Real.exp (-(ε * n / 4) * s) :=
        integral_mono_on zero_le_one hint1 hint2 hpt
    _ = (n : ℝ) ^ (-α) * D * ∫ s in (0 : ℝ)..1, Real.exp (-(ε * n / 4) * s) :=
        integral_const_mul _ _
    _ ≤ (n : ℝ) ^ (-α) * D * (1 / (ε * n / 4)) := by
        gcongr
        exact integral_exp_neg_mul_le (by positivity)
    _ = edgeJ α ε * (n : ℝ) ^ (-α - 1) := by
        rw [Real.rpow_sub hn0, Real.rpow_one]
        unfold edgeJ
        rw [← hm, ← hD]
        field_simp

/-! ### Exponentially small terms -/

/-- `e^{-c n} = o(n^β)` for every `c > 0` and every real `β`. -/
theorem exp_neg_mul_isLittleO {c : ℝ} (hc : 0 < c) (β : ℝ) :
    (fun n : ℕ => Real.exp (-c * n)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ β) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-β) * Real.exp (-c * n)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-β) c hc).comp tendsto_natCast_atTop_atTop
  have h2 : (fun n : ℕ => (n : ℝ) ^ (-β) * Real.exp (-c * n)) =o[atTop] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr h1
  have h3 := h2.mul_isBigO (isBigO_refl (fun n : ℕ => (n : ℝ) ^ β) atTop)
  refine h3.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_comm ((n : ℝ) ^ (-β)), mul_assoc, ← Real.rpow_add hn', neg_add_cancel,
      Real.rpow_zero, mul_one]
  · exact Eventually.of_forall fun n => one_mul _

lemma inv_pow_eq_exp {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (R ^ n)⁻¹ = Real.exp (-Real.log R * n) := by
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hR]

end SingularityAnalysis
