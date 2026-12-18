module

public import SingularityAnalysis.Transfer

/-!
# The contour of the paper: small circle of radius `1/n` around `1` plus two rays

The paper (proof of Theorem 1, (2.8), and of Theorem 2) integrates along
* `γ₁`: the circle `|z - 1| = 1/n`, `|arg(z - 1)| ≥ ψ`,
* `γ₂, γ₄`: the rays `z = 1 + ω t/n`, `z = 1 + ω̄ t/n`, `1 ≤ t ≤ E n`,
* `γ₃`: the arc of the circle `|z| = |1 + ω E|`.

Here the rays go from `1` towards a fixed corner `P` (`ω = e^{iψ}`, `ψ = arg(P - 1)`,
`E = |P - 1|`), so that `γ₃` is the same arc as in the Δ-contour.  We show that the integral
along this contour equals the Δ-contour integral (`paperContourInt_eq_deltaContourInt`) and hence
`2πi [zⁿ] f` (`coeff_eq_paperContourInt`).  The proof uses primitives on the two open convex sets
`{Re z > 1/2, |z| < 1 + η₁, ±(Im z cos φ₁) > (Re z - 1) sin φ₁}` which contain the upper resp.
lower half of the small circle and the segments from the apex `1 - 1/n` and from `1 + ω/n`
to `P`.
-/

open Complex Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- `∫_1^T F(1 + ω t/n) (ω/n) dt`: the ray `t ↦ 1 + ω t/n`. -/
def rayInt (F : ℂ → ℂ) (n : ℕ) (ω : ℂ) (T : ℝ) : ℂ :=
  ∫ t in (1 : ℝ)..T, F (1 + ω * t / n) * (ω / n)

/-- `∫` along the circle `|z - 1| = 1/n` from angle `θ₁` to `θ₂` (counterclockwise). -/
def smallArcInt (F : ℂ → ℂ) (n : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∫ θ in θ₁..θ₂, F (circleMap 1 (1 / n) θ) * (circleMap 0 (1 / n) θ * I)

/-- The direction of the upper ray. -/
def rayDir (P : ℂ) : ℂ := exp ((arg (P - 1) : ℂ) * I)

/-- The integral along the contour of the paper. -/
def paperContourInt (F : ℂ → ℂ) (n : ℕ) (P : ℂ) : ℂ :=
  rayInt F n (rayDir P) (n * ‖P - 1‖) + arcInt F ‖P‖ (arg P) (2 * π - arg P) -
    rayInt F n (conj (rayDir P)) (n * ‖P - 1‖) -
    smallArcInt F n (arg (P - 1)) (2 * π - arg (P - 1))

/-! ### Primitives on convex sets -/

lemma exists_primitive_of_convex {C : Set ℂ} {F : ℂ → ℂ} (hC : IsOpen C) (hconv : Convex ℝ C)
    {c : ℂ} (hc : c ∈ C) (hF : DifferentiableOn ℂ F C) :
    ∃ Φ : ℂ → ℂ, ∀ z ∈ C, HasDerivAt Φ (F z) z := by
  set U : Set ℂ := (fun w => w + c) ⁻¹' C with hU
  have hUo : IsOpen U := hC.preimage (continuous_id.add continuous_const)
  have hst : StarConvex ℝ 0 U := by
    intro w hw a b ha hb hab
    have hw' : w + c ∈ C := hw
    have h := hconv hc hw' ha hb hab
    have he : a • (0 : ℂ) + b • w + c = a • c + b • (w + c) := by
      rw [smul_zero, zero_add, smul_add]
      nth_rewrite 1 [← one_smul ℝ c]
      rw [← hab, add_smul]; abel
    show a • (0 : ℂ) + b • w + c ∈ C
    rw [he]; exact h
  have hg : DifferentiableOn ℂ (fun w => F (w + c)) U := by
    intro w hw
    exact (hF (w + c) hw).comp w ((differentiableAt_id.add_const c).differentiableWithinAt)
      (fun x hx => hx)
  obtain ⟨G, hG⟩ := exists_primitive_of_starConvex hUo hst hg
  refine ⟨fun z => G (z - c), fun z hz => ?_⟩
  have h1 : z - c ∈ U := by simp [hU, hz]
  have := (hG (z - c) h1).comp z ((hasDerivAt_id z).sub_const c)
  simpa [Function.comp_def] using this

/-! ### The two convex sets -/

/-- Upper (`s = 1`) resp. lower (`s = -1`) convex region. -/
def halfRegion (φ1 η1 s : ℝ) : Set ℂ :=
  {z | 1 / 2 < z.re ∧ ‖z‖ < 1 + η1 ∧ (z.re - 1) * Real.sin φ1 < s * z.im * Real.cos φ1}

lemma isOpen_halfRegion (φ1 η1 s : ℝ) : IsOpen (halfRegion φ1 η1 s) := by
  simp only [halfRegion, ofPred_and]
  apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
  apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
  exact isOpen_lt ((Complex.continuous_re.sub continuous_const).mul continuous_const)
    ((continuous_const.mul Complex.continuous_im).mul continuous_const)

lemma convex_halfRegion (φ1 η1 s : ℝ) : Convex ℝ (halfRegion φ1 η1 s) := by
  simp only [halfRegion, ofPred_and]
  apply Convex.inter
  · exact convex_halfSpace_gt (f := fun z : ℂ => z.re) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ _
  apply Convex.inter
  · have : {z : ℂ | ‖z‖ < 1 + η1} = ball 0 (1 + η1) := by ext z; simp
    rw [this]; exact convex_ball _ _
  · have hlin : IsLinearMap ℝ (fun z : ℂ => z.re * Real.sin φ1 - s * z.im * Real.cos φ1) :=
      ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have := convex_halfSpace_lt hlin (Real.sin φ1)
    convert this using 1
    ext z; simp only [mem_ofPred_eq, sub_mul, one_mul]; constructor <;> intro h <;> linarith

lemma halfRegion_subset_Delta {φ1 η1 s : ℝ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2)
    (hs : |s| = 1) : halfRegion φ1 η1 s ⊆ Delta φ1 η1 := by
  intro z ⟨_, hn, ha⟩
  have hcos : 0 < Real.cos φ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsim : s * z.im ≤ |z.im| := by
    calc s * z.im ≤ |s * z.im| := le_abs_self _
      _ = |z.im| := by rw [abs_mul, hs, one_mul]
  refine ⟨hn, ?_⟩
  · calc (z.re - 1) * Real.sin φ1 < s * z.im * Real.cos φ1 := ha
      _ ≤ |z.im| * Real.cos φ1 := mul_le_mul_of_nonneg_right hsim hcos.le

/-! ### Points of the contour -/

lemma circleMap_one_re (R θ : ℝ) : (circleMap 1 R θ).re = 1 + R * Real.cos θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_re]

lemma circleMap_one_im (R θ : ℝ) : (circleMap 1 R θ).im = R * Real.sin θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_im]

lemma norm_circleMap_one_le (R θ : ℝ) (hR : 0 ≤ R) : ‖circleMap 1 R θ‖ ≤ 1 + R := by
  unfold circleMap
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Complex.norm_exp_ofReal_mul_I,
    mul_one]

lemma mem_halfRegion_of_ray {φ1 η1 : ℝ} {P : ℂ} (hPre : 1 < P.re)
    (hP : P ∈ halfRegion φ1 η1 1) (hη1 : 0 < η1) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    1 + (l : ℂ) * (P - 1) ∈ halfRegion φ1 η1 1 ∧
      1 + (l : ℂ) * (conj P - 1) ∈ halfRegion φ1 η1 (-1) := by
  obtain ⟨_, hPn, hPa⟩ := hP
  have hn : ∀ Q : ℂ, ‖Q‖ = ‖P‖ → ‖1 + (l : ℂ) * (Q - 1)‖ < 1 + η1 := by
    intro Q hQ
    have : 1 + (l : ℂ) * (Q - 1) = ((1 - l : ℝ) : ℂ) + (l : ℂ) * Q := by push_cast; ring
    rw [this]
    calc ‖((1 - l : ℝ) : ℂ) + (l : ℂ) * Q‖ ≤ ‖((1 - l : ℝ) : ℂ)‖ + ‖(l : ℂ) * Q‖ := norm_add_le _ _
      _ = (1 - l) + l * ‖P‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hl0.le, hQ]
      _ < 1 + η1 := by nlinarith
  refine ⟨⟨?_, hn P rfl, ?_⟩, ⟨?_, hn (conj P) (Complex.norm_conj P), ?_⟩⟩
  · simp; nlinarith
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul, zero_add] at hPa ⊢
    nlinarith
  · simp; nlinarith
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul, zero_add, Complex.conj_re,
      Complex.conj_im] at hPa ⊢
    nlinarith

lemma mem_halfRegion_arc {φ1 η1 ψ : ℝ} (hφ1 : 0 < φ1) (hψ : φ1 < ψ) {n : ℕ} (hn : 3 ≤ n)
    (hnη : 1 / (n : ℝ) < η1) {θ : ℝ} :
    (θ ∈ Icc ψ π → circleMap 1 (1 / n) θ ∈ halfRegion φ1 η1 1) ∧
      (θ ∈ Icc π (2 * π - ψ) → circleMap 1 (1 / n) θ ∈ halfRegion φ1 η1 (-1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have hinv3 : 1 / (n : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hre : 1 / 2 < (circleMap 1 (1 / n) θ).re := by
    rw [circleMap_one_re]
    have := Real.neg_one_le_cos θ
    nlinarith
  have hnorm : ‖circleMap 1 (1 / n) θ‖ < 1 + η1 :=
    (norm_circleMap_one_le _ θ hinv.le).trans_lt (by linarith)
  constructor
  · intro hθ
    refine ⟨hre, hnorm, ?_⟩
    rw [circleMap_one_re, circleMap_one_im]
    have hs : 0 < Real.sin (θ - φ1) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [Real.sin_sub] at hs
    nlinarith
  · intro hθ
    refine ⟨hre, hnorm, ?_⟩
    rw [circleMap_one_re, circleMap_one_im]
    have hs : Real.sin (θ + φ1) < 0 := by
      have h' := Real.sin_pos_of_pos_of_lt_pi (x := θ + φ1 - π) (by linarith [hθ.1])
        (by linarith [hθ.2])
      rw [Real.sin_sub_pi] at h'; linarith
    rw [Real.sin_add] at hs
    nlinarith

/-! ### Fundamental theorem of calculus along the pieces -/

lemma rayInt_eq_sub {F Φ : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) {ω : ℂ} {T : ℝ} (hT : 1 ≤ T)
    {C : Set ℂ} (hpath : ∀ t ∈ Icc (1 : ℝ) T, 1 + ω * t / n ∈ C)
    (hΦ : ∀ z ∈ C, HasDerivAt Φ (F z) z) (hF : ContinuousOn F C) :
    rayInt F n ω T = Φ (1 + ω * T / n) - Φ (1 + ω * (1 : ℝ) / n) := by
  unfold rayInt
  have hl : ∀ t : ℝ, HasDerivAt (fun w : ℂ => 1 + ω * w / n) (ω / n) (t : ℂ) := by
    intro t
    have := ((hasDerivAt_id (t : ℂ)).const_mul ω).div_const (n : ℂ) |>.const_add 1
    simpa using this
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + ω * t / n) (ω / n) t :=
    fun t => (hl t).comp_ofReal
  apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Φ (1 + ω * t / n))
  · intro t ht
    rw [uIcc_of_le hT] at ht
    have h3 : HasDerivAt (fun w : ℂ => Φ (1 + ω * w / n)) (F (1 + ω * t / n) * (ω / n))
        (t : ℂ) := (hΦ _ (hpath t ht)).comp (t : ℂ) (hl t)
    exact h3.comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hF.comp (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t ht => hpath t ht)

lemma smallArcInt_eq_sub {F Φ : ℂ → ℂ} {n : ℕ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {C : Set ℂ}
    (hpath : ∀ θ ∈ Icc θ₁ θ₂, circleMap 1 (1 / n) θ ∈ C)
    (hΦ : ∀ z ∈ C, HasDerivAt Φ (F z) z) (hF : ContinuousOn F C) :
    smallArcInt F n θ₁ θ₂ = Φ (circleMap 1 (1 / n) θ₂) - Φ (circleMap 1 (1 / n) θ₁) := by
  unfold smallArcInt
  apply integral_eq_sub_of_hasDerivAt (f := fun θ => Φ (circleMap 1 (1 / n) θ))
  · intro θ hθ'
    rw [uIcc_of_le hθ] at hθ'
    exact (hΦ _ (hpath θ hθ')).comp θ (hasDerivAt_circleMap 1 (1 / n) θ)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hθ]
    refine ContinuousOn.mul ?_ ((continuous_circleMap 0 _).continuousOn.mul continuousOn_const)
    exact hF.comp (continuous_circleMap 1 _).continuousOn (fun θ hθ => hpath θ hθ)

lemma smallArcInt_add {F : ℂ → ℂ} {n : ℕ} {θ₁ θ₂ θ₃ : ℝ} (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃)
    (hF : ContinuousOn F (circleMap 1 (1 / n) '' Icc θ₁ θ₃)) :
    smallArcInt F n θ₁ θ₂ + smallArcInt F n θ₂ θ₃ = smallArcInt F n θ₁ θ₃ := by
  unfold smallArcInt
  have hint : ∀ a b, θ₁ ≤ a → a ≤ b → b ≤ θ₃ → IntervalIntegrable
      (fun θ => F (circleMap 1 (1 / n) θ) * (circleMap 0 (1 / n) θ * I)) volume a b := by
    intro a b ha hab hb
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    refine ContinuousOn.mul ?_ ((continuous_circleMap 0 _).continuousOn.mul continuousOn_const)
    exact hF.comp (continuous_circleMap 1 _).continuousOn
      (fun θ hθ => ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩)
  exact integral_add_adjacent_intervals (hint _ _ le_rfl h12 (by linarith))
    (hint _ _ h12 h23 le_rfl)

/-! ### The two contours give the same integral -/

theorem paperContourInt_eq_deltaContourInt {F : ℂ → ℂ} {φ1 η1 : ℝ} {P : ℂ}
    (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2) (hη1 : 0 < η1) (hPre : 1 < P.re) (hPim : 0 < P.im)
    (hP : P ∈ Delta φ1 η1) {n : ℕ} (hn : 3 ≤ n) (hnη : 1 / (n : ℝ) < η1)
    (hnE : 1 ≤ (n : ℝ) * ‖P - 1‖)
    (hFu : DifferentiableOn ℂ F (halfRegion φ1 η1 1))
    (hFl : DifferentiableOn ℂ F (halfRegion φ1 η1 (-1))) :
    paperContourInt F n P = deltaContourInt F (apex n) P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set E := ‖P - 1‖ with hE
  set ψ := arg (P - 1) with hψ
  set ω := rayDir P with hω
  have hE0 : 0 < E := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by rw [h] at hPre; simp at hPre))
  have hEω : (E : ℂ) * ω = P - 1 := norm_mul_exp_arg_mul_I (P - 1)
  have hEC : (E : ℂ) ≠ 0 := by exact_mod_cast hE0.ne'
  -- `P` in the upper region
  obtain ⟨hPn, hPa⟩ := hP
  rw [abs_of_pos hPim] at hPa
  have hPu : P ∈ halfRegion φ1 η1 1 := ⟨by linarith, hPn, by linarith⟩
  have hPl : conj P ∈ halfRegion φ1 η1 (-1) :=
    ⟨by simp; linarith, by rwa [Complex.norm_conj], by simp; linarith⟩
  -- `ψ > φ1`
  have hPim1 : (P - 1).im = P.im := by simp
  have hψpos : 0 < ψ := by
    rw [hψ]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (by rw [hPim1]; linarith)) ?_
    intro h; have := (Complex.arg_eq_zero_iff.mp h.symm).2; rw [hPim1] at this; linarith
  have hψlt : ψ < π / 2 := by
    rw [hψ]
    have := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (P - 1).re by
      simp; linarith)))
    exact (abs_lt.mp this).2
  have hψφ : φ1 < ψ := by
    have hre : (P - 1).re = E * Real.cos ψ := by
      rw [← hEω, hω, rayDir, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : (P - 1).im = E * Real.sin ψ := by
      rw [← hEω, hω, rayDir, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hre him
    have hs : 0 < Real.sin (ψ - φ1) := by
      rw [Real.sin_sub]
      have : E * (Real.sin ψ * Real.cos φ1 - Real.cos ψ * Real.sin φ1) > 0 := by
        rw [hre] at hPa; rw [him] at hPa; nlinarith
      exact pos_of_mul_pos_right this hE0.le
    by_contra hle; push_neg at hle
    have : Real.sin (ψ - φ1) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  -- the apex
  have hapexC : (apex n : ℂ) = circleMap 1 (1 / n) π := by
    simp only [circleMap, apex, Complex.exp_pi_mul_I]; push_cast; ring
  have ha_u : (apex n : ℂ) ∈ halfRegion φ1 η1 1 := by
    rw [hapexC]; exact (mem_halfRegion_arc hφ1 hψφ hn hnη).1 ⟨by linarith, le_rfl⟩
  have ha_l : (apex n : ℂ) ∈ halfRegion φ1 η1 (-1) := by
    rw [hapexC]
    exact (mem_halfRegion_arc hφ1 hψφ hn hnη).2 ⟨le_rfl, by linarith⟩
  -- primitives
  obtain ⟨Φu, hΦu⟩ := exists_primitive_of_convex (isOpen_halfRegion φ1 η1 1)
    (convex_halfRegion φ1 η1 1) hPu hFu
  obtain ⟨Φl, hΦl⟩ := exists_primitive_of_convex (isOpen_halfRegion φ1 η1 (-1))
    (convex_halfRegion φ1 η1 (-1)) hPl hFl
  -- ray points
  have hray : ∀ t ∈ Icc (1 : ℝ) (n * E), 1 + ω * t / n ∈ halfRegion φ1 η1 1 ∧
      1 + conj ω * t / n ∈ halfRegion φ1 η1 (-1) := by
    intro t ht
    have hl0 : 0 < t / (n * E) := by have := ht.1; positivity
    have hl1 : t / (n * E) ≤ 1 := by rw [div_le_one (by positivity)]; exact ht.2
    have h := mem_halfRegion_of_ray hPre hPu hη1 hl0 hl1
    have e1 : 1 + ω * t / n = 1 + ((t / (n * E) : ℝ) : ℂ) * (P - 1) := by
      rw [← hEω]; push_cast; field_simp
    have e2 : 1 + conj ω * t / n = 1 + ((t / (n * E) : ℝ) : ℂ) * (conj P - 1) := by
      have : conj P - 1 = (E : ℂ) * conj ω := by
        rw [← map_one (starRingEnd ℂ), ← map_sub, ← hEω, map_mul, Complex.conj_ofReal]
      rw [this]; push_cast; field_simp
    rw [e1, e2]; exact h
  have hPend : 1 + ω * ((n * E : ℝ) : ℂ) / n = P := by
    rw [show ω * ((n * E : ℝ) : ℂ) / n = (E : ℂ) * ω by push_cast; field_simp]
    rw [hEω]; ring
  have hPend' : 1 + conj ω * ((n * E : ℝ) : ℂ) / n = conj P := by
    have : conj P - 1 = (E : ℂ) * conj ω := by
      rw [← map_one (starRingEnd ℂ), ← map_sub, ← hEω, map_mul, Complex.conj_ofReal]
    rw [show conj ω * ((n * E : ℝ) : ℂ) / n = (E : ℂ) * conj ω by push_cast; field_simp]
    rw [← this]; ring
  have hQ : 1 + ω * ((1 : ℝ) : ℂ) / n = circleMap 1 (1 / n) ψ := by
    simp [circleMap, hω, rayDir, hψ]; ring
  have hQ' : 1 + conj ω * ((1 : ℝ) : ℂ) / n = circleMap 1 (1 / n) (2 * π - ψ) := by
    have : conj ω = exp (((2 * π - ψ : ℝ) : ℂ) * I) := by
      rw [hω, rayDir, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← hψ,
        show ((2 * π - ψ : ℝ) : ℂ) * I = (↑ψ * -I) + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [circleMap, this]; push_cast; ring
  -- the pieces
  have hE1 : (1 : ℝ) ≤ n * E := hnE
  have hr1 := rayInt_eq_sub (F := F) (by omega) hE1 (fun t ht => (hray t ht).1) hΦu hFu.continuousOn
  have hr2 := rayInt_eq_sub (F := F) (ω := conj ω) (by omega) hE1 (fun t ht => (hray t ht).2) hΦl
    hFl.continuousOn
  have ha1 := smallArcInt_eq_sub (F := F) (n := n) (le_of_lt (by linarith : ψ < π))
    (fun θ hθ => (mem_halfRegion_arc hφ1 hψφ hn hnη).1 hθ) hΦu hFu.continuousOn
  have ha2 := smallArcInt_eq_sub (F := F) (n := n) (by linarith : π ≤ 2 * π - ψ)
    (fun θ hθ => (mem_halfRegion_arc hφ1 hψφ hn hnη).2 hθ) hΦl hFl.continuousOn
  have hsplit := smallArcInt_add (F := F) (n := n) (le_of_lt (by linarith : ψ < π))
    (by linarith : π ≤ 2 * π - ψ) (by
      rintro _ ⟨θ, hθ, rfl⟩
      rcases le_total θ π with h | h
      · have hm := (mem_halfRegion_arc hφ1 hψφ hn hnη).1 ⟨hθ.1, h⟩
        exact (hFu.differentiableAt ((isOpen_halfRegion _ _ _).mem_nhds hm)).continuousAt
          |>.continuousWithinAt
      · have hm := (mem_halfRegion_arc hφ1 hψφ hn hnη).2 ⟨h, hθ.2⟩
        exact (hFl.differentiableAt ((isOpen_halfRegion _ _ _).mem_nhds hm)).continuousAt
          |>.continuousWithinAt)
  have hs1 := segInt_eq_sub (F := F) (Φ := Φu) (p := (apex n : ℂ)) (q := P)
    (fun z hz => hΦu z ((convex_halfRegion φ1 η1 1).segment_subset ha_u hPu hz))
    (hFu.continuousOn.mono ((convex_halfRegion φ1 η1 1).segment_subset ha_u hPu))
  have hs2 := segInt_eq_sub (F := F) (Φ := Φl) (p := (apex n : ℂ)) (q := conj P)
    (fun z hz => hΦl z ((convex_halfRegion φ1 η1 (-1)).segment_subset ha_l hPl hz))
    (hFl.continuousOn.mono ((convex_halfRegion φ1 η1 (-1)).segment_subset ha_l hPl))
  unfold paperContourInt deltaContourInt
  rw [← hω, ← hψ, ← hsplit, hr1, hr2, ha1, ha2, hs1, hs2, hPend, hPend', hQ, hQ', ← hapexC]
  ring

end SingularityAnalysis
