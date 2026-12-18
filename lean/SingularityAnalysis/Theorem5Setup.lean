module

public import SingularityAnalysis.Weighted
public import SingularityAnalysis.Statements
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.Liouville

/-!
# Slowly varying functions: consequences of (V1), (V2)

From (V1) and the *first* half of (V2) (`L(u e^{iθ})/L(u) → 1` uniformly in `θ`) we derive

* `tendsto_logDer`: the logarithmic derivative `ℓ(u) = u L'(u)/L(u)` tends to `0` along the
  real axis (Cauchy estimate for `w ↦ L(w e^{iτ})/L(w)` plus the fundamental theorem of
  calculus in the angular variable);
* `norm_sub_le_of_ratio` (Grönwall): for every `κ > 0` and all large real `x, y`,
  `|L(y) - L(x)| ≤ |L(x)| (max(y/x, x/y)^κ - 1)`;
* `potterWeight_of_slowlyVarying`: `x ↦ |L(max x X)|` is a Potter weight with any exponent
  `κ > 0`;
* `norm_L_inv_one_sub`: for `z ∈ Δ` near `1`, `L(1/(1-z))` is within a factor `1 ± η` of
  `L(1/|1-z|)`.

The second half of (V2) (`L(u log² u) ∼ L(u)`) is not needed.
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The logarithmic derivative `v L'(v) / L(v)`. -/
def logDer (L : ℂ → ℂ) (v : ℂ) : ℂ := v * deriv L v / L v

/-- The data of a slowly varying function (unpacked). -/
structure SVData (L : ℂ → ℂ) (u0 φL : ℝ) (ε : ℝ → ℝ) : Prop where
  u0_pos : 0 < u0
  φ_pos : 0 < φL
  φ_lt : φL < π / 2
  hε : Tendsto ε atTop (𝓝 0)
  V1 : ∀ u : ℂ, u ≠ u0 → |arg (u - u0)| ≤ π - φL → L u ≠ 0 ∧ AnalyticAt ℂ L u
  V2 : ∀ θ ∈ Icc (-(π - φL)) (π - φL), ∀ u : ℝ, u0 ≤ u →
    ‖L (u * exp (θ * I)) / L u - 1‖ < ε u

lemma SlowlyVaryingWeak.svData {L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) :
    ∃ u0 φL : ℝ, ∃ ε : ℝ → ℝ, SVData L u0 φL ε := by
  obtain ⟨u0, φL, ε, h0, hφ, hφ', hε, hV1, hV2⟩ := hL.exists_data
  exact ⟨u0, φL, ε, ⟨h0, hφ, hφ', hε, hV1, hV2⟩⟩

lemma SlowlyVarying.svData {L : ℂ → ℂ} (hL : SlowlyVarying L) :
    ∃ u0 φL : ℝ, ∃ ε : ℝ → ℝ, SVData L u0 φL ε := hL.toWeak.svData

/-! ### Generic lemmas -/

lemma re_mul_exp (w : ℂ) (τ : ℝ) :
    (w * exp (τ * I)).re = w.re * Real.cos τ - w.im * Real.sin τ := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma abs_arg_le_pi_div_six {u : ℝ} (hu : 0 < u) {w : ℂ} (hw : w ∈ closedBall (u : ℂ) (u / 4)) :
    |arg w| ≤ π / 6 ∧ 3 * u / 4 ≤ ‖w‖ ∧ 3 * u / 4 ≤ w.re ∧ |w.im| ≤ u / 4 := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre : |w.re - u| ≤ u / 4 := by
    have := Complex.abs_re_le_norm (w - u); simp at this; linarith
  have him : |w.im| ≤ u / 4 := by
    have := Complex.abs_im_le_norm (w - u); simp at this; linarith
  have hre' : 3 * u / 4 ≤ w.re := by linarith [(abs_le.mp hre).1]
  have hn : 3 * u / 4 ≤ ‖w‖ := hre'.trans (Complex.re_le_norm w)
  refine ⟨?_, hn, hre', him⟩
  have hn0 : 0 < ‖w‖ := by linarith
  have hlt : |arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hsin : |Real.sin (arg w)| ≤ 1 / 3 := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith
  -- Jordan: `2/π |x| ≤ |sin x|` on `[-π/2, π/2]`
  have hJ : 2 / π * |arg w| ≤ |Real.sin (arg w)| := by
    rcases le_total 0 (arg w) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_lt.mp hlt]))]
      exact Real.mul_le_sin h (by linarith [abs_lt.mp hlt])
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
        (by linarith [abs_lt.mp hlt])), ← Real.sin_neg]
      have := Real.mul_le_sin (x := -arg w) (by linarith) (by linarith [abs_lt.mp hlt])
      linarith
  have hπ := Real.pi_pos
  have : 2 / π * |arg w| ≤ 1 / 3 := hJ.trans hsin
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
  linarith

lemma re_rot_ge {u : ℝ} (hu : 0 < u) {w : ℂ} (hw : w ∈ closedBall (u : ℂ) (u / 4)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) : u / 2 ≤ (w * exp (τ * I)).re := by
  obtain ⟨-, -, hre, him⟩ := abs_arg_le_pi_div_six hu hw
  rw [re_mul_exp]
  have hc : 7 / 8 ≤ Real.cos τ := by
    have := Real.one_sub_sq_div_two_le_cos (x := τ)
    nlinarith [hτ.1, hτ.2]
  have hs : |Real.sin τ| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans (by
    rw [abs_of_nonneg hτ.1]; exact hτ.2)
  have h1 : 3 * u / 4 * (7 / 8) ≤ w.re * Real.cos τ :=
    mul_le_mul hre hc (by norm_num) (by linarith)
  have h2 : w.im * Real.sin τ ≤ u / 4 * (1 / 2) := by
    calc w.im * Real.sin τ ≤ |w.im * Real.sin τ| := le_abs_self _
      _ = |w.im| * |Real.sin τ| := abs_mul _ _
      _ ≤ u / 4 * (1 / 2) := mul_le_mul him hs (abs_nonneg _) (by linarith)
  linarith

lemma norm_sub_le_gronwall {g c : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (hd : ∀ σ ∈ Icc a b, HasDerivAt g (c σ * g σ) σ) (hc : ∀ σ ∈ Icc a b, ‖c σ‖ ≤ κ) :
    ‖g b - g a‖ ≤ ‖g a‖ * (Real.exp (κ * (b - a)) - 1) := by
  have hcont : ContinuousOn (fun σ => g σ - g a) (Icc a b) := fun σ hσ =>
    ((hd σ hσ).continuousAt.sub continuousAt_const).continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun σ => g σ - g a)
    (f' := fun σ => c σ * g σ) (δ := 0) (K := κ) (ε := κ * ‖g a‖) hcont
    (fun σ hσ => ((hd σ (Ico_subset_Icc_self hσ)).sub_const (g a)).hasDerivWithinAt)
    (by simp) (fun σ hσ => by
      have hσ' := Ico_subset_Icc_self hσ
      rw [norm_mul]
      calc ‖c σ‖ * ‖g σ‖ ≤ κ * ‖g σ‖ := mul_le_mul_of_nonneg_right (hc σ hσ') (norm_nonneg _)
        _ ≤ κ * (‖g σ - g a‖ + ‖g a‖) := by
            gcongr; exact norm_le_norm_sub_add (g σ) (g a)
        _ = κ * ‖g σ - g a‖ + κ * ‖g a‖ := by ring) b ⟨hab, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hκ.ne'] at h
  simp only at h
  calc ‖g b - g a‖ ≤ 0 * Real.exp (κ * (b - a)) + κ * ‖g a‖ / κ * (Real.exp (κ * (b - a)) - 1) := h
    _ = ‖g a‖ * (Real.exp (κ * (b - a)) - 1) := by field_simp; ring

lemma clamp_ratio_le {x y X : ℝ} (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) :
    max (max y X / max x X) (max x X / max y X) ≤ max (y / x) (x / y) := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → max b X / max a X ≤ max (b / a) (a / b) := by
    intro a b ha hb
    have ha' : 0 < max a X := lt_of_lt_of_le hX (le_max_right _ _)
    rcases le_total b X with hbX | hbX
    · rw [max_eq_right hbX, div_le_iff₀ ha']
      have : 1 ≤ max (b / a) (a / b) := by
        rcases le_total a b with h | h
        · exact le_max_of_le_left ((one_le_div ha).mpr h)
        · exact le_max_of_le_right ((one_le_div hb).mpr h)
      nlinarith [le_max_right a X]
    · rw [max_eq_left hbX]
      calc b / max a X ≤ b / a := div_le_div_of_nonneg_left hb.le ha (le_max_left _ _)
        _ ≤ _ := le_max_left _ _
  exact max_le (key x y hx hy) (by rw [max_comm (y / x)]; exact key y x hy hx)

lemma abs_arg_neg {v : ℂ} (hv : v ≠ 0) : |arg (-v)| = π - |arg v| := by
  have hπ := Real.pi_pos
  rcases lt_trichotomy v.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h]
    have h1 : arg v < 0 := Complex.arg_neg_iff.mpr h
    have h2 := neg_pi_lt_arg v
    rw [abs_of_nonpos h1.le, abs_of_nonneg (by linarith)]; ring
  · have hv' : v = (v.re : ℂ) := by apply Complex.ext <;> simp [h]
    have hre : v.re ≠ 0 := by intro h0; apply hv; rw [hv', h0]; simp
    rcases lt_or_gt_of_ne hre with hr | hr
    · rw [hv', ← Complex.ofReal_neg, arg_ofReal_of_nonneg (by linarith), arg_ofReal_of_neg hr]
      simp [abs_of_pos hπ]
    · rw [hv', ← Complex.ofReal_neg, arg_ofReal_of_neg (by linarith), arg_ofReal_of_nonneg hr.le]
      simp [abs_of_pos hπ]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h]
    have h1 : 0 < arg v := by
      rcases (arg_nonneg_iff.mpr h.le).lt_or_eq with h' | h'
      · exact h'
      · exfalso; rw [eq_comm, Complex.arg_eq_zero_iff] at h'; linarith [h'.2]
    have h2 := arg_le_pi v
    rw [abs_of_pos h1, abs_of_nonpos (by linarith)]; ring

lemma abs_arg_inv_one_sub {φ' η : ℝ} (hφ' : 0 < φ') (hφ'' : φ' < π) {z : ℂ}
    (hz : z ∈ Delta φ' η) : |arg (1 / (1 - z))| ≤ π - φ' := by
  rw [mem_Delta_iff_arg hφ' hφ''] at hz
  obtain ⟨-, hz1, harg⟩ := hz
  have hv : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1 : |arg (1 - z)| = π - |arg (z - 1)| := by
    rw [show 1 - z = -(z - 1) by ring]; exact abs_arg_neg hv
  rw [one_div, arg_inv]
  split_ifs with h
  · rw [h] at h1; rw [abs_of_pos Real.pi_pos] at h1 ⊢
    have := abs_nonneg (arg (z - 1)); linarith
  · rw [abs_neg]; linarith

namespace SVData

variable {L : ℂ → ℂ} {u0 φL : ℝ} {ε : ℝ → ℝ} (hS : SVData L u0 φL ε)
include hS

lemma good {w : ℂ} (hw : u0 < w.re) : L w ≠ 0 ∧ AnalyticAt ℂ L w := by
  have hne : w ≠ u0 := by
    intro h; rw [h] at hw; simp at hw
  apply hS.V1 w hne
  have h1 : |arg (w - u0)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp; linarith))
  have := hS.φ_lt
  linarith

lemma exists_ratio_le {η : ℝ} (hη : 0 < η) :
    ∃ U, u0 < U ∧ ∀ x : ℝ, U ≤ x → ∀ θ : ℝ, |θ| ≤ π - φL →
      ‖L (x * exp (θ * I)) / L x - 1‖ ≤ η := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hS.hε.eventually (ge_mem_nhds hη))
  refine ⟨max U (u0 + 1), by linarith [le_max_right U (u0 + 1)], fun x hx θ hθ => ?_⟩
  exact (hS.V2 θ (abs_le.mp hθ) x (by linarith [le_max_right U (u0 + 1)])).le.trans
    (hU x ((le_max_left _ _).trans hx))

/-! ### The logarithmic derivative tends to `0` -/

/-- The key Cauchy estimate: `|ℓ(u e^{iτ}) - ℓ(u)| ≤ 32 η`. -/
lemma norm_logDer_rot_sub_le {η U : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hU0 : u0 ≤ U)
    (hU : ∀ x : ℝ, U ≤ x → ∀ θ : ℝ, |θ| ≤ π - φL → ‖L (x * exp (θ * I)) / L x - 1‖ ≤ η)
    {u : ℝ} (hu : 4 * U / 3 ≤ u) (hu0 : 2 * u0 < u) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) :
    ‖logDer L (u * exp (τ * I)) - logDer L u‖ ≤ 32 * η := by
  have hupos : 0 < u := by linarith [hS.u0_pos]
  have hπ := Real.pi_pos
  have hφL := hS.φ_lt
  set e := exp (τ * I) with he
  have hgood : ∀ w ∈ closedBall (u : ℂ) (u / 4),
      (L w ≠ 0 ∧ AnalyticAt ℂ L w) ∧ (L (w * e) ≠ 0 ∧ AnalyticAt ℂ L (w * e)) := by
    intro w hw
    obtain ⟨-, -, hre, -⟩ := abs_arg_le_pi_div_six hupos hw
    exact ⟨hS.good (by linarith), hS.good (by linarith [re_rot_ge hupos hw hτ])⟩
  set P : ℂ → ℂ := fun w => L (w * e) / L w with hP
  -- `|P - 1| ≤ 4η` on the closed disc
  have hPb : ∀ w ∈ closedBall (u : ℂ) (u / 4), ‖P w - 1‖ ≤ 4 * η := by
    intro w hw
    obtain ⟨harg, hnorm, -, -⟩ := abs_arg_le_pi_div_six hupos hw
    set x := ‖w‖ with hx
    have hxU : U ≤ x := by linarith
    have hw' : (x : ℂ) * exp (arg w * I) = w := norm_mul_exp_arg_mul_I w
    have hwe : w * e = (x : ℂ) * exp (((arg w + τ : ℝ) : ℂ) * I) := by
      nth_rewrite 1 [← hw']
      rw [he, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
    have hθ1 : |arg w| ≤ π - φL := by linarith
    have hθ2 : |arg w + τ| ≤ π - φL := by
      have := abs_add_le (arg w) τ
      rw [abs_of_nonneg hτ.1] at this; linarith [hτ.2, Real.two_le_pi]
    have h1 := hU x hxU (arg w + τ) hθ2
    have h2 := hU x hxU (arg w) hθ1
    have hLx : L x ≠ 0 := (hS.good (w := (x : ℂ)) (by
      rw [Complex.ofReal_re]; linarith [hS.u0_pos])).1
    set R1 := L ((x : ℂ) * exp (((arg w + τ : ℝ) : ℂ) * I)) / L x
    set R2 := L ((x : ℂ) * exp ((arg w : ℂ) * I)) / L x
    have hR2 : 1 / 2 ≤ ‖R2‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - R2)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
    have hPw : P w = R1 / R2 := by
      simp only [hP, R1, R2]
      rw [hwe, hw']
      have hLw : L w ≠ 0 := (hgood w hw).1.1
      field_simp
    rw [hPw, div_sub_one (by intro h; rw [h, norm_zero] at hR2; linarith), norm_div,
      div_le_iff₀ (by linarith)]
    have : ‖R1 - R2‖ ≤ 2 * η := by
      calc ‖R1 - R2‖ = ‖(R1 - 1) - (R2 - 1)‖ := by ring_nf
        _ ≤ ‖R1 - 1‖ + ‖R2 - 1‖ := norm_sub_le _ _
        _ ≤ 2 * η := by linarith
    nlinarith
  -- differentiability
  have hdP : DifferentiableOn ℂ P (closedBall (u : ℂ) (u / 4)) := by
    intro w hw
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hgood w hw
    apply DifferentiableAt.differentiableWithinAt
    exact (h4.differentiableAt.comp w (differentiableAt_id.mul_const e)).div h2.differentiableAt h1
  have hdc : DiffContOnCl ℂ (fun w => P w - 1) (ball (u : ℂ) (u / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hdP.sub_const 1
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < u / 4)
    hdc (fun w hw => hPb w (sphere_subset_closedBall hw))
  have hderiv_eq : deriv (fun w => P w - 1) u = deriv P u := by
    simp [deriv_sub_const]
  rw [hderiv_eq] at hcauchy
  -- identify `deriv P u`
  obtain ⟨⟨hLu, hLa⟩, ⟨hLue, hLea⟩⟩ := hgood u (mem_closedBall_self (by positivity))
  have hPd : HasDerivAt P ((deriv L (u * e) * e * L u - L (u * e) * deriv L u) / L u ^ 2) u := by
    have h1 : HasDerivAt (fun w => L (w * e)) (deriv L (u * e) * e) u := by
      have := hLea.differentiableAt.hasDerivAt.comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).mul_const e)
      simpa [Function.comp_def] using this
    exact h1.div hLa.differentiableAt.hasDerivAt hLu
  rw [hPd.deriv] at hcauchy
  have hPu : ‖P u - 1‖ ≤ 4 * η := hPb u (mem_closedBall_self (by positivity))
  have hPu0 : 1 / 2 ≤ ‖P u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - P u)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  have hkey : logDer L (u * e) - logDer L u =
      (u : ℂ) * ((deriv L (u * e) * e * L u - L (u * e) * deriv L u) / L u ^ 2) / P u := by
    simp only [logDer, hP]
    field_simp
  rw [hkey, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hupos.le,
    div_le_iff₀ (by linarith)]
  calc u * ‖(deriv L (u * e) * e * L u - L (u * e) * deriv L u) / L u ^ 2‖ ≤
      u * (4 * η / (u / 4)) := mul_le_mul_of_nonneg_left hcauchy hupos.le
    _ = 16 * η := by field_simp; norm_num
    _ ≤ 32 * η * ‖P u‖ := by nlinarith

/-- `ℓ(u) → 0` along the real axis. -/
theorem tendsto_logDer : Tendsto (fun u : ℝ => logDer L u) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  set η := min (1 / 8) (e / 100) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηe : η ≤ e / 100 := min_le_right _ _
  obtain ⟨U, hU0, hU⟩ := hS.exists_ratio_le hη0
  refine ⟨max (4 * U / 3) (2 * u0 + 1), fun u hu => ?_⟩
  have hu1 : 4 * U / 3 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2 * u0 < u := by linarith [le_max_right (4 * U / 3) (2 * u0 + 1)]
  have hupos : 0 < u := by linarith [hS.u0_pos]
  rw [dist_zero_right]
  -- the curve `τ ↦ u e^{iτ}` and `R(τ) = L(u e^{iτ})/L(u)`
  set γ : ℝ → ℂ := fun τ => (u : ℂ) * exp (τ * I) with hγ
  have hγmem : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), u0 < (γ τ).re := by
    intro τ hτ
    have := re_rot_ge hupos (mem_closedBall_self (by positivity) : (u : ℂ) ∈ closedBall (u : ℂ) (u / 4)) hτ
    simp only [hγ]; linarith
  have hLu : L u ≠ 0 := (hS.good (by simp; linarith)).1
  set R : ℝ → ℂ := fun τ => L (γ τ) / L u with hR
  have hγd : ∀ τ : ℝ, HasDerivAt γ ((u : ℂ) * (I * exp ((τ : ℂ) * I))) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * I) I τ := by
      have := ((hasDerivAt_id τ).ofReal_comp).mul_const I
      simpa using this
    have h3 := h1.cexp.const_mul (u : ℂ)
    convert h3 using 1
    ring
  have hRd : ∀ τ ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt R (I * logDer L (γ τ) * R τ) τ := by
    intro τ hτ
    obtain ⟨hL0, hLa⟩ := hS.good (hγmem τ hτ)
    have h1 : HasDerivAt (fun τ => L (γ τ) / L u)
        (deriv L (γ τ) * ((u : ℂ) * (I * exp ((τ : ℂ) * I))) / L u) τ :=
      (hLa.differentiableAt.hasDerivAt.comp τ (hγd τ)).div_const (L u)
    refine h1.congr_deriv ?_
    have hL0' : L ((u : ℂ) * exp ((τ : ℂ) * I)) ≠ 0 := hL0
    simp only [logDer, hR, hγ]
    field_simp
  -- continuity of the derivative
  have hcont : ContinuousOn (fun τ => I * logDer L (γ τ) * R τ) (Icc (0 : ℝ) (1 / 2)) := by
    intro τ hτ
    obtain ⟨hL0, hLa⟩ := hS.good (hγmem τ hτ)
    apply ContinuousAt.continuousWithinAt
    have hγc : ContinuousAt γ τ := (hγd τ).continuousAt
    have hLc : ContinuousAt (fun τ => L (γ τ)) τ := hLa.continuousAt.comp hγc
    have hdc : ContinuousAt (fun τ => deriv L (γ τ)) τ := hLa.deriv.continuousAt.comp hγc
    simp only [logDer, hR]
    exact (continuousAt_const.mul ((hγc.mul hdc).div hLc hL0)).mul (hLc.div_const _)
  have hFTC : R (1 / 2) - R 0 = ∫ τ in (0 : ℝ)..(1 / 2), I * logDer L (γ τ) * R τ := by
    rw [integral_eq_sub_of_hasDerivAt (fun τ hτ => hRd τ (by
      rw [uIcc_of_le (by norm_num)] at hτ; exact hτ))
      ((hcont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable)]
  have hR0 : R 0 = 1 := by
    simp only [hR, hγ]; simp [hLu]
  -- bounds on `R`
  have hRb : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), ‖R τ - 1‖ ≤ η := by
    intro τ hτ
    have hθ : |τ| ≤ π - φL := by
      rw [abs_of_nonneg hτ.1]; have := hS.φ_lt; linarith [hτ.2, Real.two_le_pi]
    exact hU u (by linarith) τ hθ
  have hRn : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), ‖R τ‖ ≤ 2 := by
    intro τ hτ
    have := norm_le_norm_add_norm_sub' (R τ) 1
    have h := hRb τ hτ
    rw [norm_one] at this; linarith
  have hld : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), ‖logDer L (γ τ) - logDer L u‖ ≤ 32 * η :=
    fun τ hτ => hS.norm_logDer_rot_sub_le hη0 hη8 hU0.le hU hu1 hu2 hτ
  -- decomposition of the integral
  have hRint : IntervalIntegrable R volume 0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    intro τ hτ
    exact ((hRd τ hτ).continuousAt).continuousWithinAt
  have hdint : IntervalIntegrable (fun τ => I * (logDer L (γ τ) - logDer L u) * R τ) volume
      0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    have h1 : ContinuousOn (fun τ => I * logDer L (γ τ) * R τ) (Icc (0 : ℝ) (1 / 2)) := hcont
    have h2 : ContinuousOn (fun τ => I * logDer L u * R τ) (Icc (0 : ℝ) (1 / 2)) := by
      intro τ hτ
      exact (continuousAt_const.mul ((hRd τ hτ).continuousAt)).continuousWithinAt
    exact (h1.sub h2).congr (fun τ _ => by simp only [Pi.sub_apply]; ring)
  have hsplit : (∫ τ in (0 : ℝ)..(1 / 2), I * logDer L (γ τ) * R τ) =
      I * logDer L u * (∫ τ in (0 : ℝ)..(1 / 2), R τ) +
        ∫ τ in (0 : ℝ)..(1 / 2), I * (logDer L (γ τ) - logDer L u) * R τ := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add (hRint.const_mul _) hdint]
    congr 1; funext τ; ring
  have hI1 : ‖(∫ τ in (0 : ℝ)..(1 / 2), R τ) - 1 / 2‖ ≤ η * (1 / 2) := by
    have : (∫ τ in (0 : ℝ)..(1 / 2), R τ) - 1 / 2 = ∫ τ in (0 : ℝ)..(1 / 2), (R τ - 1) := by
      rw [integral_sub hRint intervalIntegrable_const]; simp
    rw [this]
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / 2) (C := η)
      (f := fun τ => R τ - 1) (fun τ hτ => hRb τ (by
        rw [uIoc_of_le (by norm_num)] at hτ; exact ⟨hτ.1.le, hτ.2⟩))
    rwa [sub_zero, abs_of_pos (by norm_num)] at h
  have hI1' : (1 - η) / 2 ≤ ‖∫ τ in (0 : ℝ)..(1 / 2), R τ‖ := by
    have := norm_sub_norm_le (1 / 2 : ℂ) ((1 / 2 : ℂ) - ∫ τ in (0 : ℝ)..(1 / 2), R τ)
    rw [sub_sub_cancel, norm_sub_rev] at this
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2] at this
    linarith
  have hI2 : ‖∫ τ in (0 : ℝ)..(1 / 2), I * (logDer L (γ τ) - logDer L u) * R τ‖ ≤
      32 * η * 2 * (1 / 2) := by
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / 2) (C := 32 * η * 2)
      (f := fun τ => I * (logDer L (γ τ) - logDer L u) * R τ) (fun τ hτ => by
        rw [uIoc_of_le (by norm_num)] at hτ
        have hτ' : τ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hτ.1.le, hτ.2⟩
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        exact mul_le_mul (hld τ hτ') (hRn τ hτ') (norm_nonneg _) (by positivity))
    rwa [sub_zero, abs_of_pos (by norm_num)] at h
  have hmain : I * logDer L u * (∫ τ in (0 : ℝ)..(1 / 2), R τ) =
      (R (1 / 2) - 1) - ∫ τ in (0 : ℝ)..(1 / 2), I * (logDer L (γ τ) - logDer L u) * R τ := by
    rw [← hR0, hFTC, hsplit]; ring
  have hnorm := congrArg norm hmain
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at hnorm
  have hbound : ‖logDer L u‖ * ‖∫ τ in (0 : ℝ)..(1 / 2), R τ‖ ≤ η + 32 * η := by
    rw [hnorm]
    refine (norm_sub_le _ _).trans ?_
    have := hRb (1 / 2) ⟨by norm_num, le_rfl⟩
    linarith
  have hpos : 0 < (1 - η) / 2 := by linarith
  have : ‖logDer L (u : ℂ)‖ * ((1 - η) / 2) ≤ 33 * η :=
    le_trans (mul_le_mul_of_nonneg_left hI1' (norm_nonneg _)) (by linarith)
  have hfin : ‖logDer L (u : ℂ)‖ ≤ 33 * η / ((1 - η) / 2) := by
    rw [le_div_iff₀ hpos]; exact this
  calc ‖logDer L (u : ℂ)‖ ≤ 33 * η / ((1 - η) / 2) := hfin
    _ ≤ 33 * η / (7 / 16) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num); linarith
    _ < e := by nlinarith

/-! ### Grönwall: slow growth along the real axis -/

/-- `|L(y) - L(x)| ≤ |L(x)| (max(y/x, x/y)^κ - 1)` for large real `x, y`. -/
theorem exists_gronwall {κ : ℝ} (hκ : 0 < κ) :
    ∃ X, 1 ≤ X ∧ u0 < X ∧ ∀ x y : ℝ, X ≤ x → X ≤ y →
      ‖L y - L x‖ ≤ ‖L x‖ * (max (y / x) (x / y) ^ κ - 1) := by
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hS.tendsto_logDer κ hκ)
  set X := max (max X0 1) (u0 + 1) with hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans (le_max_left _ _)
  have hXu : u0 < X := by linarith [le_max_right (max X0 1) (u0 + 1), hX]
  have hXX0 : X0 ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨X, hX1, hXu, fun x y hx hy => ?_⟩
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  -- the curve `σ ↦ L(e^σ)` and its derivative
  have hderiv : ∀ σ : ℝ, X ≤ Real.exp σ →
      HasDerivAt (fun σ : ℝ => L (Real.exp σ)) (logDer L (Real.exp σ) * L (Real.exp σ)) σ := by
    intro σ hσ
    obtain ⟨hL0, hLa⟩ := hS.good (w := (Real.exp σ : ℂ)) (by
      rw [Complex.ofReal_re]; linarith)
    have h1 : HasDerivAt (fun σ : ℝ => ((Real.exp σ : ℝ) : ℂ)) (Real.exp σ : ℂ) σ :=
      (Real.hasDerivAt_exp σ).ofReal_comp
    refine (hLa.differentiableAt.hasDerivAt.comp σ h1).congr_deriv ?_
    simp only [logDer]
    field_simp
  have hbound : ∀ σ : ℝ, X ≤ Real.exp σ → ‖logDer L (Real.exp σ)‖ ≤ κ := by
    intro σ hσ
    have := hX0 (Real.exp σ) (hXX0.trans hσ)
    rw [dist_zero_right] at this; exact this.le
  rcases le_total x y with hxy | hxy
  · -- forward
    have h := norm_sub_le_gronwall (g := fun σ : ℝ => L (Real.exp σ))
      (c := fun σ => logDer L (Real.exp σ)) (Real.log_le_log hx0 hxy) hκ
      (fun σ hσ => hderiv σ (by
        calc X ≤ x := hx
          _ = Real.exp (Real.log x) := (Real.exp_log hx0).symm
          _ ≤ Real.exp σ := Real.exp_le_exp.mpr hσ.1))
      (fun σ hσ => hbound σ (by
        calc X ≤ x := hx
          _ = Real.exp (Real.log x) := (Real.exp_log hx0).symm
          _ ≤ Real.exp σ := Real.exp_le_exp.mpr hσ.1))
    simp only [Real.exp_log hx0, Real.exp_log hy0] at h
    have hm : max (y / x) (x / y) = y / x := by
      apply max_eq_left
      rw [div_le_div_iff₀ hy0 hx0]; nlinarith
    rw [hm, Real.rpow_def_of_pos (by positivity), Real.log_div hy0.ne' hx0.ne']
    convert h using 3; ring
  · -- backward
    have h := norm_sub_le_gronwall (g := fun σ : ℝ => L (Real.exp (-σ)))
      (c := fun σ => -logDer L (Real.exp (-σ)))
      (a := -Real.log x) (b := -Real.log y) (by linarith [Real.log_le_log hy0 hxy]) hκ
      (fun σ hσ => by
        have hσ' : X ≤ Real.exp (-σ) := by
          calc X ≤ y := hy
            _ = Real.exp (Real.log y) := (Real.exp_log hy0).symm
            _ ≤ Real.exp (-σ) := Real.exp_le_exp.mpr (by linarith [hσ.2])
        have := (hderiv (-σ) hσ').scomp σ (hasDerivAt_neg σ)
        refine this.congr_deriv ?_
        rw [neg_one_smul]; ring)
      (fun σ hσ => by
        rw [norm_neg]
        exact hbound (-σ) (by
          calc X ≤ y := hy
            _ = Real.exp (Real.log y) := (Real.exp_log hy0).symm
            _ ≤ Real.exp (-σ) := Real.exp_le_exp.mpr (by linarith [hσ.2])))
    simp only [neg_neg, Real.exp_log hx0, Real.exp_log hy0] at h
    have hm : max (y / x) (x / y) = x / y := by
      apply max_eq_right
      rw [div_le_div_iff₀ hx0 hy0]; nlinarith
    rw [hm, Real.rpow_def_of_pos (by positivity), Real.log_div hx0.ne' hy0.ne']
    convert h using 2
    ring_nf

/-! ### Potter weights -/

theorem potterWeight {κ : ℝ} (hκ : 0 < κ) {X : ℝ} (hX1 : 1 ≤ X) (hXu : u0 < X)
    (hG : ∀ x y : ℝ, X ≤ x → X ≤ y → ‖L y - L x‖ ≤ ‖L x‖ * (max (y / x) (x / y) ^ κ - 1)) :
    PotterWeight (fun x => ‖L ((max x X : ℝ) : ℂ)‖) 1 κ where
  pos x _ := norm_pos_iff.mpr (hS.good (w := ((max x X : ℝ) : ℂ)) (by
    rw [Complex.ofReal_re]; linarith [le_max_right x X])).1
  nonneg_κ := hκ.le
  bound x y hx hy := by
    have h := hG (max x X) (max y X) (le_max_right _ _) (le_max_right _ _)
    have h1 : ‖L ((max y X : ℝ) : ℂ)‖ ≤ ‖L ((max x X : ℝ) : ℂ)‖ *
        max (max y X / max x X) (max x X / max y X) ^ κ := by
      have := norm_le_norm_add_norm_sub' (L ((max y X : ℝ) : ℂ)) (L ((max x X : ℝ) : ℂ))
      calc ‖L ((max y X : ℝ) : ℂ)‖ ≤ ‖L ((max x X : ℝ) : ℂ)‖ +
            ‖L ((max y X : ℝ) : ℂ) - L ((max x X : ℝ) : ℂ)‖ := this
        _ ≤ ‖L ((max x X : ℝ) : ℂ)‖ + ‖L ((max x X : ℝ) : ℂ)‖ *
            (max (max y X / max x X) (max x X / max y X) ^ κ - 1) := by gcongr
        _ = _ := by ring
    have h2 := clamp_ratio_le hx hy (by linarith : (0 : ℝ) < X)
    have hm0 : 0 ≤ max (max y X / max x X) (max x X / max y X) :=
      le_max_of_le_left (div_nonneg (by linarith [le_max_right y X]) (by linarith [le_max_right x X]))
    calc ‖L ((max y X : ℝ) : ℂ)‖ ≤ ‖L ((max x X : ℝ) : ℂ)‖ *
          max (max y X / max x X) (max x X / max y X) ^ κ := h1
      _ ≤ ‖L ((max x X : ℝ) : ℂ)‖ * max (y / x) (x / y) ^ κ := by
          gcongr
      _ = 1 * max (y / x) (x / y) ^ κ * ‖L ((max x X : ℝ) : ℂ)‖ := by ring

/-! ### Geometry: `1/(1-z)` for `z ∈ Δ` lies in the sector of (V2) -/

/-- For `z ∈ Δ(φ', ·)` (`φ' ≥ φ_L`) close to `1`, `L(1/(1-z))` is close to `L(1/|1-z|)`. -/
theorem norm_L_inv_one_sub {η U : ℝ} (hU0 : u0 < U)
    (hU : ∀ x : ℝ, U ≤ x → ∀ θ : ℝ, |θ| ≤ π - φL → ‖L (x * exp (θ * I)) / L x - 1‖ ≤ η)
    {φ' η' : ℝ} (hφ' : φL ≤ φ') (hφ'' : φ' < π) {z : ℂ} (hz : z ∈ Delta φ' η')
    (hzU : U ≤ ‖1 - z‖⁻¹) :
    ‖L (1 / (1 - z)) - L ((‖1 - z‖⁻¹ : ℝ) : ℂ)‖ ≤ η * ‖L ((‖1 - z‖⁻¹ : ℝ) : ℂ)‖ := by
  have hφ0 : 0 < φ' := lt_of_lt_of_le hS.φ_pos hφ'
  have harg := abs_arg_inv_one_sub hφ0 hφ'' hz
  have hn : ‖1 / (1 - z)‖ = ‖1 - z‖⁻¹ := by rw [norm_div, norm_one, one_div]
  have hw : ((‖1 - z‖⁻¹ : ℝ) : ℂ) * exp (arg (1 / (1 - z)) * I) = 1 / (1 - z) := by
    rw [← hn]; exact norm_mul_exp_arg_mul_I _
  have h := hU _ hzU (arg (1 / (1 - z))) (by linarith)
  have hL0 : L ((‖1 - z‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    (hS.good (w := ((‖1 - z‖⁻¹ : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)).1
  rw [hw, div_sub_one hL0, norm_div, div_le_iff₀ (norm_pos_iff.mpr hL0)] at h
  exact h

end SVData

end SingularityAnalysis
