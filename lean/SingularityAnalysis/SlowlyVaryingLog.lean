module

public import SingularityAnalysis.Theorem5
public import SingularityAnalysis.ComplexExponents
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# `(log u)^γ (log log u)^δ` is slowly varying (N3)

We show that `L(u) = (log u)^γ (log log u)^δ` (principal branches, `γ, δ ∈ ℂ`) satisfies
(V1) and (V2) of Section 4.2 (`slowlyVarying_Lcc`).  Hence Theorem 2 and Corollary 4 are special
cases of Theorem 5 (`theorem2_of_theorem5`, `corollary4_of_theorem5`), and Theorem 5 also gives a
`∼`-transfer for this scale (`theorem2_isEquivalent`).

Key computation: if `log v = ℓ (1 + x)` with `ℓ = log u ≥ e` real and `x` small, then
`L(v)/L(u) = exp(γ D₁ + δ D₂)` with `D₁ = log(1 + x)`, `D₂ = log(1 + D₁ / log ℓ)`, so
`|L(v)/L(u) - 1| ≤ 2 K |x|`, `K = (3/2)|γ| + (9/4)|δ|`.
For `v = u e^{iθ}` we have `x = iθ/ℓ`, for `v = u log² u` we have `x = 2 log ℓ / ℓ`.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The constant `K = (3/2)|γ| + (9/4)|δ|`. -/
def Kslow (γ δ : ℂ) : ℝ := 3 / 2 * ‖γ‖ + 9 / 4 * ‖δ‖

lemma Kslow_nonneg (γ δ : ℂ) : 0 ≤ Kslow γ δ := by unfold Kslow; positivity

lemma cpow_eq_exp {z : ℂ} (hz : z ≠ 0) (γ : ℂ) : z ^ γ = exp (log z * γ) :=
  Complex.cpow_def_of_ne_zero hz γ

/-- The ratio estimate. -/
theorem Lcc_ratio_le (γ δ : ℂ) {u : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) {v x : ℂ}
    (hv : log v = (Real.log u : ℂ) * (1 + x)) (hx : ‖x‖ ≤ 1 / 3)
    (hK : Kslow γ δ * ‖x‖ ≤ 1) :
    ‖Lcc γ δ v / Lcc γ δ u - 1‖ ≤ 2 * Kslow γ δ * ‖x‖ := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  set ℓ := Real.log u with hℓ
  have hℓe : Real.exp 1 ≤ ℓ := (Real.le_log_iff_exp_le hu0).mpr hu
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (Real.exp_pos _) hℓe
  set lam := Real.log ℓ with hlam
  have hlam1 : 1 ≤ lam := (Real.le_log_iff_exp_le hℓ0).mpr hℓe
  have hlam0 : 0 < lam := by linarith
  -- `D₁`
  have hx2 : ‖x‖ ≤ 1 / 2 := by linarith
  have h1x : 1 + x ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hx; linarith
  set D1 := log (1 + x) with hD1
  have hD1b : ‖D1‖ ≤ 3 / 2 * ‖x‖ := norm_log_one_add_half_le_self hx2
  have hD1h : ‖D1‖ ≤ 1 / 2 := by linarith
  have hD1l : ‖D1 / lam‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam0.le, div_le_iff₀ hlam0]
    nlinarith
  set D2 := log (1 + D1 / lam) with hD2
  have hD2b : ‖D2‖ ≤ 9 / 4 * ‖x‖ := by
    have := norm_log_one_add_half_le_self hD1l
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam0.le] at this
    have h' : ‖D1‖ / lam ≤ ‖D1‖ := div_le_self (norm_nonneg _) hlam1
    nlinarith
  have h1D : 1 + D1 / lam ≠ 0 := by
    intro h
    have : D1 / lam = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hD1l; linarith
  -- logarithms
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  have hsplit : (lam : ℂ) + D1 = (lam : ℂ) * (1 + D1 / lam) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hlamC]
  have hlv : log (log v) = (lam : ℂ) + D1 := by
    rw [hv, Complex.log_ofReal_mul hℓ0 h1x]
  have hlv0 : log v ≠ 0 := by
    rw [hv]; exact mul_ne_zero (by exact_mod_cast hℓ0.ne') h1x
  have hllv : log (log (log v)) = (Real.log lam : ℂ) + D2 := by
    rw [hlv, hsplit, Complex.log_ofReal_mul hlam0 h1D]
  have hllv0 : log (log v) ≠ 0 := by
    rw [hlv, hsplit]
    exact mul_ne_zero (by exact_mod_cast hlam0.ne') h1D
  have hlu : log (u : ℂ) = (ℓ : ℂ) := (Complex.ofReal_log hu0.le).symm
  have hllu : log (log (u : ℂ)) = (lam : ℂ) := by
    rw [hlu]; exact (Complex.ofReal_log hℓ0.le).symm
  have hlllu : log (log (log (u : ℂ))) = (Real.log lam : ℂ) := by
    rw [hllu]; exact (Complex.ofReal_log hlam0.le).symm
  have hlu0 : log (u : ℂ) ≠ 0 := by rw [hlu]; exact_mod_cast hℓ0.ne'
  have hllu0 : log (log (u : ℂ)) ≠ 0 := by rw [hllu]; exact_mod_cast hlam0.ne'
  -- the ratio
  have hratio : Lcc γ δ v / Lcc γ δ u = exp (D1 * γ + D2 * δ) := by
    unfold Lcc
    rw [cpow_eq_exp hlv0, cpow_eq_exp hllv0, cpow_eq_exp hlu0, cpow_eq_exp hllu0,
      hllv, hlv, hlllu, hllu, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1; ring
  rw [hratio]
  have hb : ‖D1 * γ + D2 * δ‖ ≤ Kslow γ δ * ‖x‖ := by
    calc ‖D1 * γ + D2 * δ‖ ≤ ‖D1‖ * ‖γ‖ + ‖D2‖ * ‖δ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 3 / 2 * ‖x‖ * ‖γ‖ + 9 / 4 * ‖x‖ * ‖δ‖ := by gcongr
      _ = Kslow γ δ * ‖x‖ := by unfold Kslow; ring
  calc ‖exp (D1 * γ + D2 * δ) - 1‖ ≤ 2 * ‖D1 * γ + D2 * δ‖ := norm_exp_sub_one_le (hb.trans hK)
    _ ≤ 2 * (Kslow γ δ * ‖x‖) := by gcongr
    _ = 2 * Kslow γ δ * ‖x‖ := by ring

/-! ### The comparison function -/

/-- `g(x) = (π + 2 log log x) / log x`. -/
def gslow (x : ℝ) : ℝ := (π + 2 * Real.log (Real.log x)) / Real.log x

lemma tendsto_gslow : Tendsto gslow atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => π / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have := h1.add (h2.const_mul 2)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun x => ?_
  unfold gslow; ring

/-! ### Geometry of the sector in (V1) -/

lemma norm_ge_of_arg_le {u0 : ℝ} (hu0 : 0 < u0) {u : ℂ} (hu : u ≠ u0)
    (harg : |arg (u - u0)| ≤ π - π / 3) : u0 / 2 ≤ ‖u‖ := by
  set w := u - u0 with hw
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hu
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcos : -(1 / 2) ≤ Real.cos (arg w) := by
    rw [← Real.cos_abs]
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (arg w)) (by linarith [Real.pi_pos])
      harg
    rw [Real.cos_pi_sub, Real.cos_pi_div_three] at h; linarith
  rw [Complex.cos_arg hw0, le_div_iff₀ hr] at hcos
  -- `‖u‖² = (u0 + Re w)² + (Im w)²`
  have hu' : u = u0 + w := by rw [hw]; ring
  have hsq : ‖u‖ ^ 2 = (u0 + w.re) ^ 2 + w.im ^ 2 := by
    rw [hu', Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have : (u0 / 2) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg (‖w‖ - u0 / 2)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).mp this

lemma mem_slitPlane_of_arg_le {u0 : ℝ} (hu0 : 0 < u0) {u : ℂ}
    (harg : |arg (u - u0)| ≤ π - π / 3) : u ∈ slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hπ : arg (u - u0) = π := by
    rw [Complex.arg_eq_pi_iff]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact ⟨by linarith [h.1], h.2⟩
  rw [hπ, abs_of_pos Real.pi_pos] at harg
  linarith [Real.pi_pos]

/-! ### Main result -/

/-- **N3:** `(log u)^γ (log log u)^δ` is slowly varying in the sense of (V1), (V2). -/
theorem slowlyVarying_Lcc (γ δ : ℂ) : SlowlyVarying (Lcc γ δ) := by
  set K := Kslow γ δ with hK
  have hK0 : 0 ≤ K := Kslow_nonneg γ δ
  set c := min (1 / 3 : ℝ) (1 / (K + 1)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (tendsto_gslow.eventually (ge_mem_nhds hc0))
  set u0 := max (max U (Real.exp (Real.exp 1))) (2 * Real.exp 2) with hu0
  have hu0e : Real.exp (Real.exp 1) ≤ u0 := (le_max_right _ _).trans (le_max_left _ _)
  have hu02 : 2 * Real.exp 2 ≤ u0 := le_max_right _ _
  have hu0U : U ≤ u0 := (le_max_left _ _).trans (le_max_left _ _)
  have hu0p : 0 < u0 := lt_of_lt_of_le (by positivity) hu02
  refine ⟨u0, π / 3, fun x => 2 * K * gslow x + x⁻¹, hu0p, by positivity,
    by linarith [Real.pi_pos], ?_, ?_, ?_⟩
  · -- `ε → 0`
    have := (tendsto_gslow.const_mul (2 * K)).add tendsto_inv_atTop_zero
    simpa using this
  · -- (V1)
    intro u hu harg
    have hn := norm_ge_of_arg_le hu0p hu harg
    have hs := mem_slitPlane_of_arg_le hu0p harg
    have hu0' : u ≠ 0 := slitPlane_ne_zero hs
    have hre : 2 ≤ (log u).re := by
      rw [Complex.log_re, Real.le_log_iff_exp_le (norm_pos_iff.mpr hu0')]
      have : Real.exp 2 ≤ u0 / 2 := by linarith
      linarith
    have hls : log u ∈ slitPlane := Or.inl (by linarith)
    have hl0 : log u ≠ 0 := slitPlane_ne_zero hls
    have hlre : 0 < (log (log u)).re := by
      rw [Complex.log_re]
      apply Real.log_pos
      exact lt_of_lt_of_le (by linarith) ((Complex.re_le_norm _).trans' hre)
    have hlls : log (log u) ∈ slitPlane := Or.inl hlre
    have hll0 : log (log u) ≠ 0 := slitPlane_ne_zero hlls
    refine ⟨?_, ?_⟩
    · unfold Lcc
      rw [cpow_eq_exp hl0, cpow_eq_exp hll0]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    · have ha1 : AnalyticAt ℂ log u := analyticAt_clog hs
      have ha2 : AnalyticAt ℂ (fun w => log (log w)) u := (analyticAt_clog hls).comp ha1
      exact (ha1.cpow analyticAt_const hls).mul (ha2.cpow analyticAt_const hlls)
  · -- (V2)
    intro θ hθ u hu
    have hue : Real.exp (Real.exp 1) ≤ u := hu0e.trans hu
    have hupos : 0 < u := lt_of_lt_of_le hu0p hu
    have hg := hU u (hu0U.trans hu)
    have hgc1 : gslow u ≤ 1 / 3 := hg.trans (min_le_left _ _)
    have hgc2 : gslow u ≤ 1 / (K + 1) := hg.trans (min_le_right _ _)
    set ℓ := Real.log u with hℓ
    have hℓe : Real.exp 1 ≤ ℓ := (Real.le_log_iff_exp_le hupos).mpr hue
    have hℓ0 : 0 < ℓ := lt_of_lt_of_le (Real.exp_pos _) hℓe
    have hlam : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith [Real.add_one_le_exp 1])
    have hKx : ∀ x : ℂ, ‖x‖ ≤ gslow u → K * ‖x‖ ≤ 1 := by
      intro x hx
      calc K * ‖x‖ ≤ K * (1 / (K + 1)) := by gcongr; exact hx.trans hgc2
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
    have hε : ∀ x : ℂ, ‖x‖ ≤ gslow u → 2 * K * ‖x‖ < 2 * K * gslow u + u⁻¹ := by
      intro x hx
      have : 2 * K * ‖x‖ ≤ 2 * K * gslow u := by gcongr
      linarith [inv_pos.mpr hupos]
    have hθπ : |θ| ≤ π := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    refine ⟨?_, ?_⟩
    · -- rotation
      set x : ℂ := (θ : ℂ) * I / (ℓ : ℂ) with hx
      have hxn : ‖x‖ = |θ| / ℓ := by
        rw [hx, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hℓ0.le]
      have hxg : ‖x‖ ≤ gslow u := by
        rw [hxn, gslow, ← hℓ]
        apply div_le_div_of_nonneg_right _ hℓ0.le
        linarith
      have hv : log ((u : ℂ) * exp (θ * I)) = (ℓ : ℂ) * (1 + x) := by
        rw [Complex.log_ofReal_mul hupos (Complex.exp_ne_zero _), Complex.log_exp]
        · rw [hx, ← hℓ, mul_add, mul_one, mul_div_cancel₀ _ (by exact_mod_cast hℓ0.ne')]
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero]
          linarith [hθ.1, Real.pi_pos]
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero]
          linarith [hθ.2, Real.pi_pos]
      have h := Lcc_ratio_le γ δ hue hv (hxg.trans hgc1) (hKx x hxg)
      exact lt_of_le_of_lt h (hε x hxg)
    · -- `u log² u`
      set x : ℂ := ((2 * Real.log ℓ / ℓ : ℝ) : ℂ) with hx
      have hxn : ‖x‖ = 2 * Real.log ℓ / ℓ := by
        rw [hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hxg : ‖x‖ ≤ gslow u := by
        rw [hxn, gslow, ← hℓ]
        apply div_le_div_of_nonneg_right _ hℓ0.le
        linarith [Real.pi_pos]
      have hv : log ((u : ℂ) * (Real.log u : ℂ) ^ 2) = (ℓ : ℂ) * (1 + x) := by
        have e : (u : ℂ) * (Real.log u : ℂ) ^ 2 = ((u * ℓ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [e, ← Complex.ofReal_log (by positivity), Real.log_mul hupos.ne' (by positivity),
          Real.log_pow, hx]
        push_cast
        have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
        rw [← hℓ]
        field_simp
      have h := Lcc_ratio_le γ δ hue hv (hxg.trans hgc1) (hKx x hxg)
      have h' := lt_of_le_of_lt h (hε x hxg)
      convert h' using 4

/-! ### Theorem 2 and Corollary 4 as special cases of Theorem 5 -/

lemma norm_Lcc_natCast_eq_Lr (γ δ : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    ‖Lcc γ δ (n : ℂ)‖ = Lr γ δ n := (Lr_eq_norm_Lc γ δ hn).symm

lemma isBigO_norm_Lcc_Lr (α γ δ : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖Lcc γ δ (n : ℂ)‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [norm_Lcc_natCast_eq_Lr γ δ hn, one_mul]

/-- **Theorem 2 as a special case of Theorem 5.** -/
theorem theorem2_of_theorem5 {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) :=
  (theorem5_bigO (slowlyVarying_Lcc γ δ) hφ hφ' hη hf hO).trans (isBigO_norm_Lcc_Lr α γ δ)

/-- **Corollary 4 as a special case of Theorem 5.** -/
theorem corollary4_of_theorem5 {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) :=
  (theorem5_littleO (slowlyVarying_Lcc γ δ) hφ hφ' hη hf ho).trans_isBigO
    (isBigO_norm_Lcc_Lr α γ δ)

/-- **`∼`-transfer for the scale of Theorem 2** (from Theorem 5), `α ∉ ℕ`, `γ, δ ∈ ℂ`:
`f ∼ (1-z)^α L(1/(1-z))` implies `f_n ∼ n^{-α-1} L(n) / Γ(-α)`. -/
theorem theorem2_isEquivalent {f : ℂ → ℂ} {φ η α : ℝ} {γ δ : ℂ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ (α : ℂ) * Lcc γ δ (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)) * Lcc γ δ n) :=
  theorem5_isEquivalent (slowlyVarying_Lcc γ δ) hφ hφ' hη hf hα hsim

end SingularityAnalysis
