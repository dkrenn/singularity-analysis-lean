module

public import SingularityAnalysis.PaperContour
public import SingularityAnalysis.LogScale
public import SingularityAnalysis.HankelEdgeInt

/-!
# Theorem 2 with the proof of the paper

The proof follows §3 of the paper: Cauchy's formula on the contour
`γ₁ ∪ γ₂ ∪ γ₃ ∪ γ₄` (circle of radius `1/n` around `1`, two rays, outer arc), and
* on `γ₁`: `|f| ≤ K n^{-α} M₁(n)` with `M₁(n) = sup_{|u| = n} |L(u)| = O(L(n))`  (3.3),
* on the rays, `1 ≤ t ≤ log² n`: `|L(-n/(ωt))| ≤ M₂(n) = O(L(n))`  (3.5),
* on the rays, `t ≥ log² n`: the crude polynomial bound for `L` together with
  `(1 + t cos φ/n)^{-n} ≤ e^{-t cos φ/2}`, which makes this part super-polynomially small (3.7),
* on `γ₃` (and on the rays far from `1`): exponentially small.
The `O`-hypothesis is first turned into `|f(z)| ≤ C |1-z|^α w(1/|1-z|)` with the real weight
`w = logWeight γ δ` (`|L(u)| ≤ 2^{|γ|+|δ|} w(|u|)`, `norm_Lc_le`).
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Geometry of the rays -/

lemma phi_lt_arg_sub_one {φ1 η1 : ℝ} {P : ℂ} (hφ1' : φ1 < π / 2) (hPre : 1 < P.re)
    (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1) : φ1 < arg (P - 1) := by
  set E := ‖P - 1‖
  set ψ := arg (P - 1) with hψ
  have hE0 : 0 < E := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by rw [h] at hPre; simp at hPre))
  have hEω : (E : ℂ) * rayDir P = P - 1 := norm_mul_exp_arg_mul_I (P - 1)
  obtain ⟨-, hPa⟩ := hP
  rw [abs_of_pos hPim] at hPa
  have hψlt : ψ < π / 2 := by
    have := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (P - 1).re by
      simp; linarith)))
    exact (abs_lt.mp this).2
  have hre : (P - 1).re = E * Real.cos ψ := by
    rw [← hEω, rayDir, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (P - 1).im = E * Real.sin ψ := by
    rw [← hEω, rayDir, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hre him
  have hs : 0 < Real.sin (ψ - φ1) := by
    rw [Real.sin_sub]
    have : E * (Real.sin ψ * Real.cos φ1 - Real.cos ψ * Real.sin φ1) > 0 := by
      rw [hre] at hPa; rw [him] at hPa; nlinarith
    exact pos_of_mul_pos_right this hE0.le
  have hψ0 : 0 ≤ ψ := Complex.arg_nonneg_iff.mpr (by simp; linarith)
  by_contra hle; push_neg at hle
  have : Real.sin (ψ - φ1) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  linarith

/-- The points of the two rays, and their basic quantities. -/
lemma ray_facts {φ1 η1 : ℝ} {P : ℂ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2) (hη1 : 0 < η1) (hPre : 1 < P.re) (hPim : 0 < P.im)
    (hP : P ∈ Delta φ1 η1) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) (n * ‖P - 1‖))
    (ω : ℂ) (hω : ω = rayDir P ∨ ω = conj (rayDir P)) :
    1 + ω * t / n ∈ Delta φ1 η1 ∧ ‖1 - (1 + ω * t / n)‖ = t / n ∧
      1 + (P.re - 1) / ‖P - 1‖ * t / n ≤ ‖1 + ω * t / n‖ ∧
      (P.re - 1) / ‖P - 1‖ * t ≤ (P.re - 1) * n := by
  set E := ‖P - 1‖ with hE
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hE0 : 0 < E := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by rw [h] at hPre; simp at hPre))
  have hEC : (E : ℂ) ≠ 0 := by exact_mod_cast hE0.ne'
  have hEω : (E : ℂ) * rayDir P = P - 1 := norm_mul_exp_arg_mul_I (P - 1)
  have hωn : ‖rayDir P‖ = 1 := by rw [rayDir, Complex.norm_exp_ofReal_mul_I]
  have hωre : (rayDir P).re = (P.re - 1) / E := by
    have := congrArg Complex.re hEω
    rw [Complex.re_ofReal_mul] at this
    simp only [Complex.sub_re, Complex.one_re] at this
    field_simp; linarith
  obtain ⟨hPn, hPa⟩ := hP
  rw [abs_of_pos hPim] at hPa
  have hPu : P ∈ halfRegion φ1 η1 1 := ⟨by linarith, hPn, by linarith⟩
  have hl0 : 0 < t / (n * E) := by have := ht.1; positivity
  have hl1 : t / (n * E) ≤ 1 := by rw [div_le_one (by positivity)]; exact ht.2
  have hmem := mem_halfRegion_of_ray hPre hPu hη1 hl0 hl1
  have hφ0 : |(1 : ℝ)| = 1 := abs_one
  have hω' : ‖ω‖ = 1 ∧ ω.re = (P.re - 1) / E := by
    rcases hω with h | h <;> rw [h]
    · exact ⟨hωn, hωre⟩
    · exact ⟨by rw [Complex.norm_conj, hωn], by rw [Complex.conj_re, hωre]⟩
  have ht0 : 0 ≤ t := by linarith [ht.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hω with h | h <;> rw [h]
    · have e1 : 1 + rayDir P * t / n = 1 + ((t / (n * E) : ℝ) : ℂ) * (P - 1) := by
        rw [← hEω]; push_cast; field_simp
      rw [e1]
      exact halfRegion_subset_Delta hφ1 hφ1' (by norm_num) hmem.1
    · have e2 : 1 + conj (rayDir P) * t / n = 1 + ((t / (n * E) : ℝ) : ℂ) * (conj P - 1) := by
        have : conj P - 1 = (E : ℂ) * conj (rayDir P) := by
          rw [← map_one (starRingEnd ℂ), ← map_sub, ← hEω, map_mul, Complex.conj_ofReal]
        rw [this]; push_cast; field_simp
      rw [e2]
      exact halfRegion_subset_Delta hφ1 hφ1' (by norm_num) hmem.2
  · rw [show (1 : ℂ) - (1 + ω * t / n) = -(ω * t / n) by ring, norm_neg, norm_div, norm_mul,
      hω'.1, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg ht0, one_mul]
  · calc 1 + (P.re - 1) / E * t / n = (1 + ω * t / n).re := by
          simp only [Complex.add_re, Complex.one_re, Complex.div_natCast_re, Complex.re_mul_ofReal,
            hω'.2]
      _ ≤ ‖1 + ω * t / n‖ := Complex.re_le_norm _
  · rw [div_mul_eq_mul_div, div_le_iff₀ hE0]
    have : t ≤ n * E := ht.2
    nlinarith

/-! ### `M₂(n) = O(L(n))`: `w(n/t) ≤ 2^{|γ|+|δ|} w(n)` for `1 ≤ t ≤ log² n` -/

lemma logWeight_le_of_sqrt_le (γ δ : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ x ^ 2) :
    logWeight γ δ x ≤ 2 ^ |γ| * 2 ^ |δ| * logWeight γ δ y := by
  unfold logWeight
  have hs := logShift_pos
  have hs1 : 1 ≤ logShift := by
    have := exp_one_le_logShift; linarith [Real.add_one_le_exp 1]
  set A := Real.log (x + logShift) with hA
  set B := Real.log (y + logShift) with hB
  have hAe : Real.exp 1 ≤ A := exp_one_le_log_add_shift hx.le
  have hBe : Real.exp 1 ≤ B := exp_one_le_log_add_shift (by linarith)
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hAB : A ≤ B := Real.log_le_log (by linarith) (by linarith)
  have hB2 : B ≤ 2 * A := by
    have h2 : Real.log ((x + logShift) ^ 2) = 2 * A := by rw [Real.log_pow]; push_cast; ring
    rw [← h2]
    apply Real.log_le_log (by linarith)
    nlinarith
  have hlA : 1 ≤ Real.log A := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hAe
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB
  have hlB2 : Real.log B ≤ 2 * Real.log A := by
    have h1 : Real.log B ≤ Real.log (2 * A) := Real.log_le_log (by linarith) hB2
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have h1 : A ^ γ ≤ 2 ^ |γ| * B ^ γ :=
    rpow_ratio_le (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
  have h2 : Real.log A ^ δ ≤ 2 ^ |δ| * Real.log B ^ δ :=
    rpow_ratio_le (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
  calc A ^ γ * Real.log A ^ δ ≤ (2 ^ |γ| * B ^ γ) * (2 ^ |δ| * Real.log B ^ δ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    _ = _ := by ring

lemma eventually_logWeight_div_le (γ δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ Real.log n ^ 2 →
      logWeight γ δ (n / t) ≤ 2 ^ |γ| * 2 ^ |δ| * logWeight γ δ n := by
  have hlo := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo, eventually_ge_atTop 2]
    with n hn hn2 t ht1 htL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0 _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  have hL : Real.log n ^ 2 ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; rw [show Real.log n ^ (2 : ℝ) = Real.log n ^ 2 by norm_cast] at hn
    exact hn
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < (n : ℝ) / t := div_pos hn0 ht0
  apply logWeight_le_of_sqrt_le γ δ hx0
  · exact div_le_self hn0.le ht1
  · have hs : Real.sqrt n ≤ n / t := by
      rw [le_div_iff₀ ht0]
      have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      have := Real.mul_self_sqrt hn0.le
      nlinarith [htL, hL]
    have := Real.sq_sqrt hn0.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-! ### The integral along a ray -/

lemma norm_rayInt_le {f : ℂ → ℂ} {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} {c T K1 K2 K3 : ℝ}
    (hc : 0 < c) (hT : 1 ≤ T) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hpt : ∀ t ∈ Icc (1 : ℝ) T, 1 + c * t / n ≤ ‖1 + ω * t / n‖ ∧ c * t ≤ n ∧ ‖ω‖ = 1)
    (hb : ∀ t ∈ Icc (1 : ℝ) T, ‖f (1 + ω * t / n)‖ * Real.exp (-(c * t / 2)) / n ≤
      K1 * Real.exp (-(t / (4 / c))) + K2 * Real.exp (-(t / (8 / c))) + K3) :
    ‖rayInt (fun z => f z / z ^ (n + 1)) n ω T‖ ≤
      Real.exp 3 * (K1 * expInt (4 / c) + K2 * expInt (8 / c) + K3 * T) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold rayInt
  set g : ℝ → ℝ := fun t => Real.exp 3 * (K1 * Real.exp (-(t / (4 / c))) +
    K2 * Real.exp (-(t / (8 / c))) + K3) with hg
  have hgi : IntervalIntegrable g volume 1 T := by
    apply Continuous.intervalIntegrable; rw [hg]; fun_prop
  have h := norm_integral_le_of_norm_le (a := (1 : ℝ)) (b := T) (g := g)
    (f := fun t : ℝ => f (1 + ω * t / n) / (1 + ω * t / n) ^ (n + 1) * (ω / n))
    (hab := hT) (Filter.Eventually.of_forall fun t ht => ?_) hgi
  · refine h.trans ?_
    rw [hg, intervalIntegral.integral_const_mul]
    have i1 := intervalIntegral_exp_le_expInt (c := 4 / c) (by positivity) zero_le_one hT
    have i2 := intervalIntegral_exp_le_expInt (c := 8 / c) (by positivity) zero_le_one hT
    have hint1 : IntervalIntegrable (fun t => K1 * Real.exp (-(t / (4 / c)))) volume 1 T := by
      apply Continuous.intervalIntegrable; fun_prop
    have hint2 : IntervalIntegrable (fun t => K2 * Real.exp (-(t / (8 / c)))) volume 1 T := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [integral_add (hint1.add hint2) intervalIntegrable_const, integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have he3 := (Real.exp_pos 3).le
    have h3 : (T - 1) * K3 ≤ K3 * T := by nlinarith
    apply mul_le_mul_of_nonneg_left _ he3
    linarith [mul_le_mul_of_nonneg_left i1 hK1, mul_le_mul_of_nonneg_left i2 hK2]
  · have ht' : t ∈ Icc (1 : ℝ) T := ⟨ht.1.le, ht.2⟩
    obtain ⟨hz, hct, hω⟩ := hpt t ht'
    have hx0 : 0 ≤ c * t / n := by have := ht'.1; positivity
    have hx1 : c * t / n ≤ 1 := by rw [div_le_one hn0]; exact hct
    have hpow := one_div_pow_le_exp hn hx0 hx1
    rw [mul_div_cancel₀ _ hn0.ne'] at hpow
    have hz' : 1 - 1 / (n : ℝ) + c * t / n ≤ ‖1 + ω * t / n‖ := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have hzpos : 0 < 1 - 1 / (n : ℝ) + c * t / n := by
      have := apex_pos hn; unfold apex at this; linarith
    have hinv : 1 / ‖1 + ω * t / n‖ ^ (n + 1) ≤ 1 / (1 - 1 / (n : ℝ) + c * t / n) ^ (n + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hzpos.le hz' _
    rw [norm_mul, norm_div, norm_pow, norm_div, hω, Complex.norm_natCast]
    have hb' := hb t ht'
    calc ‖f (1 + ω * t / n)‖ / ‖1 + ω * t / n‖ ^ (n + 1) * (1 / n) =
          ‖f (1 + ω * t / n)‖ * (1 / ‖1 + ω * t / n‖ ^ (n + 1)) / n := by ring
      _ ≤ ‖f (1 + ω * t / n)‖ * (Real.exp 3 * Real.exp (-(c * t) / 2)) / n := by
          gcongr; exact hinv.trans hpow
      _ = Real.exp 3 * (‖f (1 + ω * t / n)‖ * Real.exp (-(c * t / 2)) / n) := by ring_nf
      _ ≤ g t := by rw [hg]; exact mul_le_mul_of_nonneg_left hb' (Real.exp_pos 3).le

lemma rpow_le_one_add_rpow_abs {t a : ℝ} (ht : 1 ≤ t) : t ^ a ≤ (1 + t) ^ |a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow (by linarith) (by linarith) h
  · calc t ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht h
      _ ≤ (1 + t) ^ |a| := Real.one_le_rpow (by linarith) (abs_nonneg _)

set_option maxHeartbeats 4000000 in
/-- The core estimate of the paper's proof of Theorem 2 / Corollary 4: if `|f(z)| ≤ C' |1-z|^α
w(1/|1-z|)` near `1` (and `f = O(|1-z|^α w(1/|1-z|))`, used only far from `1`), then
`|f_n| ≤ (C' A + ε) n^{-α-1} w(n)` for large `n`, where `A` depends only on `φ, η, α, γ, δ`. -/
theorem paper_raw {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℂ → ℂ) (C' δ1 : ℝ), DifferentiableOn ℂ f (Delta φ η) →
      f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹) →
      0 ≤ C' → 0 < δ1 →
      (∀ z ∈ Delta φ η, ‖1 - z‖ < δ1 →
        ‖f z‖ ≤ C' * (‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹)) →
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ‖coeff f n‖ ≤ (C' * A + ε) * ((n : ℝ) ^ (-α - 1) * logWeight γ δ n) := by
  set w := logWeight γ δ with hwdef
  set κ0 := |γ| + |δ| with hκ0
  have hκ00 : 0 ≤ κ0 := by positivity
  have hw : PotterWeight w 1 κ0 := potterWeight_logWeight γ δ
  -- the contour data
  obtain ⟨φ1, η1, P, hφφ1, hφ1, hη1, hη1η, hPre, hPre1, hPim, hP⟩ := exists_contour_data hφ hφ' hη
  have hφ10 : 0 < φ1 := by linarith
  have hsub1 : Delta φ1 η1 ⊆ Delta φ η := fun z hz => Delta_subset hφ hφφ1.le hφ1 hη1η.le hz
  obtain ⟨E, hE⟩ : ∃ E, E = ‖P - 1‖ := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by rw [h] at hPre; simp at hPre))
  obtain ⟨c, hc⟩ : ∃ c, c = (P.re - 1) / E := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by linarith) hE0
  have hP1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
  -- constants
  obtain ⟨Cw, hCw0, hCw⟩ := weight_le_exp |α| (abs_nonneg _) 0 (ε := c / 4) (by positivity)
  set A2 : ℝ := 2 ^ |γ| * 2 ^ |δ| with hA2
  have hA20 : 0 ≤ A2 := by positivity
  have hw1 : 0 < w 1 := hw.pos 1 one_pos
  set X4 := expInt (4 / c)
  set X8 := expInt (8 / c)
  have hX4 : 0 ≤ X4 := expInt_nonneg _
  have hX8 : 0 ≤ X8 := expInt_nonneg _
  set A0 := Real.exp 3 * A2 * Cw * X4 + Real.exp 3 * Cw * X8 with hA0
  have hA00 : 0 ≤ A0 := by positivity
  refine ⟨(2 * A0 + 2 * π * Real.exp 3) / (2 * π), by positivity, ?_⟩
  intro f C' δ1 hf hO' hC'0 hδ1 hC ε hε
  -- (2.7): the bounds near `1` and far from `1`
  obtain ⟨K', hK'0, hK'⟩ := exists_global_bound hφ hφφ1 hφ1 hη1 hη1η hf
    (isBigO_rpow_of_weighted hw hO')
  set δ0 := min (min δ1 (‖P‖ - 1)) 1 with hδ0
  have hδ00 : 0 < δ0 := lt_min (lt_min hδ1 (by linarith)) one_pos
  set M := K' * max (δ0 ^ (α - κ0)) ((2 + η1) ^ (α - κ0)) with hM
  have hM0 : 0 ≤ M := mul_nonneg hK'0 (le_max_of_le_left (Real.rpow_nonneg hδ00.le _))
  have hfar : ∀ z ∈ Delta φ1 η1, δ0 ≤ ‖1 - z‖ → ‖f z‖ ≤ M := by
    intro z hz hzδ
    have hup : ‖1 - z‖ ≤ 2 + η1 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 + η1 := by rw [norm_one]; linarith [hz.1]
    exact (hK' z hz).trans (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem hδ00 hzδ hup) hK'0)
  have hnear : ∀ z ∈ Delta φ η, ‖1 - z‖ < δ0 →
      ‖f z‖ ≤ C' * (‖1 - z‖ ^ α * w ‖1 - z‖⁻¹) := by
    intro z hz hzδ
    have hzδ1 : ‖1 - z‖ < δ1 := lt_of_lt_of_le hzδ ((min_le_left _ _).trans (min_le_left _ _))
    exact hC z hz hzδ1
  set ε1 := ε / 2 with hε1
  have hε10 : 0 < ε1 := by positivity
  set Kr := Real.exp 3 * C' * A2 * Cw * X4 + Real.exp 3 * C' * Cw * X8 + ε1 with hKr
  -- eventual conditions
  have hlogL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (16 * κ0 / c + 1))
  have hq : 0 < c * δ0 / 2 := by positivity
  have hlP : 0 < Real.log ‖P‖ := Real.log_pos hP1
  have hE1 := (exp_neg_mul_isLittleO hq (-α - 1 - κ0)).def
    (show 0 < ε1 * w 1 / (Real.exp 3 * M * E + 1) by positivity)
  have hE2 := (exp_neg_mul_isLittleO hlP (-α - 1 - κ0)).def
    (show 0 < ε1 * w 1 / (M + 1) by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (max (1 / η1) (1 / δ0)) (1 / E))
  filter_upwards [eventually_logWeight_div_le γ δ, hlogL, hE1, hE2,
    eventually_ge_atTop (max N0 3)] with n hwdiv hlogn he1 he2 hnN
  have hn3 : 3 ≤ n := le_of_max_le_right hnN
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnN0 : (N0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hnN
  have hnη : 1 / (n : ℝ) < η1 := by
    have h1 : 1 / η1 < n := lt_of_lt_of_le
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN0) hnN0
    rw [div_lt_iff₀ hη1] at h1; rw [div_lt_iff₀ hn0]; linarith
  have hnδ : 1 / (n : ℝ) < δ0 := by
    have h1 : 1 / δ0 < n := lt_of_lt_of_le
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN0) hnN0
    rw [div_lt_iff₀ hδ00] at h1; rw [div_lt_iff₀ hn0]; linarith
  have hnE : 1 ≤ (n : ℝ) * E := by
    have h1 : 1 / E < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN0) hnN0
    rw [div_lt_iff₀ hE0] at h1; linarith
  set Wn := (n : ℝ) ^ (-α - 1) * w n with hWn
  have hwn : 0 < w n := hw.pos n hn0
  have hWn0 : 0 ≤ Wn := by positivity
  -- `w(1) ≤ n^{κ0} w(n)`
  have hw1n : w 1 ≤ (n : ℝ) ^ κ0 * w n := by
    have h := hw.bound n 1 hn0 one_pos
    have hm : max (1 / (n : ℝ)) (n / 1) = n := by
      rw [div_one]; apply max_eq_right
      rw [div_le_iff₀ hn0]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith
    rw [hm, one_mul] at h; exact h
  -- `W(n) ≥ w(1) n^{-α-1-κ0}`
  have hWlow : w 1 * (n : ℝ) ^ (-α - 1 - κ0) ≤ Wn := by
    have : (n : ℝ) ^ (-α - 1 - κ0) * (n : ℝ) ^ κ0 = (n : ℝ) ^ (-α - 1) := by
      rw [← Real.rpow_add hn0]; ring_nf
    calc w 1 * (n : ℝ) ^ (-α - 1 - κ0) ≤ (n : ℝ) ^ κ0 * w n * (n : ℝ) ^ (-α - 1 - κ0) :=
          mul_le_mul_of_nonneg_right hw1n (Real.rpow_nonneg hn0.le _)
      _ = Wn := by rw [hWn, ← this]; ring
  -- the paper's contour
  set F : ℂ → ℂ := fun z => f z / z ^ (n + 1) with hF
  have hFd : ∀ s : ℝ, |s| = 1 → DifferentiableOn ℂ F (halfRegion φ1 η1 s) := by
    intro s hs z hz
    have hzΔ := hsub1 (halfRegion_subset_Delta hφ10 hφ1 hs hz)
    have hz0 : z ≠ 0 := by
      intro h; have := hz.1; rw [h, Complex.zero_re] at this; linarith
    have hfz : DifferentiableAt ℂ f z :=
      hf.differentiableAt ((isOpen_Delta φ η).mem_nhds hzΔ)
    have : DifferentiableAt ℂ F z :=
      hfz.div (differentiableAt_id.pow _) (pow_ne_zero _ hz0)
    exact this.differentiableWithinAt
  have hcont := paperContourInt_eq_deltaContourInt (F := F) hφ10 hφ1 hη1 hPre hPim hP hn3 hnη
    (by rw [← hE]; exact hnE) (hFd 1 abs_one) (hFd (-1) (by norm_num))
  have hC0 : deltaContour (apex n) P ⊆ Delta φ η :=
    (deltaContour_subset hφ10 hφ1 hη1 hPre hPim hP hn2).trans hsub1
  have hcauchy := coeff_eq_deltaContourInt (isOpen_Delta φ η)
    (starConvex_Delta hφ (by linarith) hη) (zero_mem_Delta hφ (by linarith) hη) hf
    (apex_pos hn2) (by linarith) hPim hC0 n
  have hnorm : 2 * π * ‖coeff f n‖ = ‖paperContourInt F n P‖ := by
    rw [hcont, hcauchy, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    simp [abs_of_pos Real.pi_pos]
  -- (3.5)–(3.8): the rays
  have hray : ∀ ω : ℂ, (ω = rayDir P ∨ ω = conj (rayDir P)) →
      ‖rayInt F n ω (n * E)‖ ≤ Kr * Wn := by
    intro ω hω
    set L := Real.log n ^ 2 with hL
    set K1 := C' * A2 * Cw * Wn with hK1
    set K2 := C' * w 1 * Cw * ((n : ℝ) ^ (κ0 - α - 1) * Real.exp (-(c * L / 8))) with hK2
    set K3 := M * Real.exp (-(c * δ0 * n / 2)) / n with hK3
    have hK10 : 0 ≤ K1 := by positivity
    have hK20 : 0 ≤ K2 := by positivity
    have hK30 : 0 ≤ K3 := by positivity
    have hpt : ∀ t ∈ Icc (1 : ℝ) (n * E), 1 + c * t / n ≤ ‖1 + ω * t / n‖ ∧ c * t ≤ n ∧
        ‖ω‖ = 1 := by
      intro t ht
      obtain ⟨_, _, h3, h4⟩ := ray_facts hφ10 hφ1 hη1 hPre hPim hP (n := n) (show 1 ≤ n by omega)
        (by rw [← hE]; exact ht) ω hω
      rw [← hE, ← hc] at h3 h4
      refine ⟨h3, ?_, ?_⟩
      · calc c * t ≤ (P.re - 1) * n := h4
          _ ≤ 1 * n := mul_le_mul_of_nonneg_right hPre1 hn0.le
          _ = n := one_mul _
      rcases hω with h | h <;> rw [h]
      · rw [rayDir, Complex.norm_exp_ofReal_mul_I]
      · rw [Complex.norm_conj, rayDir, Complex.norm_exp_ofReal_mul_I]
    have hb : ∀ t ∈ Icc (1 : ℝ) (n * E), ‖f (1 + ω * t / n)‖ * Real.exp (-(c * t / 2)) / n ≤
        K1 * Real.exp (-(t / (4 / c))) + K2 * Real.exp (-(t / (8 / c))) + K3 := by
      intro t ht
      obtain ⟨hzΔ, hr, -, -⟩ := ray_facts hφ10 hφ1 hη1 hPre hPim hP (n := n) (show 1 ≤ n by omega)
        (by rw [← hE]; exact ht) ω hω
      have ht1 : 1 ≤ t := ht.1
      have ht0 : 0 < t := by linarith
      have he := (Real.exp_pos (-(c * t / 2))).le
      have hcw := hCw t ht0.le
      rw [pow_zero, mul_one] at hcw
      have htα : t ^ α ≤ Cw * Real.exp (c / 4 * t) :=
        (rpow_le_one_add_rpow_abs ht1).trans hcw
      have hexp1 : Real.exp (c / 4 * t) * Real.exp (-(c * t / 2)) = Real.exp (-(t / (4 / c))) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      rcases lt_or_ge (t / n) δ0 with htδ | htδ
      · -- near `1`
        have hf1 := hnear _ (hsub1 hzΔ) (by rw [hr]; exact htδ)
        rw [hr, inv_div] at hf1
        have hpow : (t / n) ^ α = t ^ α * (n : ℝ) ^ (-α) := by
          rw [Real.div_rpow ht0.le hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]
        rcases le_or_gt t L with htL | htL
        · -- `t ≤ log² n`: (3.5)
          have hwd := hwdiv t ht1 htL
          calc ‖f (1 + ω * t / n)‖ * Real.exp (-(c * t / 2)) / n ≤
                C' * ((t / n) ^ α * (A2 * w n)) * Real.exp (-(c * t / 2)) / n := by
                gcongr
                exact hf1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwd
                  (Real.rpow_nonneg (by positivity) _)) hC'0)
            _ = C' * A2 * w n * (n : ℝ) ^ (-α) / n * (t ^ α * Real.exp (-(c * t / 2))) := by
                rw [hpow]; ring
            _ ≤ C' * A2 * w n * (n : ℝ) ^ (-α) / n * (Cw * Real.exp (c / 4 * t) *
                  Real.exp (-(c * t / 2))) := by gcongr
            _ = K1 * Real.exp (-(t / (4 / c))) := by
                rw [hK1, hWn, mul_assoc Cw, hexp1, Real.rpow_sub_one hn0.ne']; ring
            _ ≤ _ := by linarith [mul_nonneg hK20 (Real.exp_pos (-(t / (8 / c)))).le]
        · -- `log² n < t`: (3.7)
          have hnt : 1 ≤ (n : ℝ) / t := by
            rw [le_div_iff₀ ht0]; have := htδ.le; rw [div_lt_iff₀ hn0] at htδ
            have : δ0 ≤ 1 := min_le_right _ _
            nlinarith
          have hpot : w (n / t) ≤ (n : ℝ) ^ κ0 * w 1 := by
            have h := hw.bound 1 (n / t) one_pos (by positivity)
            have hm : max ((n : ℝ) / t / 1) (1 / (n / t)) = n / t := by
              rw [div_one]; apply max_eq_left
              rw [div_le_iff₀ (by positivity)]; nlinarith
            rw [hm, one_mul] at h
            refine h.trans (mul_le_mul_of_nonneg_right ?_ hw1.le)
            exact Real.rpow_le_rpow (by positivity) (div_le_self hn0.le ht1) hκ00
          have hexp2 : Real.exp (-(t / (4 / c))) ≤ Real.exp (-(c * L / 8)) *
              Real.exp (-(t / (8 / c))) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have : t / (4 / c) = c * t / 4 := by field_simp
            have : t / (8 / c) = c * t / 8 := by field_simp
            nlinarith
          calc ‖f (1 + ω * t / n)‖ * Real.exp (-(c * t / 2)) / n ≤
                C' * ((t / n) ^ α * ((n : ℝ) ^ κ0 * w 1)) * Real.exp (-(c * t / 2)) / n := by
                gcongr
                exact hf1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpot
                  (Real.rpow_nonneg (by positivity) _)) hC'0)
            _ = C' * w 1 * ((n : ℝ) ^ (-α) * (n : ℝ) ^ κ0 / n) *
                  (t ^ α * Real.exp (-(c * t / 2))) := by rw [hpow]; ring
            _ ≤ C' * w 1 * ((n : ℝ) ^ (-α) * (n : ℝ) ^ κ0 / n) *
                  (Cw * Real.exp (c / 4 * t) * Real.exp (-(c * t / 2))) := by gcongr
            _ = C' * w 1 * Cw * ((n : ℝ) ^ (κ0 - α - 1)) * Real.exp (-(t / (4 / c))) := by
                rw [mul_assoc Cw, hexp1]
                have : (n : ℝ) ^ (-α) * (n : ℝ) ^ κ0 / n = (n : ℝ) ^ (κ0 - α - 1) := by
                  rw [← Real.rpow_add hn0, Real.rpow_sub_one hn0.ne']; ring_nf
                rw [this]; ring
            _ ≤ C' * w 1 * Cw * ((n : ℝ) ^ (κ0 - α - 1)) *
                  (Real.exp (-(c * L / 8)) * Real.exp (-(t / (8 / c)))) := by gcongr
            _ = K2 * Real.exp (-(t / (8 / c))) := by rw [hK2]; ring
            _ ≤ _ := by linarith [mul_nonneg hK10 (Real.exp_pos (-(t / (4 / c)))).le]
      · -- far from `1` (exponentially small)
        have hf1 := hfar _ hzΔ (by rw [hr]; exact htδ)
        have htn : δ0 * n ≤ t := by rw [le_div_iff₀ hn0] at htδ; linarith
        have hexp3 : Real.exp (-(c * t / 2)) ≤ Real.exp (-(c * δ0 * n / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc ‖f (1 + ω * t / n)‖ * Real.exp (-(c * t / 2)) / n ≤
              M * Real.exp (-(c * δ0 * n / 2)) / n := by gcongr
          _ = K3 := rfl
          _ ≤ _ := by
              have := mul_nonneg hK10 (Real.exp_pos (-(t / (4 / c)))).le
              have := mul_nonneg hK20 (Real.exp_pos (-(t / (8 / c)))).le
              linarith
    have h := norm_rayInt_le (f := f) hn2 hc0 hnE hK10 hK20 hK30 hpt hb
    refine h.trans ?_
    -- the three contributions
    have hL2 : (n : ℝ) ^ (κ0 - α - 1) * Real.exp (-(c * L / 8)) * w 1 ≤ Wn := by
      have hlog : 16 * κ0 / c + 1 ≤ Real.log n := hlogn
      have hl0 : 0 ≤ Real.log n := by linarith [show 0 ≤ 16 * κ0 / c by positivity]
      have h2 : (n : ℝ) ^ (2 * κ0) * Real.exp (-(c * L / 8)) ≤ 1 := by
        rw [Real.rpow_def_of_pos hn0, ← Real.exp_add, Real.exp_le_one_iff, hL]
        have : 16 * κ0 / c ≤ Real.log n := by linarith
        rw [div_le_iff₀ hc0] at this
        have hprod := mul_le_mul_of_nonneg_left this hl0
        have : Real.log n * (2 * κ0) ≤ c * Real.log n ^ 2 / 8 := by nlinarith
        linarith
      have e : (n : ℝ) ^ (κ0 - α - 1) = (n : ℝ) ^ (2 * κ0) * ((n : ℝ) ^ (-α - 1 - κ0)) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      calc (n : ℝ) ^ (κ0 - α - 1) * Real.exp (-(c * L / 8)) * w 1 =
            ((n : ℝ) ^ (2 * κ0) * Real.exp (-(c * L / 8))) * (w 1 * (n : ℝ) ^ (-α - 1 - κ0)) := by
            rw [e]; ring
        _ ≤ 1 * Wn := mul_le_mul h2 hWlow (by positivity) zero_le_one
        _ = Wn := one_mul _
    have hT3 : Real.exp 3 * (K3 * (n * E)) ≤ ε1 * Wn := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg
        hn0.le _)] at he1
      have : Real.exp 3 * (K3 * (n * E)) = (Real.exp 3 * M * E) * Real.exp (-(c * δ0 / 2) * n) := by
        rw [hK3, show -(c * δ0 / 2) * (n : ℝ) = -(c * δ0 * n / 2) by ring]
        field_simp
      rw [this]
      calc (Real.exp 3 * M * E) * Real.exp (-(c * δ0 / 2) * n) ≤
            (Real.exp 3 * M * E) * (ε1 * w 1 / (Real.exp 3 * M * E + 1) *
              (n : ℝ) ^ (-α - 1 - κ0)) :=
            mul_le_mul_of_nonneg_left he1 (by positivity)
        _ ≤ ε1 * (w 1 * (n : ℝ) ^ (-α - 1 - κ0)) := by
            rw [show (Real.exp 3 * M * E) * (ε1 * w 1 / (Real.exp 3 * M * E + 1) *
              (n : ℝ) ^ (-α - 1 - κ0)) = ((Real.exp 3 * M * E) / (Real.exp 3 * M * E + 1)) *
              (ε1 * (w 1 * (n : ℝ) ^ (-α - 1 - κ0))) by ring]
            have : (Real.exp 3 * M * E) / (Real.exp 3 * M * E + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have h0 : 0 ≤ ε1 * (w 1 * (n : ℝ) ^ (-α - 1 - κ0)) := by positivity
            exact mul_le_of_le_one_left h0 this
        _ ≤ ε1 * Wn := mul_le_mul_of_nonneg_left hWlow hε10.le
    calc Real.exp 3 * (K1 * X4 + K2 * X8 + K3 * (n * E)) =
          Real.exp 3 * C' * A2 * Cw * X4 * Wn +
            Real.exp 3 * C' * Cw * X8 * ((n : ℝ) ^ (κ0 - α - 1) * Real.exp (-(c * L / 8)) * w 1) +
            Real.exp 3 * (K3 * (n * E)) := by rw [hK1, hK2]; ring
      _ ≤ Real.exp 3 * C' * A2 * Cw * X4 * Wn + Real.exp 3 * C' * Cw * X8 * Wn + ε1 * Wn := by
          gcongr
      _ = Kr * Wn := by rw [hKr]; ring
  -- (3.3): the small circle
  have hsmall : ‖smallArcInt F n (arg (P - 1)) (2 * π - arg (P - 1))‖ ≤
      2 * π * (Real.exp 3 * C' * Wn) := by
    unfold smallArcInt
    have hψ0 : 0 ≤ arg (P - 1) := Complex.arg_nonneg_iff.mpr (by simp; linarith)
    have hψ1 : arg (P - 1) ≤ 2 * π - arg (P - 1) := by
      have := Complex.arg_le_pi (P - 1); linarith [Real.pi_pos]
    have h := norm_integral_le_of_norm_le_const (a := arg (P - 1)) (b := 2 * π - arg (P - 1))
      (C := Real.exp 3 * C' * Wn)
      (f := fun θ => F (circleMap 1 (1 / n) θ) * (circleMap 0 (1 / n) θ * I)) ?_
    · refine h.trans ?_
      rw [abs_of_nonneg (by linarith)]
      have : 0 ≤ Real.exp 3 * C' * Wn := by positivity
      nlinarith [mul_nonneg this hψ0]
    · intro θ hθ
      rw [uIoc_of_le hψ1] at hθ
      have hψφ := phi_lt_arg_sub_one hφ1 hPre hPim hP
      have hmem : circleMap 1 (1 / n) θ ∈ Delta φ1 η1 := by
        rcases le_total θ π with h | h
        · exact halfRegion_subset_Delta hφ10 hφ1 abs_one
            ((mem_halfRegion_arc hφ10 hψφ hn3 hnη).1 ⟨hθ.1.le, h⟩)
        · exact halfRegion_subset_Delta hφ10 hφ1 (by norm_num)
            ((mem_halfRegion_arc hφ10 hψφ hn3 hnη).2 ⟨h, hθ.2⟩)
      have hr : ‖1 - circleMap 1 (1 / n) θ‖ = 1 / n := by
        rw [circleMap, show (1 : ℂ) - (1 + ((1 / n : ℝ) : ℂ) * exp (θ * I)) =
          -(((1 / n : ℝ) : ℂ) * exp (θ * I)) by ring, norm_neg, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hf1 := hnear _ (hsub1 hmem) (by rw [hr]; exact hnδ)
      rw [hr, show (1 / (n : ℝ))⁻¹ = n by field_simp] at hf1
      have hz : 1 - 1 / (n : ℝ) + 0 ≤ ‖circleMap 1 (1 / n) θ‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - circleMap 1 (1 / n) θ)
        rw [sub_sub_cancel, norm_one, hr] at this; linarith
      have hpos : 0 < 1 - 1 / (n : ℝ) + 0 := by
        have := apex_pos hn2; unfold apex at this; linarith
      have hpow := one_div_pow_le_exp hn2 le_rfl zero_le_one
      rw [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hpow
      have hinv : 1 / ‖circleMap 1 (1 / n) θ‖ ^ (n + 1) ≤ Real.exp 3 :=
        le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le hz _)) hpow
      simp only [hF]
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
      have hnα : (1 / (n : ℝ)) ^ α = (n : ℝ) ^ (-α) := by
        rw [one_div, Real.inv_rpow hn0.le, Real.rpow_neg hn0.le]
      calc ‖f (circleMap 1 (1 / n) θ)‖ / ‖circleMap 1 (1 / n) θ‖ ^ (n + 1) * (1 / n) =
            ‖f (circleMap 1 (1 / n) θ)‖ * (1 / ‖circleMap 1 (1 / n) θ‖ ^ (n + 1)) * (1 / n) := by
            ring
        _ ≤ (C' * ((1 / (n : ℝ)) ^ α * w n)) * Real.exp 3 * (1 / n) := by gcongr
        _ = Real.exp 3 * C' * Wn := by
            rw [hnα, hWn, show (-α - 1) = -α + (-1) by ring, Real.rpow_add hn0,
              Real.rpow_neg_one]; ring
  -- the outer arc
  have harc : ‖arcInt F ‖P‖ (arg P) (2 * π - arg P)‖ ≤ 2 * π * (ε1 * Wn) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg
      hn0.le _)] at he2
    have hR : 0 < ‖P‖ := by linarith
    have hbnd : M / ‖P‖ ^ n ≤ ε1 * Wn := by
      have : M / ‖P‖ ^ n = M * Real.exp (-Real.log ‖P‖ * n) := by
        rw [div_eq_mul_inv, inv_pow_eq_exp hR n]
      rw [this]
      calc M * Real.exp (-Real.log ‖P‖ * n) ≤
            M * (ε1 * w 1 / (M + 1) * (n : ℝ) ^ (-α - 1 - κ0)) :=
            mul_le_mul_of_nonneg_left he2 hM0
        _ ≤ ε1 * (w 1 * (n : ℝ) ^ (-α - 1 - κ0)) := by
            rw [show M * (ε1 * w 1 / (M + 1) * (n : ℝ) ^ (-α - 1 - κ0)) =
              (M / (M + 1)) * (ε1 * (w 1 * (n : ℝ) ^ (-α - 1 - κ0))) by ring]
            have : M / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have h0 : 0 ≤ ε1 * (w 1 * (n : ℝ) ^ (-α - 1 - κ0)) := by positivity
            exact mul_le_of_le_one_left h0 this
        _ ≤ ε1 * Wn := mul_le_mul_of_nonneg_left hWlow hε10.le
    unfold arcInt
    have h := norm_integral_le_of_norm_le_const (a := arg P) (b := 2 * π - arg P)
      (C := M / ‖P‖ ^ n) (f := fun θ => F (circleMap 0 ‖P‖ θ) * (circleMap 0 ‖P‖ θ * I)) ?_
    · refine h.trans ?_
      have h0 : 0 ≤ arg P := Complex.arg_nonneg_iff.mpr hPim.le
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * π - arg P - arg P by
        linarith [arg_le_two_pi_sub_arg P])]
      have : 0 ≤ M / ‖P‖ ^ n := by positivity
      calc M / ‖P‖ ^ n * (2 * π - arg P - arg P) ≤ 2 * π * (M / ‖P‖ ^ n) := by nlinarith
        _ ≤ 2 * π * (ε1 * Wn) := by gcongr
    · intro θ hθ
      rw [uIoc_of_le (arg_le_two_pi_sub_arg P)] at hθ
      have hmem := arc_mem_Delta hφ10 hφ1 (by linarith) hPim hP (θ := θ) ⟨hθ.1.le, hθ.2⟩
      have hδz : δ0 ≤ ‖1 - circleMap 0 ‖P‖ θ‖ := by
        have := norm_sub_norm_le (circleMap 0 ‖P‖ θ) 1
        rw [norm_circleMap_zero, abs_of_pos hR, norm_one, norm_sub_rev] at this
        have : δ0 ≤ ‖P‖ - 1 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have hf1 := hfar _ hmem hδz
      simp only [hF]
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hR, pow_succ]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hR.ne']
      gcongr
  -- assembling
  have hpi : 0 < 2 * π := by positivity
  have hsum : ‖paperContourInt F n P‖ ≤ 2 * (Kr * Wn) + 2 * π * (ε1 * Wn) +
      2 * π * (Real.exp 3 * C' * Wn) := by
    unfold paperContourInt
    have h1 := hray (rayDir P) (Or.inl rfl)
    have h2 := hray (conj (rayDir P)) (Or.inr rfl)
    rw [← hE]
    set a := rayInt F n (rayDir P) (n * E)
    set b := arcInt F ‖P‖ (arg P) (2 * π - arg P)
    set c' := rayInt F n (conj (rayDir P)) (n * E)
    set d := smallArcInt F n (arg (P - 1)) (2 * π - arg (P - 1))
    have e1 : ‖a + b - c' - d‖ ≤ ‖a‖ + ‖b‖ + ‖c'‖ + ‖d‖ := by
      calc ‖a + b - c' - d‖ ≤ ‖a + b - c'‖ + ‖d‖ := norm_sub_le _ _
        _ ≤ (‖a + b‖ + ‖c'‖) + ‖d‖ := by linarith [norm_sub_le (a + b) c']
        _ ≤ (‖a‖ + ‖b‖ + ‖c'‖) + ‖d‖ := by linarith [norm_add_le a b]
    linarith
  have key : 2 * (Kr * Wn) + 2 * π * (ε1 * Wn) + 2 * π * (Real.exp 3 * C' * Wn) =
      2 * π * (C' * ((2 * A0 + 2 * π * Real.exp 3) / (2 * π)) * Wn) + (2 + 2 * π) * ε1 * Wn := by
    rw [hKr, hA0]; field_simp; ring
  have hπ1 : 1 ≤ π := by linarith [Real.two_le_pi]
  have hε2 : (2 + 2 * π) * ε1 * Wn ≤ 2 * π * (ε * Wn) := by
    rw [hε1]; nlinarith [mul_nonneg hε.le hWn0]
  have hgoal : 2 * π * ‖coeff f n‖ ≤ 2 * π * ((C' * ((2 * A0 + 2 * π * Real.exp 3) / (2 * π)) +
      ε) * Wn) := by
    rw [hnorm]
    refine hsum.trans ?_
    rw [key]; nlinarith
  exact le_of_mul_le_mul_left hgoal hpi

/-- **Theorem 2**, proved along the lines of the paper (contour with a circle of radius `1/n`
around `1`, two rays split at `t = log² n`, outer arc). -/
theorem theorem2_paper {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) := by
  have hw := potterWeight_logWeight γ δ
  have hO' := hO.trans (isBigO_Lc_logWeight φ η α γ δ)
  refine IsBigO.trans ?_ (isBigO_logWeight_Lr α γ δ)
  obtain ⟨A, hA0, hA⟩ := paper_raw (α := α) (γ := γ) (δ := δ) hφ hφ' hη
  obtain ⟨C, hC⟩ := hO'.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ1, hδ1, hC⟩ := hC
  have hnear : ∀ z ∈ Delta φ η, ‖1 - z‖ < δ1 →
      ‖f z‖ ≤ max C 0 * (‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹) := by
    intro z hz hzδ1
    have h := hC (by rw [dist_eq_norm, norm_sub_rev]; exact hzδ1) hz
    have hr0 : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
    have hnn : 0 ≤ ‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (hw.pos _ (inv_pos.mpr hr0)).le
    rw [Real.norm_of_nonneg hnn] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  refine IsBigO.of_bound (max C 0 * A + 1) ?_
  filter_upwards [hA f (max C 0) δ1 hf hO' (le_max_right _ _) hδ1 hnear 1 one_pos,
    eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn0'.le _) (hw.pos _ hn0').le)]

/-- **Corollary 4**, proved as in the paper (same contour as `theorem2_paper`). -/
theorem corollary4_paper {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) := by
  have hw := potterWeight_logWeight γ δ
  have ho' := ho.trans_isBigO (isBigO_Lc_logWeight φ η α γ δ)
  refine IsLittleO.trans_isBigO ?_ (isBigO_logWeight_Lr α γ δ)
  obtain ⟨A, hA0, hA⟩ := paper_raw (α := α) (γ := γ) (δ := δ) hφ hφ' hη
  refine IsLittleO.of_bound fun e he => ?_
  set C' := e / (2 * (A + 1)) with hC'
  have hC'0 : 0 < C' := by positivity
  have hC := ho'.def hC'0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ1, hδ1, hC⟩ := hC
  have hnear : ∀ z ∈ Delta φ η, ‖1 - z‖ < δ1 →
      ‖f z‖ ≤ C' * (‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹) := by
    intro z hz hzδ1
    have h := hC (by rw [dist_eq_norm, norm_sub_rev]; exact hzδ1) hz
    have hr0 : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
    have hnn : 0 ≤ ‖1 - z‖ ^ α * logWeight γ δ ‖1 - z‖⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (hw.pos _ (inv_pos.mpr hr0)).le
    rwa [Real.norm_of_nonneg hnn] at h
  filter_upwards [hA f C' δ1 hf ho'.isBigO hC'0.le hδ1 hnear (e / 2) (by positivity),
    eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hW : 0 ≤ (n : ℝ) ^ (-α - 1) * logWeight γ δ n :=
    mul_nonneg (Real.rpow_nonneg hn0'.le _) (hw.pos _ hn0').le
  rw [Real.norm_of_nonneg hW]
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ hW)
  have : C' * A ≤ e / 2 := by
    rw [hC', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **Theorem 1**, proved with the paper's contour (`γ = δ = 0` in `theorem2_paper`). -/
theorem transfer_bigO_paper {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  have h := theorem2_paper (γ := 0) (δ := 0) hφ hφ' hη hf (by simpa [Lc] using hO)
  simpa [Lr] using h

/-- **Corollary 1**, proved with the paper's contour (`γ = δ = 0` in `corollary4_paper`). -/
theorem transfer_littleO_paper {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  have h := corollary4_paper (γ := 0) (δ := 0) hφ hφ' hη hf (by simpa [Lc] using ho)
  simpa [Lr] using h

end SingularityAnalysis
