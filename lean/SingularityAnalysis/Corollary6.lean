module

public import SingularityAnalysis.Theorem3B
public import SingularityAnalysis.Corollary5

/-!
# Corollary 6

If `f` is analytic in `Δ` and, as `z → 1` in `Δ`,
`f(z) = (1-z)^α L^γ Λ^δ [∑_{j<m} c_j Λ^{-j} + O(Λ^{-m})]`, `L = log(1/(1-z))`, `Λ = log L`,
then `fₙ = n^{-α-1}/Γ(-α) (log n)^γ (log log n)^δ [∑_{j<m} c_j (log log n)^{-j} + O((log log n)^{-m})]`.

Proof as in the paper: replace `L^γ Λ^{δ-j}` by `((1/z)L)^γ ((1/z) log((1/z)L))^{δ-j}`
(error `O(|1-z|^{Re α+1} |L|^{Re γ} |Λ|^{Re δ - j})`), transfer the remainder with Theorem 2 and
expand every `(1-z)^α ((1/z)L)^γ ((1/z) log((1/z)L))^{δ-j}` with Theorem 3B (`M = 1`).
The paper's hypotheses `α, γ ∉ ℕ` are not needed (for `α ∈ ℕ`, `1/Γ(-α) = 0`).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

lemma exp_one_lt_log_sixteen : Real.exp 1 < Real.log 16 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.log_two_gt_d9
  have : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  linarith

lemma gammaDerivCoeff_zero (α : ℂ) : gammaDerivCoeff 0 α = (Gamma (-α))⁻¹ := by
  simp [gammaDerivCoeff]

lemma E3B_zero (γ δ x : ℂ) : E3B γ δ 0 x = 1 := by
  simp [E3B, coeff]

section NearOne

variable {z : ℂ}

lemma near_one_facts (hz : z ∈ slitRegion) (h1 : ‖1 - z‖ ≤ 1 / 16) :
    0 < z.re ∧ z ≠ 0 ∧ 15 / 16 ≤ ‖z‖ ∧ 0 < (-log (1 - z)).re ∧
      1 ≤ (log (-log (1 - z))).re ∧ ‖log z‖ ≤ 3 / 2 * ‖1 - z‖ := by
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hzre : 0 < z.re := by
    have := Complex.abs_re_le_norm (1 - z)
    rw [Complex.sub_re, Complex.one_re] at this
    have := abs_le.mp (this.trans h1); linarith [this.1]
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzre; simp at hzre
  have hzn : 15 / 16 ≤ ‖z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - z)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  have hLre : (-log (1 - z)).re = -Real.log ‖1 - z‖ := by
    rw [Complex.neg_re, Complex.log_re]
  have h16 : Real.log 16 ≤ (-log (1 - z)).re := by
    rw [hLre]
    have := Real.log_le_log hpos h1
    rw [one_div, Real.log_inv] at this
    linarith
  have hL1 : Real.exp 1 ≤ ‖-log (1 - z)‖ :=
    (exp_one_lt_log_sixteen.le.trans h16).trans (Complex.re_le_norm _)
  refine ⟨hzre, hz0, hzn, by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 16)], ?_, ?_⟩
  · rw [Complex.log_re]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hL1
  · have := Complex.norm_log_one_add_half_le_self (z := z - 1)
      (by rw [norm_sub_rev]; linarith)
    rwa [show 1 + (z - 1) = z by ring, norm_sub_rev] at this

/-- The replacement error of Corollary 6. -/
lemma norm_cor6_diff (γ w : ℂ) (hz : z ∈ slitRegion) (h1 : ‖1 - z‖ ≤ 1 / 16)
    (h2 : 3 / 2 * ‖γ‖ * ‖1 - z‖ ≤ 1) (h3 : 8 * ‖w‖ * ‖1 - z‖ ≤ 1) :
    ‖(-log (1 - z)) ^ γ * log (-log (1 - z)) ^ w - logFactor z ^ γ * logLogFactor z ^ w‖ ≤
      Real.exp (π * |γ.im|) * Real.exp (π * |w.im|) * (3 * ‖γ‖ + 48 * bConst w * ‖w‖) *
        (‖-log (1 - z)‖ ^ γ.re * ‖log (-log (1 - z))‖ ^ w.re * ‖1 - z‖) := by
  obtain ⟨hzre, hz0, hzn, hLre, hAre, hlogz⟩ := near_one_facts hz h1
  have hdL := norm_cpow_L_sub_logFactor_cpow γ hz (by linarith) h2
  set L := -log (1 - z) with hL
  set A := log L with hA
  have hL0 : L ≠ 0 := fun h => by rw [h] at hLre; simp at hLre
  have hA0 : A ≠ 0 := fun h => by rw [h] at hAre; norm_num at hAre
  have hAn : 1 ≤ ‖A‖ := hAre.trans (Complex.re_le_norm A)
  have hargz := arg_lt_of_re_pos hzre
  have hargL := arg_lt_of_re_pos hLre
  have hargA := arg_lt_of_re_pos (by linarith : 0 < A.re)
  have hzπ : arg z ≠ π := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at hargz; linarith [Real.pi_pos]
  have hlf : logFactor z = L * z⁻¹ := by rw [logFactor_of_ne hz0, hL, div_eq_mul_inv]
  have hlog : log (L * z⁻¹) = A - log z := by
    rw [(log_mul_eq_add_log_iff hL0 (inv_ne_zero hz0)).mpr, log_inv z hzπ, sub_eq_add_neg]
    rw [arg_inv, ite_eq_right_iff.mpr (fun h => absurd h hzπ)]
    constructor <;> linarith [abs_lt.mp hargz, abs_lt.mp hargL]
  set u : ℂ := (1 - log z / A) / z with hu
  have hLL : logLogFactor z = A * u := by
    rw [logLogFactor_of_ne hz0, hlf, hlog, hu]; field_simp
  have hu1 : ‖u - 1‖ ≤ 4 * ‖1 - z‖ := by
    have he : u - 1 = ((1 - z) - log z / A) / z := by rw [hu]; field_simp; ring
    rw [he, norm_div]
    have hnum : ‖(1 - z) - log z / A‖ ≤ 5 / 2 * ‖1 - z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div]
      have : ‖log z‖ / ‖A‖ ≤ ‖log z‖ := div_le_self (norm_nonneg _) hAn
      linarith
    rw [div_le_iff₀ (by linarith)]
    have hr := norm_nonneg (1 - z)
    have hk : 15 / 16 * ‖1 - z‖ ≤ ‖1 - z‖ * ‖z‖ :=
      (mul_le_mul_of_nonneg_right hzn hr).trans_eq (mul_comm _ _)
    linarith
  have hu14 : ‖u - 1‖ ≤ 1 / 4 := by linarith
  have hure : 0 < u.re := by
    have := Complex.abs_re_le_norm (u - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := abs_le.mp (this.trans hu14); linarith [this.1]
  have hargu := arg_lt_of_re_pos hure
  have hu0 : u ≠ 0 := fun h => by rw [h] at hure; simp at hure
  have hAu : (A * u) ^ w = A ^ w * u ^ w := by
    have hl : log (A * u) = log A + log u := (log_mul_eq_add_log_iff hA0 hu0).mpr
      ⟨by linarith [abs_lt.mp hargA, abs_lt.mp hargu], by
        linarith [abs_lt.mp hargA, abs_lt.mp hargu]⟩
    rw [cpow_def_of_ne_zero (mul_ne_zero hA0 hu0), hl, cpow_def_of_ne_zero hA0,
      cpow_def_of_ne_zero hu0, ← Complex.exp_add]
    congr 1; ring
  have huw : ‖u ^ w - 1‖ ≤ bConst w * (4 * ‖w‖ * ‖u - 1‖) := by
    have h := norm_cpow_sub_cpow_le (w := u) (w₀ := 1) w hu14 (by simp)
      (by nlinarith [mul_le_mul_of_nonneg_left hu1 (norm_nonneg w)])
    simpa [one_cpow] using h
  have hLγ := norm_cpow_le_exp L γ
  have hAw := norm_cpow_le_exp A w
  have hLF : ‖logFactor z ^ γ‖ ≤ 3 * (‖L‖ ^ γ.re * Real.exp (π * |γ.im|)) := by
    have h0 : ‖logFactor z ^ γ‖ ≤ ‖L ^ γ‖ + ‖L ^ γ - logFactor z ^ γ‖ := by
      calc ‖logFactor z ^ γ‖ = ‖L ^ γ - (L ^ γ - logFactor z ^ γ)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h3γ : 3 * ‖γ‖ * ‖1 - z‖ ≤ 2 := by linarith
    have hp : 0 ≤ ‖L‖ ^ γ.re * Real.exp (π * |γ.im|) := by positivity
    calc ‖logFactor z ^ γ‖ ≤ ‖L‖ ^ γ.re * Real.exp (π * |γ.im|) +
          Real.exp (π * |γ.im|) * 3 * ‖γ‖ * ‖L‖ ^ γ.re * ‖1 - z‖ := by linarith
      _ = (‖L‖ ^ γ.re * Real.exp (π * |γ.im|)) * (1 + 3 * ‖γ‖ * ‖1 - z‖) := by ring
      _ ≤ (‖L‖ ^ γ.re * Real.exp (π * |γ.im|)) * 3 := by gcongr; linarith
      _ = _ := by ring
  rw [hLL, hAu]
  have hexp : L ^ γ * A ^ w - logFactor z ^ γ * (A ^ w * u ^ w) =
      (L ^ γ - logFactor z ^ γ) * A ^ w - logFactor z ^ γ * A ^ w * (u ^ w - 1) := by ring
  rw [hexp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have hR := norm_nonneg (1 - z)
  have hbw := bConst_nonneg w
  have hu4 : ‖u ^ w - 1‖ ≤ bConst w * (4 * ‖w‖ * (4 * ‖1 - z‖)) :=
    huw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu1 (by positivity)) hbw)
  have hAw0 : 0 ≤ ‖A‖ ^ w.re * Real.exp (π * |w.im|) := by positivity
  calc ‖L ^ γ - logFactor z ^ γ‖ * ‖A ^ w‖ + ‖logFactor z ^ γ‖ * ‖A ^ w‖ * ‖u ^ w - 1‖
      ≤ (Real.exp (π * |γ.im|) * 3 * ‖γ‖ * ‖L‖ ^ γ.re * ‖1 - z‖) *
          (‖A‖ ^ w.re * Real.exp (π * |w.im|)) +
        (3 * (‖L‖ ^ γ.re * Real.exp (π * |γ.im|))) * (‖A‖ ^ w.re * Real.exp (π * |w.im|)) *
          (bConst w * (4 * ‖w‖ * (4 * ‖1 - z‖))) := by
        apply add_le_add
        · exact mul_le_mul hdL hAw (norm_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul hLF hAw (norm_nonneg _) (by positivity)) hu4
            (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma norm_logL_le (hz : z ∈ slitRegion) (h1 : ‖1 - z‖ ≤ 1 / 16) :
    ‖log (-log (1 - z))‖ ≤ 2 * (-Real.log ‖1 - z‖ + π) := by
  obtain ⟨_, _, _, hLre, hAre, _⟩ := near_one_facts hz h1
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have h := norm_log_le_abs_log_norm_add_pi (-log (1 - z))
  have hl0 : 0 ≤ Real.log ‖-log (1 - z)‖ := by
    rw [Complex.log_re] at hAre; linarith
  rw [abs_of_nonneg hl0] at h
  have hLn : 0 < ‖-log (1 - z)‖ := hLre.trans_le (Complex.re_le_norm _)
  have h2 := Real.log_le_sub_one_of_pos hLn
  have h3 := norm_neg_log_one_sub_le hz (by linarith)
  have h4 : 0 ≤ -Real.log ‖1 - z‖ := by
    have := Real.log_nonpos hpos.le (by linarith); linarith
  linarith [Real.pi_pos]

end NearOne

lemma norm_Lc_eq (a b : ℝ) {z : ℂ} (hz : z ∈ slitRegion) :
    ‖Lc a b (1 / (1 - z))‖ = ‖-log (1 - z)‖ ^ a * ‖log (-log (1 - z))‖ ^ b := by
  have hπ : arg (1 - z) ≠ π := slitPlane_arg_ne_pi hz
  unfold Lc
  rw [one_div, log_inv _ hπ, norm_mul, norm_cpow_real, norm_cpow_real]

/-- `log^{a-1} n · (log log n)^{b+p} = O(log^a n · (log log n)^b)` (any real `p`). -/
lemma isBigO_loglog_shift (c a b a' b' p : ℝ) (ha : a' = a - 1) (hb : b' = b + p) :
    (fun n : ℕ => (n : ℝ) ^ c * Real.log n ^ a' * Real.log (Real.log n) ^ b') =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ c * Real.log n ^ a * Real.log (Real.log n) ^ b) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop p one_pos).bound one_pos
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_natCast.eventually hlo,
    tendsto_log_natCast.eventually (Real.tendsto_log_atTop.eventually_gt_atTop 0),
    eventually_ge_atTop 2] with n hn hμ hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := Real.log n with hx
  set μ := Real.log x with hμ'
  have hx0 : 0 < x := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ha, hb,
    Real.rpow_sub_one hx0.ne', Real.rpow_add hμ]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_one, one_mul] at hn
  have hk : x ^ a / x * (μ ^ b * μ ^ p) = x ^ a * μ ^ b * (μ ^ p / x) := by
    field_simp
  have hq : μ ^ p / x ≤ 1 := by rw [div_le_one hx0]; exact hn
  calc (n : ℝ) ^ c * (x ^ a / x) * (μ ^ b * μ ^ p) =
        (n : ℝ) ^ c * x ^ a * μ ^ b * (μ ^ p / x) := by rw [mul_assoc, hk]; ring
    _ ≤ (n : ℝ) ^ c * x ^ a * μ ^ b * 1 := by gcongr
    _ = 1 * ((n : ℝ) ^ c * x ^ a * μ ^ b) := by ring

/-- **Corollary 6** (without the paper's hypotheses `α, γ ∉ ℕ`). -/
theorem corollary6 {f : ℂ → ℂ} {φ η : ℝ} {α γ δ : ℂ} {m : ℕ} (c : ℕ → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - (1 - z) ^ α * (-log (1 - z)) ^ γ * log (-log (1 - z)) ^ δ *
        ∑ j ∈ Finset.range m, c j * log (-log (1 - z)) ^ (-(j : ℂ)))
      =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ γ‖ *
        ‖log (-log (1 - z)) ^ (δ - m)‖)) :
    (fun n : ℕ => coeff f n - (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        ∑ j ∈ Finset.range m, c j / ((Real.log (Real.log n) : ℝ) : ℂ) ^ j)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re *
        Real.log (Real.log n) ^ (δ.re - m)) := by
  have hΔ : Delta φ η ⊆ slitRegion := fun z hz =>
    one_sub_mem_slitPlane_of_mem_Delta hφ (by linarith) hz
  set g : ℕ → ℂ → ℂ := fun j z => (1 - z) ^ α * logFactor z ^ γ * logLogFactor z ^ (δ - j)
    with hg
  have hgB : ∀ j, g j = f3B α γ (δ - j) := fun j => by
    funext z; simp only [hg, f3B, f3A]
  set F : ℂ → ℂ := fun z => f z - ∑ j ∈ Finset.range m, c j * g j z with hF
  set W : ℂ → ℝ := fun z => ‖1 - z‖ ^ α.re * ‖Lc γ.re (δ.re - m) (1 / (1 - z))‖ with hW
  have hnear : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ slitRegion ∧ ‖1 - z‖ ≤ 1 / 16 := by
    have : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧ z ∈ ball (1 : ℂ) (1 / 16) :=
      eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 16)))
    filter_upwards [this] with z ⟨h1, h2⟩
    exact ⟨hΔ h1, by rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp h2).le⟩
  -- (1a) the hypothesis in terms of `W`
  have hO1 : (fun z => f z - (1 - z) ^ α * (-log (1 - z)) ^ γ * log (-log (1 - z)) ^ δ *
      ∑ j ∈ Finset.range m, c j * log (-log (1 - z)) ^ (-(j : ℂ))) =O[𝓝[Delta φ η] 1] W := by
    refine hO.trans (IsBigO.of_bound (Real.exp (π * |γ.im|) * Real.exp (π * |δ.im|)) ?_)
    filter_upwards [hnear] with z ⟨hz, _⟩
    rw [hW]; simp only
    rw [norm_Lc_eq _ _ hz, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
      (by positivity)]
    have h1 := norm_cpow_le_exp (-log (1 - z)) γ
    have h2 := norm_cpow_le_exp (log (-log (1 - z))) (δ - m)
    have hre : (δ - m).re = δ.re - m := by simp
    have him : (δ - m).im = δ.im := by simp
    rw [hre, him] at h2
    calc ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ γ‖ * ‖log (-log (1 - z)) ^ (δ - m)‖ ≤
        ‖1 - z‖ ^ α.re * (‖-log (1 - z)‖ ^ γ.re * Real.exp (π * |γ.im|)) *
          (‖log (-log (1 - z))‖ ^ (δ.re - m) * Real.exp (π * |δ.im|)) := by gcongr
      _ = _ := by ring
  -- (1b) the replacement errors
  have hO2 : ∀ j ∈ Finset.range m, (fun z => c j * ((1 - z) ^ α *
      ((-log (1 - z)) ^ γ * log (-log (1 - z)) ^ (δ - j) -
        logFactor z ^ γ * logLogFactor z ^ (δ - j)))) =O[𝓝[Delta φ η] 1] W := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hp : (0 : ℝ) ≤ (m : ℝ) - j := by
      have : (j : ℝ) < m := by exact_mod_cast hjm
      linarith
    refine IsBigO.const_mul_left ?_ _
    obtain ⟨Cj, hCj, hCjb⟩ := exists_mul_neg_log_rpow_le ((m : ℝ) - j) hp
    set w : ℂ := δ - j with hw
    set ρ := min (1 / 16) (min (2 / (3 * (‖γ‖ + 1))) (1 / (8 * (‖w‖ + 1)))) with hρ
    have hρ0 : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hev : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ slitRegion ∧ ‖1 - z‖ ≤ ρ := by
      have : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧ z ∈ ball (1 : ℂ) ρ :=
        eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 1 hρ0))
      filter_upwards [this] with z ⟨h1, h2⟩
      exact ⟨hΔ h1, by rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp h2).le⟩
    set K := Real.exp (π * |γ.im|) * Real.exp (π * |w.im|) * (3 * ‖γ‖ + 48 * bConst w * ‖w‖)
      with hK
    have hK0 : 0 ≤ K := by have := bConst_nonneg w; positivity
    refine IsBigO.of_bound (Real.exp (π * |α.im|) * K * (2 ^ ((m : ℝ) - j) * Cj)) ?_
    filter_upwards [hev] with z ⟨hz, hzr⟩
    have hr1 : ‖1 - z‖ ≤ 1 / 16 := hzr.trans (min_le_left _ _)
    have hr2 : 3 / 2 * ‖γ‖ * ‖1 - z‖ ≤ 1 := by
      have h := hzr.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [norm_nonneg γ, norm_nonneg (1 - z)]
    have hr3 : 8 * ‖w‖ * ‖1 - z‖ ≤ 1 := by
      have h := hzr.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [norm_nonneg w, norm_nonneg (1 - z)]
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
    obtain ⟨_, _, _, _, hAre, _⟩ := near_one_facts hz hr1
    have hA1 : 1 ≤ ‖log (-log (1 - z))‖ := hAre.trans (Complex.re_le_norm _)
    have hA0 : 0 < ‖log (-log (1 - z))‖ := by linarith
    have hdiff := norm_cor6_diff γ w hz hr1 hr2 hr3
    have hwre : w.re = (δ.re - m) + ((m : ℝ) - j) := by rw [hw]; simp
    have hsplit : ‖log (-log (1 - z))‖ ^ w.re =
        ‖log (-log (1 - z))‖ ^ (δ.re - m) * ‖log (-log (1 - z))‖ ^ ((m : ℝ) - j) := by
      rw [hwre, Real.rpow_add hA0]
    have hCz : ‖log (-log (1 - z))‖ ^ ((m : ℝ) - j) * ‖1 - z‖ ≤ 2 ^ ((m : ℝ) - j) * Cj := by
      have hl := norm_logL_le hz hr1
      have h4 : 0 ≤ -Real.log ‖1 - z‖ + π := by
        have := Real.log_nonpos hpos.le (by linarith); linarith [Real.pi_pos]
      calc ‖log (-log (1 - z))‖ ^ ((m : ℝ) - j) * ‖1 - z‖ ≤
            (2 * (-Real.log ‖1 - z‖ + π)) ^ ((m : ℝ) - j) * ‖1 - z‖ := by gcongr
        _ = 2 ^ ((m : ℝ) - j) * (‖1 - z‖ * (-Real.log ‖1 - z‖ + π) ^ ((m : ℝ) - j)) := by
            rw [Real.mul_rpow (by norm_num) h4]; ring
        _ ≤ 2 ^ ((m : ℝ) - j) * Cj := by gcongr; exact hCjb _ hpos (by linarith)
    rw [hW]; simp only
    rw [norm_Lc_eq _ _ hz, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hα := norm_cpow_le_exp (1 - z) α
    calc ‖(1 - z) ^ α‖ * ‖(-log (1 - z)) ^ γ * log (-log (1 - z)) ^ w -
          logFactor z ^ γ * logLogFactor z ^ w‖ ≤
          (‖1 - z‖ ^ α.re * Real.exp (π * |α.im|)) *
            (K * (‖-log (1 - z)‖ ^ γ.re * ‖log (-log (1 - z))‖ ^ w.re * ‖1 - z‖)) := by
          gcongr
      _ = Real.exp (π * |α.im|) * K *
            (‖log (-log (1 - z))‖ ^ ((m : ℝ) - j) * ‖1 - z‖) *
            (‖1 - z‖ ^ α.re * (‖-log (1 - z)‖ ^ γ.re *
              ‖log (-log (1 - z))‖ ^ (δ.re - m))) := by rw [hsplit]; ring
      _ ≤ Real.exp (π * |α.im|) * K * (2 ^ ((m : ℝ) - j) * Cj) *
            (‖1 - z‖ ^ α.re * (‖-log (1 - z)‖ ^ γ.re *
              ‖log (-log (1 - z))‖ ^ (δ.re - m))) := by gcongr
  -- `F = (hypothesis) + ∑ (corrections)` near `1`
  have hFO : F =O[𝓝[Delta φ η] 1] W := by
    have hsum := (hO1.add (IsBigO.sum hO2))
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [hnear] with z ⟨hz, hzr⟩
    obtain ⟨_, _, _, _, hAre, _⟩ := near_one_facts hz hzr
    have hA0 : log (-log (1 - z)) ≠ 0 := fun h => by rw [h] at hAre; norm_num at hAre
    have : ∀ j ∈ Finset.range m, (1 - z) ^ α * (-log (1 - z)) ^ γ * log (-log (1 - z)) ^ δ *
        (c j * log (-log (1 - z)) ^ (-(j : ℂ))) =
        c j * ((1 - z) ^ α * ((-log (1 - z)) ^ γ * log (-log (1 - z)) ^ (δ - j))) := by
      intro j _
      rw [show δ - (j : ℂ) = δ + -(j : ℂ) by ring, cpow_add _ _ hA0]; ring
    simp only [hF, hg, Finset.sum_apply]
    rw [Finset.mul_sum, Finset.sum_congr rfl this]
    have key : ∑ j ∈ Finset.range m, c j * ((1 - z) ^ α * logFactor z ^ γ *
        logLogFactor z ^ (δ - j)) = ∑ j ∈ Finset.range m, c j * ((1 - z) ^ α *
          ((-log (1 - z)) ^ γ * log (-log (1 - z)) ^ (δ - j))) -
        ∑ j ∈ Finset.range m, c j * ((1 - z) ^ α * ((-log (1 - z)) ^ γ *
          log (-log (1 - z)) ^ (δ - j) - logFactor z ^ γ * logLogFactor z ^ (δ - j))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [key]; ring
  -- (2) transfer of the remainder by Theorem 2
  have hgd : ∀ j, DifferentiableOn ℂ (g j) (Delta φ η) := fun j => by
    rw [hgB j]; exact (differentiableOn_f3B α γ (δ - j)).mono hΔ
  have hFd : DifferentiableOn ℂ F (Delta φ η) := by
    apply hf.sub
    intro z hz
    have : DifferentiableWithinAt ℂ (∑ j ∈ Finset.range m, fun z => c j * g j z)
        (Delta φ η) z :=
      DifferentiableWithinAt.sum fun j _ => ((hgd j).const_mul (c j)) z hz
    rw [Finset.sum_fn] at this
    exact this
  have hT2 := theorem2 (f := F) (α := α.re) (γ := γ.re) (δ := δ.re - m) hφ hφ' hη hFd hFO
  have hT2' : (fun n : ℕ => coeff F n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) *
      Real.log n ^ γ.re * Real.log (Real.log n) ^ (δ.re - m)) := by
    refine hT2.congr_right (fun n => ?_)
    simp only [Lr]; ring
  -- (3) Theorem 3B (`M = 1`) for every term
  have h3B : ∀ j ∈ Finset.range m, (fun n : ℕ => c j * (coeff (g j) n -
      (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ((Real.log (Real.log n) : ℝ) : ℂ) ^ (δ - j) * (Gamma (-α))⁻¹)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re *
        Real.log (Real.log n) ^ (δ.re - m)) := by
    intro j _
    have h := theorem3B α γ (δ - j) 1
    simp only [Finset.sum_range_one, pow_zero, div_one, gammaDerivCoeff_zero, E3B_zero,
      mul_one] at h
    have hs := isBigO_loglog_shift (-α.re - 1) γ.re (δ.re - m) (γ.re - ((1 : ℕ) : ℝ))
      ((δ - (j : ℂ)).re) ((m : ℝ) - j) (by simp) (by simp)
    exact (h.trans hs).const_mul_left (c j)
  -- (4) collecting
  have hfa : AnalyticAt ℂ f 0 := analyticAt_zero_of_differentiableOn_Delta hφ hφ' hη hf
  have hga : ∀ j, AnalyticAt ℂ (g j) 0 := fun j => by
    rw [hgB j]
    exact (differentiableOn_f3B α γ (δ - j)).analyticAt
      (isOpen_slitRegion.mem_nhds zero_mem_slitRegion)
  refine (hT2'.add (IsBigO.sum h3B)).congr' ?_ EventuallyEq.rfl
  filter_upwards [tendsto_log_natCast.eventually
    (Real.tendsto_log_atTop.eventually_gt_atTop 0)] with n hμ
  have hμC : ((Real.log (Real.log n) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  have hcoeff : coeff F n = coeff f n - ∑ j ∈ Finset.range m, c j * coeff (g j) n := by
    have hsa : AnalyticAt ℂ (fun z => ∑ j ∈ Finset.range m, c j * g j z) 0 :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hga j)
    rw [hF, coeff_sub hfa hsa, coeff_sum (f := fun j z => c j * g j z) _
      (fun j _ => analyticAt_const.mul (hga j))]
    simp only [coeff_const_mul]
  rw [hcoeff]
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
  have hid : ∑ j ∈ Finset.range m, c j * ((n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
      ((Real.log (Real.log n) : ℝ) : ℂ) ^ (δ - j) * (Gamma (-α))⁻¹) =
      (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        ∑ j ∈ Finset.range m, c j / ((Real.log (Real.log n) : ℝ) : ℂ) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [cpow_sub _ _ hμC, cpow_natCast]
    ring
  rw [hid]
  ring

end SingularityAnalysis
