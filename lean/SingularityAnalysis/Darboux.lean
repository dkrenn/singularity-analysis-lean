module

public import SingularityAnalysis.Applications

/-!
# Darboux's lemma (5.2) and a comparison with the transfer method

* `coeff_tendsto_zero_of_continuousOn`: if `h` is analytic in `|z| < 1` and extends continuously
  to `|z| ≤ 1`, then `[zⁿ] h → 0` (a Riemann–Lebesgue type statement, proved with Cauchy
  estimates and uniform continuity: `h(z) - h(rz)` is uniformly small).
* `darboux_lemma` (5.2): if `g` is analytic in `|z| < 1` and its `k`-th derivative extends
  continuously to `|z| ≤ 1`, then `[zⁿ] g = o(n^{-k})`.
* `darboux_vs_transfer`: for `g(z) = (1-z)^{k+1/2}` Darboux gives `o(n^{-k})`, the transfer method
  gives `O(n^{-k-3/2})`, and the latter is sharp (the paper's remark in §5.1).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- Cauchy estimate on the open unit disc: `|F| ≤ B` on `|z| < 1` implies `|[zᵐ] F| ≤ B`. -/
lemma norm_coeff_le_of_ball {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {B : ℝ}
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ B) (m : ℕ) : ‖coeff F m‖ ≤ B := by
  have hlim : Tendsto (fun R : ℝ => B * (R⁻¹) ^ m) (𝓝[<] 1) (𝓝 (B * (1⁻¹) ^ m)) :=
    ((tendsto_inv₀ one_ne_zero).pow m |>.const_mul B).mono_left nhdsWithin_le_nhds
  rw [inv_one, one_pow, mul_one] at hlim
  refine ge_of_tendsto hlim ?_
  have hpos : ∀ᶠ R in 𝓝[<] (1 : ℝ), 0 < R ∧ R < 1 := by
    have h1 : ∀ᶠ R in 𝓝[<] (1 : ℝ), R < 1 := self_mem_nhdsWithin
    have h2 : ∀ᶠ R in 𝓝[<] (1 : ℝ), 0 < R :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
    filter_upwards [h1, h2] with R a b using ⟨b, a⟩
  filter_upwards [hpos] with R ⟨hR0, hR1⟩
  apply norm_coeff_le_of_sphere hR0
  · exact hF.mono (closedBall_subset_ball hR1)
  · intro w hw
    apply hB
    rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hw; linarith

/-- Coefficients of a function analytic in `|z| < 1` and continuous on `|z| ≤ 1` tend to `0`. -/
theorem coeff_tendsto_zero_of_continuousOn {h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hG : ContinuousOn G (closedBall 0 1))
    (hGh : EqOn G h (ball 0 1)) : Tendsto (fun m : ℕ => coeff h m) atTop (𝓝 0) := by
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  have hUC := hK.uniformContinuousOn_of_continuous hG
  rw [Metric.uniformContinuousOn_iff] at hUC
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have ha : AnalyticAt ℂ h 0 := hh.analyticAt hb
  have hbound : ∀ m, ‖coeff h m‖ ≤ M := fun m =>
    norm_coeff_le_of_ball hh (fun z hz => by rw [← hGh hz]; exact hM z (ball_subset_closedBall hz)) m
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := hUC (ε / 3) (by positivity)
  set r : ℝ := max (1 / 2) (1 - δ / 2) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hrδ : 1 - r < δ := by have := le_max_right (1 / 2 : ℝ) (1 - δ / 2); linarith
  -- `F(z) = h(z) - h(rz)` is small on the disc
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg z]
  have hhr : DifferentiableOn ℂ (fun z => h ((r : ℂ) * z)) (ball 0 1) :=
    hh.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmap
  have hF : DifferentiableOn ℂ (fun z => h z - h ((r : ℂ) * z)) (ball 0 1) := hh.sub hhr
  have hFb : ∀ z ∈ ball (0 : ℂ) 1, ‖h z - h ((r : ℂ) * z)‖ ≤ ε / 3 := by
    intro z hz
    rw [← hGh hz, ← hGh (hmap z hz)]
    have hd : dist z ((r : ℂ) * z) < δ := by
      rw [dist_eq_norm, show z - (r : ℂ) * z = ((1 - r : ℝ) : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have := hδG z (ball_subset_closedBall hz) _ (ball_subset_closedBall (hmap z hz)) hd
    rw [dist_eq_norm] at this; exact this.le
  have hcF : ∀ m, ‖coeff (fun z => h z - h ((r : ℂ) * z)) m‖ ≤ ε / 3 :=
    norm_coeff_le_of_ball hF hFb
  have hcoeff : ∀ m, coeff (fun z => h z - h ((r : ℂ) * z)) m = (1 - (r : ℂ) ^ m) * coeff h m := by
    intro m
    have har : AnalyticAt ℂ (fun z => h ((r : ℂ) * z)) 0 :=
      ha.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
    rw [coeff_sub ha har, coeff_comp_mul hb hh]; ring
  -- `r^m M → 0`
  have hrm : Tendsto (fun m : ℕ => r ^ m * M) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const M
    simpa using this
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrm) (ε / 3) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right]
  have h1 := hcF m
  rw [hcoeff, norm_mul] at h1
  have h2 := hN m hm
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h2
  have hrmn : ‖(r : ℂ) ^ m‖ = r ^ m := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  calc ‖coeff h m‖ = ‖(1 - (r : ℂ) ^ m) * coeff h m + (r : ℂ) ^ m * coeff h m‖ := by ring_nf
    _ ≤ ‖1 - (r : ℂ) ^ m‖ * ‖coeff h m‖ + r ^ m * ‖coeff h m‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, hrmn]
    _ ≤ ε / 3 + r ^ m * M := by
        gcongr
        exact hbound m
    _ < ε := by linarith

lemma coeff_add_eq_iteratedDeriv (g : ℂ → ℂ) (k n : ℕ) :
    coeff g (n + k) = coeff (iteratedDeriv k g) n * n.factorial / (n + k).factorial := by
  unfold coeff
  have e : iteratedDeriv (n + k) g = iteratedDeriv n (iteratedDeriv k g) := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  rw [e]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- **Darboux's lemma (5.2).**  If `g` is analytic in `|z| < 1` and `g^{(k)}` extends
continuously to `|z| ≤ 1`, then `[zⁿ] g = o(n^{-k})`. -/
theorem darboux_lemma {g G : ℂ → ℂ} (k : ℕ) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hG : ContinuousOn G (closedBall 0 1)) (hGg : EqOn G (iteratedDeriv k g) (ball 0 1)) :
    (fun n : ℕ => coeff g n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-(k : ℝ))) := by
  have hb : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hk : DifferentiableOn ℂ (iteratedDeriv k g) (ball 0 1) := by
    have := (hg.analyticOnNhd hb).iterated_deriv k
    rw [← iteratedDeriv_eq_iterate] at this
    exact this.differentiableOn
  have ht := coeff_tendsto_zero_of_continuousOn hk hG hGg
  refine IsLittleO.of_bound fun ε hε => ?_
  have ht' := (Metric.tendsto_atTop.mp ht) (ε / 2 ^ k) (by positivity)
  obtain ⟨N, hN⟩ := ht'
  filter_upwards [eventually_ge_atTop (N + 2 * k + 1)] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  have hm : N ≤ m := by omega
  have hc := hN m hm
  rw [dist_zero_right] at hc
  rw [coeff_add_eq_iteratedDeriv g k m]
  have hn0 : (0 : ℝ) < (m + k : ℕ) := by exact_mod_cast (show 0 < m + k by omega)
  -- `m! / (m+k)! ≤ 2^k (m+k)^{-k}`
  have hfac : ((m.factorial : ℝ) / (m + k).factorial) ≤ 2 ^ k * ((m + k : ℕ) : ℝ) ^ (-(k : ℝ)) := by
    have hd := Nat.factorial_mul_descFactorial (show k ≤ m + k by omega)
    rw [show m + k - k = m by omega] at hd
    have hp := Nat.pow_sub_le_descFactorial (m + k) k
    have hpos : (0 : ℝ) < ((m + k).descFactorial k : ℕ) := by
      have : 0 < (m + k).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
      exact_mod_cast this
    have e : ((m.factorial : ℝ) / (m + k).factorial) = 1 / ((m + k).descFactorial k : ℕ) := by
      rw [← hd]; push_cast
      have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      field_simp
    rw [e, Real.rpow_neg hn0.le, Real.rpow_natCast, div_le_iff₀ hpos]
    have hhalf : ((m + k : ℕ) : ℝ) ≤ 2 * ((m + k + 1 - k : ℕ) : ℝ) := by
      push_cast [show k ≤ m + k + 1 by omega]; push_cast; linarith [show (k : ℝ) ≤ m by
        exact_mod_cast (show k ≤ m by omega)]
    have hpow : ((m + k : ℕ) : ℝ) ^ k ≤ 2 ^ k * ((m + k).descFactorial k : ℕ) := by
      calc ((m + k : ℕ) : ℝ) ^ k ≤ (2 * ((m + k + 1 - k : ℕ) : ℝ)) ^ k :=
            pow_le_pow_left₀ (by positivity) hhalf k
        _ = 2 ^ k * ((m + k + 1 - k : ℕ) : ℝ) ^ k := by rw [mul_pow]
        _ ≤ 2 ^ k * ((m + k).descFactorial k : ℕ) := by
            gcongr; exact_mod_cast hp
    have hinv : ((m + k : ℕ) : ℝ) ^ k * (((m + k : ℕ) : ℝ) ^ k)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hn0.ne')
    calc (1 : ℝ) = ((m + k : ℕ) : ℝ) ^ k * (((m + k : ℕ) : ℝ) ^ k)⁻¹ := hinv.symm
      _ ≤ 2 ^ k * ((m + k).descFactorial k : ℕ) * (((m + k : ℕ) : ℝ) ^ k)⁻¹ := by gcongr
      _ = _ := by ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), norm_div, norm_mul]
  simp only [Complex.norm_natCast]
  calc ‖coeff (iteratedDeriv k g) m‖ * (m.factorial : ℝ) / ((m + k).factorial : ℝ)
      = ‖coeff (iteratedDeriv k g) m‖ * ((m.factorial : ℝ) / (m + k).factorial) := by ring
    _ ≤ ε / 2 ^ k * (2 ^ k * ((m + k : ℕ) : ℝ) ^ (-(k : ℝ))) :=
        mul_le_mul hc.le hfac (by positivity) (by positivity)
    _ = ε * ((m + k : ℕ) : ℝ) ^ (-(k : ℝ)) := by field_simp

/-- **Darboux versus transfer (§5.1).**  For `g(z) = (1-z)^{k+1/2}` (which is `k` times
continuously differentiable on `|z| ≤ 1`), Darboux's lemma gives `gₙ = o(n^{-k})`, while the
transfer method gives `gₙ = O(n^{-k-3/2})`, and this is sharp: `gₙ ≠ o(n^{-k-3/2})`. -/
theorem darboux_vs_transfer (k : ℕ) :
    (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ ((k : ℂ) + 1 / 2)) n) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(k : ℝ))) ∧
      (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ ((k : ℂ) + 1 / 2)) n) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(k : ℝ) - 3 / 2)) ∧
      ¬ (fun n : ℕ => coeff (fun z : ℂ => (1 - z) ^ ((k : ℂ) + 1 / 2)) n) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(k : ℝ) - 3 / 2)) := by
  set β : ℂ := (k : ℂ) + 1 / 2 with hβ
  set g : ℂ → ℂ := fun z => (1 - z) ^ β with hg
  -- the limit `gₙ n^{β+1} → 1/Γ(-β) ≠ 0`
  have hlim := tendsto_coeff_one_sub_cpow β
  have hΓ : (Gamma (-β))⁻¹ ≠ 0 := by
    apply inv_ne_zero; apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    simp [hβ] at this
    have h2 : ((2 * m : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : 2 * m = 2 * k + 1 := by exact_mod_cast h2
    omega
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖(n : ℂ) ^ (β + 1)‖ = (n : ℝ) ^ ((k : ℝ) + 3 / 2) := by
    intro n hn
    rw [norm_natCast_cpow_of_pos (by omega)]
    congr 1; simp [hβ]; ring
  -- `O`-part
  have hO : (fun n : ℕ => coeff g n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(k : ℝ) - 3 / 2)) := by
    obtain ⟨C, hC⟩ := (hlim.norm.isBoundedUnder_le : IsBoundedUnder (· ≤ ·) atTop _)
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_map.mp hC, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, hnorm n hn1] at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
      show -(k : ℝ) - 3 / 2 = -((k : ℝ) + 3 / 2) by ring, Real.rpow_neg hn0.le]
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)] at hn
    rwa [div_eq_mul_inv] at hn
  refine ⟨?_, hO, ?_⟩
  · -- Darboux
    have hball : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ∈ slitPlane := by
      intro z hz
      left
      have h1 := Complex.abs_re_le_norm z
      have h2 := le_abs_self z.re
      rw [mem_ball_zero_iff] at hz
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
      (((differentiableAt_const _).sub differentiableAt_id).cpow_const
        (hball z hz)).differentiableWithinAt
    set P : ℂ := ∏ j ∈ Finset.range k, ((j : ℂ) - β) with hP
    refine darboux_lemma (G := fun z => P * (1 - z) ^ (1 / 2 : ℂ)) k hgd ?_ ?_
    · intro z hz
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_const.mul
      have hre : 0 ≤ (1 - z).re := by
        have h1 := Complex.abs_re_le_norm z
        have h2 := le_abs_self z.re
        rw [mem_closedBall_zero_iff] at hz
        simp only [Complex.sub_re, Complex.one_re]; linarith
      exact (continuousAt_cpow_const_of_re_pos (Or.inl hre) (by norm_num)).comp
        (continuousAt_const.sub continuousAt_id)
    · intro z hz
      simp only
      rw [hg, iteratedDeriv_one_sub_cpow β k hz]
      congr 2; rw [hβ]; ring
  · -- sharpness
    intro ho
    have hto : Tendsto (fun n : ℕ => coeff g n * (n : ℂ) ^ (β + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 := ho.norm_left.tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [norm_mul, hnorm n hn,
        show -(k : ℝ) - 3 / 2 = -((k : ℝ) + 3 / 2) by ring, Real.rpow_neg hn0.le, div_inv_eq_mul]
    exact hΓ (tendsto_nhds_unique hlim hto)

end SingularityAnalysis
