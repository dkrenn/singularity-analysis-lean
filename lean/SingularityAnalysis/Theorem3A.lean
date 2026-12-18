module

public import SingularityAnalysis.HankelEdgeInt

/-!
# Theorem 3A

`[zⁿ] (1-z)^α ((1/z) log(1/(1-z)))^γ
   = n^{-α-1} (log n)^γ (∑_{k<M} (-1)^k (γ choose k) G_k(α) / log^k n + O(log^{-M} n))`,
`G_k(α) = (d/ds)^k (1/Γ(-s))|_{s=α}`, for **all** complex `α, γ` (the paper assumes
`α, γ ∉ ℕ`, which is only needed for the leading coefficient to be nonzero).

Proof: Cauchy's formula along the Δ-contour with corner `P_n = 1 - 1/n + (1+i)/4`; the two
edges are handled by `edge_estimate`, the arc is exponentially small.  This gives the expansion
with the Hankel integrals `hankel α k` in place of `G_k(α)` (`raw_theorem3A`).  The special case
`γ = 0` together with the already proven `[zⁿ](1-z)^α n^{α+1} → 1/Γ(-α)` identifies
`hankel α 0 = 1/Γ(-α)` (this *is* Hankel's formula), and `∂_α hankel α k = hankel α (k+1)`
gives `hankel α k = G_k(α)`.
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### The arc -/

lemma norm_cornerP_bounds {n : ℕ} (hn : 8 ≤ n) : 9 / 8 ≤ ‖cornerP n‖ ∧ ‖cornerP n‖ ≤ 3 / 2 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h0 : 0 < 1 / (n : ℝ) := by positivity
  constructor
  · calc 9 / 8 ≤ (cornerP n).re := by rw [cornerP_re]; unfold apex; linarith
      _ ≤ ‖cornerP n‖ := Complex.re_le_norm _
  · have := Complex.norm_le_abs_re_add_abs_im (cornerP n)
    rw [cornerP_re, cornerP_im] at this
    unfold apex at this
    rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)] at this
    linarith

/-- A uniform bound for `f3A` on the arcs. -/
lemma norm_f3A_arc_le (α γ : ℂ) {R : ℝ} (hR1 : 9 / 8 ≤ R) (hR2 : R ≤ 3 / 2) {z : ℂ}
    (hz : ‖z‖ = R) (hzs : z ∈ slitRegion) :
    ‖f3A α γ z‖ ≤ (Real.exp (π * |α.im|) * (24 ^ |α.re| * 3 ^ |α.re|)) *
      (Real.exp (π * |γ.im|) * (84 ^ |γ.re| * 7 ^ |γ.re|)) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hw0 : 1 - z ≠ 0 := slitPlane_ne_zero hzs
  have h1z_lo : 1 / 8 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le z 1; rw [norm_sub_rev z 1, norm_one] at this; linarith
  have h1z_hi : ‖1 - z‖ ≤ 3 := by
    have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; linarith
  unfold f3A
  rw [norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · refine (norm_cpow_le_exp _ _).trans ?_
    have hb := rpow_le_of_between (p := α.re) (x := 3) (c := 1 / 24) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) h1z_hi
    rw [show ((1 : ℝ) / 24)⁻¹ = 24 by norm_num] at hb
    calc ‖1 - z‖ ^ α.re * Real.exp (π * |α.im|) ≤ (24 ^ |α.re| * 3 ^ |α.re|) *
          Real.exp (π * |α.im|) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by ring
  · refine (norm_cpow_le_exp _ _).trans ?_
    rw [logFactor_of_ne hz0, norm_div, norm_neg, hz]
    have hlo : 1 / 4 ≤ ‖log (1 - z)‖ := norm_log_ge_quarter hw0 (by
      rw [show 1 - z - 1 = -z by ring, norm_neg, hz]; linarith)
    have hhi : ‖log (1 - z)‖ ≤ 7 := by
      have h := norm_log_le_abs_log_norm_add_pi (1 - z)
      have hl1 : Real.log ‖1 - z‖ ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < ‖1 - z‖ by linarith); linarith
      have hl2 : -3 ≤ Real.log ‖1 - z‖ := by
        have := Real.log_le_log (by norm_num) h1z_lo
        rw [one_div, Real.log_inv] at this
        linarith [log_eight_le_three]
      have : |Real.log ‖1 - z‖| ≤ 3 := abs_le.mpr ⟨hl2, by linarith⟩
      linarith [Real.pi_le_four]
    have hR0 : 0 < R := by linarith
    have hb := rpow_le_of_between (p := γ.re) (y := ‖log (1 - z)‖ / R) (x := 7) (c := 1 / 84)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ hR0]; nlinarith)
      (by rw [div_le_iff₀ hR0]; nlinarith)
    rw [show ((1 : ℝ) / 84)⁻¹ = 84 by norm_num] at hb
    calc (‖log (1 - z)‖ / R) ^ γ.re * Real.exp (π * |γ.im|) ≤ (84 ^ |γ.re| * 7 ^ |γ.re|) *
          Real.exp (π * |γ.im|) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by ring

/-- The arc contribution is exponentially small. -/
lemma norm_arc_le (α γ : ℂ) {n : ℕ} (hn : 8 ≤ n) :
    ‖arcInt (fun z => f3A α γ z / z ^ (n + 1)) ‖cornerP n‖ (arg (cornerP n))
        (2 * π - arg (cornerP n))‖ ≤
      2 * π * ((Real.exp (π * |α.im|) * (24 ^ |α.re| * 3 ^ |α.re|)) *
        (Real.exp (π * |γ.im|) * (84 ^ |γ.re| * 7 ^ |γ.re|))) * (8 / 9) ^ n := by
  obtain ⟨hR1, hR2⟩ := norm_cornerP_bounds hn
  set R := ‖cornerP n‖ with hR
  set B := (Real.exp (π * |α.im|) * (24 ^ |α.re| * 3 ^ |α.re|)) *
    (Real.exp (π * |γ.im|) * (84 ^ |γ.re| * 7 ^ |γ.re|)) with hB
  have hR0 : 0 < R := by linarith
  have hPre : 0 < (cornerP n).re := by rw [cornerP_re]; linarith [apex_pos (show 2 ≤ n by omega)]
  have hPim : 0 < (cornerP n).im := by rw [cornerP_im]; norm_num
  have harg0 : 0 ≤ arg (cornerP n) := Complex.arg_nonneg_iff.mpr hPim.le
  have hle : arg (cornerP n) ≤ 2 * π - arg (cornerP n) := arg_le_two_pi_sub_arg _
  unfold arcInt
  have hbound : ∀ θ ∈ Set.uIoc (arg (cornerP n)) (2 * π - arg (cornerP n)),
      ‖f3A α γ (circleMap 0 R θ) / circleMap 0 R θ ^ (n + 1) * (circleMap 0 R θ * I)‖ ≤
        B * (8 / 9) ^ n := by
    intro θ hθ
    rw [uIoc_of_le hle] at hθ
    have hzs : circleMap 0 R θ ∈ slitRegion :=
      arc_subset_slitRegion hPre hPim ⟨θ, ⟨hθ.1.le, hθ.2⟩, rfl⟩
    have hzn : ‖circleMap 0 R θ‖ = R := by simp [norm_circleMap_zero, abs_of_pos hR0]
    have hf := norm_f3A_arc_le α γ hR1 hR2 hzn hzs
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, hzn]
    have hRn : R / R ^ (n + 1) = (R ^ n)⁻¹ := by rw [pow_succ]; field_simp
    have hRn2 : (R ^ n)⁻¹ ≤ (8 / 9) ^ n := by
      rw [← inv_pow, show ((8 : ℝ) / 9) = (9 / 8)⁻¹ by norm_num]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hR1) n
    calc ‖f3A α γ (circleMap 0 R θ)‖ / R ^ (n + 1) * R =
          ‖f3A α γ (circleMap 0 R θ)‖ * (R / R ^ (n + 1)) := by ring
      _ ≤ B * (8 / 9) ^ n := by
          rw [hRn]; exact mul_le_mul hf hRn2 (by positivity) (by rw [hB]; positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [abs_of_nonneg (by linarith)]
  have hB0 : 0 ≤ B * (8 / 9) ^ n := by rw [hB]; positivity
  nlinarith [mul_nonneg hB0 harg0]

/-! ### The raw expansion -/

theorem raw_theorem3A (α γ : ℂ) (M : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (α + 1) * coeff (f3A α γ) n -
        ((Real.log n : ℝ) : ℂ) ^ γ *
          ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k * hankel α k‖ ≤
        K * Real.log n ^ (γ.re - M) := by
  obtain ⟨K1, hK1⟩ := edge_estimate isDir_hQ α γ M
  obtain ⟨K2, hK2⟩ := edge_estimate isDir_conj_hQ α γ M
  set B := (Real.exp (π * |α.im|) * (24 ^ |α.re| * 3 ^ |α.re|)) *
    (Real.exp (π * |γ.im|) * (84 ^ |γ.re| * 7 ^ |γ.re|)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- the arc term is `O(1/n)` and `1/n = O(log^{Re γ - M} n)`
  set k0 := ⌈|α.re|⌉₊ + 2 with hk0
  have harc_t : Tendsto (fun n : ℕ => (n : ℝ) ^ k0 * (8 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k0 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hev := eventually_rpow_exp_le_rpow 0 (γ.re - M) le_rfl one_pos
  refine ⟨(K1 + K2) / (2 * π) + 2 * π * B / (2 * π), ?_⟩
  filter_upwards [hK1, hK2, eventually_ge_atTop 8, harc_t.eventually (ge_mem_nhds one_pos),
    tendsto_log_natCast.eventually hev, tendsto_log_natCast.eventually (eventually_ge_atTop 0)]
    with n h1 h2 hn8 hpow hlog hlog0
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set x := Real.log n with hx
  have hpi : 0 < 2 * π := by positivity
  have hcauchy := coeff_f3A_eq α γ hn2
  -- arc estimate
  have harc := norm_arc_le α γ hn8
  have hnorm_n : ‖(n : ℂ) ^ (α + 1)‖ = (n : ℝ) ^ (α.re + 1) := by
    rw [norm_natCast_cpow_of_pos (by omega)]; simp
  have hnk : (n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n ≤ (n : ℝ)⁻¹ := by
    have h1 : (n : ℝ) ^ (α.re + 1) ≤ (n : ℝ) ^ ((k0 : ℝ) - 1) := by
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have := Nat.le_ceil |α.re|
      have := le_abs_self α.re
      rw [hk0]; push_cast; linarith
    have h2 : (n : ℝ) ^ ((k0 : ℝ) - 1) = (n : ℝ) ^ k0 * (n : ℝ)⁻¹ := by
      rw [Real.rpow_sub hn0, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]
    calc (n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n ≤ (n : ℝ) ^ k0 * (n : ℝ)⁻¹ * (8 / 9 : ℝ) ^ n :=
          by rw [← h2]; gcongr
      _ = ((n : ℝ) ^ k0 * (8 / 9 : ℝ) ^ n) * (n : ℝ)⁻¹ := by ring
      _ ≤ 1 * (n : ℝ)⁻¹ := by gcongr
      _ = (n : ℝ)⁻¹ := one_mul _
  have hninv : (n : ℝ)⁻¹ ≤ x ^ (γ.re - M) := by
    have h := hlog
    rw [Real.rpow_zero, one_mul, one_mul, Real.exp_neg, hx, Real.exp_log hn0] at h
    exact h
  -- decomposition
  have hdecomp : (n : ℂ) ^ (α + 1) * coeff (f3A α γ) n -
      ((x : ℝ) : ℂ) ^ γ * ∑ k ∈ Finset.range M, bcoef γ k / ((x : ℝ) : ℂ) ^ k * hankel α k =
      (2 * π * I)⁻¹ *
        (((n : ℂ) ^ (α + 1) * segInt (fun z => f3A α γ z / z ^ (n + 1)) (apex n)
            ((apex n : ℂ) + hQ) -
          ((x : ℝ) : ℂ) ^ γ * ∑ k ∈ Finset.range M,
            bcoef γ k / ((x : ℝ) : ℂ) ^ k * edgeHankel hQ α k) -
         ((n : ℂ) ^ (α + 1) * segInt (fun z => f3A α γ z / z ^ (n + 1)) (apex n)
            ((apex n : ℂ) + conj hQ) -
          ((x : ℝ) : ℂ) ^ γ * ∑ k ∈ Finset.range M,
            bcoef γ k / ((x : ℝ) : ℂ) ^ k * edgeHankel (conj hQ) α k) +
         (n : ℂ) ^ (α + 1) * arcInt (fun z => f3A α γ z / z ^ (n + 1)) ‖cornerP n‖
            (arg (cornerP n)) (2 * π - arg (cornerP n))) := by
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have hc : coeff (f3A α γ) n = (2 * π * I)⁻¹ *
        deltaContourInt (fun z => f3A α γ z / z ^ (n + 1)) (apex n) (cornerP n) := by
      rw [hcauchy]; field_simp
    rw [hc]
    unfold deltaContourInt hankel
    rw [conj_cornerP]
    unfold cornerP
    simp only [Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range M, ((x : ℝ) : ℂ) ^ γ * (bcoef γ i / ((x : ℝ) : ℂ) ^ i *
        ((2 * π * I)⁻¹ * (edgeHankel hQ α i - edgeHankel (conj hQ) α i))) =
        (2 * π * I)⁻¹ * (∑ i ∈ Finset.range M, ((x : ℝ) : ℂ) ^ γ * (bcoef γ i /
          ((x : ℝ) : ℂ) ^ i * edgeHankel hQ α i) - ∑ i ∈ Finset.range M,
          ((x : ℝ) : ℂ) ^ γ * (bcoef γ i / ((x : ℝ) : ℂ) ^ i * edgeHankel (conj hQ) α i)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hs]
    ring
  rw [hdecomp, norm_mul, norm_inv]
  have h2piN : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2piN]
  have hconj : (apex n : ℂ) + conj hQ = conj (cornerP n) := by rw [conj_cornerP]
  have harc' : ‖(n : ℂ) ^ (α + 1) * arcInt (fun z => f3A α γ z / z ^ (n + 1)) ‖cornerP n‖
      (arg (cornerP n)) (2 * π - arg (cornerP n))‖ ≤ 2 * π * B * x ^ (γ.re - M) := by
    rw [norm_mul, hnorm_n]
    calc (n : ℝ) ^ (α.re + 1) * ‖arcInt _ _ _ _‖ ≤
          (n : ℝ) ^ (α.re + 1) * (2 * π * B * (8 / 9) ^ n) := by
          gcongr
      _ = 2 * π * B * ((n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n) := by ring
      _ ≤ 2 * π * B * x ^ (γ.re - M) := by
          gcongr; exact hnk.trans hninv
  calc (2 * π)⁻¹ * ‖_ - _ + _‖ ≤ (2 * π)⁻¹ * (K1 * x ^ (γ.re - M) + K2 * x ^ (γ.re - M) +
        2 * π * B * x ^ (γ.re - M)) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by field_simp

/-! ### Identification of the Hankel integrals -/

lemma bcoef_zero (γ : ℂ) : bcoef γ 0 = 1 := by
  unfold bcoef; rw [coeff_one_sub_cpow]; simp

lemma hankel_zero_eq (α : ℂ) : hankel α 0 = (Gamma (-α))⁻¹ := by
  obtain ⟨K, hK⟩ := raw_theorem3A α 0 1
  have hf : f3A α 0 = fun z => (1 - z) ^ α := by funext z; simp [f3A]
  -- `n^{α+1} c_n → hankel α 0`
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) ^ (α + 1) * coeff (f3A α 0) n) atTop
      (𝓝 (hankel α 0)) := by
    have hlim : Tendsto (fun n : ℕ => K * Real.log n ^ ((0 : ℂ).re - (1 : ℕ))) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => K * (Real.log n)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_log_natCast).const_mul K
      refine this.congr' ?_
      filter_upwards [tendsto_log_natCast.eventually (eventually_gt_atTop 0)] with n hn
      simp [Real.rpow_neg_one]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hK] with n hn
    simpa [bcoef_zero] using hn
  have h2 := tendsto_coeff_one_sub_cpow α
  rw [← hf] at h2
  have h2' : Tendsto (fun n : ℕ => (n : ℂ) ^ (α + 1) * coeff (f3A α 0) n) atTop
      (𝓝 (Gamma (-α))⁻¹) := h2.congr fun n => mul_comm _ _
  exact tendsto_nhds_unique h1 h2'

/-- **Hankel's formula** (in the form needed here): `hankel α k = G_k(α)`. -/
theorem hankel_eq_gammaDerivCoeff (α : ℂ) (k : ℕ) : hankel α k = gammaDerivCoeff k α := by
  have h0 : (fun α => hankel α 0) = fun s => (Gamma (-s))⁻¹ := funext hankel_zero_eq
  unfold gammaDerivCoeff
  rw [← h0, iteratedDeriv_hankel k]

/-! ### Theorem 3A -/

/-- **Theorem 3A.**  For all complex `α, γ` and every `M`,
`[zⁿ] (1-z)^α ((1/z) log(1/(1-z)))^γ
   = n^{-α-1} (log n)^γ (∑_{k<M} (-1)^k (γ choose k) G_k(α) / log^k n + O(log^{-M} n))`.
The paper's hypothesis `α, γ ∉ {0, 1, 2, …}` is not needed (it only guarantees that the
leading coefficient `1/Γ(-α)` is nonzero). -/
theorem theorem3A (α γ : ℂ) (M : ℕ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α * logFactor z ^ γ) n -
        (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
          ∑ k ∈ Finset.range M, (-1) ^ k * cchoose γ k * gammaDerivCoeff k α /
            ((Real.log n : ℝ) : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - M)) := by
  obtain ⟨K, hK⟩ := raw_theorem3A α γ M
  refine IsBigO.of_bound K ?_
  filter_upwards [hK, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hsum : ∑ k ∈ Finset.range M, (-1) ^ k * cchoose γ k * gammaDerivCoeff k α /
      ((Real.log n : ℝ) : ℂ) ^ k =
      ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k * hankel α k := by
    apply Finset.sum_congr rfl; intro k _
    rw [bcoef_eq, hankel_eq_gammaDerivCoeff]; ring
  have hpow : (n : ℂ) ^ (-α - 1) * (n : ℂ) ^ (α + 1) = 1 := by
    rw [← cpow_add _ _ hnC]; ring_nf; exact cpow_zero _
  have heq : coeff (fun z => (1 - z) ^ α * logFactor z ^ γ) n -
      (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ∑ k ∈ Finset.range M, (-1) ^ k * cchoose γ k * gammaDerivCoeff k α /
          ((Real.log n : ℝ) : ℂ) ^ k =
      (n : ℂ) ^ (-α - 1) * ((n : ℂ) ^ (α + 1) * coeff (f3A α γ) n -
        ((Real.log n : ℝ) : ℂ) ^ γ *
          ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k * hankel α k) := by
    rw [hsum, mul_sub, ← mul_assoc, hpow, one_mul]
    unfold f3A; ring
  rw [heq, norm_mul, norm_natCast_cpow_of_pos (by omega : 0 < n)]
  have hre : (-α - 1).re = -α.re - 1 := by simp
  rw [hre, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn0.le _)
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) _))]
  calc (n : ℝ) ^ (-α.re - 1) * ‖_‖ ≤ (n : ℝ) ^ (-α.re - 1) * (K * Real.log n ^ (γ.re - M)) :=
        mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hn0.le _)
    _ = K * ((n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - M)) := by ring

end SingularityAnalysis
