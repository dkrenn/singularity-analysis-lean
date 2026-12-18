module

public import SingularityAnalysis.HankelEdge

/-!
# The integrated edge estimate (proof of Theorem 3A)

`n^{α+1} ∫_{edge} F = ∫₀ⁿ G_n(r) Q dr` (change of variables `z = 1 + (-1 + rQ)/n`), and

  `n^{α+1} ∫_{edge} F = λ^γ ∑_{k<M} b_k λ^{-k} ∫₀^∞ h_k(-1 + rQ) Q dr + O(λ^{Re γ - M})`,

`λ = log n`, obtained by splitting at `r = λ`.
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Auxiliary asymptotics on `ℝ` -/

/-- `(1 + x)^q e^{-c x} ≤ ε` for all large `x`. -/
lemma eventually_rpow_mul_exp_le (q : ℝ) (hq : 0 ≤ q) {c : ℝ} (hc : 0 < c) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, (1 + x) ^ q * Real.exp (-(c * x)) ≤ ε := by
  obtain ⟨C, hC, hCb⟩ := one_add_rpow_le_exp hq (ε := c / 2) (by positivity)
  have ht : Tendsto (fun x : ℝ => C * Real.exp (-(c / 2 * x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => c / 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    simpa using h2
  filter_upwards [ht.eventually (ge_mem_nhds hε), eventually_ge_atTop 0] with x hx hx0
  calc (1 + x) ^ q * Real.exp (-(c * x)) ≤ C * Real.exp (c / 2 * x) * Real.exp (-(c * x)) :=
        mul_le_mul_of_nonneg_right (hCb x hx0) (Real.exp_pos _).le
    _ = C * Real.exp (-(c / 2 * x)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ ε := hx

lemma eventually_log_add_seven_div_le : ∀ᶠ x : ℝ in atTop, (Real.log (1 + x) + 7) / x ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (1 + x) ≤ (1 + x) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : (1 + x) ^ (1 / 2 : ℝ) ≤ x / 8 := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [div_le_iff₀ hx0]
  linarith

lemma tendsto_log_natCast : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `x^a y ≤ x^{a - M}` if `x ≥ 1` and `x^M y ≤ 1`. -/
lemma rpow_mul_le_rpow_sub {x y a : ℝ} (M : ℕ) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (h : (1 + x) ^ (M : ℝ) * y ≤ 1) : x ^ a * y ≤ x ^ (a - M) := by
  have hx0 : 0 < x := by linarith
  have hxM : x ^ (M : ℝ) * y ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx0.le (by linarith) (Nat.cast_nonneg M)) hy) h
  calc x ^ a * y = x ^ (a - M) * (x ^ (M : ℝ) * y) := by
        rw [← mul_assoc, ← Real.rpow_add hx0]; ring_nf
    _ ≤ x ^ (a - M) * 1 := mul_le_mul_of_nonneg_left hxM (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a - M) := mul_one _

/-! ### Change of variables -/

lemma segInt_eq_integral_edgeG {Q : ℂ} (α γ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (α + 1) * segInt (fun z => f3A α γ z / z ^ (n + 1)) (apex n) ((apex n : ℂ) + Q) =
      ∫ r in (0 : ℝ)..n, edgeG α γ n Q r * Q := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  set F : ℂ → ℂ := fun z => f3A α γ z / z ^ (n + 1) with hF
  unfold segInt
  simp only [add_sub_cancel_left]
  have h1 : ∫ r in (0 : ℝ)..n, edgeG α γ n Q r * Q =
      (n : ℂ) ^ α * ∫ r in (0 : ℝ)..n, F ((apex n : ℂ) + ((r / n : ℝ) : ℂ) * Q) * Q := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [edgeG, hF, ez_eq_apex Q hn r]
    ring
  have h2 : ∫ r in (0 : ℝ)..n, F ((apex n : ℂ) + ((r / n : ℝ) : ℂ) * Q) * Q =
      (n : ℝ) • ∫ s in (0 : ℝ)..1, F ((apex n : ℂ) + (s : ℂ) * Q) * Q := by
    have := intervalIntegral.integral_comp_div (a := 0) (b := (n : ℝ))
      (f := fun s : ℝ => F ((apex n : ℂ) + (s : ℂ) * Q) * Q) hn0.ne'
    rw [zero_div, div_self hn0.ne'] at this
    exact this
  rw [h1, h2, Complex.real_smul, cpow_add _ _ hnC, cpow_one]
  push_cast
  ring

/-! ### Continuity and integrability -/

lemma continuousOn_edgeG {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (fun r => edgeG α γ n Q r * Q) (Ici 0) := by
  have hn1 : 1 ≤ n := by omega
  have hez : Continuous (fun r : ℝ => ez Q n r) := by unfold ez tE; fun_prop
  have hf := (differentiableOn_f3A α γ).continuousOn
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have hmem := ez_mem_slitRegion hQd hn1 (r := r) hr
  have h1 : ContinuousAt (fun r => f3A α γ (ez Q n r)) r :=
    ContinuousAt.comp (g := f3A α γ) (f := fun r => ez Q n r)
      (hf.continuousAt (isOpen_slitRegion.mem_nhds hmem)) hez.continuousAt
  have h2 : ContinuousAt (fun r => ez Q n r ^ (n + 1)) r := (hez.pow _).continuousAt
  have hne : ez Q n r ^ (n + 1) ≠ 0 := pow_ne_zero _ (ez_ne_zero hQd hn hr)
  unfold edgeG
  exact ((continuousAt_const.mul (h1.div h2 hne))).mul continuousAt_const

lemma intervalIntegrable_edgeG {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) {n : ℕ} (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => edgeG α γ n Q r * Q) volume a b :=
  ((continuousOn_edgeG hQd α γ hn).mono
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc
    hab

lemma integrableOn_edgeT {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) (M n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun r => edgeT α γ M n Q r * Q) (Ioi a) := by
  have h : IntegrableOn (fun r => ((Real.log n : ℝ) : ℂ) ^ γ *
      ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k *
        (hInt α k (tE Q r) * Q)) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ (fun k _ => ?_)
    exact (integrableOn_hInt hQd α k Q).const_mul _
  refine (h.mono_set (Ioi_subset_Ioi ha)).congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [edgeT, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

lemma integral_edgeT {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) (M n : ℕ) :
    ∫ r in Ioi (0 : ℝ), edgeT α γ M n Q r * Q =
      ((Real.log n : ℝ) : ℂ) ^ γ *
        ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k * edgeHankel Q α k := by
  have he : (fun r => edgeT α γ M n Q r * Q) = fun r => ((Real.log n : ℝ) : ℂ) ^ γ *
      ∑ k ∈ Finset.range M, bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k *
        (hInt α k (tE Q r) * Q) := by
    funext r
    simp only [edgeT, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [he, integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul]; rfl
  · intro k _
    exact (integrableOn_hInt hQd α k Q).const_mul _

/-! ### Exponential integrals -/

/-- `∫₀^∞ e^{-r/c} dr` (only finiteness matters). -/
def expInt (c : ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), Real.exp (-(r / c))

lemma integrableOn_exp_neg_div' {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => Real.exp (-(r / c))) (Ioi 0) := by
  simpa using integrableOn_exp_neg_div 1 hc

lemma intervalIntegral_exp_le_expInt {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, Real.exp (-(r / c)) ≤ expInt c := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set (integrableOn_exp_neg_div' hc)
    (ae_of_all _ fun r => (Real.exp_pos _).le)
    (ae_of_all _ fun r hr => (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)) hr)

lemma setIntegral_exp_le_expInt {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ r in Ioi a, Real.exp (-(r / c)) ≤ expInt c :=
  setIntegral_mono_set (integrableOn_exp_neg_div' hc)
    (ae_of_all _ fun r => (Real.exp_pos _).le) (ae_of_all _ fun r hr => (Ioi_subset_Ioi ha) hr)

lemma expInt_nonneg (c : ℝ) : 0 ≤ expInt c :=
  setIntegral_nonneg measurableSet_Ioi fun r _ => (Real.exp_pos _).le

/-- `(1 + x)^q e^{-c x} ≤ x^b` for all large `x`. -/
lemma eventually_rpow_exp_le_rpow (q b : ℝ) (hq : 0 ≤ q) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (1 + x) ^ q * Real.exp (-(c * x)) ≤ x ^ b := by
  filter_upwards [eventually_rpow_mul_exp_le (q + |b|) (by positivity) hc one_pos,
    eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 + x := by linarith
  calc (1 + x) ^ q * Real.exp (-(c * x)) =
        (1 + x) ^ (-|b|) * ((1 + x) ^ (q + |b|) * Real.exp (-(c * x))) := by
        rw [← mul_assoc, ← Real.rpow_add h1x]; ring_nf
    _ ≤ (1 + x) ^ (-|b|) * 1 :=
        mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg h1x.le _)
    _ ≤ x ^ (-|b|) := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by simp)
    _ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [neg_abs_le b])

/-! ### The edge estimate -/

set_option maxHeartbeats 4000000 in
/-- **The edge estimate.** -/
theorem edge_estimate {Q : ℂ} (hQd : IsDir Q) (α γ : ℂ) (M : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (α + 1) *
          segInt (fun z => f3A α γ z / z ^ (n + 1)) (apex n) ((apex n : ℂ) + Q) -
        ((Real.log n : ℝ) : ℂ) ^ γ * ∑ k ∈ Finset.range M,
          bcoef γ k / ((Real.log n : ℝ) : ℂ) ^ k * edgeHankel Q α k‖ ≤
        K * Real.log n ^ (γ.re - M) := by
  obtain ⟨D, hD0, hD⟩ := exists_binomial_remainder γ M
  obtain ⟨C1, hC1, hC1b⟩ := weight_le_exp (|α.re| + 2) (by positivity) 0 (ε := 1 / 8)
    (by norm_num)
  obtain ⟨C2, hC2, hC2b⟩ := weight_le_exp |α.re| (abs_nonneg _) M (ε := 1 / 8) (by norm_num)
  obtain ⟨C3, hC3, hC3b⟩ := weight_le_exp |α.re| (abs_nonneg _) 0 (ε := 1 / 16) (by norm_num)
  choose CH hCH hCHb using fun k => exists_hInt_bound α k
  set CT := ∑ k ∈ Finset.range M, ‖bcoef γ k‖ * CH k with hCT
  have hCT0 : 0 ≤ CT := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (hCH k).le
  set K1 := hConst α * (bConst γ * (4 * (‖γ‖ + 2)) * C1 + D * C2) with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (hConst_pos α).le (add_nonneg
    (mul_nonneg (mul_nonneg (bConst_nonneg γ) (by positivity)) hC1.le) (mul_nonneg hD0 hC2.le))
  set A := Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 *
    (Real.exp (π * |γ.im|) * 12 ^ |γ.re|) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hQ1 : ‖Q‖ ≤ 1 := hQd.norm_le.trans (by norm_num)
  refine ⟨K1 * expInt 8 * 2 + A * C3 * 14 ^ (2 * |γ.re|) * expInt 32 + CT * expInt 16, ?_⟩
  -- eventual conditions, as conditions on `x = log n`
  have ev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ (1 + x) * Real.exp (-x) ≤ 1 / 2 ∧
      (‖γ‖ + 2) * (2 * (1 + x) ^ 2) * Real.exp (-x) ≤ 1 ∧
      (Real.log (1 + x) + 7) / x ≤ 1 / 2 ∧ (1 + x) ^ (M : ℝ) * Real.exp (-x) ≤ 1 ∧
      (1 + x) ^ (2 * |γ.re|) * Real.exp (-(1 / 32 * x)) ≤ x ^ (γ.re - M) ∧
      (1 + x) ^ (M : ℝ) * Real.exp (-(1 / 16 * x)) ≤ 1 := by
    have e2 := eventually_rpow_mul_exp_le 1 zero_le_one one_pos (ε := 1 / 2) (by norm_num)
    have e3 := eventually_rpow_mul_exp_le 2 zero_le_two one_pos
      (ε := 1 / ((‖γ‖ + 2) * 2)) (by positivity)
    have e5 := eventually_rpow_mul_exp_le (M : ℝ) (Nat.cast_nonneg M) one_pos one_pos
    have e6 := eventually_rpow_exp_le_rpow (2 * |γ.re|) (γ.re - M) (by positivity)
      (c := 1 / 32) (by norm_num)
    have e7 := eventually_rpow_mul_exp_le (M : ℝ) (Nat.cast_nonneg M) (c := 1 / 16)
      (by norm_num) one_pos
    filter_upwards [eventually_ge_atTop 1, e2, e3, eventually_log_add_seven_div_le, e5, e6, e7]
      with x h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, ?_, ?_, h4, ?_, h6, h7⟩
    · simpa using h2
    · have hpos : 0 < (‖γ‖ + 2) * 2 := by positivity
      rw [Real.rpow_two, one_mul] at h3
      rw [le_div_iff₀ hpos] at h3
      nlinarith
    · simpa using h5
  filter_upwards [tendsto_log_natCast.eventually ev, eventually_ge_atTop 2] with n hev hn
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hev
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := Real.log n with hx
  have hx0 : 0 < x := by linarith
  have hnx : (n : ℝ)⁻¹ = Real.exp (-x) := by rw [hx, Real.exp_neg, Real.exp_log hn0]
  have hxn : x ≤ n := by have := Real.log_le_sub_one_of_pos hn0; linarith
  set L : ℂ := ((x : ℝ) : ℂ) with hL
  -- the integrals
  set G : ℝ → ℂ := fun r => edgeG α γ n Q r * Q with hG
  set T : ℝ → ℂ := fun r => edgeT α γ M n Q r * Q with hT
  have hGint : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable G volume a b :=
    fun a b ha hab => intervalIntegrable_edgeG hQd α γ hn ha hab
  have hTint : ∀ a, 0 ≤ a → IntegrableOn T (Ioi a) :=
    fun a ha => integrableOn_edgeT hQd α γ M n a ha
  have hTint' : IntervalIntegrable T volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).mpr
      ((hTint 0 le_rfl).mono_set Ioc_subset_Ioi_self)
  rw [segInt_eq_integral_edgeG α γ hn1, ← integral_edgeT hQd α γ M n,
    ← intervalIntegral.integral_add_adjacent_intervals (hGint 0 x le_rfl hx0.le)
      (hGint x n hx0.le hxn),
    ← intervalIntegral.integral_interval_add_Ioi (hTint 0 le_rfl) (hTint x hx0.le)]
  have hsplit : (∫ r in (0 : ℝ)..x, G r) + (∫ r in x..(n : ℝ), G r) -
      ((∫ r in (0 : ℝ)..x, T r) + ∫ r in Ioi x, T r) =
      (∫ r in (0 : ℝ)..x, (G r - T r)) + (∫ r in x..(n : ℝ), G r) - ∫ r in Ioi x, T r := by
    rw [intervalIntegral.integral_sub (hGint 0 x le_rfl hx0.le) hTint']; ring
  rw [hsplit]
  -- (1) the main range
  have hmain : ‖∫ r in (0 : ℝ)..x, (G r - T r)‖ ≤
      x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * expInt 8 := by
    have hb : ∀ r ∈ Ioc (0 : ℝ) x, ‖G r - T r‖ ≤
        x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * Real.exp (-(r / 8)) := by
      intro r hr
      have hr0 : 0 ≤ r := hr.1.le
      have hrx : r ≤ x := hr.2
      have h1r : 0 < 1 + r := by linarith
      have hw : (1 + r) / n ≤ 1 / 2 := by
        rw [div_eq_mul_inv, hnx]
        calc (1 + r) * Real.exp (-x) ≤ (1 + x) * Real.exp (-x) := by gcongr
          _ ≤ 1 / 2 := hx2
      have hv : (Real.log (1 + r) + 7) / x ≤ 1 / 2 := by
        refine le_trans ?_ hx4
        gcongr
      have hδ : (‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n ≤ 1 := by
        rw [div_eq_mul_inv, hnx]
        calc (‖γ‖ + 2) * (2 * (1 + r) ^ 2) * Real.exp (-x) ≤
            (‖γ‖ + 2) * (2 * (1 + x) ^ 2) * Real.exp (-x) := by gcongr
          _ ≤ 1 := hx3
      have h := norm_edgeG_sub_edgeT_le hQd α γ M hD0 hD hn hr0 hx1 hw hv hδ
      have hGT : G r - T r = (edgeG α γ n Q r - edgeT α γ M n Q r) * Q := by
        simp only [hG, hT]; ring
      have hw1 : (1 + r) ^ |α.re| * (1 + r) ^ 2 * Real.exp (-(r / 4)) ≤
          C1 * Real.exp (-(r / 8)) := by
        have := hC1b r hr0
        rw [pow_zero, mul_one, Real.rpow_add h1r] at this
        calc (1 + r) ^ |α.re| * (1 + r) ^ 2 * Real.exp (-(r / 4)) ≤
            C1 * Real.exp (1 / 8 * r) * Real.exp (-(r / 4)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              rw [← Real.rpow_two]; exact this
          _ = C1 * Real.exp (-(r / 8)) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
      have hw2 : (1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ M * Real.exp (-(r / 4)) ≤
          C2 * Real.exp (-(r / 8)) := by
        calc (1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ M * Real.exp (-(r / 4)) ≤
            C2 * Real.exp (1 / 8 * r) * Real.exp (-(r / 4)) :=
              mul_le_mul_of_nonneg_right (hC2b r hr0) (Real.exp_pos _).le
          _ = C2 * Real.exp (-(r / 8)) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
      have hxM : 0 < x ^ M := by positivity
      rw [hGT, norm_mul]
      calc ‖edgeG α γ n Q r - edgeT α γ M n Q r‖ * ‖Q‖ ≤
            ‖edgeG α γ n Q r - edgeT α γ M n Q r‖ * 1 :=
            mul_le_mul_of_nonneg_left hQ1 (norm_nonneg _)
        _ ≤ x ^ γ.re * (hConst α * ((1 + r) ^ |α.re| * Real.exp (-(r / 4)))) *
              (bConst γ * (2 * ((‖γ‖ + 2) * (2 * (1 + r) ^ 2) / n)) +
                D * ((Real.log (1 + r) + 7) / x) ^ M) := by rw [mul_one]; exact h
        _ = x ^ γ.re * hConst α * (bConst γ * (4 * (‖γ‖ + 2)) * (n : ℝ)⁻¹ *
              ((1 + r) ^ |α.re| * (1 + r) ^ 2 * Real.exp (-(r / 4))) +
              D * (1 / x ^ M) *
              ((1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ M * Real.exp (-(r / 4)))) := by
            rw [div_pow]; field_simp; ring
        _ ≤ x ^ γ.re * hConst α * (bConst γ * (4 * (‖γ‖ + 2)) * (n : ℝ)⁻¹ *
              (C1 * Real.exp (-(r / 8))) + D * (1 / x ^ M) * (C2 * Real.exp (-(r / 8)))) := by
            have := bConst_nonneg γ
            have := (hConst_pos α).le
            gcongr
        _ ≤ x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * Real.exp (-(r / 8)) := by
            rw [hK1]
            have hb0 := bConst_nonneg γ
            have hc0 := (hConst_pos α).le
            have hxr := Real.rpow_nonneg hx0.le γ.re
            have he := (Real.exp_pos (-(r / 8))).le
            have hni : 0 ≤ (n : ℝ)⁻¹ := by positivity
            have hxi : 0 ≤ 1 / x ^ M := by positivity
            have hg2 : 0 ≤ bConst γ * (4 * (‖γ‖ + 2)) := by positivity
            nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hxr hc0) he)
                (mul_nonneg (mul_nonneg hg2 hC1.le) hxi),
              mul_nonneg (mul_nonneg (mul_nonneg hxr hc0) he)
                (mul_nonneg (mul_nonneg hD0 hC2.le) hni)]
    calc ‖∫ r in (0 : ℝ)..x, (G r - T r)‖ ≤
          ∫ r in (0 : ℝ)..x, x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * Real.exp (-(r / 8)) :=
          intervalIntegral.norm_integral_le_of_norm_le hx0.le (ae_of_all _ hb)
            (by apply Continuous.intervalIntegrable; fun_prop)
      _ = x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * ∫ r in (0 : ℝ)..x, Real.exp (-(r / 8)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * expInt 8 := by
          apply mul_le_mul_of_nonneg_left
            (intervalIntegral_exp_le_expInt (by norm_num) le_rfl hx0.le)
          have := Real.rpow_nonneg hx0.le γ.re
          positivity
  -- (2) the tail of `G`
  have htailG : ‖∫ r in x..(n : ℝ), G r‖ ≤
      A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) * expInt 32 := by
    have hb : ∀ r ∈ Ioc x (n : ℝ), ‖G r‖ ≤
        A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) *
          Real.exp (-(r / 32)) := by
      intro r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have h := norm_edgeG_le hQd α γ hn hr0 hr.2
      have h3 := hC3b r hr0
      rw [pow_zero, mul_one] at h3
      have hexp : Real.exp (1 / 16 * r) * Real.exp (-(r / 8)) ≤
          Real.exp (-(x / 32)) * Real.exp (-(r / 32)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; linarith [hr.1]
      simp only [hG]
      rw [norm_mul]
      have hL0 : 0 ≤ (2 * (x + 7)) ^ (2 * |γ.re|) := Real.rpow_nonneg (by linarith) _
      calc ‖edgeG α γ n Q r‖ * ‖Q‖ ≤ ‖edgeG α γ n Q r‖ * 1 :=
            mul_le_mul_of_nonneg_left hQ1 (norm_nonneg _)
        _ ≤ A * (2 * (x + 7)) ^ (2 * |γ.re|) * ((1 + r) ^ |α.re| * Real.exp (-(r / 8))) := by
            rw [mul_one]; refine h.trans (le_of_eq ?_); rw [hA]; ring
        _ ≤ A * (2 * (x + 7)) ^ (2 * |γ.re|) *
              (C3 * Real.exp (1 / 16 * r) * Real.exp (-(r / 8))) := by gcongr
        _ = A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) *
              (Real.exp (1 / 16 * r) * Real.exp (-(r / 8))) := by ring
        _ ≤ A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) *
              (Real.exp (-(x / 32)) * Real.exp (-(r / 32))) := by gcongr
        _ = _ := by ring
    calc ‖∫ r in x..(n : ℝ), G r‖ ≤ ∫ r in x..(n : ℝ), A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) *
          Real.exp (-(x / 32)) * Real.exp (-(r / 32)) :=
          intervalIntegral.norm_integral_le_of_norm_le hxn (ae_of_all _ hb)
            (by apply Continuous.intervalIntegrable; fun_prop)
      _ = A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) *
            ∫ r in x..(n : ℝ), Real.exp (-(r / 32)) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left
            (intervalIntegral_exp_le_expInt (by norm_num) hx0.le hxn)
          have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 * (x + 7) by linarith) (2 * |γ.re|)
          positivity
  -- (3) the tail of `T`
  have htailT : ‖∫ r in Ioi x, T r‖ ≤ x ^ γ.re * CT * Real.exp (-(x / 16)) * expInt 16 := by
    have hb : ∀ r ∈ Ioi x, ‖T r‖ ≤
        x ^ γ.re * CT * Real.exp (-(x / 16)) * Real.exp (-(r / 16)) := by
      intro r hr
      have hr0 : 0 ≤ r := by linarith [mem_Ioi.mp hr]
      simp only [hT, edgeT]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      have hsum : ‖∑ k ∈ Finset.range M, bcoef γ k / ((x : ℝ) : ℂ) ^ k * hInt α k (tE Q r)‖ ≤
          CT * Real.exp (-(r / 8)) := by
        refine (norm_sum_le _ _).trans ?_
        rw [hCT, Finset.sum_mul]
        apply Finset.sum_le_sum; intro k _
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have hxk : 1 ≤ x ^ k := one_le_pow₀ hx1
        have h1 := hCHb k Q hQd r hr0
        calc ‖bcoef γ k‖ / x ^ k * ‖hInt α k (tE Q r)‖ ≤ ‖bcoef γ k‖ / 1 *
              (CH k * Real.exp (-(r / 8))) := by
              gcongr
          _ = ‖bcoef γ k‖ * CH k * Real.exp (-(r / 8)) := by ring
      have hexp : Real.exp (-(r / 8)) ≤ Real.exp (-(x / 16)) * Real.exp (-(r / 16)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [mem_Ioi.mp hr]
      calc x ^ γ.re * ‖∑ k ∈ Finset.range M, bcoef γ k / ((x : ℝ) : ℂ) ^ k *
            hInt α k (tE Q r)‖ * ‖Q‖ ≤ x ^ γ.re * (CT * Real.exp (-(r / 8))) * 1 := by
            gcongr
        _ ≤ x ^ γ.re * (CT * (Real.exp (-(x / 16)) * Real.exp (-(r / 16)))) * 1 := by gcongr
        _ = _ := by ring
    have hint : IntegrableOn (fun r => x ^ γ.re * CT * Real.exp (-(x / 16)) *
        Real.exp (-(r / 16))) (Ioi x) :=
      ((integrableOn_exp_neg_div' (c := 16) (by norm_num)).mono_set
        (Ioi_subset_Ioi hx0.le)).const_mul _
    calc ‖∫ r in Ioi x, T r‖ ≤ ∫ r in Ioi x, x ^ γ.re * CT * Real.exp (-(x / 16)) *
          Real.exp (-(r / 16)) :=
          norm_integral_le_of_norm_le hint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hb))
      _ = x ^ γ.re * CT * Real.exp (-(x / 16)) * ∫ r in Ioi x, Real.exp (-(r / 16)) :=
          integral_const_mul _ _
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (setIntegral_exp_le_expInt (by norm_num) hx0.le)
          have := Real.rpow_nonneg hx0.le γ.re
          positivity
  -- (4) collecting
  have hxM : x ^ γ.re * (1 / x ^ M) = x ^ (γ.re - M) := by
    rw [Real.rpow_sub hx0, Real.rpow_natCast]; ring
  have hi : x ^ γ.re * (n : ℝ)⁻¹ ≤ x ^ (γ.re - M) := by
    rw [hnx]; exact rpow_mul_le_rpow_sub M hx1 (Real.exp_pos _).le hx5
  have hii : (2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) ≤
      14 ^ (2 * |γ.re|) * x ^ (γ.re - M) := by
    have h1 : (2 * (x + 7)) ^ (2 * |γ.re|) ≤ 14 ^ (2 * |γ.re|) * (1 + x) ^ (2 * |γ.re|) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have h2 : Real.exp (-(x / 32)) = Real.exp (-(1 / 32 * x)) := by ring_nf
    calc (2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) ≤
        14 ^ (2 * |γ.re|) * (1 + x) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) := by gcongr
      _ = 14 ^ (2 * |γ.re|) * ((1 + x) ^ (2 * |γ.re|) * Real.exp (-(1 / 32 * x))) := by
          rw [h2]; ring
      _ ≤ 14 ^ (2 * |γ.re|) * x ^ (γ.re - M) := by gcongr
  have hiii : x ^ γ.re * Real.exp (-(x / 16)) ≤ x ^ (γ.re - M) := by
    have h2 : Real.exp (-(x / 16)) = Real.exp (-(1 / 16 * x)) := by ring_nf
    rw [h2]; exact rpow_mul_le_rpow_sub M hx1 (Real.exp_pos _).le hx7
  have hE8 := expInt_nonneg 8
  have hE16 := expInt_nonneg 16
  have hE32 := expInt_nonneg 32
  calc ‖(∫ r in (0 : ℝ)..x, (G r - T r)) + (∫ r in x..(n : ℝ), G r) - ∫ r in Ioi x, T r‖
      ≤ ‖∫ r in (0 : ℝ)..x, (G r - T r)‖ + ‖∫ r in x..(n : ℝ), G r‖ +
          ‖∫ r in Ioi x, T r‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ ≤ x ^ γ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * expInt 8 +
          A * C3 * (2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32)) * expInt 32 +
          x ^ γ.re * CT * Real.exp (-(x / 16)) * expInt 16 := by gcongr
    _ = K1 * expInt 8 * (x ^ γ.re * (n : ℝ)⁻¹ + x ^ γ.re * (1 / x ^ M)) +
          A * C3 * expInt 32 * ((2 * (x + 7)) ^ (2 * |γ.re|) * Real.exp (-(x / 32))) +
          CT * expInt 16 * (x ^ γ.re * Real.exp (-(x / 16))) := by ring
    _ ≤ K1 * expInt 8 * (x ^ (γ.re - M) + x ^ (γ.re - M)) +
          A * C3 * expInt 32 * (14 ^ (2 * |γ.re|) * x ^ (γ.re - M)) +
          CT * expInt 16 * x ^ (γ.re - M) := by
        rw [hxM]; gcongr
    _ = _ := by ring

end SingularityAnalysis
