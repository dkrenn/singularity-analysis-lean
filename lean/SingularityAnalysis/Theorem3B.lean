module

public import SingularityAnalysis.Theorem3BTail

/-!
# Theorem 3B

`[zⁿ] (1-z)^α (L/z)^γ ((1/z) log(L/z))^δ`, `L = log(1/(1-z))`, equals
`n^{-α-1} (log n)^γ (log log n)^δ (∑_{k<M} G_k(α) E_k(log log n)/(log n log log n)^k
  + O(log^{-M} n))`
for **all** complex `α, γ, δ` (with the sign correction `+` in the generating function of
the `E_k`, see `README.md`).
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Generalities -/

lemma segInt_eq_integral_general {Q : ℂ} (f : ℂ → ℂ) (α : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (α + 1) * segInt (fun z => f z / z ^ (n + 1)) (apex n) ((apex n : ℂ) + Q) =
      ∫ r in (0 : ℝ)..n, (n : ℂ) ^ α * (f (ez Q n r) / ez Q n r ^ (n + 1)) * Q := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  set F : ℂ → ℂ := fun z => f z / z ^ (n + 1) with hF
  unfold segInt
  simp only [add_sub_cancel_left]
  have h1 : ∫ r in (0 : ℝ)..n, (n : ℂ) ^ α * (f (ez Q n r) / ez Q n r ^ (n + 1)) * Q =
      (n : ℂ) ^ α * ∫ r in (0 : ℝ)..n, F ((apex n : ℂ) + ((r / n : ℝ) : ℂ) * Q) * Q := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [hF, ez_eq_apex Q hn r]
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

lemma edgeG3B_eq_general (α γ δ : ℂ) (n : ℕ) (Q : ℂ) (r : ℝ) :
    edgeG3B α γ δ n Q r = (n : ℂ) ^ α * (f3B α γ δ (ez Q n r) / ez Q n r ^ (n + 1)) := by
  unfold edgeG3B edgeG f3B; ring

lemma eventually_log_add_seven_div_le_quarter :
    ∀ᶠ x : ℝ in atTop, (Real.log (1 + x) + 7) / x ≤ 1 / 4 := by
  filter_upwards [eventually_ge_atTop (300 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (1 + x) ≤ (1 + x) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : (1 + x) ^ (1 / 2 : ℝ) ≤ x / 16 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [div_le_iff₀ hx0]
  linarith

lemma rpow_sub_abs_le {x μ a d : ℝ} (hμ : 1 ≤ μ) (hμx : μ ≤ x) :
    x ^ (a - |d|) ≤ x ^ a * μ ^ d := by
  have hx0 : 0 < x := by linarith
  have hμ0 : 0 < μ := by linarith
  rw [sub_eq_add_neg, Real.rpow_add hx0]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0.le _)
  calc x ^ (-|d|) ≤ μ ^ (-|d|) := Real.rpow_le_rpow_of_nonpos hμ0 hμx (by simp)
    _ ≤ μ ^ d := Real.rpow_le_rpow_of_exponent_le hμ (by linarith [neg_abs_le d])

/-! ### The comparison integrand -/

lemma integrableOn_edgeT3B {Q : ℂ} (hQd : IsDir Q) (α γ δ : ℂ) (M n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun r => edgeT3B α γ δ M n Q r * Q) (Ioi a) := by
  have h : IntegrableOn (fun r => ((Real.log n : ℝ) : ℂ) ^ γ *
      ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
      ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k / ((Real.log n : ℝ) : ℂ) ^ k *
        (hInt α k (tE Q r) * Q)) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ (fun k _ => ?_)
    exact (integrableOn_hInt hQd α k Q).const_mul _
  refine (h.mono_set (Ioi_subset_Ioi ha)).congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [edgeT3B, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

lemma integral_edgeT3B {Q : ℂ} (hQd : IsDir Q) (α γ δ : ℂ) (M n : ℕ) :
    ∫ r in Ioi (0 : ℝ), edgeT3B α γ δ M n Q r * Q =
      ((Real.log n : ℝ) : ℂ) ^ γ * ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k / ((Real.log n : ℝ) : ℂ) ^ k *
          edgeHankel Q α k := by
  have he : (fun r => edgeT3B α γ δ M n Q r * Q) = fun r => ((Real.log n : ℝ) : ℂ) ^ γ *
      ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
      ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k / ((Real.log n : ℝ) : ℂ) ^ k *
        (hInt α k (tE Q r) * Q) := by
    funext r
    simp only [edgeT3B, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [he, integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul]; rfl
  · intro k _
    exact (integrableOn_hInt hQd α k Q).const_mul _

/-! ### The edge estimate for Theorem 3B -/

set_option maxHeartbeats 8000000 in
theorem edge_estimate3B {Q : ℂ} (hQd : IsDir Q) (α γ δ : ℂ) (M : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (α + 1) *
          segInt (fun z => f3B α γ δ z / z ^ (n + 1)) (apex n) ((apex n : ℂ) + Q) -
        ((Real.log n : ℝ) : ℂ) ^ γ * ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
          ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k /
            ((Real.log n : ℝ) : ℂ) ^ k * edgeHankel Q α k‖ ≤
        K * (Real.log n ^ (γ.re - M) * Real.log (Real.log n) ^ δ.re) := by
  -- constants
  obtain ⟨C1, hC1, hC1b⟩ := weight_le_exp (|α.re| + 2) (by positivity) 0 (ε := 1 / 8)
    (by norm_num)
  obtain ⟨C2, hC2, hC2b⟩ := weight_le_exp |α.re| (abs_nonneg _) M (ε := 1 / 8) (by norm_num)
  obtain ⟨C3, hC3, hC3b⟩ := weight_le_exp |α.re| (abs_nonneg _) 0 (ε := 1 / 16) (by norm_num)
  obtain ⟨m, hm0, hm⟩ := exists_logLogFactor_lower
  choose CH hCH hCHb using fun k => exists_hInt_bound α k
  set bB := bConst γ * bConst δ with hbB
  have hbB0 : 0 ≤ bB := mul_nonneg (bConst_nonneg γ) (bConst_nonneg δ)
  set CT := ∑ k ∈ Finset.range M, 3 * bB * 2 ^ k * CH k with hCT
  have hCT0 : 0 ≤ CT := Finset.sum_nonneg fun k _ => by have := hCH k; positivity
  set K1 := hConst α * (bB * (4 * (‖γ + δ‖ + 2) + 4 * ‖δ‖) * C1 + 2 * bB * 2 ^ M * C2) with hK1
  have hK10 : 0 ≤ K1 := by have := hConst_pos α; positivity
  set q := 2 * |γ.re| + 2 * |δ.re| with hq
  set A3 := Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 *
    (Real.exp (π * |γ.im|) * 12 ^ |γ.re|) * Real.exp (π * |δ.im|) * (m⁻¹) ^ |δ.re| with hA3
  have hA30 : 0 ≤ A3 := by rw [hA3]; positivity
  set Cb := A3 * 36 ^ q * C3 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have hQ1 : ‖Q‖ ≤ 1 := hQd.norm_le.trans (by norm_num)
  refine ⟨K1 * expInt 8 * 2 + Cb * expInt 32 + CT * expInt 16, ?_⟩
  -- eventual conditions in `x = log n`
  have ev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ (1 + x) * Real.exp (-x) ≤ 1 / 4 ∧
      (‖γ + δ‖ + 2) * (2 * (1 + x) ^ 2) * Real.exp (-x) ≤ 1 ∧
      2 * ‖δ‖ * ((1 + x) * Real.exp (-x)) ≤ 1 ∧
      (Real.log (1 + x) + 7) / x ≤ 1 / 4 ∧ (1 + x) ^ (M : ℝ) * Real.exp (-x) ≤ 1 ∧
      (1 + x) ^ q * Real.exp (-(1 / 32 * x)) ≤ x ^ (γ.re - M - |δ.re|) ∧
      (1 + x) ^ (M : ℝ) * Real.exp (-(1 / 16 * x)) ≤ 1 ∧ 4 ≤ Real.log x := by
    have e2 := eventually_rpow_mul_exp_le 1 zero_le_one one_pos (ε := 1 / 4) (by norm_num)
    have e3 := eventually_rpow_mul_exp_le 2 zero_le_two one_pos
      (ε := 1 / ((‖γ + δ‖ + 2) * 2)) (by positivity)
    have e3b := eventually_rpow_mul_exp_le 1 zero_le_one one_pos
      (ε := 1 / (2 * ‖δ‖ + 1)) (by positivity)
    have e5 := eventually_rpow_mul_exp_le (M : ℝ) (Nat.cast_nonneg M) one_pos one_pos
    have e6 := eventually_rpow_exp_le_rpow q (γ.re - M - |δ.re|) (by positivity)
      (c := 1 / 32) (by norm_num)
    have e7 := eventually_rpow_mul_exp_le (M : ℝ) (Nat.cast_nonneg M) (c := 1 / 16)
      (by norm_num) one_pos
    have e8 := Real.tendsto_log_atTop.eventually_ge_atTop 4
    filter_upwards [eventually_ge_atTop 1, e2, e3, e3b, eventually_log_add_seven_div_le_quarter,
      e5, e6, e7, e8] with x h1 h2 h3 h3b h4 h5 h6 h7 h8
    refine ⟨h1, by simpa using h2, ?_, ?_, h4, by simpa using h5, h6, h7, h8⟩
    · have hpos : 0 < (‖γ + δ‖ + 2) * 2 := by positivity
      rw [Real.rpow_two, one_mul, le_div_iff₀ hpos] at h3
      nlinarith
    · rw [Real.rpow_one, one_mul, le_div_iff₀ (by positivity)] at h3b
      have : 0 ≤ (1 + x) * Real.exp (-x) := by
        have := Real.exp_pos (-x); nlinarith
      nlinarith [norm_nonneg δ]
  filter_upwards [tendsto_log_natCast.eventually ev, eventually_ge_atTop 2] with n hev hn
  obtain ⟨hx1, hx2, hx3, hx3b, hx4, hx5, hx6, hx7, hx8⟩ := hev
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := Real.log n with hx
  set μ := Real.log x with hμ
  have hx0 : 0 < x := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hμx : μ ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hnx : (n : ℝ)⁻¹ = Real.exp (-x) := by rw [hx, Real.exp_neg, Real.exp_log hn0]
  have hxn : x ≤ n := by have := Real.log_le_sub_one_of_pos hn0; linarith
  have hxr := Real.rpow_nonneg hx0.le γ.re
  have hμr := Real.rpow_nonneg hμ0.le δ.re
  set G : ℝ → ℂ := fun r => edgeG3B α γ δ n Q r * Q with hG
  set T : ℝ → ℂ := fun r => edgeT3B α γ δ M n Q r * Q with hT
  have hGcont : ContinuousOn G (Icc 0 n) := by
    have hez : Continuous (fun r : ℝ => ez Q n r) := by unfold ez tE; fun_prop
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have hmem := ez_mem_slitRegion hQd hn1 (r := r) hr.1
    have h1 : ContinuousAt (fun r => f3B α γ δ (ez Q n r)) r :=
      ContinuousAt.comp (g := f3B α γ δ) (f := fun r => ez Q n r)
        ((differentiableOn_f3B α γ δ _ hmem).differentiableAt
          (isOpen_slitRegion.mem_nhds hmem)).continuousAt hez.continuousAt
    have h2 : ContinuousAt (fun r => ez Q n r ^ (n + 1)) r := (hez.pow _).continuousAt
    have hne : ez Q n r ^ (n + 1) ≠ 0 := pow_ne_zero _ (ez_ne_zero hQd hn hr.1)
    simp only [hG, edgeG3B_eq_general]
    exact ((continuousAt_const.mul (h1.div h2 hne))).mul continuousAt_const
  rw [segInt_eq_integral_general (f3B α γ δ) α hn1, ← integral_edgeT3B hQd α γ δ M n]
  have hGeq : (fun r => (n : ℂ) ^ α * (f3B α γ δ (ez Q n r) / ez Q n r ^ (n + 1)) * Q) = G := by
    funext r; simp only [hG, edgeG3B_eq_general]
  rw [hGeq]
  -- (1) main range
  have hmain : ∀ r ∈ Ioc (0 : ℝ) x, ‖G r - T r‖ ≤
      x ^ γ.re * μ ^ δ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * Real.exp (-(r / 8)) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have h1r : 0 < 1 + r := by linarith
    have hnr : (1 + r) / n ≤ (1 + x) * Real.exp (-x) := by
      rw [div_eq_mul_inv, hnx]; gcongr; exact hr.2
    have hw : (1 + r) / n ≤ 1 / 4 := hnr.trans hx2
    have hv : (Real.log (1 + r) + 7) / x ≤ 1 / 4 := le_trans (by gcongr; exact hr.2) hx4
    have hε : (‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n ≤ 1 := by
      rw [div_eq_mul_inv, hnx]
      calc (‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) * Real.exp (-x) ≤
          (‖γ + δ‖ + 2) * (2 * (1 + x) ^ 2) * Real.exp (-x) := by gcongr; exact hr.2
        _ ≤ 1 := hx3
    have hδl : 2 * ‖δ‖ * ((1 + r) / n) ≤ 1 :=
      le_trans (by gcongr) hx3b
    have h := norm_edgeG3B_sub_le hQd α γ δ M hn hr0 hx1 (by rw [← hμ]; linarith) hw hv hε hδl
    have hw1 : (1 + r) ^ |α.re| * (1 + r) ^ 2 * Real.exp (-(r / 4)) ≤
        C1 * Real.exp (-(r / 8)) := by
      have := hC1b r hr0
      rw [pow_zero, mul_one, Real.rpow_add h1r] at this
      calc (1 + r) ^ |α.re| * (1 + r) ^ 2 * Real.exp (-(r / 4)) ≤
          C1 * Real.exp (1 / 8 * r) * Real.exp (-(r / 4)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [← Real.rpow_two]; exact this
        _ = C1 * Real.exp (-(r / 8)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hw2 : (1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ M * Real.exp (-(r / 4)) ≤
        C2 * Real.exp (-(r / 8)) := by
      calc (1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ M * Real.exp (-(r / 4)) ≤
          C2 * Real.exp (1 / 8 * r) * Real.exp (-(r / 4)) :=
            mul_le_mul_of_nonneg_right (hC2b r hr0) (Real.exp_pos _).le
        _ = C2 * Real.exp (-(r / 8)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hlin : (1 + r) / n ≤ (1 + r) ^ 2 / n := by
      gcongr; nlinarith
    have hGT : G r - T r = (edgeG3B α γ δ n Q r - edgeT3B α γ δ M n Q r) * Q := by
      simp only [hG, hT]; ring
    have hxM : 0 < x ^ M := by positivity
    rw [hGT, norm_mul]
    have hc0 := (hConst_pos α).le
    have he := (Real.exp_pos (-(r / 8))).le
    have hni : 0 ≤ (n : ℝ)⁻¹ := by positivity
    have hxi : 0 ≤ 1 / x ^ M := by positivity
    calc ‖edgeG3B α γ δ n Q r - edgeT3B α γ δ M n Q r‖ * ‖Q‖ ≤
          ‖edgeG3B α γ δ n Q r - edgeT3B α γ δ M n Q r‖ * 1 :=
          mul_le_mul_of_nonneg_left hQ1 (norm_nonneg _)
      _ ≤ x ^ γ.re * μ ^ δ.re * (hConst α * ((1 + r) ^ |α.re| * Real.exp (-(r / 4)))) *
            (bB * (2 * ((‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n) + 4 * ‖δ‖ * ((1 + r) / n)) +
              2 * bB * 2 ^ M * ((Real.log (1 + r) + 7) / x) ^ M) := by rw [mul_one]; exact h
      _ ≤ x ^ γ.re * μ ^ δ.re * (hConst α * ((1 + r) ^ |α.re| * Real.exp (-(r / 4)))) *
            (bB * (4 * (‖γ + δ‖ + 2) + 4 * ‖δ‖) * ((1 + r) ^ 2 * (n : ℝ)⁻¹) +
              2 * bB * 2 ^ M * ((Real.log (1 + r) + 7) ^ M * (1 / x ^ M))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_pow]
          have e1 : bB * (2 * ((‖γ + δ‖ + 2) * (2 * (1 + r) ^ 2) / n)) =
              bB * (4 * (‖γ + δ‖ + 2)) * ((1 + r) ^ 2 * (n : ℝ)⁻¹) := by
            rw [div_eq_mul_inv]; ring
          have e2 : bB * (4 * ‖δ‖ * ((1 + r) / n)) ≤ bB * (4 * ‖δ‖) * ((1 + r) ^ 2 * (n : ℝ)⁻¹) := by
            have hh : 4 * ‖δ‖ * ((1 + r) / n) ≤ 4 * ‖δ‖ * ((1 + r) ^ 2 * (n : ℝ)⁻¹) := by
              rw [← div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hlin (by positivity)
            calc bB * (4 * ‖δ‖ * ((1 + r) / n)) ≤ bB * (4 * ‖δ‖ * ((1 + r) ^ 2 * (n : ℝ)⁻¹)) :=
                  mul_le_mul_of_nonneg_left hh hbB0
              _ = bB * (4 * ‖δ‖) * ((1 + r) ^ 2 * (n : ℝ)⁻¹) := by ring
          have e3 : (Real.log (1 + r) + 7) ^ M / x ^ M = (Real.log (1 + r) + 7) ^ M * (1 / x ^ M) := by
            ring
          rw [e3]
          nlinarith [e1, e2]
      _ = x ^ γ.re * μ ^ δ.re * hConst α * (bB * (4 * (‖γ + δ‖ + 2) + 4 * ‖δ‖) * (n : ℝ)⁻¹ *
            ((1 + r) ^ |α.re| * (1 + r) ^ 2 * Real.exp (-(r / 4))) +
            2 * bB * 2 ^ M * (1 / x ^ M) *
            ((1 + r) ^ |α.re| * (Real.log (1 + r) + 7) ^ M * Real.exp (-(r / 4)))) := by ring
      _ ≤ x ^ γ.re * μ ^ δ.re * hConst α * (bB * (4 * (‖γ + δ‖ + 2) + 4 * ‖δ‖) * (n : ℝ)⁻¹ *
            (C1 * Real.exp (-(r / 8))) +
            2 * bB * 2 ^ M * (1 / x ^ M) * (C2 * Real.exp (-(r / 8)))) := by gcongr
      _ ≤ x ^ γ.re * μ ^ δ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * Real.exp (-(r / 8)) := by
          rw [hK1]
          have hg2 : 0 ≤ bB * (4 * (‖γ + δ‖ + 2) + 4 * ‖δ‖) := by positivity
          have hg3 : 0 ≤ 2 * bB * 2 ^ M := by positivity
          have hxμ : 0 ≤ x ^ γ.re * μ ^ δ.re := mul_nonneg hxr hμr
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hxμ hc0) he)
              (mul_nonneg (mul_nonneg hg2 hC1.le) hxi),
            mul_nonneg (mul_nonneg (mul_nonneg hxμ hc0) he)
              (mul_nonneg (mul_nonneg hg3 hC2.le) hni)]
  -- (2) tail of `G`
  have htailG : ∀ r ∈ Ioc x (n : ℝ), ‖G r‖ ≤ Cb * (1 + x) ^ q * Real.exp (-(r / 16)) := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have h1 := norm_edgeG_le hQd α γ hn hr0 hr.2
    have hlo := hm Q hQd n hn r hr0 hr.2
    have hhi := norm_logLogFactor_ez_le hQd hn hr0 hr.2
    set X := 4 * (x + 9) with hX
    have hX1 : 1 ≤ X := by rw [hX]; linarith
    have hm5 : m ≤ X := by
      have : m ≤ ‖logLogFactor (ez Q n r)‖ := hlo
      linarith
    have hll : ‖logLogFactor (ez Q n r) ^ δ‖ ≤
        Real.exp (π * |δ.im|) * ((m⁻¹) ^ |δ.re| * X ^ (2 * |δ.re|)) := by
      refine (norm_cpow_le_exp _ _).trans ?_
      have hb := rpow_le_of_between (p := δ.re) hX1 (c := m / X) (by positivity)
        (by rw [div_le_one (by linarith)]; exact hm5)
        (by rw [div_mul_cancel₀ _ (by linarith)]; exact hlo) hhi
      rw [inv_div, Real.div_rpow (by linarith) hm0.le] at hb
      have h2 : X ^ (2 * |δ.re|) = X ^ |δ.re| * X ^ |δ.re| := by
        rw [two_mul, Real.rpow_add (by linarith)]
      have h3 : X ^ |δ.re| / m ^ |δ.re| = (m⁻¹) ^ |δ.re| * X ^ |δ.re| := by
        rw [Real.inv_rpow hm0.le]; ring
      rw [h3] at hb
      calc ‖logLogFactor (ez Q n r)‖ ^ δ.re * Real.exp (π * |δ.im|) ≤
          ((m⁻¹) ^ |δ.re| * X ^ |δ.re| * X ^ |δ.re|) * Real.exp (π * |δ.im|) :=
            mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = _ := by rw [h2]; ring
    have hpoly1 : (2 * (x + 7)) ^ (2 * |γ.re|) ≤ 36 ^ (2 * |γ.re|) * (1 + x) ^ (2 * |γ.re|) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hpoly2 : X ^ (2 * |δ.re|) ≤ 36 ^ (2 * |δ.re|) * (1 + x) ^ (2 * |δ.re|) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith), hX]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hpoly : (2 * (x + 7)) ^ (2 * |γ.re|) * X ^ (2 * |δ.re|) ≤ 36 ^ q * (1 + x) ^ q := by
      rw [hq, Real.rpow_add (by norm_num), Real.rpow_add (by linarith)]
      calc (2 * (x + 7)) ^ (2 * |γ.re|) * X ^ (2 * |δ.re|) ≤
          (36 ^ (2 * |γ.re|) * (1 + x) ^ (2 * |γ.re|)) *
            (36 ^ (2 * |δ.re|) * (1 + x) ^ (2 * |δ.re|)) :=
            mul_le_mul hpoly1 hpoly2 (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = _ := by ring
    have hw3 := hC3b r hr0
    rw [pow_zero, mul_one] at hw3
    have hwe : (1 + r) ^ |α.re| * Real.exp (-(r / 8)) ≤ C3 * Real.exp (-(r / 16)) := by
      calc (1 + r) ^ |α.re| * Real.exp (-(r / 8)) ≤ C3 * Real.exp (1 / 16 * r) *
          Real.exp (-(r / 8)) := mul_le_mul_of_nonneg_right hw3 (Real.exp_pos _).le
        _ = C3 * Real.exp (-(r / 16)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    simp only [hG, edgeG3B]
    rw [norm_mul, norm_mul]
    have hE := norm_nonneg (edgeG α γ n Q r)
    calc ‖edgeG α γ n Q r‖ * ‖logLogFactor (ez Q n r) ^ δ‖ * ‖Q‖ ≤
        (Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 *
          (Real.exp (π * |γ.im|) * 12 ^ |γ.re| * (2 * (Real.log n + 7)) ^ (2 * |γ.re|)) *
          ((1 + r) ^ |α.re| * Real.exp (-(r / 8)))) *
        (Real.exp (π * |δ.im|) * ((m⁻¹) ^ |δ.re| * X ^ (2 * |δ.re|))) * 1 := by
          gcongr
      _ = A3 * ((2 * (x + 7)) ^ (2 * |γ.re|) * X ^ (2 * |δ.re|)) *
          ((1 + r) ^ |α.re| * Real.exp (-(r / 8))) := by rw [hA3]; ring
      _ ≤ A3 * (36 ^ q * (1 + x) ^ q) * (C3 * Real.exp (-(r / 16))) := by gcongr
      _ = Cb * (1 + x) ^ q * Real.exp (-(r / 16)) := by rw [hCb]; ring
  -- (3) tail of `T`
  have htailT : ∀ r ∈ Ioi x, ‖T r‖ ≤ x ^ γ.re * μ ^ δ.re * CT * Real.exp (-(r / 8)) := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [mem_Ioi.mp hr]
    simp only [hT, edgeT3B]
    rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0,
      norm_cpow_eq_rpow_re_of_pos hμ0]
    have hsum : ‖∑ k ∈ Finset.range M, c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k *
        hInt α k (tE Q r)‖ ≤ CT * Real.exp (-(r / 8)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [hCT, Finset.sum_mul]
      apply Finset.sum_le_sum; intro k _
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      have hxk : 1 ≤ x ^ k := one_le_pow₀ hx1
      have hc := norm_c3B_le γ δ (show 4 ≤ μ by linarith) k
      have h1 := hCHb k Q hQd r hr0
      calc ‖c3B γ δ μ k‖ / x ^ k * ‖hInt α k (tE Q r)‖ ≤
            (3 * bB * 2 ^ k) / 1 * (CH k * Real.exp (-(r / 8))) := by
            gcongr
        _ = 3 * bB * 2 ^ k * CH k * Real.exp (-(r / 8)) := by ring
    calc x ^ γ.re * μ ^ δ.re * ‖∑ k ∈ Finset.range M, c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k *
          hInt α k (tE Q r)‖ * ‖Q‖ ≤ x ^ γ.re * μ ^ δ.re * (CT * Real.exp (-(r / 8))) * 1 := by
          gcongr
      _ = _ := by ring
  -- (4) combine
  have hb := norm_integral_sub_integral_le hx0 hxn hGcont
    ((integrableOn_edgeT3B hQd α γ δ M n 0 le_rfl))
    (by positivity) (by positivity) (by positivity) hmain htailG htailT
  refine hb.trans ?_
  have hxM : x ^ γ.re * (1 / x ^ M) = x ^ (γ.re - M) := by
    rw [Real.rpow_sub hx0, Real.rpow_natCast]; ring
  have hi : x ^ γ.re * (n : ℝ)⁻¹ ≤ x ^ (γ.re - M) := by
    rw [hnx]; exact rpow_mul_le_rpow_sub M hx1 (Real.exp_pos _).le hx5
  have hii : (1 + x) ^ q * Real.exp (-(x / 32)) ≤ x ^ (γ.re - M) * μ ^ δ.re := by
    have h2 : Real.exp (-(x / 32)) = Real.exp (-(1 / 32 * x)) := by ring_nf
    rw [h2]
    refine hx6.trans ?_
    rw [show γ.re - M - |δ.re| = (γ.re - M) - |δ.re| by ring]
    exact rpow_sub_abs_le hμ1 hμx
  have hiii : x ^ γ.re * Real.exp (-(x / 16)) ≤ x ^ (γ.re - M) := by
    have h2 : Real.exp (-(x / 16)) = Real.exp (-(1 / 16 * x)) := by ring_nf
    rw [h2]; exact rpow_mul_le_rpow_sub M hx1 (Real.exp_pos _).le hx7
  have hE8 := expInt_nonneg 8
  have hE16 := expInt_nonneg 16
  have hE32 := expInt_nonneg 32
  calc x ^ γ.re * μ ^ δ.re * K1 * ((n : ℝ)⁻¹ + 1 / x ^ M) * expInt 8 +
        Cb * (1 + x) ^ q * Real.exp (-(x / 32)) * expInt 32 +
        x ^ γ.re * μ ^ δ.re * CT * Real.exp (-(x / 16)) * expInt 16
      = K1 * expInt 8 * μ ^ δ.re * (x ^ γ.re * (n : ℝ)⁻¹ + x ^ γ.re * (1 / x ^ M)) +
          Cb * expInt 32 * ((1 + x) ^ q * Real.exp (-(x / 32))) +
          CT * expInt 16 * μ ^ δ.re * (x ^ γ.re * Real.exp (-(x / 16))) := by ring
    _ ≤ K1 * expInt 8 * μ ^ δ.re * (x ^ (γ.re - M) + x ^ (γ.re - M)) +
          Cb * expInt 32 * (x ^ (γ.re - M) * μ ^ δ.re) +
          CT * expInt 16 * μ ^ δ.re * x ^ (γ.re - M) := by
        rw [hxM]; gcongr
    _ = _ := by ring

/-! ### The raw expansion and Theorem 3B -/

lemma coeff_f3B_eq (α γ δ : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    deltaContourInt (fun z => f3B α γ δ z / z ^ (n + 1)) (apex n) (cornerP n) =
      2 * π * I * coeff (f3B α γ δ) n :=
  coeff_eq_deltaContourInt isOpen_slitRegion starConvex_slitRegion zero_mem_slitRegion
    (differentiableOn_f3B α γ δ) (apex_pos hn) (by simp; linarith [apex_pos hn])
    (by simp) (deltaContour_cornerP_subset hn) n

theorem raw_theorem3B (α γ δ : ℂ) (M : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (α + 1) * coeff (f3B α γ δ) n -
        ((Real.log n : ℝ) : ℂ) ^ γ * ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
          ∑ k ∈ Finset.range M, c3B γ δ (Real.log (Real.log n)) k /
            ((Real.log n : ℝ) : ℂ) ^ k * hankel α k‖ ≤
        K * (Real.log n ^ (γ.re - M) * Real.log (Real.log n) ^ δ.re) := by
  obtain ⟨K1, hK1⟩ := edge_estimate3B isDir_hQ α γ δ M
  obtain ⟨K2, hK2⟩ := edge_estimate3B isDir_conj_hQ α γ δ M
  obtain ⟨B, hB0, hB⟩ := exists_f3B_arc_bound α γ δ
  set k0 := ⌈|α.re|⌉₊ + 2 with hk0
  have harc_t : Tendsto (fun n : ℕ => (n : ℝ) ^ k0 * (8 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k0 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hev := eventually_rpow_exp_le_rpow 0 (γ.re - M - |δ.re|) le_rfl one_pos
  refine ⟨(K1 + K2) / (2 * π) + 2 * π * B / (2 * π), ?_⟩
  filter_upwards [hK1, hK2, eventually_ge_atTop 8, harc_t.eventually (ge_mem_nhds one_pos),
    tendsto_log_natCast.eventually hev,
    tendsto_log_natCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)]
    with n h1 h2 hn8 hpow hlog hlogl
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set x := Real.log n with hx
  set μ := Real.log x with hμ
  have hx0 : 0 < x := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hμx : μ ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hpi : 0 < 2 * π := by positivity
  have hcauchy := coeff_f3B_eq α γ δ hn2
  have harc := norm_arc_f3B_le α γ δ hB0 hB hn8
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
  have hninv : (n : ℝ)⁻¹ ≤ x ^ (γ.re - M) * μ ^ δ.re := by
    have h := hlog
    rw [Real.rpow_zero, one_mul, one_mul, Real.exp_neg, hx, Real.exp_log hn0] at h
    exact h.trans (rpow_sub_abs_le hlogl hμx)
  have hdecomp : (n : ℂ) ^ (α + 1) * coeff (f3B α γ δ) n -
      ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ *
        ∑ k ∈ Finset.range M, c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k * hankel α k =
      (2 * π * I)⁻¹ *
        (((n : ℂ) ^ (α + 1) * segInt (fun z => f3B α γ δ z / z ^ (n + 1)) (apex n)
            ((apex n : ℂ) + hQ) -
          ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ * ∑ k ∈ Finset.range M,
            c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k * edgeHankel hQ α k) -
         ((n : ℂ) ^ (α + 1) * segInt (fun z => f3B α γ δ z / z ^ (n + 1)) (apex n)
            ((apex n : ℂ) + conj hQ) -
          ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ * ∑ k ∈ Finset.range M,
            c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k * edgeHankel (conj hQ) α k) +
         (n : ℂ) ^ (α + 1) * arcInt (fun z => f3B α γ δ z / z ^ (n + 1)) ‖cornerP n‖
            (arg (cornerP n)) (2 * π - arg (cornerP n))) := by
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have hc : coeff (f3B α γ δ) n = (2 * π * I)⁻¹ *
        deltaContourInt (fun z => f3B α γ δ z / z ^ (n + 1)) (apex n) (cornerP n) := by
      rw [hcauchy]; field_simp
    rw [hc]
    unfold deltaContourInt hankel
    rw [conj_cornerP]
    unfold cornerP
    simp only [Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range M, ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ *
        (c3B γ δ μ i / ((x : ℝ) : ℂ) ^ i *
        ((2 * π * I)⁻¹ * (edgeHankel hQ α i - edgeHankel (conj hQ) α i))) =
        (2 * π * I)⁻¹ * (∑ i ∈ Finset.range M, ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ *
          (c3B γ δ μ i / ((x : ℝ) : ℂ) ^ i * edgeHankel hQ α i) - ∑ i ∈ Finset.range M,
          ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ *
            (c3B γ δ μ i / ((x : ℝ) : ℂ) ^ i * edgeHankel (conj hQ) α i)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hs]
    ring
  rw [hdecomp, norm_mul, norm_inv]
  have h2piN : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2piN]
  set W := x ^ (γ.re - M) * μ ^ δ.re with hW
  have harc' : ‖(n : ℂ) ^ (α + 1) * arcInt (fun z => f3B α γ δ z / z ^ (n + 1)) ‖cornerP n‖
      (arg (cornerP n)) (2 * π - arg (cornerP n))‖ ≤ 2 * π * B * W := by
    rw [norm_mul, hnorm_n]
    calc (n : ℝ) ^ (α.re + 1) * ‖arcInt _ _ _ _‖ ≤
          (n : ℝ) ^ (α.re + 1) * (2 * π * B * (8 / 9) ^ n) := by
          gcongr
      _ = 2 * π * B * ((n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n) := by ring
      _ ≤ 2 * π * B * W := by
          gcongr; exact hnk.trans hninv
  calc (2 * π)⁻¹ * ‖_ - _ + _‖ ≤ (2 * π)⁻¹ * (K1 * W + K2 * W + 2 * π * B * W) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by field_simp

/-- **Theorem 3B** (with the corrected sign `+` in the generating function of the `E_k`).
For **all** complex `α, γ, δ` and every `M`,
`[zⁿ] (1-z)^α ((1/z) log(1/(1-z)))^γ ((1/z) log((1/z) log(1/(1-z))))^δ
   = n^{-α-1} (log n)^γ (log log n)^δ
       (∑_{k<M} G_k(α) E_k(log log n) / (log n · log log n)^k + O(log^{-M} n))`.
The hypotheses `α, γ, δ ∉ {0, 1, 2, …}` of the paper are not needed. -/
theorem theorem3B (α γ δ : ℂ) (M : ℕ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α * logFactor z ^ γ * logLogFactor z ^ δ) n -
        (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
          ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
          ∑ k ∈ Finset.range M, gammaDerivCoeff k α *
            E3B γ δ k ((Real.log (Real.log n) : ℝ) : ℂ) /
            (((Real.log n * Real.log (Real.log n) : ℝ)) : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - M) *
          Real.log (Real.log n) ^ δ.re) := by
  obtain ⟨K, hK⟩ := raw_theorem3B α γ δ M
  refine IsBigO.of_bound K ?_
  filter_upwards [hK, eventually_ge_atTop 2,
    tendsto_log_natCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4)]
    with n hn hn1 hμ4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  set x := Real.log n with hx
  set μ := Real.log x with hμ
  have hx0 : 0 < x := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hμ0 : 0 < μ := by linarith
  have hxC : ((x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hμC : ((μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
  have hsum : ∑ k ∈ Finset.range M, gammaDerivCoeff k α * E3B γ δ k ((μ : ℝ) : ℂ) /
      (((x * μ : ℝ)) : ℂ) ^ k =
      ∑ k ∈ Finset.range M, c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k * hankel α k := by
    apply Finset.sum_congr rfl; intro k _
    rw [E3B_eq γ δ hμ4 k, hankel_eq_gammaDerivCoeff]
    push_cast
    field_simp
    ring
  have hpow : (n : ℂ) ^ (-α - 1) * (n : ℂ) ^ (α + 1) = 1 := by
    rw [← cpow_add _ _ hnC]; ring_nf; exact cpow_zero _
  have heq : coeff (fun z => (1 - z) ^ α * logFactor z ^ γ * logLogFactor z ^ δ) n -
      (n : ℂ) ^ (-α - 1) * ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ *
        ∑ k ∈ Finset.range M, gammaDerivCoeff k α * E3B γ δ k ((μ : ℝ) : ℂ) /
          (((x * μ : ℝ)) : ℂ) ^ k =
      (n : ℂ) ^ (-α - 1) * ((n : ℂ) ^ (α + 1) * coeff (f3B α γ δ) n -
        ((x : ℝ) : ℂ) ^ γ * ((μ : ℝ) : ℂ) ^ δ *
          ∑ k ∈ Finset.range M, c3B γ δ μ k / ((x : ℝ) : ℂ) ^ k * hankel α k) := by
    rw [hsum, mul_sub, ← mul_assoc, hpow, one_mul]
    unfold f3B f3A; ring
  rw [heq, norm_mul, norm_natCast_cpow_of_pos (by omega : 0 < n)]
  have hre : (-α - 1).re = -α.re - 1 := by simp
  rw [hre, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn0.le _)
    (Real.rpow_nonneg hx0.le _)) (Real.rpow_nonneg hμ0.le _))]
  calc (n : ℝ) ^ (-α.re - 1) * ‖_‖ ≤ (n : ℝ) ^ (-α.re - 1) *
        (K * (x ^ (γ.re - M) * μ ^ δ.re)) :=
        mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hn0.le _)
    _ = K * ((n : ℝ) ^ (-α.re - 1) * x ^ (γ.re - M) * μ ^ δ.re) := by ring

end SingularityAnalysis
