module

public import SingularityAnalysis.Theorem3B
public import SingularityAnalysis.Prop1Algebra

/-!
# Proposition 1

`[zⁿ](1 - z)^α = n^{-α-1}/Γ(-α) · (∑_{k<m} e_k(α)/n^k + O(n^{-m}))` with
`e_k(α) = ∑_{l=k}^{2k} λ_{k,l} (α+1)⋯(α+l)` and `λ_{k,l} = [v^k t^l] e^t (1+vt)^{-1-1/v}`,
for **every** complex `α` (for `α ∈ ℕ` both sides are eventually `0`, resp. `O`-small).

Proof as in the paper (§3, (3.20)–(3.21)): Cauchy's formula on the Hankel-type contour,
the substitution `z = 1 + t/n`, which gives `n^{α+1} [zⁿ](1-z)^α =
(1/2πi) ∫ (-t)^α (1 + t/n)^{-n-1} dt`, and the expansion
`(1 + t/n)^{-n-1} = e^{-t} ∑_{k} (∑_l λ_{k,l} t^l) n^{-k}`, integrated term by term with
Hankel's formula `(1/2πi) ∫ (-t)^{α} t^l e^{-t} dt = (-1)^l / Γ(-α-l) = (α+1)⋯(α+l)/Γ(-α)`.

The paper's formula (2.4) contains an extra factor `(-1)^l`; `proposition1_literal_false`
shows that this version is wrong.
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The comparison integrand on an edge. -/
def edgeTP (α : ℂ) (m n : ℕ) (Q : ℂ) (r : ℝ) : ℂ :=
  ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
    ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * hInt (α + l) 0 (tE Q r)

lemma edgeTP_eq {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (m n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    edgeTP α m n Q r = hInt α 0 (tE Q r) *
      ∑ k ∈ Finset.range m, coeff (fun v => lamGen v (tE Q r)) k * ((n : ℂ)⁻¹) ^ k := by
  have ht := tE_ne_zero hQd hr
  unfold edgeTP
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [coeffV_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  have := pow_mul_hInt ht α l
  linear_combination (-(lamCoeff k l * ((n : ℂ)⁻¹) ^ k)) * this

lemma edgeG_zero_eq {Q : ℂ} (hQd : IsDir Q) (α : ℂ) {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    edgeG α 0 n Q r = hInt α 0 (tE Q r) * lamGen ((n : ℂ)⁻¹) (tE Q r) := by
  have hn1 : 1 ≤ n := by omega
  have hez := ez_ne_zero hQd hn hr
  rw [edgeG_eq hQd α 0 hn1 hr, lamGen_inv_nat hn1 hez]
  unfold hInt ez at *
  simp only [cpow_zero, pow_zero, mul_one]
  have he : exp (-tE Q r) * exp (tE Q r) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-((-tE Q r) ^ α * ((1 + tE Q r / n) ^ (n + 1))⁻¹)) * he

lemma integrableOn_edgeTP {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (m n : ℕ) :
    IntegrableOn (fun r => edgeTP α m n Q r * Q) (Ioi 0) := by
  have h : IntegrableOn (fun r => ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
      ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * (hInt (α + l) 0 (tE Q r) * Q))
      (Ioi 0) := by
    refine integrable_finsetSum _ (fun k _ => Integrable.const_mul ?_ _)
    refine integrable_finsetSum _ (fun l _ => Integrable.const_mul ?_ _)
    exact integrableOn_hInt hQd (α + l) 0 Q
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [edgeTP, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

lemma integral_edgeTP {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (m n : ℕ) :
    ∫ r in Ioi (0 : ℝ), edgeTP α m n Q r * Q =
      ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
        ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * edgeHankel Q (α + l) 0 := by
  have he : (fun r => edgeTP α m n Q r * Q) = fun r => ∑ k ∈ Finset.range m,
      ((n : ℂ) ^ k)⁻¹ * ∑ l ∈ Finset.Icc k (2 * k),
        lamCoeff k l * (-1) ^ l * (hInt (α + l) 0 (tE Q r) * Q) := by
    funext r
    simp only [edgeTP, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [he, integral_finsetSum]
  · apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl; intro l _
      rw [integral_const_mul]; rfl
    · intro l _
      exact (integrableOn_hInt hQd (α + l) 0 Q).const_mul _
  · intro k _
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ (fun l _ => Integrable.const_mul ?_ _)
    exact integrableOn_hInt hQd (α + l) 0 Q

/-- `8 (2 + c log y)² ≤ y` eventually. -/
lemma eventually_sq_log_le (c : ℝ) :
    ∀ᶠ y : ℝ in atTop, 8 * (2 + c * Real.log y) ^ 2 ≤ y := by
  have hε : (0 : ℝ) < 1 / (32 * c ^ 2 + 1) := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop 2 one_pos).bound hε
  filter_upwards [hlo, eventually_ge_atTop (128 : ℝ)] with y hy hy1
  have hy0 : 0 < y := by linarith
  rw [Real.rpow_one, Real.norm_of_nonneg hy0.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)] at hy
  have hL : Real.log y ^ (2 : ℝ) = Real.log y ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [hL] at hy
  have h1 : (2 + c * Real.log y) ^ 2 ≤ 8 + 2 * c ^ 2 * Real.log y ^ 2 := by
    nlinarith [sq_nonneg (2 - c * Real.log y)]
  have h2 : c ^ 2 * Real.log y ^ 2 ≤ y / 32 := by
    have hc : 0 ≤ c ^ 2 := sq_nonneg c
    have : (32 * c ^ 2 + 1) * Real.log y ^ 2 ≤ y := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hy
      linarith
    nlinarith [sq_nonneg (Real.log y)]
  nlinarith

set_option maxHeartbeats 4000000 in
theorem edge_estimateP {Q : ℂ} (hQd : IsDir Q) (α : ℂ) (m : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (α + 1) *
          segInt (fun z => f3A α 0 z / z ^ (n + 1)) (apex n) ((apex n : ℂ) + Q) -
        ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
          ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * edgeHankel Q (α + l) 0‖ ≤
        K * ((n : ℝ) ^ m)⁻¹ := by
  obtain ⟨C1, hC1, hC1b⟩ := weight_le_exp (|α.re| + 2 * m) (by positivity) 0 (ε := 1 / 8)
    (by norm_num)
  obtain ⟨C3, hC3, hC3b⟩ := weight_le_exp |α.re| (abs_nonneg _) 0 (ε := 1 / 16) (by norm_num)
  choose CH hCH hCHb using fun l : ℕ => exists_hInt_bound (α + l) 0
  set CT := ∑ k ∈ Finset.range m, ∑ l ∈ Finset.Icc k (2 * k), ‖lamCoeff k l‖ * CH l with hCT
  have hCT0 : 0 ≤ CT := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by
    have := hCH l; positivity
  set K1 := hConst α * 12 * 16 ^ m * C1 with hK1
  have hK10 : 0 ≤ K1 := by have := hConst_pos α; positivity
  set Cb := Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 * C3 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have hQ1 : ‖Q‖ ≤ 1 := hQd.norm_le.trans (by norm_num)
  refine ⟨K1 * expInt 8 + Cb * expInt 32 + CT * expInt 16, ?_⟩
  set c := 32 * ((m : ℝ) + 1) with hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_sq_log_le c),
    eventually_ge_atTop 3] with n hsq hn3
  have hn : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := c * Real.log n with hx
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hx0 : 0 < x := by positivity
  have hxn : x ≤ n := by nlinarith
  have hexp32 : Real.exp (-(x / 32)) ≤ ((n : ℝ) ^ m)⁻¹ := by
    have : Real.exp (-(x / 32)) = ((n : ℝ) ^ (m + 1))⁻¹ := by
      rw [hx, hc, Real.exp_neg, show 32 * ((m : ℝ) + 1) * Real.log n / 32 =
        ((m + 1 : ℕ) : ℝ) * Real.log n by push_cast; ring, Real.exp_nat_mul, Real.exp_log hn0]
    rw [this]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
  have hexp16 : Real.exp (-(x / 16)) ≤ ((n : ℝ) ^ m)⁻¹ := by
    refine le_trans ?_ hexp32
    apply Real.exp_le_exp.mpr; linarith
  set G : ℝ → ℂ := fun r => edgeG α 0 n Q r * Q with hG
  set T : ℝ → ℂ := fun r => edgeTP α m n Q r * Q with hT
  have hGcont : ContinuousOn G (Icc 0 n) := by
    have hez : Continuous (fun r : ℝ => ez Q n r) := by unfold ez tE; fun_prop
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have hmem := ez_mem_slitRegion hQd hn1 (r := r) hr.1
    have h1 : ContinuousAt (fun r => f3A α 0 (ez Q n r)) r :=
      ContinuousAt.comp (g := f3A α 0) (f := fun r => ez Q n r)
        ((differentiableOn_f3A α 0 _ hmem).differentiableAt
          (isOpen_slitRegion.mem_nhds hmem)).continuousAt hez.continuousAt
    have h2 : ContinuousAt (fun r => ez Q n r ^ (n + 1)) r := (hez.pow _).continuousAt
    have hne : ez Q n r ^ (n + 1) ≠ 0 := pow_ne_zero _ (ez_ne_zero hQd hn hr.1)
    simp only [hG, edgeG]
    exact ((continuousAt_const.mul (h1.div h2 hne))).mul continuousAt_const
  rw [segInt_eq_integral_general (f3A α 0) α hn1, ← integral_edgeTP hQd α m n]
  have hGeq : (fun r => (n : ℂ) ^ α * (f3A α 0 (ez Q n r) / ez Q n r ^ (n + 1)) * Q) = G := by
    funext r; simp only [hG, edgeG]
  rw [hGeq]
  -- (1) main range
  have hmain : ∀ r ∈ Ioc (0 : ℝ) x, ‖G r - T r‖ ≤ K1 * ((n : ℝ) ^ m)⁻¹ * Real.exp (-(r / 8)) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    set t := tE Q r with ht
    have htn : ‖t‖ ≤ 1 + r := norm_tE_le hQd hr0
    have hv : ‖(n : ℂ)⁻¹‖ ≤ 1 / (8 * (1 + ‖t‖) ^ 2) := by
      rw [norm_inv, Complex.norm_natCast, one_div]
      apply inv_anti₀ (by positivity)
      calc 8 * (1 + ‖t‖) ^ 2 ≤ 8 * (2 + x) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply pow_le_pow_left₀ (by positivity)
            linarith [hr.2]
        _ ≤ (n : ℝ) := hsq
    have hrem := norm_lamGen_sub_le t m hv
    have hGT : G r - T r = hInt α 0 t * (lamGen ((n : ℂ)⁻¹) t -
        ∑ k ∈ Finset.range m, coeff (fun v => lamGen v t) k * ((n : ℂ)⁻¹) ^ k) * Q := by
      simp only [hG, hT]
      rw [edgeG_zero_eq hQd α hn hr0, edgeTP_eq hQd α m n hr0]
      ring
    have hH := norm_hInt_le hQd hr0 α 0
    simp only [pow_zero, mul_one] at hH
    have hw := hC1b r hr0
    simp only [pow_zero, mul_one] at hw
    have h1r : 0 < 1 + r := by linarith
    have hpow : (4 * (1 + ‖t‖) ^ 2 * ‖(n : ℂ)⁻¹‖) ^ m ≤ 16 ^ m * ((1 + r) ^ 2) ^ m *
        ((n : ℝ) ^ m)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
      have h2 : (1 + ‖t‖) ^ 2 ≤ 4 * (1 + r) ^ 2 := by nlinarith [norm_nonneg t]
      calc (4 * (1 + ‖t‖) ^ 2 * (n : ℝ)⁻¹) ^ m ≤ (4 * (4 * (1 + r) ^ 2) * (n : ℝ)⁻¹) ^ m := by
            gcongr
        _ = 16 ^ m * ((1 + r) ^ 2) ^ m * ((n : ℝ) ^ m)⁻¹ := by
            rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow]
            ring
    have hcomb : (1 + r) ^ |α.re| * ((1 + r) ^ 2) ^ m = (1 + r) ^ (|α.re| + 2 * m) := by
      rw [← pow_mul, Real.rpow_add h1r, ← Real.rpow_natCast]; push_cast; ring_nf
    rw [hGT, norm_mul, norm_mul]
    have he := (Real.exp_pos (-(r / 4))).le
    have hni : 0 ≤ ((n : ℝ) ^ m)⁻¹ := by positivity
    calc ‖hInt α 0 t‖ * ‖lamGen ((n : ℂ)⁻¹) t -
          ∑ k ∈ Finset.range m, coeff (fun v => lamGen v t) k * ((n : ℂ)⁻¹) ^ k‖ * ‖Q‖ ≤
        (hConst α * (1 + r) ^ |α.re| * Real.exp (-(r / 4))) *
          (12 * (16 ^ m * ((1 + r) ^ 2) ^ m * ((n : ℝ) ^ m)⁻¹)) * 1 := by
          have hc0 := (hConst_pos α).le
          apply mul_le_mul (mul_le_mul hH (hrem.trans (mul_le_mul_of_nonneg_left hpow
            (by norm_num))) (norm_nonneg _) (by positivity)) hQ1 (norm_nonneg _) (by positivity)
      _ = hConst α * 12 * 16 ^ m * ((n : ℝ) ^ m)⁻¹ *
            ((1 + r) ^ (|α.re| + 2 * m) * Real.exp (-(r / 4))) := by rw [← hcomb]; ring
      _ ≤ hConst α * 12 * 16 ^ m * ((n : ℝ) ^ m)⁻¹ *
            (C1 * Real.exp (1 / 8 * r) * Real.exp (-(r / 4))) := by
          have := (hConst_pos α).le
          gcongr
      _ = K1 * ((n : ℝ) ^ m)⁻¹ * Real.exp (-(r / 8)) := by
          rw [hK1, mul_assoc C1, ← Real.exp_add]; ring_nf
  -- (2) tail of `G`
  have htailG : ∀ r ∈ Ioc x (n : ℝ), ‖G r‖ ≤ Cb * Real.exp (-(r / 16)) := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have h1 := norm_edgeG_le hQd α 0 hn hr0 hr.2
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, mul_zero, Real.exp_zero,
      Real.rpow_zero, mul_one] at h1
    have hw := hC3b r hr0
    rw [pow_zero, mul_one] at hw
    simp only [hG]
    rw [norm_mul]
    calc ‖edgeG α 0 n Q r‖ * ‖Q‖ ≤ (Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 *
          ((1 + r) ^ |α.re| * Real.exp (-(r / 8)))) * 1 := by gcongr
      _ ≤ Real.exp (π * |α.im|) * 8 ^ |α.re| * Real.exp 3 *
          (C3 * Real.exp (1 / 16 * r) * Real.exp (-(r / 8))) * 1 := by gcongr
      _ = Cb * Real.exp (-(r / 16)) := by
          rw [hCb, mul_assoc C3, ← Real.exp_add]; ring_nf
  -- (3) tail of `T`
  have htailT : ∀ r ∈ Ioi x, ‖T r‖ ≤ CT * Real.exp (-(r / 8)) := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [mem_Ioi.mp hr]
    simp only [hT, edgeTP]
    rw [norm_mul]
    calc ‖∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ * ∑ l ∈ Finset.Icc k (2 * k),
          lamCoeff k l * (-1) ^ l * hInt (α + l) 0 (tE Q r)‖ * ‖Q‖ ≤
        (∑ k ∈ Finset.range m, ∑ l ∈ Finset.Icc k (2 * k),
          ‖lamCoeff k l‖ * (CH l * Real.exp (-(r / 8)))) * 1 := by
          refine mul_le_mul ?_ hQ1 (norm_nonneg _) (Finset.sum_nonneg fun k _ =>
            Finset.sum_nonneg fun l _ => by have := hCH l; positivity)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul]
          have hk : ‖((n : ℂ) ^ k)⁻¹‖ ≤ 1 := by
            rw [norm_inv, norm_pow, Complex.norm_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn1))
          calc ‖((n : ℂ) ^ k)⁻¹‖ * ‖∑ l ∈ Finset.Icc k (2 * k),
                lamCoeff k l * (-1) ^ l * hInt (α + l) 0 (tE Q r)‖ ≤
              1 * ∑ l ∈ Finset.Icc k (2 * k), ‖lamCoeff k l‖ * (CH l * Real.exp (-(r / 8))) := by
                apply mul_le_mul hk _ (norm_nonneg _) zero_le_one
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
                rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
                exact mul_le_mul_of_nonneg_left (hCHb l Q hQd r hr0) (norm_nonneg _)
            _ = _ := one_mul _
      _ = CT * Real.exp (-(r / 8)) := by
          rw [mul_one, hCT, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro l _
          ring
  -- (4) combine
  have hb := norm_integral_sub_integral_le hx0 hxn hGcont (integrableOn_edgeTP hQd α m n)
    (by positivity) hCb0 hCT0 hmain htailG htailT
  refine hb.trans ?_
  have hE8 := expInt_nonneg 8
  have hE16 := expInt_nonneg 16
  have hE32 := expInt_nonneg 32
  calc K1 * ((n : ℝ) ^ m)⁻¹ * expInt 8 + Cb * Real.exp (-(x / 32)) * expInt 32 +
        CT * Real.exp (-(x / 16)) * expInt 16 ≤
      K1 * ((n : ℝ) ^ m)⁻¹ * expInt 8 + Cb * ((n : ℝ) ^ m)⁻¹ * expInt 32 +
        CT * ((n : ℝ) ^ m)⁻¹ * expInt 16 := by gcongr
    _ = _ := by ring

/-- The raw expansion with Hankel integrals. -/
theorem raw_proposition1 (α : ℂ) (m : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) ^ (α + 1) * coeff (f3A α 0) n -
        ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
          ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * hankel (α + l) 0‖ ≤
        K * ((n : ℝ) ^ m)⁻¹ := by
  obtain ⟨K1, hK1⟩ := edge_estimateP isDir_hQ α m
  obtain ⟨K2, hK2⟩ := edge_estimateP isDir_conj_hQ α m
  set B := (Real.exp (π * |α.im|) * (24 ^ |α.re| * 3 ^ |α.re|)) *
    (Real.exp (π * |(0 : ℂ).im|) * (84 ^ |(0 : ℂ).re| * 7 ^ |(0 : ℂ).re|)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set k0 := ⌈|α.re|⌉₊ + m + 2 with hk0
  have harc_t : Tendsto (fun n : ℕ => (n : ℝ) ^ k0 * (8 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k0 (by rw [abs_of_pos (by norm_num)]; norm_num)
  refine ⟨(K1 + K2) / (2 * π) + 2 * π * B / (2 * π), ?_⟩
  filter_upwards [hK1, hK2, eventually_ge_atTop 8, harc_t.eventually (ge_mem_nhds one_pos)]
    with n h1 h2 hn8 hpow
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpi : 0 < 2 * π := by positivity
  have hcauchy := coeff_f3A_eq α 0 hn2
  have harc := norm_arc_le α 0 hn8
  have hnorm_n : ‖(n : ℂ) ^ (α + 1)‖ = (n : ℝ) ^ (α.re + 1) := by
    rw [norm_natCast_cpow_of_pos (by omega)]; simp
  have hnk : (n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n ≤ ((n : ℝ) ^ m)⁻¹ := by
    have h1 : (n : ℝ) ^ (α.re + 1) ≤ (n : ℝ) ^ ((k0 : ℝ) - m) := by
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have := Nat.le_ceil |α.re|
      have := le_abs_self α.re
      rw [hk0]; push_cast; linarith
    have h2 : (n : ℝ) ^ ((k0 : ℝ) - m) = (n : ℝ) ^ k0 * ((n : ℝ) ^ m)⁻¹ := by
      rw [Real.rpow_sub hn0, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
    calc (n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n ≤
          (n : ℝ) ^ k0 * ((n : ℝ) ^ m)⁻¹ * (8 / 9 : ℝ) ^ n := by rw [← h2]; gcongr
      _ = ((n : ℝ) ^ k0 * (8 / 9 : ℝ) ^ n) * ((n : ℝ) ^ m)⁻¹ := by ring
      _ ≤ 1 * ((n : ℝ) ^ m)⁻¹ := by gcongr
      _ = ((n : ℝ) ^ m)⁻¹ := one_mul _
  set S : ℂ → ℂ := fun Q => ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
    ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * edgeHankel Q (α + l) 0 with hS
  have hdecomp : (n : ℂ) ^ (α + 1) * coeff (f3A α 0) n -
      ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
        ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * hankel (α + l) 0 =
      (2 * π * I)⁻¹ *
        (((n : ℂ) ^ (α + 1) * segInt (fun z => f3A α 0 z / z ^ (n + 1)) (apex n)
            ((apex n : ℂ) + hQ) - S hQ) -
         ((n : ℂ) ^ (α + 1) * segInt (fun z => f3A α 0 z / z ^ (n + 1)) (apex n)
            ((apex n : ℂ) + conj hQ) - S (conj hQ)) +
         (n : ℂ) ^ (α + 1) * arcInt (fun z => f3A α 0 z / z ^ (n + 1)) ‖cornerP n‖
            (arg (cornerP n)) (2 * π - arg (cornerP n))) := by
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have hc : coeff (f3A α 0) n = (2 * π * I)⁻¹ *
        deltaContourInt (fun z => f3A α 0 z / z ^ (n + 1)) (apex n) (cornerP n) := by
      rw [hcauchy]; field_simp
    have hsum : ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
        ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * hankel (α + l) 0 =
        (2 * π * I)⁻¹ * (S hQ - S (conj hQ)) := by
      simp only [hS, hankel]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      ring
    rw [hc, hsum]
    unfold deltaContourInt
    rw [conj_cornerP]
    unfold cornerP
    ring
  rw [hdecomp, norm_mul, norm_inv]
  have h2piN : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2piN]
  set W := ((n : ℝ) ^ m)⁻¹ with hW
  have harc' : ‖(n : ℂ) ^ (α + 1) * arcInt (fun z => f3A α 0 z / z ^ (n + 1)) ‖cornerP n‖
      (arg (cornerP n)) (2 * π - arg (cornerP n))‖ ≤ 2 * π * B * W := by
    rw [norm_mul, hnorm_n]
    calc (n : ℝ) ^ (α.re + 1) * ‖arcInt _ _ _ _‖ ≤
          (n : ℝ) ^ (α.re + 1) * (2 * π * B * (8 / 9) ^ n) := by
          gcongr
      _ = 2 * π * B * ((n : ℝ) ^ (α.re + 1) * (8 / 9 : ℝ) ^ n) := by ring
      _ ≤ 2 * π * B * W := by gcongr
  calc (2 * π)⁻¹ * ‖_ - _ + _‖ ≤ (2 * π)⁻¹ * (K1 * W + K2 * W + 2 * π * B * W) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by field_simp

/-- **Proposition 1** (with the literal `λ_{k,l} = [v^k t^l] e^t (1+vt)^{-1-1/v}`, corrected
sign).  For **every** complex `α` and every `m`,
`[zⁿ](1 - z)^α = n^{-α-1}/Γ(-α) · (∑_{k<m} e_k(α)/n^k) + O(n^{-Re α-1-m})`,
`e_k(α) = ∑_{l=k}^{2k} λ_{k,l} (α+1)⋯(α+l)`, `e_0 = 1`. -/
theorem proposition1 (α : ℂ) (m : ℕ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α) n -
        (n : ℂ) ^ (-α - 1) / Gamma (-α) * ∑ k ∈ Finset.range m, eCoeff k α / (n : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1 - m)) := by
  obtain ⟨K, hK⟩ := raw_proposition1 α m
  refine IsBigO.of_bound K ?_
  filter_upwards [hK, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hsum : ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
      ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * hankel (α + l) 0 =
      (Gamma (-α))⁻¹ * ∑ k ∈ Finset.range m, eCoeff k α / (n : ℂ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [eCoeff, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro l _
    rw [hankel_zero_eq, show -(α + (l : ℂ)) = -(α + l) from rfl]
    have := inv_Gamma_neg_add_nat α l
    rw [div_eq_mul_inv]
    linear_combination (lamCoeff k l * ((n : ℂ) ^ k)⁻¹) * this
  have hpow : (n : ℂ) ^ (-α - 1) * (n : ℂ) ^ (α + 1) = 1 := by
    rw [← cpow_add _ _ hnC]; ring_nf; exact cpow_zero _
  have hf : (fun z : ℂ => (1 - z) ^ α) = f3A α 0 := by funext z; simp [f3A]
  have heq : coeff (fun z => (1 - z) ^ α) n -
      (n : ℂ) ^ (-α - 1) / Gamma (-α) * ∑ k ∈ Finset.range m, eCoeff k α / (n : ℂ) ^ k =
      (n : ℂ) ^ (-α - 1) * ((n : ℂ) ^ (α + 1) * coeff (f3A α 0) n -
        ∑ k ∈ Finset.range m, ((n : ℂ) ^ k)⁻¹ *
          ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * (-1) ^ l * hankel (α + l) 0) := by
    rw [hsum, mul_sub, ← mul_assoc, hpow, one_mul, hf, div_eq_mul_inv]
    ring
  rw [heq, norm_mul, norm_natCast_cpow_of_pos (by omega : 0 < n)]
  have hre : (-α - 1).re = -α.re - 1 := by simp
  rw [hre, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  have hsplit : (n : ℝ) ^ (-α.re - 1 - m) = (n : ℝ) ^ (-α.re - 1) * ((n : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_sub hn0, Real.rpow_natCast, div_eq_mul_inv]
  rw [hsplit]
  calc (n : ℝ) ^ (-α.re - 1) * ‖_‖ ≤ (n : ℝ) ^ (-α.re - 1) * (K * ((n : ℝ) ^ m)⁻¹) :=
        mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hn0.le _)
    _ = K * ((n : ℝ) ^ (-α.re - 1) * ((n : ℝ) ^ m)⁻¹) := by ring

/-- The literal formula (2.4) of the paper, with the factor `(-1)^l`, is wrong:
already for `α = 1/2`, `m = 2` the claimed expansion fails. -/
theorem proposition1_literal_false :
    ¬ (fun n : ℕ => coeff (fun z => (1 - z) ^ (1 / 2 : ℂ)) n -
        (n : ℂ) ^ (-(1 / 2 : ℂ) - 1) / Gamma (-(1 / 2 : ℂ)) *
          ∑ k ∈ Finset.range 2, eCoeffLit k (1 / 2 : ℂ) / (n : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℂ).re - 1 - (2 : ℕ))) := by
  intro hlit
  set α : ℂ := 1 / 2 with hα
  have hcorr := proposition1 α 2
  have hdiff := hcorr.sub hlit
  -- the difference of the two main terms
  have hΓ : (Gamma (-α))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply Complex.Gamma_ne_zero
    intro k hk
    have hk' : (k : ℂ) = 1 / 2 := by rw [hα] at hk; linear_combination hk
    have h2 := congrArg Complex.re hk'
    simp only [Complex.natCast_re] at h2
    norm_num at h2
    have h3 : (2 : ℝ) * k = 1 := by linarith
    have h4 : 2 * k = 1 := by exact_mod_cast h3
    omega
  have he0 : eCoeffLit 0 α = eCoeff 0 α := by
    simp [eCoeffLit, eCoeff]
  have he1 : eCoeffLit 1 α - eCoeff 1 α = 3 := by
    simp only [eCoeffLit, eCoeff, ← Finset.sum_sub_distrib]
    rw [show Finset.Icc 1 (2 * 1) = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    rw [lamCoeff_one_one]
    simp [risingFrom, Finset.prod_range_succ, hα]
    norm_num
  have hkey : ∀ n : ℕ, 1 ≤ n →
      (coeff (fun z => (1 - z) ^ α) n -
        (n : ℂ) ^ (-α - 1) / Gamma (-α) * ∑ k ∈ Finset.range 2, eCoeff k α / (n : ℂ) ^ k) -
      (coeff (fun z => (1 - z) ^ α) n -
        (n : ℂ) ^ (-α - 1) / Gamma (-α) * ∑ k ∈ Finset.range 2, eCoeffLit k α / (n : ℂ) ^ k) =
      3 * (Gamma (-α))⁻¹ * ((n : ℂ) ^ (-α - 1) / n) := by
    intro n hn
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one,
      pow_one]
    rw [he0]
    have : eCoeffLit 1 α = eCoeff 1 α + 3 := by linear_combination he1
    rw [this]
    simp only [div_eq_mul_inv]
    ring
  -- `n^{-3/2}/n = O(n^{-7/2})` is false
  have hO : (fun n : ℕ => 3 * (Gamma (-α))⁻¹ * ((n : ℂ) ^ (-α - 1) / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α.re - 1 - (2 : ℕ))) := by
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hkey n hn
  have hO2 : (fun n : ℕ => ((n : ℝ) ^ (-α.re - 1 - 1) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-α.re - 1 - (2 : ℕ))) := by
    have hc : (3 * (Gamma (-α))⁻¹ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hΓ
    refine (IsBigO.of_bound ‖(3 * (Gamma (-α))⁻¹ : ℂ)‖⁻¹ ?_).trans hO
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hre : (-α - 1).re = -α.re - 1 := by simp
    have hcpos : 0 < ‖(3 * (Gamma (-α))⁻¹ : ℂ)‖ := norm_pos_iff.mpr hc
    have hnorm : ‖(3 * (Gamma (-α))⁻¹ : ℂ) * ((n : ℂ) ^ (-α - 1) / n)‖ =
        ‖(3 * (Gamma (-α))⁻¹ : ℂ)‖ * ((n : ℝ) ^ (-α.re - 1) / n) := by
      rw [norm_mul, norm_div, norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast, hre]
    rw [hnorm, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), ← mul_assoc,
      inv_mul_cancel₀ hcpos.ne', one_mul, Real.rpow_sub hn0, Real.rpow_one]
  -- contradiction: `n^{a-1} = O(n^{a-2})` is false
  obtain ⟨C, hC⟩ := hO2.bound
  obtain ⟨n, hn1, hn2⟩ := (hC.and (eventually_gt_atTop (max ⌈C⌉₊ 1))).exists
  have hn0 : (0 : ℝ) < n := by
    have := le_max_right ⌈C⌉₊ 1; exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn1
  have hsplit : (n : ℝ) ^ (-α.re - 1 - 1) = n * (n : ℝ) ^ (-α.re - 1 - (2 : ℕ)) := by
    rw [show -α.re - 1 - 1 = 1 + (-α.re - 1 - (2 : ℕ)) by push_cast; ring, Real.rpow_add hn0,
      Real.rpow_one]
  rw [hsplit] at hn1
  have hpos : 0 < (n : ℝ) ^ (-α.re - 1 - (2 : ℕ)) := Real.rpow_pos_of_pos hn0 _
  have hCn : C < n := lt_of_le_of_lt (Nat.le_ceil C)
    (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn2))
  nlinarith

end SingularityAnalysis
