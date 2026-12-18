module

public import SingularityAnalysis.Transfer

/-!
# Weighted transfer theorems (towards Theorem 2 and Corollary 4)

The proofs of Theorem 2 and Corollary 4 in the paper repeat the proof of Theorem 1 with an
extra slowly varying factor `L`.  We isolate the analytic core in a form that is uniform in all
constants:

* `norm_coeff_le_split` — if `|f(z)| ≤ K₁|1-z|^{β₁} + K₂|1-z|^{β₂}` for `z ∈ Δ` near `1` and
  `|f(z)| ≤ M` for `z ∈ Δ` away from `1`, then `|fₙ|` is bounded by
  `D(β₁) K₁ n^{-β₁-1} + D(β₂) K₂ n^{-β₂-1} +` (exponentially small), with constants `D(β)`
  depending only on the contour.

The point is that the constants `K₁, K₂` may depend on `n`: for a weight `w` with
`w(y) ≤ C max(y/x, x/y)^κ w(x)` one gets near `1`
`w(1/|1-z|) ≤ C w(n) ((n|1-z|)^κ + (n|1-z|)^{-κ})`, which is of the above shape with
`K₁ ∝ w(n) n^κ`, `K₂ ∝ w(n) n^{-κ}` and `β = α ± κ`.
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- The constant `D(β) = (|P|+1) e³ C_β J(β) / π` of the edge contribution. -/
def splitD (P : ℂ) (β : ℝ) : ℝ :=
  (‖P‖ + 1) * Real.exp 3 * max (edgeC P ^ β) ((‖P‖ + 1) ^ β) * edgeJ β (P.re - 1) / π

lemma splitD_nonneg {P : ℂ} (hPre : 1 < P.re) (hPim : 0 < P.im) (β : ℝ) : 0 ≤ splitD P β := by
  unfold splitD
  have hC : 0 ≤ max (edgeC P ^ β) ((‖P‖ + 1) ^ β) :=
    le_max_of_le_left (Real.rpow_nonneg (edgeC_pos (by linarith) hPim).le _)
  have hJ := edgeJ_nonneg β (show 0 < P.re - 1 by linarith)
  have := Real.pi_pos
  have := Real.exp_pos 3
  have hP := norm_nonneg P
  positivity

set_option maxHeartbeats 1000000 in
/-- **Uniform master bound with a near/far split.** -/
theorem norm_coeff_le_split {f : ℂ → ℂ} {φ η φ1 η1 : ℝ} {P : ℂ}
    (hφ : 0 < φ) (hφφ1 : φ ≤ φ1) (hφ1 : φ1 < π / 2) (hη1 : 0 < η1) (hη1η : η1 ≤ η)
    (hPre : 1 < P.re) (hPre1 : P.re - 1 ≤ 1) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    {δ : ℝ} (hδ : 0 < δ) (hδP : δ ≤ P.re - 1)
    {n : ℕ} (hn : 2 ≤ n) (hnδ : 1 / (n : ℝ) ≤ δ / (4 * (‖P‖ + 1)))
    {K1 K2 β1 β2 M : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hM : 0 ≤ M)
    (hnear : ∀ z ∈ Delta φ1 η1, ‖1 - z‖ < δ →
      ‖f z‖ ≤ K1 * ‖1 - z‖ ^ β1 + K2 * ‖1 - z‖ ^ β2)
    (hfar : ∀ z ∈ Delta φ1 η1, δ ≤ ‖1 - z‖ → ‖f z‖ ≤ M) :
    ‖coeff f n‖ ≤ splitD P β1 * K1 * (n : ℝ) ^ (-β1 - 1) +
      splitD P β2 * K2 * (n : ℝ) ^ (-β2 - 1) +
      (‖P‖ + 1) * Real.exp 3 * M / π *
        Real.exp (-((P.re - 1) * (δ / (4 * (‖P‖ + 1))) / 2) * n) +
      M * Real.exp (-Real.log ‖P‖ * n) := by
  have hφ1pos : 0 < φ1 := lt_of_lt_of_le hφ hφφ1
  have hε0 : 0 < P.re - 1 := by linarith
  set B := ‖P‖ + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [norm_nonneg P]
  set C1 := max (edgeC P ^ β1) (B ^ β1) with hC1
  set C2 := max (edgeC P ^ β2) (B ^ β2) with hC2
  have hC10 : 0 ≤ C1 := le_max_of_le_left (Real.rpow_nonneg (edgeC_pos (by linarith) hPim).le _)
  have hC20 : 0 ≤ C2 := le_max_of_le_left (Real.rpow_nonneg (edgeC_pos (by linarith) hPim).le _)
  set s0 := δ / (4 * B) with hs0
  have hs00 : 0 < s0 := div_pos hδ (by linarith)
  set q := (P.re - 1) * s0 / 2 with hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hinvpos : (0 : ℝ) < 1 / n := by positivity
  have he3 : 0 < Real.exp 3 := Real.exp_pos 3
  -- the edge majorant
  set g : ℝ → ℝ := fun s => (K1 * C1 * (1 / (n : ℝ) + s) ^ β1 + K2 * C2 * (1 / (n : ℝ) + s) ^ β2)
    * Real.exp (-(n * ((P.re - 1) * s)) / 2) with hg
  set E : ℝ → ℝ := fun s => B * Real.exp 3 * (g s + M * Real.exp (-q * n)) with hE
  have hcont1 : ∀ β : ℝ, ContinuousOn (fun s : ℝ => (1 / (n : ℝ) + s) ^ β) (Icc 0 1) := by
    intro β
    refine ContinuousOn.rpow_const (by fun_prop) (fun s hs => Or.inl ?_)
    linarith [hs.1]
  have hgcont : ContinuousOn g (Icc 0 1) := by
    rw [hg]
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ((continuousOn_const.mul (hcont1 β1)).add (continuousOn_const.mul (hcont1 β2)))
  have hgint : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]; exact hgcont
  have hEint : IntervalIntegrable E volume 0 1 := by
    rw [hE]
    exact (hgint.add intervalIntegrable_const).const_mul _
  have hEdge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (z = edgePt n P s ∨ z = conj (edgePt n P s)) →
      ‖f z‖ / ‖z‖ ^ (n + 1) * (‖P‖ + 1) ≤ E s := by
    intro s hs z hz
    obtain ⟨hzmem, hup, hpow1, hdec⟩ :=
      edge_pointwise hφ1pos hφ1 hη1 hPre hPre1 hPim hP hn hs hz β1
    obtain ⟨-, -, hpow2, -⟩ := edge_pointwise hφ1pos hφ1 hη1 hPre hPre1 hPim hP hn hs hz β2
    rw [← hB] at hup hpow1 hpow2 ⊢
    rw [← hC1] at hpow1
    rw [← hC2] at hpow2
    have hX : 0 < 1 / (n : ℝ) + s := by linarith [hs.1]
    have hgs0 : 0 ≤ g s := by
      rw [hg]
      apply mul_nonneg _ (Real.exp_pos _).le
      have := Real.rpow_nonneg hX.le β1
      have := Real.rpow_nonneg hX.le β2
      positivity
    have hMq : 0 ≤ M * Real.exp (-q * n) := mul_nonneg hM (Real.exp_pos _).le
    have hEs : E s = B * Real.exp 3 * (g s + M * Real.exp (-q * n)) := by simp only [hE]
    rw [hEs]
    have hzpos : 0 ≤ 1 / ‖z‖ ^ (n + 1) := by positivity
    rcases lt_or_ge ‖1 - z‖ δ with hnr | hfr
    · have hfz := hnear z hzmem hnr
      have H1 : ‖f z‖ ≤ K1 * C1 * (1 / (n : ℝ) + s) ^ β1 + K2 * C2 * (1 / (n : ℝ) + s) ^ β2 := by
        refine hfz.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hpow1 hK1
        have h2 := mul_le_mul_of_nonneg_left hpow2 hK2
        nlinarith
      calc ‖f z‖ / ‖z‖ ^ (n + 1) * B = ‖f z‖ * (1 / ‖z‖ ^ (n + 1)) * B := by ring
        _ ≤ (K1 * C1 * (1 / (n : ℝ) + s) ^ β1 + K2 * C2 * (1 / (n : ℝ) + s) ^ β2) *
              (Real.exp 3 * Real.exp (-(n * ((P.re - 1) * s)) / 2)) * B := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul H1 hdec hzpos ((norm_nonneg _).trans H1)
        _ = B * Real.exp 3 * g s := by rw [hg]; ring
        _ ≤ B * Real.exp 3 * (g s + M * Real.exp (-q * n)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    · have hfz := hfar z hzmem hfr
      have hss : s0 ≤ s := by
        by_contra hlt
        push Not at hlt
        have : ‖1 - z‖ < δ := by
          calc ‖1 - z‖ ≤ B * (1 / n + s) := hup
            _ < B * (s0 + s0) := by
                apply mul_lt_mul_of_pos_left _ (by linarith)
                linarith
            _ = δ / 2 := by rw [hs0]; field_simp; ring
            _ < δ := by linarith
        linarith
      have hdec2 : Real.exp (-(n * ((P.re - 1) * s)) / 2) ≤ Real.exp (-q * n) := by
        apply Real.exp_le_exp.mpr
        have : (P.re - 1) * s0 ≤ (P.re - 1) * s := mul_le_mul_of_nonneg_left hss hε0.le
        have h2 := mul_le_mul_of_nonneg_left this hnpos.le
        rw [hq]
        linarith
      calc ‖f z‖ / ‖z‖ ^ (n + 1) * B = ‖f z‖ * (1 / ‖z‖ ^ (n + 1)) * B := by ring
        _ ≤ M * (Real.exp 3 * Real.exp (-q * n)) * B := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul hfz (hdec.trans (mul_le_mul_of_nonneg_left hdec2 he3.le)) hzpos hM
        _ = B * Real.exp 3 * (M * Real.exp (-q * n)) := by ring
        _ ≤ B * Real.exp 3 * (g s + M * Real.exp (-q * n)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  -- the arc
  have hR1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
  have hR : 0 < ‖P‖ := by linarith
  have hArc : ∀ θ ∈ Icc (arg P) (2 * π - arg P),
      ‖f (circleMap 0 ‖P‖ θ)‖ / ‖P‖ ^ (n + 1) * ‖P‖ ≤ M * Real.exp (-Real.log ‖P‖ * n) := by
    intro θ hθ
    have hz : circleMap 0 ‖P‖ θ ∈ Delta φ1 η1 :=
      arc_mem_Delta hφ1pos hφ1 (by linarith) hPim hP hθ
    have hzn : ‖circleMap 0 ‖P‖ θ‖ = ‖P‖ := by simp [norm_circleMap_zero]
    have h1 : ‖P‖ - 1 ≤ ‖1 - circleMap 0 ‖P‖ θ‖ := by
      have := norm_sub_norm_le (circleMap 0 ‖P‖ θ) 1
      rw [norm_sub_rev, norm_one, hzn] at this; linarith
    have hfz := hfar _ hz (by linarith [Complex.re_le_norm P])
    rw [← inv_pow_eq_exp hR]
    calc ‖f (circleMap 0 ‖P‖ θ)‖ / ‖P‖ ^ (n + 1) * ‖P‖ =
          ‖f (circleMap 0 ‖P‖ θ)‖ * (‖P‖ ^ n)⁻¹ := by
          rw [pow_succ]; field_simp
      _ ≤ M * (‖P‖ ^ n)⁻¹ := by gcongr
  have h := two_pi_norm_coeff_le hφ hφφ1 hφ1 hη1 hη1η hPre hPim hP hf hn hEint hEdge hArc
  -- integral of the edge majorant
  have hJ1 := integral_edge_le β1 hε0 (n := n) (by omega)
  have hJ2 := integral_edge_le β2 hε0 (n := n) (by omega)
  have hi : ∀ β : ℝ, IntervalIntegrable (fun s : ℝ =>
      (1 / (n : ℝ) + s) ^ β * Real.exp (-(n * ((P.re - 1) * s)) / 2)) volume 0 1 := by
    intro β
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hcont1 β).mul (by fun_prop)
  have hgeq : ∫ s in (0 : ℝ)..1, g s = K1 * C1 * (∫ s in (0 : ℝ)..1,
        (1 / (n : ℝ) + s) ^ β1 * Real.exp (-(n * ((P.re - 1) * s)) / 2)) +
      K2 * C2 * (∫ s in (0 : ℝ)..1,
        (1 / (n : ℝ) + s) ^ β2 * Real.exp (-(n * ((P.re - 1) * s)) / 2)) := by
    rw [show g = fun s => K1 * C1 * ((1 / (n : ℝ) + s) ^ β1 *
          Real.exp (-(n * ((P.re - 1) * s)) / 2)) + K2 * C2 * ((1 / (n : ℝ) + s) ^ β2 *
          Real.exp (-(n * ((P.re - 1) * s)) / 2)) by funext s; simp only [hg]; ring]
    rw [intervalIntegral.integral_add ((hi β1).const_mul _) ((hi β2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint : ∫ s in (0 : ℝ)..1, E s ≤ B * Real.exp 3 *
      (K1 * C1 * (edgeJ β1 (P.re - 1) * (n : ℝ) ^ (-β1 - 1)) +
        K2 * C2 * (edgeJ β2 (P.re - 1) * (n : ℝ) ^ (-β2 - 1)) + M * Real.exp (-q * n)) := by
    rw [hE, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hgint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, hgeq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_le_mul_of_nonneg_left hJ1 (mul_nonneg hK1 hC10)
    have := mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hK2 hC20)
    linarith
  have hpi : 0 < π := Real.pi_pos
  have hfin : 2 * π * ‖coeff f n‖ ≤ 2 * π * (splitD P β1 * K1 * (n : ℝ) ^ (-β1 - 1) +
      splitD P β2 * K2 * (n : ℝ) ^ (-β2 - 1) +
      (‖P‖ + 1) * Real.exp 3 * M / π *
        Real.exp (-((P.re - 1) * (δ / (4 * (‖P‖ + 1))) / 2) * n) +
      M * Real.exp (-Real.log ‖P‖ * n)) := by
    calc 2 * π * ‖coeff f n‖ ≤ 2 * (∫ s in (0 : ℝ)..1, E s) +
          2 * π * (M * Real.exp (-Real.log ‖P‖ * n)) := h
      _ ≤ 2 * (B * Real.exp 3 *
          (K1 * C1 * (edgeJ β1 (P.re - 1) * (n : ℝ) ^ (-β1 - 1)) +
            K2 * C2 * (edgeJ β2 (P.re - 1) * (n : ℝ) ^ (-β2 - 1)) + M * Real.exp (-q * n))) +
          2 * π * (M * Real.exp (-Real.log ‖P‖ * n)) := by gcongr
      _ = _ := by
          simp only [splitD, hB, hC1, hC2, hq, hs0]
          field_simp
  exact le_of_mul_le_mul_left hfin (by positivity)

/-! ### Weights with polynomially bounded ratios -/

/-- A positive weight on `(0, ∞)` with polynomially bounded ratios (a Potter-type bound):
`w(y) ≤ C · max(y/x, x/y)^κ · w(x)` for all `x, y > 0`. -/
structure PotterWeight (w : ℝ → ℝ) (C κ : ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < w x
  nonneg_κ : 0 ≤ κ
  bound : ∀ x y, 0 < x → 0 < y → w y ≤ C * max (y / x) (x / y) ^ κ * w x

lemma max_inv_rpow_le {a κ : ℝ} (ha : 0 < a) :
    max a a⁻¹ ^ κ ≤ a ^ κ + a⁻¹ ^ κ := by
  rcases le_total a a⁻¹ with h | h
  · rw [max_eq_right h]; have := Real.rpow_nonneg ha.le κ; linarith
  · rw [max_eq_left h]; have := Real.rpow_nonneg (inv_nonneg.mpr ha.le) κ; linarith

namespace PotterWeight

variable {w : ℝ → ℝ} {C κ : ℝ}

lemma one_le_C (hw : PotterWeight w C κ) : 1 ≤ C := by
  have h := hw.bound 1 1 one_pos one_pos
  rw [div_one, max_self, Real.one_rpow, mul_one] at h
  exact (le_mul_iff_one_le_left (hw.pos 1 one_pos)).mp h

/-- The key estimate: `r^α w(1/r) ≤ C w(x) (x^κ r^{α+κ} + x^{-κ} r^{α-κ})`. -/
lemma near (hw : PotterWeight w C κ) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (α : ℝ) :
    r ^ α * w r⁻¹ ≤ C * w x * (x ^ κ * r ^ (α + κ) + x ^ (-κ) * r ^ (α - κ)) := by
  have hxr : 0 < x * r := mul_pos hx hr
  have hb := hw.bound x r⁻¹ hx (inv_pos.mpr hr)
  have e1 : r⁻¹ / x = (x * r)⁻¹ := by field_simp
  have e2 : x / r⁻¹ = x * r := by field_simp
  rw [e1, e2, max_comm] at hb
  have hm := max_inv_rpow_le (κ := κ) hxr
  have hC0 : 0 ≤ C := zero_le_one.trans hw.one_le_C
  have hwx := (hw.pos x hx).le
  have hrα := Real.rpow_nonneg hr.le α
  have key1 : r ^ α * (x * r) ^ κ = x ^ κ * r ^ (α + κ) := by
    rw [Real.mul_rpow hx.le hr.le, Real.rpow_add hr]; ring
  have key2 : r ^ α * (x * r)⁻¹ ^ κ = x ^ (-κ) * r ^ (α - κ) := by
    rw [Real.inv_rpow hxr.le, ← Real.rpow_neg hxr.le, Real.mul_rpow hx.le hr.le, sub_eq_add_neg,
      Real.rpow_add hr]
    ring
  calc r ^ α * w r⁻¹ ≤ r ^ α * (C * max (x * r) (x * r)⁻¹ ^ κ * w x) :=
        mul_le_mul_of_nonneg_left hb hrα
    _ ≤ r ^ α * (C * ((x * r) ^ κ + (x * r)⁻¹ ^ κ) * w x) := by gcongr
    _ = C * w x * (r ^ α * (x * r) ^ κ + r ^ α * (x * r)⁻¹ ^ κ) := by ring
    _ = _ := by rw [key1, key2]

/-- Lower bound `w(1) ≤ C x^κ w(x)` for `x ≥ 1`. -/
lemma lower (hw : PotterWeight w C κ) {x : ℝ} (hx : 1 ≤ x) : w 1 ≤ C * x ^ κ * w x := by
  have hx0 : 0 < x := by linarith
  have hb := hw.bound x 1 hx0 one_pos
  have hm : max (1 / x) (x / 1) = x := by
    rw [div_one]; apply max_eq_right
    rw [div_le_iff₀ hx0]; nlinarith
  rwa [hm] at hb

/-- Upper bound `w(1/r) ≤ C w(1) r^{-κ}` for `0 < r ≤ 1`. -/
lemma upper_small (hw : PotterWeight w C κ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    w r⁻¹ ≤ C * w 1 * r ^ (-κ) := by
  have hb := hw.bound 1 r⁻¹ one_pos (inv_pos.mpr hr0)
  have hm : max (r⁻¹ / 1) (1 / r⁻¹) = r⁻¹ := by
    rw [div_one, one_div, inv_inv]; apply max_eq_left
    exact hr1.trans ((one_le_inv₀ hr0).mpr hr1)
  rw [hm, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le] at hb
  calc w r⁻¹ ≤ C * r ^ (-κ) * w 1 := hb
    _ = C * w 1 * r ^ (-κ) := by ring

end PotterWeight

/-- From the weighted hypothesis near `1` we get a (cruder) power bound near `1`. -/
lemma isBigO_rpow_of_weighted {f : ℂ → ℂ} {w : ℝ → ℝ} {φ η α C κ : ℝ}
    (hw : PotterWeight w C κ)
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * w ‖1 - z‖⁻¹)) :
    f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ (α - κ)) := by
  refine hO.trans (IsBigO.of_bound (C * w 1) ?_)
  have : ∀ᶠ z in 𝓝[Delta φ η] (1 : ℂ), z ∈ Delta φ η ∧ z ∈ ball (1 : ℂ) 1 :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 1 one_pos))
  filter_upwards [this] with z ⟨hzΔ, hz1⟩
  have hr0 : 0 < ‖1 - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hzΔ).symm)
  have hr1 : ‖1 - z‖ ≤ 1 := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp hz1).le
  have hb := hw.upper_small hr0 hr1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (hw.pos _ (inv_pos.mpr hr0)).le), Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  calc ‖1 - z‖ ^ α * w ‖1 - z‖⁻¹ ≤ ‖1 - z‖ ^ α * (C * w 1 * ‖1 - z‖ ^ (-κ)) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr0.le _)
    _ = C * w 1 * ‖1 - z‖ ^ (α - κ) := by rw [show α - κ = α + -κ by ring, Real.rpow_add hr0]; ring

/-- `n^{-α-1-κ} = O(n^{-α-1} w(n))`. -/
lemma rpow_isBigO_weight {w : ℝ → ℝ} {C κ : ℝ} (hw : PotterWeight w C κ) (α : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ (-α - 1 - κ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * w n) := by
  have hw1 := hw.pos 1 one_pos
  refine IsBigO.of_bound (C / w 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hl := hw.lower hn1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _), Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hnpos.le _) (hw.pos n hnpos).le), div_mul_eq_mul_div,
    le_div_iff₀ hw1]
  have e : (n : ℝ) ^ (-α - 1 - κ) * (n : ℝ) ^ κ = (n : ℝ) ^ (-α - 1) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  calc (n : ℝ) ^ (-α - 1 - κ) * w 1 ≤ (n : ℝ) ^ (-α - 1 - κ) * (C * (n : ℝ) ^ κ * w n) :=
        mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hnpos.le _)
    _ = C * ((n : ℝ) ^ (-α - 1 - κ) * (n : ℝ) ^ κ) * w n := by ring
    _ = C * ((n : ℝ) ^ (-α - 1) * w n) := by rw [e]; ring

/-! ### The weighted transfer theorems -/

set_option maxHeartbeats 2000000 in
/-- Common core of the weighted `O`- and `o`-transfers: a local bound with constant `C₀`
near `1` yields `|fₙ| ≤ C₀ D n^{-α-1} w(n) + R(n)` with `R = o(n^{-α-1} w(n))`, where `D`
does not depend on `C₀` or on the size of the neighbourhood. -/
theorem weighted_core {f : ℂ → ℂ} {w : ℝ → ℝ} {φ η φ1 η1 α C κ K' : ℝ} {P : ℂ}
    (hw : PotterWeight w C κ)
    (hφ : 0 < φ) (hφφ1 : φ ≤ φ1) (hφ1 : φ1 < π / 2) (hη1 : 0 < η1) (hη1η : η1 ≤ η)
    (hPre : 1 < P.re) (hPre1 : P.re - 1 ≤ 1) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hK'0 : 0 ≤ K') (hK' : ∀ z ∈ Delta φ1 η1, ‖f z‖ ≤ K' * ‖1 - z‖ ^ (α - κ))
    {C0 δ0 : ℝ} (hC00 : 0 ≤ C0) (hδ0 : 0 < δ0)
    (hloc : ∀ z ∈ Delta φ1 η1, ‖1 - z‖ < δ0 → ‖f z‖ ≤ C0 * (‖1 - z‖ ^ α * w ‖1 - z‖⁻¹)) :
    ∃ R : ℕ → ℝ, R =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * w n) ∧
      ∀ᶠ n : ℕ in atTop, ‖coeff f n‖ ≤
        C0 * (C * (splitD P (α + κ) + splitD P (α - κ))) * ((n : ℝ) ^ (-α - 1) * w n) + R n := by
  have hC0 : 0 ≤ C := zero_le_one.trans hw.one_le_C
  set δ := min δ0 (P.re - 1) with hδ
  have hδpos : 0 < δ := lt_min hδ0 (by linarith)
  have hδP : δ ≤ P.re - 1 := min_le_right _ _
  set M := K' * max (δ ^ (α - κ)) ((2 + η1) ^ (α - κ)) with hM
  have hM0 : 0 ≤ M := mul_nonneg hK'0 (le_max_of_le_left (Real.rpow_nonneg hδpos.le _))
  have hfar : ∀ z ∈ Delta φ1 η1, δ ≤ ‖1 - z‖ → ‖f z‖ ≤ M := by
    intro z hz hzδ
    have hup : ‖1 - z‖ ≤ 2 + η1 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 + η1 := by rw [norm_one]; linarith [hz.1]
    exact (hK' z hz).trans (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem hδpos hzδ hup) hK'0)
  have hB0 : 0 < ‖P‖ + 1 := by positivity
  have hR1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
  have hq0 : 0 < (P.re - 1) * (δ / (4 * (‖P‖ + 1))) / 2 := by
    have : 0 < P.re - 1 := by linarith
    positivity
  have hL0 : 0 < Real.log ‖P‖ := Real.log_pos hR1
  refine ⟨fun n => (‖P‖ + 1) * Real.exp 3 * M / π *
      Real.exp (-((P.re - 1) * (δ / (4 * (‖P‖ + 1))) / 2) * n) +
      M * Real.exp (-Real.log ‖P‖ * n), ?_, ?_⟩
  · have hpow := rpow_isBigO_weight hw α
    exact (((exp_neg_mul_isLittleO hq0 _).trans_isBigO hpow).const_mul_left _).add
      (((exp_neg_mul_isLittleO hL0 _).trans_isBigO hpow).const_mul_left _)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (‖P‖ + 1) / δ)
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnδ : 1 / (n : ℝ) ≤ δ / (4 * (‖P‖ + 1)) := by
    rw [div_le_div_iff₀ hnpos (by linarith)]
    have : 4 * (‖P‖ + 1) / δ < n := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    rw [div_lt_iff₀ hδpos] at this
    linarith
  have hwn := hw.pos n hnpos
  have hK1 : 0 ≤ C0 * C * w n * (n : ℝ) ^ κ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC00 hC0) hwn.le) (Real.rpow_nonneg hnpos.le _)
  have hK2 : 0 ≤ C0 * C * w n * (n : ℝ) ^ (-κ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC00 hC0) hwn.le) (Real.rpow_nonneg hnpos.le _)
  have hnear : ∀ z ∈ Delta φ1 η1, ‖1 - z‖ < δ →
      ‖f z‖ ≤ (C0 * C * w n * (n : ℝ) ^ κ) * ‖1 - z‖ ^ (α + κ) +
        (C0 * C * w n * (n : ℝ) ^ (-κ)) * ‖1 - z‖ ^ (α - κ) := by
    intro z hz hzδ
    have hr0 : 0 < ‖1 - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
    have h1 := hloc z hz (lt_of_lt_of_le hzδ (min_le_left _ _))
    have h2 := hw.near hr0 hnpos α
    calc ‖f z‖ ≤ C0 * (‖1 - z‖ ^ α * w ‖1 - z‖⁻¹) := h1
      _ ≤ C0 * (C * w n * ((n : ℝ) ^ κ * ‖1 - z‖ ^ (α + κ) +
            (n : ℝ) ^ (-κ) * ‖1 - z‖ ^ (α - κ))) := mul_le_mul_of_nonneg_left h2 hC00
      _ = _ := by ring
  have h := norm_coeff_le_split hφ hφφ1 hφ1 hη1 hη1η hPre hPre1 hPim hP hf hδpos hδP hn2 hnδ
    hK1 hK2 hM0 hnear hfar
  have e1 : (n : ℝ) ^ κ * (n : ℝ) ^ (-(α + κ) - 1) = (n : ℝ) ^ (-α - 1) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  have e2 : (n : ℝ) ^ (-κ) * (n : ℝ) ^ (-(α - κ) - 1) = (n : ℝ) ^ (-α - 1) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  have hfin : splitD P (α + κ) * (C0 * C * w n * (n : ℝ) ^ κ) * (n : ℝ) ^ (-(α + κ) - 1) +
      splitD P (α - κ) * (C0 * C * w n * (n : ℝ) ^ (-κ)) * (n : ℝ) ^ (-(α - κ) - 1) =
      C0 * (C * (splitD P (α + κ) + splitD P (α - κ))) * ((n : ℝ) ^ (-α - 1) * w n) := by
    calc _ = splitD P (α + κ) * C0 * C * w n * ((n : ℝ) ^ κ * (n : ℝ) ^ (-(α + κ) - 1)) +
          splitD P (α - κ) * C0 * C * w n * ((n : ℝ) ^ (-κ) * (n : ℝ) ^ (-(α - κ) - 1)) := by
          ring
      _ = _ := by rw [e1, e2]; ring
  linarith [h, hfin]

/-- **Weighted `O`-transfer.**  If `f` is analytic in `Δ(φ, η)`, `w` has polynomially bounded
ratios, and `f(z) = O(|1 - z|^α w(1/|1-z|))` as `z → 1` in `Δ`, then
`fₙ = O(n^{-α-1} w(n))`. -/
theorem transfer_bigO_weighted {f : ℂ → ℂ} {w : ℝ → ℝ} {φ η α C κ : ℝ}
    (hw : PotterWeight w C κ) (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * w ‖1 - z‖⁻¹)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * w n) := by
  obtain ⟨φ1, η1, P, hφφ1, hφ1, hη1, hη1η, hPre, hPre1, hPim, hP⟩ :=
    exists_contour_data hφ hφ' hη
  obtain ⟨K', hK'0, hK'⟩ :=
    exists_global_bound hφ hφφ1 hφ1 hη1 hη1η hf (isBigO_rpow_of_weighted hw hO)
  obtain ⟨C0, hC00, hC0b⟩ := hO.exists_nonneg
  have hloc := hC0b.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨δ0, hδ0, hloc⟩ := hloc
  have hloc' : ∀ z ∈ Delta φ1 η1, ‖1 - z‖ < δ0 →
      ‖f z‖ ≤ C0 * (‖1 - z‖ ^ α * w ‖1 - z‖⁻¹) := by
    intro z hz hzδ
    have hzΔ : z ∈ Delta φ η := Delta_subset hφ hφφ1.le hφ1 hη1η.le hz
    have hr0 : 0 < ‖1 - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
    have h := hloc (by rw [dist_eq_norm, norm_sub_rev]; exact hzδ) hzΔ
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (hw.pos _ (inv_pos.mpr hr0)).le)] at h
  obtain ⟨R, hR, hev⟩ := weighted_core hw hφ hφφ1.le hφ1 hη1 hη1η.le hPre hPre1 hPim hP hf
    hK'0 hK' hC00 hδ0 hloc'
  set D := C0 * (C * (splitD P (α + κ) + splitD P (α - κ)))
  have hbig : (fun n : ℕ => coeff f n) =O[atTop]
      (fun n : ℕ => D * ((n : ℝ) ^ (-α - 1) * w n) + R n) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hev] with n hn
    rw [one_mul]; exact hn.trans (le_abs_self _)
  exact hbig.trans (((isBigO_refl _ _).const_mul_left D).add hR.isBigO)

set_option maxHeartbeats 1000000 in
/-- **Weighted `o`-transfer.** -/
theorem transfer_littleO_weighted {f : ℂ → ℂ} {w : ℝ → ℝ} {φ η α C κ : ℝ}
    (hw : PotterWeight w C κ) (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * w ‖1 - z‖⁻¹)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * w n) := by
  obtain ⟨φ1, η1, P, hφφ1, hφ1, hη1, hη1η, hPre, hPre1, hPim, hP⟩ :=
    exists_contour_data hφ hφ' hη
  obtain ⟨K', hK'0, hK'⟩ :=
    exists_global_bound hφ hφφ1 hφ1 hη1 hη1η hf (isBigO_rpow_of_weighted hw ho.isBigO)
  have hC0 : 0 ≤ C := zero_le_one.trans hw.one_le_C
  set D := C * (splitD P (α + κ) + splitD P (α - κ)) with hD
  have hD0 : 0 ≤ D := mul_nonneg hC0 (add_nonneg (splitD_nonneg hPre hPim _)
    (splitD_nonneg hPre hPim _))
  rw [isLittleO_iff]
  intro c hc
  set e := c / (2 * (D + 1)) with he
  have he0 : 0 < e := div_pos hc (by linarith)
  have heD : e * D ≤ c / 2 := by
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hloc := ho.def he0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨δ0, hδ0, hloc⟩ := hloc
  have hloc' : ∀ z ∈ Delta φ1 η1, ‖1 - z‖ < δ0 →
      ‖f z‖ ≤ e * (‖1 - z‖ ^ α * w ‖1 - z‖⁻¹) := by
    intro z hz hzδ
    have hzΔ : z ∈ Delta φ η := Delta_subset hφ hφφ1.le hφ1 hη1η.le hz
    have hr0 : 0 < ‖1 - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (ne_one_of_mem_Delta hz).symm)
    have h := hloc (by rw [dist_eq_norm, norm_sub_rev]; exact hzδ) hzΔ
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (hw.pos _ (inv_pos.mpr hr0)).le)] at h
  obtain ⟨R, hR, hev⟩ := weighted_core hw hφ hφφ1.le hφ1 hη1 hη1η.le hPre hPre1 hPim hP hf
    hK'0 hK' he0.le hδ0 hloc'
  filter_upwards [hev, hR.def (show 0 < c / 2 by positivity), eventually_gt_atTop 0]
    with n hn hRn hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hg0 : 0 ≤ (n : ℝ) ^ (-α - 1) * w n :=
    mul_nonneg (Real.rpow_nonneg hnpos.le _) (hw.pos n hnpos).le
  rw [Real.norm_of_nonneg hg0] at hRn ⊢
  have hRn' : R n ≤ c / 2 * ((n : ℝ) ^ (-α - 1) * w n) := (le_abs_self _).trans hRn
  calc ‖coeff f n‖ ≤ e * D * ((n : ℝ) ^ (-α - 1) * w n) + R n := hn
    _ ≤ c / 2 * ((n : ℝ) ^ (-α - 1) * w n) + c / 2 * ((n : ℝ) ^ (-α - 1) * w n) := by
        gcongr
    _ = c * ((n : ℝ) ^ (-α - 1) * w n) := by ring

end SingularityAnalysis
