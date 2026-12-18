module

public import SingularityAnalysis.Estimates

/-!
# The basic transfer theorems (Section 2 of Flajolet–Odlyzko)

* `transfer_bigO`   — **Theorem 1** (`O`-transfer):
  `f` analytic in `Δ(φ, η)`, `f(z) = O(|1 - z|^α)` as `z → 1` in `Δ` ⟹ `fₙ = O(n^{-α-1})`.
* `transfer_littleO` — **Corollary 1** (`o`-transfer).

Both follow from the master estimate `two_pi_norm_coeff_le`, which bounds `2π |fₙ|` by
the contributions of the two edges and the arc of the Δ-contour.
-/

open Complex Set Filter Topology Metric Asymptotics MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

@[expose] public noncomputable section
namespace SingularityAnalysis

/-- Choice of the auxiliary data `φ₁, η₁, P` for a given Δ-domain `Δ(φ, η)`. -/
theorem exists_contour_data {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) :
    ∃ φ1 η1 : ℝ, ∃ P : ℂ, φ < φ1 ∧ φ1 < π / 2 ∧ 0 < η1 ∧ η1 < η ∧
      1 < P.re ∧ P.re - 1 ≤ 1 ∧ 0 < P.im ∧ P ∈ Delta φ1 η1 := by
  set φ1 := (φ + π / 2) / 2 with hφ1
  set η1 := min (η / 2) 1 with hη1
  have hη10 : 0 < η1 := lt_min (by linarith) one_pos
  have hη1η : η1 < η := (min_le_left _ _).trans_lt (by linarith)
  have hη11 : η1 ≤ 1 := min_le_right _ _
  have hc : 0 < Real.cos φ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 : Real.cos φ1 ≤ 1 := Real.cos_le_one _
  have hs1 : Real.sin φ1 ≤ 1 := Real.sin_le_one _
  set ε := η1 * Real.cos φ1 / 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ η1 / 4 := by rw [hε]; nlinarith
  refine ⟨φ1, η1, (1 + ε : ℝ) + (η1 / 2 : ℝ) * I, by linarith, by linarith, hη10, hη1η,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · calc ‖((1 + ε : ℝ) : ℂ) + (η1 / 2 : ℝ) * I‖
        ≤ ‖((1 + ε : ℝ) : ℂ)‖ + ‖((η1 / 2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = (1 + ε) + η1 / 2 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      _ < 1 + η1 := by linarith
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [abs_of_pos (by linarith)]
    have hsφ : 0 < Real.sin φ1 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hε]
    nlinarith [mul_pos (show (0 : ℝ) < 2 - Real.sin φ1 by linarith) (mul_pos hη10 hc)]

/-- Pointwise bounds on (both) edges of the contour. -/
theorem edge_pointwise {φ1 η1 : ℝ} {P : ℂ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2) (hη1 : 0 < η1)
    (hPre : 1 < P.re) (hPre1 : P.re - 1 ≤ 1) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z = edgePt n P s ∨ z = conj (edgePt n P s)) (α : ℝ) :
    z ∈ Delta φ1 η1 ∧ ‖1 - z‖ ≤ (‖P‖ + 1) * (1 / n + s) ∧
      ‖1 - z‖ ^ α ≤ max (edgeC P ^ α) ((‖P‖ + 1) ^ α) * (1 / n + s) ^ α ∧
      1 / ‖z‖ ^ (n + 1) ≤ Real.exp 3 * Real.exp (-(n * ((P.re - 1) * s)) / 2) := by
  obtain ⟨hmem, hnorm, hlow, hup⟩ := edge_bounds hφ1 hφ1' hη1 hPre hPim hP hn hs
  have hnz : ‖z‖ = ‖edgePt n P s‖ := by
    rcases hz with rfl | rfl
    · rfl
    · exact Complex.norm_conj _
  have h1z : ‖1 - z‖ = ‖1 - edgePt n P s‖ := by
    rcases hz with rfl | rfl
    · rfl
    · rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
  have hzmem : z ∈ Delta φ1 η1 := by
    rcases hz with rfl | rfl
    · exact hmem
    · exact conj_mem_Delta.mpr hmem
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hinvpos : (0 : ℝ) < 1 / n := by positivity
  have hX : 0 < 1 / (n : ℝ) + s := by linarith [hs.1]
  refine ⟨hzmem, h1z ▸ hup, ?_, ?_⟩
  · rw [h1z]
    exact rpow_le_of_two_sided hX (edgeC_pos (by linarith) hPim) hlow hup
  · have hx0 : 0 ≤ (P.re - 1) * s := mul_nonneg (by linarith) hs.1
    have hx1 : (P.re - 1) * s ≤ 1 := by nlinarith [hs.1, hs.2]
    have hpos : 0 < 1 - 1 / (n : ℝ) + (P.re - 1) * s := by
      have := apex_pos hn; unfold apex at this; linarith
    calc 1 / ‖z‖ ^ (n + 1) ≤ 1 / (1 - 1 / (n : ℝ) + (P.re - 1) * s) ^ (n + 1) := by
          apply one_div_le_one_div_of_le (pow_pos hpos _)
          exact pow_le_pow_left₀ hpos.le (hnz ▸ hnorm) _
      _ ≤ _ := one_div_pow_le_exp hn hx0 hx1

/-- **Master estimate.**  For `n ≥ 2`, `2π |fₙ| ≤ 2 ∫₀¹ E + 2π C_arc` whenever `E` bounds the
integrand on the two edges and `C_arc` bounds it on the arc. -/
theorem two_pi_norm_coeff_le {f : ℂ → ℂ} {φ η φ1 η1 : ℝ} {P : ℂ}
    (hφ : 0 < φ) (hφφ1 : φ ≤ φ1) (hφ1 : φ1 < π / 2) (hη1 : 0 < η1) (hη1η : η1 ≤ η)
    (hPre : 1 < P.re) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    (hf : DifferentiableOn ℂ f (Delta φ η)) {n : ℕ} (hn : 2 ≤ n)
    {E : ℝ → ℝ} (hE : IntervalIntegrable E volume 0 1)
    (hEdge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (z = edgePt n P s ∨ z = conj (edgePt n P s)) →
      ‖f z‖ / ‖z‖ ^ (n + 1) * (‖P‖ + 1) ≤ E s)
    {Carc : ℝ}
    (hArc : ∀ θ ∈ Icc (arg P) (2 * π - arg P),
      ‖f (circleMap 0 ‖P‖ θ)‖ / ‖P‖ ^ (n + 1) * ‖P‖ ≤ Carc) :
    2 * π * ‖coeff f n‖ ≤ 2 * (∫ s in (0 : ℝ)..1, E s) + 2 * π * Carc := by
  have hφ1pos : 0 < φ1 := lt_of_lt_of_le hφ hφφ1
  have hη : 0 < η := lt_of_lt_of_le hη1 hη1η
  have hC : deltaContour (apex n) P ⊆ Delta φ η :=
    (deltaContour_subset hφ1pos hφ1 hη1 hPre hPim hP hn).trans
      (Delta_subset hφ hφφ1 hφ1 hη1η)
  have hcauchy := coeff_eq_deltaContourInt (isOpen_Delta φ η)
    (starConvex_Delta hφ (by linarith) hη) (zero_mem_Delta hφ (by linarith) hη) hf
    (apex_pos hn) (by linarith) hPim hC n
  have hnorm : ‖deltaContourInt (fun z => f z / z ^ (n + 1)) (apex n) P‖ =
      2 * π * ‖coeff f n‖ := by
    rw [hcauchy, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    simp [abs_of_pos Real.pi_pos]
  rw [← hnorm]
  have hP0 : P ≠ 0 := by rintro rfl; norm_num at hPre
  have hR : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  -- the two edges
  have hseg1 : ‖segInt (fun z => f z / z ^ (n + 1)) (apex n) P‖ ≤ ∫ s in (0 : ℝ)..1, E s := by
    unfold segInt
    refine norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun s hs => ?_) hE
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have h := hEdge s hs' (edgePt n P s) (Or.inl rfl)
    have hPa : ‖P - (apex n : ℂ)‖ ≤ ‖P‖ + 1 := by
      calc ‖P - (apex n : ℂ)‖ ≤ ‖P‖ + ‖(apex n : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖P‖ + 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (apex_pos hn).le]
            linarith [apex_lt_one (n := n) (by omega)]
    calc ‖f (↑(apex n) + ↑s * (P - ↑(apex n))) / (↑(apex n) + ↑s * (P - ↑(apex n))) ^ (n + 1) *
          (P - ↑(apex n))‖
        = ‖f (edgePt n P s)‖ / ‖edgePt n P s‖ ^ (n + 1) * ‖P - (apex n : ℂ)‖ := by
          rw [norm_mul, norm_div, norm_pow]; rfl
      _ ≤ ‖f (edgePt n P s)‖ / ‖edgePt n P s‖ ^ (n + 1) * (‖P‖ + 1) := by gcongr
      _ ≤ E s := h
  have hseg2 : ‖segInt (fun z => f z / z ^ (n + 1)) (apex n) (conj P)‖ ≤
      ∫ s in (0 : ℝ)..1, E s := by
    unfold segInt
    refine norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun s hs => ?_) hE
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have h := hEdge s hs' (conj (edgePt n P s)) (Or.inr rfl)
    have hPa : ‖conj P - (apex n : ℂ)‖ ≤ ‖P‖ + 1 := by
      calc ‖conj P - (apex n : ℂ)‖ ≤ ‖conj P‖ + ‖(apex n : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖P‖ + 1 := by
            rw [Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (apex_pos hn).le]
            linarith [apex_lt_one (n := n) (by omega)]
    rw [← conj_edgePt]
    calc ‖f (conj (edgePt n P s)) / (conj (edgePt n P s)) ^ (n + 1) * (conj P - ↑(apex n))‖
        = ‖f (conj (edgePt n P s))‖ / ‖conj (edgePt n P s)‖ ^ (n + 1) *
            ‖conj P - (apex n : ℂ)‖ := by
          rw [norm_mul, norm_div, norm_pow]
      _ ≤ ‖f (conj (edgePt n P s))‖ / ‖conj (edgePt n P s)‖ ^ (n + 1) * (‖P‖ + 1) := by
          gcongr
      _ ≤ E s := h
  -- the arc
  have hCarc : 0 ≤ Carc :=
    le_trans (by positivity) (hArc (arg P) ⟨le_rfl, arg_le_two_pi_sub_arg P⟩)
  have harc : ‖arcInt (fun z => f z / z ^ (n + 1)) ‖P‖ (arg P) (2 * π - arg P)‖ ≤
      2 * π * Carc := by
    unfold arcInt
    have h := norm_integral_le_of_norm_le_const (a := arg P) (b := 2 * π - arg P) (C := Carc)
      (f := fun θ => f (circleMap 0 ‖P‖ θ) / circleMap 0 ‖P‖ θ ^ (n + 1) *
        (circleMap 0 ‖P‖ θ * I)) ?_
    · refine h.trans ?_
      have h0 : 0 ≤ arg P := Complex.arg_nonneg_iff.mpr hPim.le
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * π - arg P - arg P by
        linarith [arg_le_two_pi_sub_arg P])]
      nlinarith [mul_nonneg hCarc h0]
    · intro θ hθ
      rw [uIoc_of_le (arg_le_two_pi_sub_arg P)] at hθ
      have := hArc θ ⟨hθ.1.le, hθ.2⟩
      beta_reduce
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hR]
      exact this
  unfold deltaContourInt
  calc ‖segInt _ (apex n) P + arcInt _ ‖P‖ (arg P) (2 * π - arg P) - segInt _ (apex n) (conj P)‖
      ≤ ‖segInt (fun z => f z / z ^ (n + 1)) (apex n) P‖ +
        ‖arcInt (fun z => f z / z ^ (n + 1)) ‖P‖ (arg P) (2 * π - arg P)‖ +
        ‖segInt (fun z => f z / z ^ (n + 1)) (apex n) (conj P)‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (∫ s in (0 : ℝ)..1, E s) + 2 * π * Carc + ∫ s in (0 : ℝ)..1, E s := by gcongr
    _ = 2 * (∫ s in (0 : ℝ)..1, E s) + 2 * π * Carc := by ring

/-- Bound on the arc from a global bound `|f(z)| ≤ K |1 - z|^α`. -/
theorem arc_bound {f : ℂ → ℂ} {φ1 η1 K α : ℝ} {P : ℂ} (hφ1 : 0 < φ1) (hφ1' : φ1 < π / 2)
    (hPre : 1 < P.re) (hPim : 0 < P.im) (hP : P ∈ Delta φ1 η1)
    (hK : ∀ z ∈ Delta φ1 η1, ‖f z‖ ≤ K * ‖1 - z‖ ^ α) (n : ℕ) :
    ∀ θ ∈ Icc (arg P) (2 * π - arg P),
      ‖f (circleMap 0 ‖P‖ θ)‖ / ‖P‖ ^ (n + 1) * ‖P‖ ≤
        K * max ((‖P‖ - 1) ^ α) ((‖P‖ + 1) ^ α) * Real.exp (-Real.log ‖P‖ * n) := by
  intro θ hθ
  have hR1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
  have hR : 0 < ‖P‖ := by linarith
  have hR' : ‖P‖ ≠ 0 := hR.ne'
  have hz : circleMap 0 ‖P‖ θ ∈ Delta φ1 η1 := arc_mem_Delta hφ1 hφ1' (by linarith) hPim hP hθ
  have hzn : ‖circleMap 0 ‖P‖ θ‖ = ‖P‖ := by simp [norm_circleMap_zero]
  have h1 : ‖P‖ - 1 ≤ ‖1 - circleMap 0 ‖P‖ θ‖ := by
    have := norm_sub_norm_le (circleMap 0 ‖P‖ θ) 1
    rw [norm_sub_rev, norm_one, hzn] at this; linarith
  have h2 : ‖1 - circleMap 0 ‖P‖ θ‖ ≤ ‖P‖ + 1 := by
    calc ‖1 - circleMap 0 ‖P‖ θ‖ ≤ ‖(1 : ℂ)‖ + ‖circleMap 0 ‖P‖ θ‖ := norm_sub_le _ _
      _ = ‖P‖ + 1 := by rw [norm_one, hzn]; ring
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have h3 := hK _ hz
    have : K * ‖1 - circleMap 0 ‖P‖ θ‖ ^ α < 0 :=
      mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by linarith) _)
    linarith [norm_nonneg (f (circleMap 0 ‖P‖ θ))]
  have hfz : ‖f (circleMap 0 ‖P‖ θ)‖ ≤ K * max ((‖P‖ - 1) ^ α) ((‖P‖ + 1) ^ α) :=
    (hK _ hz).trans (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem (by linarith) h1 h2) hK0)
  rw [← inv_pow_eq_exp hR]
  calc ‖f (circleMap 0 ‖P‖ θ)‖ / ‖P‖ ^ (n + 1) * ‖P‖ =
        ‖f (circleMap 0 ‖P‖ θ)‖ * (‖P‖ ^ n)⁻¹ := by
        rw [pow_succ]; field_simp
    _ ≤ K * max ((‖P‖ - 1) ^ α) ((‖P‖ + 1) ^ α) * (‖P‖ ^ n)⁻¹ := by gcongr

/-- **Theorem 1 (O-transfer).** Assume `f` is analytic in `Δ(φ, η)` and
`f(z) = O(|1 - z|^α)` as `z → 1` in `Δ(φ, η)`. Then `[zⁿ] f(z) = O(n^{-α-1})`. -/
theorem transfer_bigO {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  obtain ⟨φ1, η1, P, hφφ1, hφ1, hη1, hη1η, hPre, hPre1, hPim, hP⟩ :=
    exists_contour_data hφ hφ' hη
  obtain ⟨K, hK0, hK⟩ := exists_global_bound hφ hφφ1 hφ1 hη1 hη1η hf hO
  have hφ1pos : 0 < φ1 := by linarith
  have hε0 : 0 < P.re - 1 := by linarith
  set Cα := max (edgeC P ^ α) ((‖P‖ + 1) ^ α) with hCα
  have hCα0 : 0 ≤ Cα := le_max_of_le_left (Real.rpow_nonneg (edgeC_pos (by linarith) hPim).le _)
  set A := max ((‖P‖ - 1) ^ α) ((‖P‖ + 1) ^ α) with hA
  have hR1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
  set L := Real.log ‖P‖ with hL
  have hL0 : 0 < L := Real.log_pos hR1
  set C1 := 2 * ((‖P‖ + 1) * (K * Cα * Real.exp 3) * edgeJ α (P.re - 1)) / (2 * π) with hC1
  set C2 := K * A with hC2
  have hmain : ∀ n : ℕ, 2 ≤ n →
      ‖coeff f n‖ ≤ C1 * (n : ℝ) ^ (-α - 1) + C2 * Real.exp (-L * n) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hinvpos : (0 : ℝ) < 1 / n := by positivity
    set E : ℝ → ℝ := fun s => (‖P‖ + 1) * (K * Cα * Real.exp 3) *
      ((1 / (n : ℝ) + s) ^ α * Real.exp (-(n * ((P.re - 1) * s)) / 2)) with hE
    have hEint : IntervalIntegrable E volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ (by fun_prop))
      refine ContinuousOn.rpow_const (by fun_prop) (fun s hs => Or.inl ?_)
      linarith [hs.1]
    have hEdge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (z = edgePt n P s ∨ z = conj (edgePt n P s)) →
        ‖f z‖ / ‖z‖ ^ (n + 1) * (‖P‖ + 1) ≤ E s := by
      intro s hs z hz
      obtain ⟨hzmem, -, hpow, hdec⟩ :=
        edge_pointwise hφ1pos hφ1 hη1 hPre hPre1 hPim hP hn hs hz α
      rw [← hCα] at hpow
      have hfz := hK z hzmem
      calc ‖f z‖ / ‖z‖ ^ (n + 1) * (‖P‖ + 1) = ‖f z‖ * (1 / ‖z‖ ^ (n + 1)) * (‖P‖ + 1) := by
            ring
        _ ≤ (K * (Cα * (1 / (n : ℝ) + s) ^ α)) *
              (Real.exp 3 * Real.exp (-(n * ((P.re - 1) * s)) / 2)) * (‖P‖ + 1) := by
            have H1 : ‖f z‖ ≤ K * (Cα * (1 / (n : ℝ) + s) ^ α) :=
              hfz.trans (mul_le_mul_of_nonneg_left hpow hK0)
            have hX0 : 0 ≤ K * (Cα * (1 / (n : ℝ) + s) ^ α) := (norm_nonneg _).trans H1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul H1 hdec (by positivity) hX0) (by positivity)
        _ = E s := by simp only [hE]; ring
    have hArc := arc_bound (n := n) hφ1pos hφ1 hPre hPim hP hK
    rw [← hA, ← hL] at hArc
    have h := two_pi_norm_coeff_le hφ hφφ1.le hφ1 hη1 hη1η.le hPre hPim hP hf hn hEint hEdge hArc
    have hint : ∫ s in (0 : ℝ)..1, E s ≤
        (‖P‖ + 1) * (K * Cα * Real.exp 3) * (edgeJ α (P.re - 1) * (n : ℝ) ^ (-α - 1)) := by
      rw [hE, intervalIntegral.integral_const_mul]
      have hJ := integral_edge_le α hε0 (n := n) (by omega)
      have hc0 : 0 ≤ (‖P‖ + 1) * (K * Cα * Real.exp 3) :=
        mul_nonneg (by linarith [norm_nonneg P]) (mul_nonneg (mul_nonneg hK0 hCα0)
          (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left hJ hc0
    have hpi : 0 < 2 * π := by positivity
    have hfin : 2 * π * ‖coeff f n‖ ≤ 2 * π * (C1 * (n : ℝ) ^ (-α - 1) + C2 * Real.exp (-L * n)) := by
      calc 2 * π * ‖coeff f n‖ ≤ 2 * (∫ s in (0 : ℝ)..1, E s) +
            2 * π * (K * A * Real.exp (-L * n)) := h
        _ ≤ 2 * ((‖P‖ + 1) * (K * Cα * Real.exp 3) * (edgeJ α (P.re - 1) * (n : ℝ) ^ (-α - 1))) +
            2 * π * (K * A * Real.exp (-L * n)) := by gcongr
        _ = 2 * π * (C1 * (n : ℝ) ^ (-α - 1) + C2 * Real.exp (-L * n)) := by
            rw [hC1, hC2]; field_simp
    exact le_of_mul_le_mul_left hfin hpi
  have hbig : (fun n : ℕ => coeff f n) =O[atTop]
      (fun n : ℕ => C1 * (n : ℝ) ^ (-α - 1) + C2 * Real.exp (-L * n)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [one_mul]
    exact (hmain n hn).trans (le_abs_self _)
  refine hbig.trans ?_
  refine IsBigO.add ((isBigO_refl _ _).const_mul_left C1) ?_
  exact ((exp_neg_mul_isLittleO hL0 (-α - 1)).isBigO).const_mul_left C2

set_option maxHeartbeats 1000000 in
/-- **Corollary 1 (o-transfer).** Assume `f` is analytic in `Δ(φ, η)` and
`f(z) = o(|1 - z|^α)` as `z → 1` in `Δ(φ, η)`. Then `[zⁿ] f(z) = o(n^{-α-1})`. -/
theorem transfer_littleO {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  obtain ⟨φ1, η1, P, hφφ1, hφ1, hη1, hη1η, hPre, hPre1, hPim, hP⟩ :=
    exists_contour_data hφ hφ' hη
  obtain ⟨K, hK0, hK⟩ := exists_global_bound hφ hφφ1 hφ1 hη1 hη1η hf ho.isBigO
  have hφ1pos : 0 < φ1 := by linarith
  have hε0 : 0 < P.re - 1 := by linarith
  set B := ‖P‖ + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [norm_nonneg P]
  set Cα := max (edgeC P ^ α) (B ^ α) with hCα
  have hCα0 : 0 ≤ Cα := le_max_of_le_left (Real.rpow_nonneg (edgeC_pos (by linarith) hPim).le _)
  set A := max ((‖P‖ - 1) ^ α) ((‖P‖ + 1) ^ α) with hA
  have hR1 : 1 < ‖P‖ := lt_of_lt_of_le hPre (Complex.re_le_norm P)
  set L := Real.log ‖P‖ with hL
  have hL0 : 0 < L := Real.log_pos hR1
  set J := edgeJ α (P.re - 1) with hJ
  have hJ0 : 0 ≤ J := edgeJ_nonneg α hε0
  set M1 := 2 * (B * Cα * Real.exp 3 * J) / (2 * π) with hM1
  have hM10 : 0 ≤ M1 := by
    rw [hM1]
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hCα0)
      (Real.exp_pos _).le) hJ0)
  rw [isLittleO_iff]
  intro c hc
  -- choose the `ε` of the paper's `ε-δ` argument
  set e := c / (2 * (M1 + 1)) with he
  have he0 : 0 < e := div_pos hc (by linarith)
  have heM : e * M1 ≤ c / 2 := by
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ z ∈ Delta φ η, dist z 1 < δ → ‖f z‖ ≤ e * ‖1 - z‖ ^ α := by
    have := ho.def he0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ, h⟩ := this
    refine ⟨δ, hδ, fun z hz hd => ?_⟩
    have := h hd hz
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at this
  set s0 := δ / (4 * B) with hs0
  have hs00 : 0 < s0 := div_pos hδ (by linarith)
  set M2 := max (s0 ^ α) ((2 : ℝ) ^ α) with hM2
  have hM20 : 0 ≤ M2 := le_max_of_le_right (Real.rpow_nonneg (by norm_num) _)
  set q := (P.re - 1) * s0 / 2 with hq
  have hq0 : 0 < q := by have := mul_pos hε0 hs00; rw [hq]; linarith
  set T : ℕ → ℝ := fun n =>
    (2 * (B * (K * Cα * M2 * Real.exp 3) * Real.exp (-q * n)) +
      2 * π * (K * A * Real.exp (-L * n))) / (2 * π) with hT
  have hTo : T =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
    have h1 := exp_neg_mul_isLittleO hq0 (-α - 1)
    have h2 := exp_neg_mul_isLittleO hL0 (-α - 1)
    have := ((h1.const_mul_left (2 * (B * (K * Cα * M2 * Real.exp 3)))).add
      (h2.const_mul_left (2 * π * (K * A)))).const_mul_left (1 / (2 * π))
    refine this.congr' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [hT]; ring
  have hTev := hTo.def (show 0 < c / 2 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / δ)
  filter_upwards [hTev, eventually_ge_atTop (max N 2)] with n hTn hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hinvpos : (0 : ℝ) < 1 / n := by positivity
  have hninv : 1 / (n : ℝ) ≤ δ / (4 * B) := by
    rw [div_le_div_iff₀ hnpos (by linarith)]
    have : 4 * B / δ < n := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    rw [div_lt_iff₀ hδ] at this
    linarith
  set E : ℝ → ℝ := fun s => B * Real.exp 3 * Cα *
    (e * ((1 / (n : ℝ) + s) ^ α * Real.exp (-(n * ((P.re - 1) * s)) / 2)) +
      K * M2 * Real.exp (-q * n)) with hE
  have hi1 : IntervalIntegrable (fun s : ℝ =>
      (1 / (n : ℝ) + s) ^ α * Real.exp (-(n * ((P.re - 1) * s)) / 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.rpow_const (by fun_prop) (fun s hs => Or.inl ?_)
    linarith [hs.1]
  have hEint : IntervalIntegrable E volume 0 1 := by
    rw [hE]
    exact ((hi1.const_mul e).add intervalIntegrable_const).const_mul _
  have hEdge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (z = edgePt n P s ∨ z = conj (edgePt n P s)) →
      ‖f z‖ / ‖z‖ ^ (n + 1) * B ≤ E s := by
    intro s hs z hz
    obtain ⟨hzmem, hup, hpow, hdec⟩ :=
      edge_pointwise hφ1pos hφ1 hη1 hPre hPre1 hPim hP hn2 hs hz α
    rw [← hB] at hup hpow
    rw [← hCα] at hpow
    have hzΔ : z ∈ Delta φ η := Delta_subset hφ hφφ1.le hφ1 hη1η.le hzmem
    have hX : 0 < 1 / (n : ℝ) + s := by linarith [hs.1]
    have hrp : 0 ≤ (1 / (n : ℝ) + s) ^ α := Real.rpow_nonneg hX.le _
    have hfirst : 0 ≤ e * ((1 / (n : ℝ) + s) ^ α * Real.exp (-(n * ((P.re - 1) * s)) / 2)) :=
      mul_nonneg he0.le (mul_nonneg hrp (Real.exp_pos _).le)
    have hsecond : 0 ≤ K * M2 * Real.exp (-q * n) :=
      mul_nonneg (mul_nonneg hK0 hM20) (Real.exp_pos _).le
    have hBEC : 0 ≤ B * Real.exp 3 * Cα :=
      mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hCα0
    have hEs : E s = B * Real.exp 3 * Cα *
        (e * ((1 / (n : ℝ) + s) ^ α * Real.exp (-(n * ((P.re - 1) * s)) / 2)) +
          K * M2 * Real.exp (-q * n)) := by simp only [hE]
    rw [hEs]
    rcases lt_or_ge s s0 with hss | hss
    · -- near the singularity: use the `o`-hypothesis
      have hd : dist z 1 < δ := by
        rw [dist_eq_norm, norm_sub_rev]
        calc ‖1 - z‖ ≤ B * (1 / n + s) := hup
          _ < B * (δ / (4 * B) + δ / (4 * B)) := by
              apply mul_lt_mul_of_pos_left _ (by linarith)
              linarith
          _ = δ / 2 := by field_simp; ring
          _ < δ := by linarith
      have hfz := hδf z hzΔ hd
      calc ‖f z‖ / ‖z‖ ^ (n + 1) * B = ‖f z‖ * (1 / ‖z‖ ^ (n + 1)) * B := by ring
        _ ≤ (e * (Cα * (1 / (n : ℝ) + s) ^ α)) *
              (Real.exp 3 * Real.exp (-(n * ((P.re - 1) * s)) / 2)) * B := by
            have H1 : ‖f z‖ ≤ e * (Cα * (1 / (n : ℝ) + s) ^ α) :=
              hfz.trans (mul_le_mul_of_nonneg_left hpow he0.le)
            have hX0 : 0 ≤ e * (Cα * (1 / (n : ℝ) + s) ^ α) := (norm_nonneg _).trans H1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul H1 hdec (by positivity) hX0) (by linarith)
        _ = B * Real.exp 3 * Cα *
              (e * ((1 / (n : ℝ) + s) ^ α * Real.exp (-(n * ((P.re - 1) * s)) / 2))) := by ring
        _ ≤ _ := by
            have := mul_nonneg hBEC hsecond
            linarith
    · -- away from the singularity: global bound and exponential smallness
      have hfz := hK z hzmem
      have hXle : 1 / (n : ℝ) + s ≤ 2 := by
        have : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hnpos]; exact_mod_cast (show 1 ≤ n by omega)
        linarith [hs.2]
      have hrp2 : (1 / (n : ℝ) + s) ^ α ≤ M2 :=
        rpow_le_max_of_mem hs00 (by linarith) hXle
      have hdec2 : Real.exp (-(n * ((P.re - 1) * s)) / 2) ≤ Real.exp (-q * n) := by
        apply Real.exp_le_exp.mpr
        have : (P.re - 1) * s0 ≤ (P.re - 1) * s := mul_le_mul_of_nonneg_left hss hε0.le
        have h2 := mul_le_mul_of_nonneg_left this hnpos.le
        rw [hq]
        linarith
      calc ‖f z‖ / ‖z‖ ^ (n + 1) * B = ‖f z‖ * (1 / ‖z‖ ^ (n + 1)) * B := by ring
        _ ≤ (K * (Cα * M2)) * (Real.exp 3 * Real.exp (-q * n)) * B := by
            have H1 : ‖f z‖ ≤ K * (Cα * M2) := hfz.trans (mul_le_mul_of_nonneg_left
                (hpow.trans (mul_le_mul_of_nonneg_left hrp2 hCα0)) hK0)
            have hX0 : 0 ≤ K * (Cα * M2) := (norm_nonneg _).trans H1
            have H2 : 1 / ‖z‖ ^ (n + 1) ≤ Real.exp 3 * Real.exp (-q * n) :=
              hdec.trans (mul_le_mul_of_nonneg_left hdec2 (Real.exp_pos _).le)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul H1 H2 (by positivity) hX0) (by linarith)
        _ = B * Real.exp 3 * Cα * (K * M2 * Real.exp (-q * n)) := by ring
        _ ≤ _ := by
            have := mul_nonneg hBEC hfirst
            linarith
  have hArc := arc_bound (n := n) hφ1pos hφ1 hPre hPim hP hK
  rw [← hA, ← hL] at hArc
  have hEdge' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (z = edgePt n P s ∨ z = conj (edgePt n P s)) →
      ‖f z‖ / ‖z‖ ^ (n + 1) * (‖P‖ + 1) ≤ E s := by
    intro s hs z hz; rw [← hB]; exact hEdge s hs z hz
  have h := two_pi_norm_coeff_le hφ hφφ1.le hφ1 hη1 hη1η.le hPre hPim hP hf hn2 hEint hEdge' hArc
  have hint : ∫ s in (0 : ℝ)..1, E s ≤ B * Real.exp 3 * Cα *
      (e * (J * (n : ℝ) ^ (-α - 1)) + K * M2 * Real.exp (-q * n)) := by
    rw [hE, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi1.const_mul e) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
    have hJn := integral_edge_le α hε0 (n := n) (by omega)
    rw [← hJ] at hJn
    have hBEC : 0 ≤ B * Real.exp 3 * Cα :=
      mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hCα0
    apply mul_le_mul_of_nonneg_left _ hBEC
    have := mul_le_mul_of_nonneg_left hJn he0.le
    linarith
  have hpi : 0 < 2 * π := by positivity
  have hbound : ‖coeff f n‖ ≤ e * M1 * (n : ℝ) ^ (-α - 1) + T n := by
    have hfin : 2 * π * ‖coeff f n‖ ≤ 2 * π * (e * M1 * (n : ℝ) ^ (-α - 1) + T n) := by
      calc 2 * π * ‖coeff f n‖ ≤ 2 * (∫ s in (0 : ℝ)..1, E s) +
            2 * π * (K * A * Real.exp (-L * n)) := h
        _ ≤ 2 * (B * Real.exp 3 * Cα *
              (e * (J * (n : ℝ) ^ (-α - 1)) + K * M2 * Real.exp (-q * n))) +
            2 * π * (K * A * Real.exp (-L * n)) := by gcongr
        _ = 2 * π * (e * M1 * (n : ℝ) ^ (-α - 1) + T n) := by
            simp only [hM1, hT]; field_simp; ring
    exact le_of_mul_le_mul_left hfin hpi
  have hnb : 0 ≤ (n : ℝ) ^ (-α - 1) := Real.rpow_nonneg hnpos.le _
  rw [Real.norm_of_nonneg hnb] at hTn ⊢
  have hTn' : T n ≤ c / 2 * (n : ℝ) ^ (-α - 1) := (le_abs_self _).trans hTn
  calc ‖coeff f n‖ ≤ e * M1 * (n : ℝ) ^ (-α - 1) + T n := hbound
    _ ≤ c / 2 * (n : ℝ) ^ (-α - 1) + c / 2 * (n : ℝ) ^ (-α - 1) := by gcongr
    _ = c * (n : ℝ) ^ (-α - 1) := by ring

end SingularityAnalysis
