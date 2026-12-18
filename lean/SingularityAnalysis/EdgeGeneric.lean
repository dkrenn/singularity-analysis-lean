module

public import SingularityAnalysis.HankelEdgeInt

/-!
# Generic edge bookkeeping

`‖∫₀ᴺ G - ∫₀^∞ T‖` is bounded by a main-range bound for `G - T` on `(0, x]` and tail bounds
for `G` on `(x, N]` and `T` on `(x, ∞)`.  Also: `log(logFactor z)` on the edge.
-/

open Complex Set Filter Topology Metric MeasureTheory Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

theorem norm_integral_sub_integral_le {G T : ℝ → ℂ} {x N a b c : ℝ} (hx0 : 0 < x) (hxN : x ≤ N)
    (hG : ContinuousOn G (Icc 0 N)) (hT : IntegrableOn T (Ioi 0)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c)
    (h1 : ∀ r ∈ Ioc 0 x, ‖G r - T r‖ ≤ a * Real.exp (-(r / 8)))
    (h2 : ∀ r ∈ Ioc x N, ‖G r‖ ≤ b * Real.exp (-(r / 16)))
    (h3 : ∀ r ∈ Ioi x, ‖T r‖ ≤ c * Real.exp (-(r / 8))) :
    ‖(∫ r in (0 : ℝ)..N, G r) - ∫ r in Ioi 0, T r‖ ≤
      a * expInt 8 + b * Real.exp (-(x / 32)) * expInt 32 +
        c * Real.exp (-(x / 16)) * expInt 16 := by
  have hGint : ∀ u v, 0 ≤ u → u ≤ v → v ≤ N → IntervalIntegrable G volume u v :=
    fun u v hu huv hvN => (hG.mono (Icc_subset_Icc hu hvN)).intervalIntegrable_of_Icc huv
  have hTint' : IntervalIntegrable T volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).mpr (hT.mono_set Ioc_subset_Ioi_self)
  have hTx : IntegrableOn T (Ioi x) := hT.mono_set (Ioi_subset_Ioi hx0.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGint 0 x le_rfl hx0.le hxN)
      (hGint x N hx0.le hxN le_rfl),
    ← intervalIntegral.integral_interval_add_Ioi hT hTx]
  have hsplit : (∫ r in (0 : ℝ)..x, G r) + (∫ r in x..N, G r) -
      ((∫ r in (0 : ℝ)..x, T r) + ∫ r in Ioi x, T r) =
      (∫ r in (0 : ℝ)..x, (G r - T r)) + (∫ r in x..N, G r) - ∫ r in Ioi x, T r := by
    rw [intervalIntegral.integral_sub (hGint 0 x le_rfl hx0.le hxN) hTint']; ring
  rw [hsplit]
  have hm : ‖∫ r in (0 : ℝ)..x, (G r - T r)‖ ≤ a * expInt 8 := by
    calc ‖∫ r in (0 : ℝ)..x, (G r - T r)‖ ≤ ∫ r in (0 : ℝ)..x, a * Real.exp (-(r / 8)) :=
          intervalIntegral.norm_integral_le_of_norm_le hx0.le (ae_of_all _ h1)
            (by apply Continuous.intervalIntegrable; fun_prop)
      _ = a * ∫ r in (0 : ℝ)..x, Real.exp (-(r / 8)) := intervalIntegral.integral_const_mul _ _
      _ ≤ a * expInt 8 := mul_le_mul_of_nonneg_left
          (intervalIntegral_exp_le_expInt (by norm_num) le_rfl hx0.le) ha
  have hg : ‖∫ r in x..N, G r‖ ≤ b * Real.exp (-(x / 32)) * expInt 32 := by
    have hb' : ∀ r ∈ Ioc x N, ‖G r‖ ≤ b * Real.exp (-(x / 32)) * Real.exp (-(r / 32)) := by
      intro r hr
      refine (h2 r hr).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hr.1])) hb
    calc ‖∫ r in x..N, G r‖ ≤ ∫ r in x..N, b * Real.exp (-(x / 32)) * Real.exp (-(r / 32)) :=
          intervalIntegral.norm_integral_le_of_norm_le hxN (ae_of_all _ hb')
            (by apply Continuous.intervalIntegrable; fun_prop)
      _ = b * Real.exp (-(x / 32)) * ∫ r in x..N, Real.exp (-(r / 32)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (intervalIntegral_exp_le_expInt (by norm_num) hx0.le hxN) (by positivity)
  have ht : ‖∫ r in Ioi x, T r‖ ≤ c * Real.exp (-(x / 16)) * expInt 16 := by
    have hc' : ∀ r ∈ Ioi x, ‖T r‖ ≤ c * Real.exp (-(x / 16)) * Real.exp (-(r / 16)) := by
      intro r hr
      refine (h3 r hr).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp hr])) hc
    have hint : IntegrableOn (fun r => c * Real.exp (-(x / 16)) * Real.exp (-(r / 16))) (Ioi x) :=
      ((integrableOn_exp_neg_div' (c := 16) (by norm_num)).mono_set
        (Ioi_subset_Ioi hx0.le)).const_mul _
    calc ‖∫ r in Ioi x, T r‖ ≤ ∫ r in Ioi x, c * Real.exp (-(x / 16)) * Real.exp (-(r / 16)) :=
          norm_integral_le_of_norm_le hint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hc'))
      _ = c * Real.exp (-(x / 16)) * ∫ r in Ioi x, Real.exp (-(r / 16)) :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_exp_le_expInt (by norm_num) hx0.le)
          (by positivity)
  calc ‖(∫ r in (0 : ℝ)..x, (G r - T r)) + (∫ r in x..N, G r) - ∫ r in Ioi x, T r‖
      ≤ ‖∫ r in (0 : ℝ)..x, (G r - T r)‖ + ‖∫ r in x..N, G r‖ + ‖∫ r in Ioi x, T r‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr

/-- In the main range: `log (logFactor z) = log λ + log (1 - v) - log z`. -/
lemma log_logFactor_ez {Q : ℂ} (hQd : IsDir Q) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hlam : 0 < Real.log n)
    (hv : ‖log (-tE Q r) / (Real.log n : ℂ)‖ ≤ 1 / 2) (hw : ‖tE Q r‖ / n ≤ 1 / 2) :
    log (logFactor (ez Q n r)) = (Real.log (Real.log n) : ℂ) +
      log (1 - log (-tE Q r) / ((Real.log n : ℝ) : ℂ)) - log (ez Q n r) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set t := tE Q r with ht
  set z := ez Q n r with hz
  set L : ℂ := ((Real.log n : ℝ) : ℂ) with hL
  set u := 1 - log (-t) / L with hu
  have hL0 : L ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hz0 : z ≠ 0 := ez_ne_zero hQd hn hr
  have ht0 : -t ≠ 0 := neg_ne_zero.mpr (tE_ne_zero hQd hr)
  have h1 : -log (1 - z) = L * u := by
    rw [hz, one_sub_ez, ← ht]
    have : -t / (n : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (-t) := by push_cast; ring
    rw [this, log_ofReal_mul (inv_pos.mpr hn0) ht0, Real.log_inv, hu]
    field_simp
    rw [hL]; push_cast; ring
  have hlf : logFactor z = L * (u * z⁻¹) := by
    rw [logFactor_of_ne hz0, h1]; field_simp
  have hure : 0 < u.re := by
    have h := Complex.abs_re_le_norm (log (-t) / L)
    rw [hu, Complex.sub_re, Complex.one_re]
    have := abs_le.mp (h.trans hv)
    linarith [this.2]
  have hzre : 0 < z.re := by
    have h := Complex.abs_re_le_norm (t / n)
    have hn' : ‖t / (n : ℂ)‖ = ‖t‖ / n := by rw [norm_div, Complex.norm_natCast]
    rw [hz, ez, Complex.add_re, Complex.one_re]
    have := abs_le.mp (h.trans (hn' ▸ hw))
    linarith [this.1]
  have hu0 : u ≠ 0 := fun h => by rw [h] at hure; simp at hure
  have hargz := arg_lt_of_re_pos hzre
  have hargu := arg_lt_of_re_pos hure
  have hzπ : arg z ≠ π := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at hargz; linarith [Real.pi_pos]
  have hlog1 : log (u * z⁻¹) = log u + log z⁻¹ := by
    rw [log_mul_eq_add_log_iff hu0 (inv_ne_zero hz0), arg_inv,
      ite_eq_right_iff.mpr (fun h => absurd h hzπ)]
    constructor <;> linarith [abs_lt.mp hargz, abs_lt.mp hargu]
  rw [hlf, hL, log_ofReal_mul hlam (mul_ne_zero hu0 (inv_ne_zero hz0)), hlog1, log_inv z hzπ]
  ring

end SingularityAnalysis
