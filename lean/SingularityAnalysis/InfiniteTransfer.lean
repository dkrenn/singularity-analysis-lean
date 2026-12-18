module

public import SingularityAnalysis.Darboux
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Corollary 3 with infinitely many terms (2-3 trees, (6.2))

The paper (§6, 2-3 trees) uses "a direct extension of Corollary 3 to the situation where the
singular expansion contains infinitely many terms whose complex exponents have a common real
part".  We prove it for purely imaginary exponents `iy_k`:

* `norm_coeff_cpow_imag_sub_le`: a **uniform** version of Proposition 1 on the imaginary axis,
  `|[zⁿ](1-z)^{iy} - n^{-iy-1}/Γ(-iy)| ≤ B(y)/n²` with `B(y) = 4(1+|y|)³ e^{π|y|/2}`.
  Proof: `[zⁿ](1-z)^{iy} = (-iy/n) ∏_{j<n}(1 - iy/j)` and Euler's limit formula
  `1/Γ(-iy) = lim (-iy) ∏_{j≤m}(1 - iy/j) m^{iy}`; the partial products are bounded by
  `e^{π|y|/2}` (Euler's sine product), and the tail `∏_{j=n}^m (1 - iy/j) (m/n)^{iy}` is
  `1 + O((y² + |y|)/n)` (logarithms and harmonic numbers).
* `transfer_tsum_imag`: if `f - ∑_k Ω_k (1-z)^{iy_k} = O(|1-z|^A)` in `Δ` with `A ≤ 1` and
  `∑ |Ω_k| B(y_k) < ∞`, then `fₙ = ∑_k Ω_k n^{-iy_k-1}/Γ(-iy_k) + O(n^{-A-1})`.
* `twoThree_transfer`: the transfer step (6.2a) ⇒ (6.2b).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Partial products -/

/-- `aP χ m = ∏_{j<m} (1 - χ/(j+1))`. -/
def aP (χ : ℂ) (m : ℕ) : ℂ := ∏ j ∈ Finset.range m, (1 - χ / ((j : ℂ) + 1))

/-- The bound `B(y) = 4(1+|y|)³ e^{π|y|/2}`. -/
def Bimag (y : ℝ) : ℝ := 4 * (1 + |y|) ^ 3 * Real.exp (π * |y| / 2)

lemma Bimag_nonneg (y : ℝ) : 0 ≤ Bimag y := by unfold Bimag; positivity

lemma prod_range_succ_sub_eq (χ : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (((j + 1 : ℕ) : ℂ) - χ) = n.factorial * aP χ n := by
  rw [aP, ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _
  have : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

lemma coeff_one_sub_cpow_succ (χ : ℂ) (n : ℕ) :
    coeff (fun z : ℂ => (1 - z) ^ χ) (n + 1) = -χ / ((n : ℂ) + 1) * aP χ n := by
  rw [coeff_one_sub_cpow, Finset.prod_range_succ', prod_range_succ_sub_eq, Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

lemma norm_one_sub_imag_div_sq (y : ℝ) (j : ℕ) :
    ‖1 - (y : ℂ) * I / ((j : ℂ) + 1)‖ ^ 2 = 1 + y ^ 2 / ((j : ℝ) + 1) ^ 2 := by
  have e : (y : ℂ) * I / ((j : ℂ) + 1) = ((y / ((j : ℝ) + 1) : ℝ) : ℂ) * I := by
    push_cast; ring
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set t : ℝ := y / ((j : ℝ) + 1) with ht
  have e2 : (1 : ℂ) - (t : ℂ) * I = ⟨1, -t⟩ := by apply Complex.ext <;> simp
  rw [e, e2, Complex.sq_norm, Complex.normSq_mk, ht]
  field_simp

lemma norm_aP_sq (y : ℝ) (m : ℕ) :
    ‖aP ((y : ℂ) * I) m‖ ^ 2 = ∏ j ∈ Finset.range m, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) := by
  rw [aP, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => norm_one_sub_imag_div_sq y j

lemma sinh_div_le_exp {t : ℝ} (ht : 0 < t) : Real.sinh t / t ≤ Real.exp t := by
  rw [div_le_iff₀ ht, Real.sinh_eq]
  have h := Real.add_one_le_exp (-2 * t)
  have e : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos t
  nlinarith

/-- Euler's sine product bounds the partial products. -/
lemma prod_le_sinh {y : ℝ} (hy : y ≠ 0) (m : ℕ) :
    ∏ j ∈ Finset.range m, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤
      Real.sinh (π * |y|) / (π * |y|) := by
  set P : ℕ → ℝ := fun m => ∏ j ∈ Finset.range m, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) with hP
  have hya : (0 : ℝ) < |y| := abs_pos.mpr hy
  have hx : ((|y| : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hya.ne') I_ne_zero
  have hC := tendsto_euler_sin_prod' hx
  have e1 : ∀ m, ∏ i ∈ Finset.range m, (1 + sineTerm (((|y| : ℝ) : ℂ) * I) i) = (P m : ℂ) := by
    intro m; simp only [hP, sineTerm]; push_cast
    apply Finset.prod_congr rfl; intro i _
    rw [mul_pow, I_sq, ← Complex.ofReal_pow, sq_abs]; push_cast; ring
  have e2 : Complex.sin (π * (((|y| : ℝ) : ℂ) * I)) / (π * (((|y| : ℝ) : ℂ) * I)) =
      ((Real.sinh (π * |y|) / (π * |y|) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * (((|y| : ℝ) : ℂ) * I) = ((π * |y| : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hyc : ((|y| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hya.ne'
    push_cast
    field_simp
  simp only [e1, e2] at hC
  have hR : Tendsto P atTop (𝓝 (Real.sinh (π * |y|) / (π * |y|))) := by
    have := (Complex.continuous_re.tendsto _).comp hC
    simp only [Function.comp_def, Complex.ofReal_re] at this
    exact this
  have hmono : Monotone P := by
    apply monotone_nat_of_le_succ; intro m
    simp only [hP, Finset.prod_range_succ]
    have h0 : 0 ≤ ∏ j ∈ Finset.range m, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) :=
      Finset.prod_nonneg fun j _ => by positivity
    have h1 : 1 ≤ 1 + y ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      have : 0 ≤ y ^ 2 / ((m : ℝ) + 1) ^ 2 := by positivity
      linarith
    nlinarith
  exact hmono.ge_of_tendsto hR m

lemma norm_aP_le (y : ℝ) (m : ℕ) : ‖aP ((y : ℂ) * I) m‖ ≤ Real.exp (π * |y| / 2) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [aP]
  have hya : (0 : ℝ) < |y| := abs_pos.mpr hy
  have h1 := (norm_aP_sq y m).trans_le ((prod_le_sinh hy m).trans
    (sinh_div_le_exp (mul_pos Real.pi_pos hya)))
  have h2 : Real.exp (π * |y|) = Real.exp (π * |y| / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp h1

/-! ### Euler's limit formula for `1/Γ(-χ)` -/

lemma aP_ne_zero (y : ℝ) (m : ℕ) : aP ((y : ℂ) * I) m ≠ 0 := by
  rw [aP, Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp [Complex.div_re] at this

lemma Gamma_neg_imag_ne_zero {y : ℝ} (hy : y ≠ 0) : Gamma (-((y : ℂ) * I)) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m hm
  have := congrArg Complex.im hm
  simp at this
  exact hy this

lemma tendsto_inv_Gamma_imag {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun m : ℕ => -((y : ℂ) * I) * aP ((y : ℂ) * I) m * (m : ℂ) ^ ((y : ℂ) * I)) atTop
      (𝓝 (Gamma (-((y : ℂ) * I)))⁻¹) := by
  set χ : ℂ := (y : ℂ) * I with hχ
  have h := (Complex.GammaSeq_tendsto_Gamma (-χ)).inv₀ (Gamma_neg_imag_ne_zero hy)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [Complex.GammaSeq, Finset.prod_range_succ']
  have e : ∏ j ∈ Finset.range m, (-χ + ((j + 1 : ℕ) : ℂ)) = m.factorial * aP χ m := by
    rw [← prod_range_succ_sub_eq]; apply Finset.prod_congr rfl; intro j _; ring
  rw [e, Complex.cpow_neg]
  simp only [CharP.cast_eq_zero, add_zero]
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (m : ℂ) ^ χ ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
    (by rw [hχ]; exact mul_ne_zero (by exact_mod_cast hy) I_ne_zero)).mpr hm0 |> fun h => h
  have h3 : aP χ m ≠ 0 := aP_ne_zero y m
  have h4 : χ ≠ 0 := mul_ne_zero (by exact_mod_cast hy) I_ne_zero
  push_cast
  field_simp

lemma norm_natCast_cpow_imag {y : ℝ} {m : ℕ} (hm : 1 ≤ m) : ‖(m : ℂ) ^ ((y : ℂ) * I)‖ = 1 := by
  rw [norm_natCast_cpow_of_pos (by omega)]; simp

lemma norm_inv_Gamma_imag_le (y : ℝ) :
    ‖(Gamma (-((y : ℂ) * I)))⁻¹‖ ≤ |y| * Real.exp (π * |y| / 2) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h := (tendsto_inv_Gamma_imag hy).norm
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [norm_mul, norm_mul, norm_natCast_cpow_imag hm, mul_one, norm_neg, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_aP_le y m) (abs_nonneg y)

/-! ### Tail estimates -/

lemma sum_Ico_inv_sq_le {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (hm : p ≤ m) :
    ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (p : ℝ) := by
  have key : ∀ m, p ≤ m →
      ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (p : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hpm ih =>
      rw [Finset.sum_Ico_succ_top hpm]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hp.trans hpm
      have : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / m - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at this ⊢
      linarith
  have := key m hm
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  linarith

lemma harmonic_sub_eq (p m : ℕ) (h : p ≤ m) :
    ((harmonic m : ℚ) : ℝ) - (harmonic p : ℝ) = ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1) := by
  rw [harmonic, harmonic, ← Finset.sum_range_add_sum_Ico _ h]
  push_cast
  try ring_nf
  try (apply Finset.sum_congr rfl; intro j _; ring)

/-- `|log(m/(p+1)) - ∑_{j=p}^{m-1} 1/(j+1)| ≤ 1/(p+1)` for `p + 1 ≤ m`. -/
lemma abs_log_sub_harmonic_le {p m : ℕ} (hpm : p + 1 ≤ m) :
    |(Real.log m - Real.log (p + 1)) - ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1)| ≤
      1 / ((p : ℝ) + 1) := by
  rw [← harmonic_sub_eq p m (by omega)]
  -- `eulerMascheroniSeq p = H_p - log(p+1)`, `eulerMascheroniSeq' m = H_m - log m`
  have hm0 : m ≠ 0 := by omega
  have e1 : Real.eulerMascheroniSeq p = (harmonic p : ℝ) - Real.log (p + 1) := rfl
  have e2 : Real.eulerMascheroniSeq' m = (harmonic m : ℝ) - Real.log m := by
    simp [Real.eulerMascheroniSeq', hm0]
  have e3 : Real.eulerMascheroniSeq' (p + 1) = (harmonic p : ℝ) + 1 / ((p : ℝ) + 1) -
      Real.log (p + 1) := by
    simp [Real.eulerMascheroniSeq', harmonic_succ]
    try push_cast
    try ring
  have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniSeq' p m
  have hanti := Real.strictAnti_eulerMascheroniSeq'.antitone hpm
  rw [abs_le]
  constructor <;> [skip; skip] <;> push_cast at * <;> linarith

/-- The tail ratio `ρ = ∏_{j=p}^{m-1} (1 - iy/(j+1)) · m^{iy} (p+1)^{-iy}` is close to `1`. -/
lemma norm_tail_sub_one_le {y : ℝ} {p m : ℕ} (hp : 2 * (1 + |y|) ^ 2 ≤ (p : ℝ) + 1)
    (hpm : p + 1 ≤ m) :
    ‖(∏ j ∈ Finset.Ico p m, (1 - (y : ℂ) * I / ((j : ℂ) + 1))) * (m : ℂ) ^ ((y : ℂ) * I) *
        (((p + 1 : ℕ) : ℂ)) ^ (-((y : ℂ) * I)) - 1‖ ≤ 4 * (y ^ 2 + |y|) / ((p : ℝ) + 1) := by
  set χ : ℂ := (y : ℂ) * I with hχ
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1' : (1 : ℝ) ≤ p := by nlinarith [abs_nonneg y]
  have hya := abs_nonneg y
  -- small factors
  have hsmall : ∀ j ∈ Finset.Ico p m, ‖-(χ / ((j : ℂ) + 1))‖ ≤ 1 / 2 := by
    intro j hj
    have hj := (Finset.mem_Ico.mp hj).1
    rw [norm_neg, norm_div, hχ, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (p : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hne : ∀ j ∈ Finset.Ico p m, (1 - χ / ((j : ℂ) + 1)) ≠ 0 := by
    intro j hj h
    have := hsmall j hj
    have hw : χ / ((j : ℂ) + 1) = 1 := by linear_combination -h
    rw [norm_neg, hw, norm_one] at this
    norm_num at this
  -- the exponent `W`
  set W : ℂ := ∑ j ∈ Finset.Ico p m, (log (1 - χ / ((j : ℂ) + 1)) + χ / ((j : ℂ) + 1)) +
    χ * (((Real.log m - Real.log (p + 1)) - ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1) : ℝ) : ℂ)
    with hW
  have hexp : (∏ j ∈ Finset.Ico p m, (1 - χ / ((j : ℂ) + 1))) * (m : ℂ) ^ χ *
      (((p + 1 : ℕ) : ℂ)) ^ (-χ) = exp W := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hp0 : ((p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
    rw [Complex.cpow_def_of_ne_zero hm0, Complex.cpow_def_of_ne_zero hp0]
    rw [show (∏ j ∈ Finset.Ico p m, (1 - χ / ((j : ℂ) + 1))) =
        exp (∑ j ∈ Finset.Ico p m, log (1 - χ / ((j : ℂ) + 1))) by
      rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun j hj => (Complex.exp_log (hne j hj)).symm]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hW, ← Complex.natCast_log, ← Complex.natCast_log]
    push_cast
    rw [Finset.sum_add_distrib, show ∑ x ∈ Finset.Ico p m, χ / ((x : ℂ) + 1) =
      χ * ∑ x ∈ Finset.Ico p m, 1 / ((x : ℂ) + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
    ring
  -- bound on `W`
  have hW1 : ‖∑ j ∈ Finset.Ico p m, (log (1 - χ / ((j : ℂ) + 1)) + χ / ((j : ℂ) + 1))‖ ≤
      y ^ 2 / p := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ j ∈ Finset.Ico p m,
        ‖log (1 - χ / ((j : ℂ) + 1)) + χ / ((j : ℂ) + 1)‖ ≤ y ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
      intro j hj
      have hz := hsmall j hj
      have hlt : ‖-(χ / ((j : ℂ) + 1))‖ < 1 := by linarith
      have h := Complex.norm_log_one_add_sub_self_le hlt
      rw [show 1 + -(χ / ((j : ℂ) + 1)) = 1 - χ / ((j : ℂ) + 1) by ring, sub_neg_eq_add] at h
      have hn : ‖-(χ / ((j : ℂ) + 1))‖ = |y| / ((j : ℝ) + 1) := by
        rw [norm_neg, norm_div, hχ, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hn] at h hz
      have h1 : (1 - |y| / ((j : ℝ) + 1))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc _ ≤ (|y| / ((j : ℝ) + 1)) ^ 2 * (1 - |y| / ((j : ℝ) + 1))⁻¹ / 2 := h
        _ ≤ (|y| / ((j : ℝ) + 1)) ^ 2 * 2 / 2 := by gcongr
        _ = _ := by rw [div_pow, sq_abs]; ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    have := sum_Ico_inv_sq_le (show 1 ≤ p by exact_mod_cast hp1') m (by omega)
    calc y ^ 2 * ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1) ^ 2 ≤ y ^ 2 * (1 / p) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg y)
      _ = _ := by ring
  have hW2 : ‖χ * (((Real.log m - Real.log (p + 1)) -
      ∑ j ∈ Finset.Ico p m, 1 / ((j : ℝ) + 1) : ℝ) : ℂ)‖ ≤ |y| / ((p : ℝ) + 1) := by
    rw [norm_mul, hχ, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]
    have := abs_log_sub_harmonic_le hpm
    calc |y| * _ ≤ |y| * (1 / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_left this hya
      _ = _ := by ring
  have hpp : 1 / (p : ℝ) ≤ 2 / ((p : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by linarith) hp1]; linarith
  have hWb : ‖W‖ ≤ 2 * (y ^ 2 + |y|) / ((p : ℝ) + 1) := by
    calc ‖W‖ ≤ y ^ 2 / p + |y| / ((p : ℝ) + 1) := (norm_add_le _ _).trans (add_le_add hW1 hW2)
      _ ≤ y ^ 2 * (2 / ((p : ℝ) + 1)) + |y| / ((p : ℝ) + 1) := by
          rw [div_eq_mul_one_div (y ^ 2)]; gcongr
      _ ≤ _ := by
          rw [show y ^ 2 * (2 / ((p : ℝ) + 1)) + |y| / ((p : ℝ) + 1) =
            (2 * y ^ 2 + |y|) / ((p : ℝ) + 1) by ring]
          apply div_le_div_of_nonneg_right _ hp1.le; nlinarith
  have hW1' : ‖W‖ ≤ 1 := by
    refine hWb.trans ?_
    rw [div_le_one hp1]; nlinarith [sq_abs y]
  rw [hexp]
  calc ‖exp W - 1‖ ≤ 2 * ‖W‖ := Complex.norm_exp_sub_one_le hW1'
    _ ≤ 2 * (2 * (y ^ 2 + |y|) / ((p : ℝ) + 1)) := by gcongr
    _ = _ := by ring

/-! ### The uniform estimate -/

/-- **Uniform Proposition 1 on the imaginary axis:**
`|[zⁿ](1-z)^{iy} - n^{-iy-1}/Γ(-iy)| ≤ B(y)/n²` for all `y ∈ ℝ`, `n ≥ 1`. -/
theorem norm_coeff_cpow_imag_sub_le (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖coeff (fun z : ℂ => (1 - z) ^ ((y : ℂ) * I)) n -
        (n : ℂ) ^ (-((y : ℂ) * I) - 1) / Gamma (-((y : ℂ) * I))‖ ≤ Bimag y / (n : ℝ) ^ 2 := by
  set χ : ℂ := (y : ℂ) * I with hχ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_ne y 0 with rfl | hy
  · -- `y = 0`: both terms vanish
    have : coeff (fun z : ℂ => (1 - z) ^ ((0 : ℝ) * I : ℂ)) n = 0 := by
      rw [coeff_one_sub_cpow, Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hn) (by simp)]
      simp
    simp only [hχ] at this ⊢
    rw [this]; simp [Bimag]; positivity
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  rw [coeff_one_sub_cpow_succ]
  have hya := abs_nonneg y
  have haP := norm_aP_le y p
  have hEXP := Real.exp_pos (π * |y| / 2)
  -- norm of the main term
  have hmain_norm : ‖((p + 1 : ℕ) : ℂ) ^ (-χ - 1) / Gamma (-χ)‖ ≤
      |y| * Real.exp (π * |y| / 2) / ((p : ℝ) + 1) := by
    rw [div_eq_mul_inv, norm_mul, norm_natCast_cpow_of_pos (by omega)]
    have : (-χ - 1).re = -1 := by simp [hχ]
    rw [this, Real.rpow_neg_one, hcast, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_inv_Gamma_imag_le y) (by positivity)
  have hcoeff_norm : ‖-χ / ((p : ℂ) + 1) * aP χ p‖ ≤
      |y| * Real.exp (π * |y| / 2) / ((p : ℝ) + 1) := by
    rw [norm_mul, norm_div, norm_neg, hχ, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hp1.le]
    calc |y| / ((p : ℝ) + 1) * ‖aP ((y : ℂ) * I) p‖ ≤
        |y| / ((p : ℝ) + 1) * Real.exp (π * |y| / 2) := by gcongr
      _ = _ := by ring
  have hB : |y| * Real.exp (π * |y| / 2) * (2 * (1 + |y|) ^ 2) ≤ Bimag y / 2 := by
    unfold Bimag
    have : |y| ≤ 1 + |y| := by linarith
    have h3 : |y| * (1 + |y|) ^ 2 ≤ (1 + |y|) ^ 3 := by nlinarith [sq_nonneg (1 + |y|)]
    nlinarith
  rcases lt_or_ge ((p : ℝ) + 1) (2 * (1 + |y|) ^ 2) with hsmall | hlarge
  · -- small `n`: crude bound
    rw [hcast]
    calc ‖-χ / ((p : ℂ) + 1) * aP χ p - ((p + 1 : ℕ) : ℂ) ^ (-χ - 1) / Gamma (-χ)‖
        ≤ |y| * Real.exp (π * |y| / 2) / ((p : ℝ) + 1) +
          |y| * Real.exp (π * |y| / 2) / ((p : ℝ) + 1) :=
          (norm_sub_le _ _).trans (add_le_add hcoeff_norm hmain_norm)
      _ = 2 * (|y| * Real.exp (π * |y| / 2)) * ((p : ℝ) + 1) / ((p : ℝ) + 1) ^ 2 := by
          field_simp; ring
      _ ≤ 2 * (|y| * Real.exp (π * |y| / 2)) * (2 * (1 + |y|) ^ 2) / ((p : ℝ) + 1) ^ 2 := by
          gcongr
      _ ≤ Bimag y / ((p : ℝ) + 1) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith
  · -- large `n`: compare with the limit
    have hlim := ((tendsto_inv_Gamma_imag hy).const_mul
      (((p + 1 : ℕ) : ℂ) ^ (-χ) / ((p : ℂ) + 1))).const_sub (-χ / ((p : ℂ) + 1) * aP χ p)
    have hE : ((p + 1 : ℕ) : ℂ) ^ (-χ - 1) / Gamma (-χ) =
        ((p + 1 : ℕ) : ℂ) ^ (-χ) / ((p : ℂ) + 1) * (Gamma (-χ))⁻¹ := by
      have hp0 : ((p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
      rw [Complex.cpow_sub _ _ hp0, Complex.cpow_one]; push_cast; ring
    rw [hE]
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [eventually_ge_atTop (p + 1)] with m hm
    -- the difference equals `(-χ/(p+1)) aP_p (1 - ρ)`
    have hsplit : aP χ m = aP χ p * ∏ j ∈ Finset.Ico p m, (1 - χ / ((j : ℂ) + 1)) := by
      rw [aP, aP, Finset.prod_range_mul_prod_Ico _ (by omega)]
    have hρ := norm_tail_sub_one_le hlarge hm (y := y)
    simp only [← hχ] at hρ
    have e : -χ / ((p : ℂ) + 1) * aP χ p - ((p + 1 : ℕ) : ℂ) ^ (-χ) / ((p : ℂ) + 1) *
        (-χ * aP χ m * (m : ℂ) ^ χ) = -χ / ((p : ℂ) + 1) * aP χ p *
        -((∏ j ∈ Finset.Ico p m, (1 - χ / ((j : ℂ) + 1))) * (m : ℂ) ^ χ *
          (((p + 1 : ℕ) : ℂ)) ^ (-χ) - 1) := by
      rw [hsplit]; ring
    rw [e, norm_mul, norm_neg]
    calc ‖-χ / ((p : ℂ) + 1) * aP χ p‖ * ‖_‖ ≤
        (|y| * Real.exp (π * |y| / 2) / ((p : ℝ) + 1)) * (4 * (y ^ 2 + |y|) / ((p : ℝ) + 1)) :=
          mul_le_mul hcoeff_norm hρ (norm_nonneg _) (by positivity)
      _ = 4 * (|y| * (y ^ 2 + |y|)) * Real.exp (π * |y| / 2) / ((p : ℝ) + 1) ^ 2 := by
          field_simp
      _ ≤ Bimag y / (((p + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [hcast]
          apply div_le_div_of_nonneg_right _ (by positivity)
          unfold Bimag
          have : |y| * (y ^ 2 + |y|) ≤ (1 + |y|) ^ 3 := by
            rw [← sq_abs y]; nlinarith [sq_nonneg |y|]
          nlinarith

lemma norm_main_imag_le (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-((y : ℂ) * I) - 1) / Gamma (-((y : ℂ) * I))‖ ≤ Bimag y / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_mul_inv, norm_mul, norm_natCast_cpow_of_pos (by omega)]
  have : (-((y : ℂ) * I) - 1).re = -1 := by simp
  rw [this, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (norm_inv_Gamma_imag_le y).trans ?_
  unfold Bimag
  have h1 : |y| ≤ (1 + |y|) ^ 3 := by nlinarith [abs_nonneg y, sq_nonneg (1 + |y|)]
  have h3 : 0 ≤ (1 + |y|) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ### Termwise coefficients of the infinite sum -/

/-- `S(z) = ∑_k Ω_k (1-z)^{i y_k}`. -/
def Simag (Ω : ℤ → ℂ) (y : ℤ → ℝ) (z : ℂ) : ℂ := ∑' k, Ω k * (1 - z) ^ ((y k : ℂ) * I)

lemma norm_one_sub_cpow_imag_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (y : ℝ) :
    ‖(1 - z) ^ ((y : ℂ) * I)‖ ≤ Real.exp (π * |y| / 2) := by
  have hre : 0 < (1 - z).re := by
    have h1 := Complex.abs_re_le_norm z
    have h2 := le_abs_self z.re
    rw [mem_ball_zero_iff] at hz
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hne : 1 - z ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [Complex.norm_cpow_of_ne_zero hne]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_zero, Real.rpow_zero, Complex.mul_im, zero_add]
  simp only [add_zero]
  rw [one_div, ← Real.exp_neg]
  · apply Real.exp_le_exp.mpr
    have harg : |arg (1 - z)| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
    have : -(arg (1 - z) * y) ≤ |arg (1 - z)| * |y| := by
      rw [← abs_mul]; exact neg_le_abs _
    nlinarith [abs_nonneg y]

lemma ball_subset_Delta {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) :
    ball (0 : ℂ) 1 ⊆ Delta φ η := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  refine ⟨by linarith, ?_⟩
  have h1 : z.re < 1 := lt_of_le_of_lt (Complex.re_le_norm z) hz
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg z.im]

lemma hasSum_coeff_Simag {Ω : ℤ → ℂ} {y : ℤ → ℝ}
    (hΩ : Summable (fun k => ‖Ω k‖ * Real.exp (π * |y k| / 2)))
    (hS : DifferentiableOn ℂ (Simag Ω y) (ball 0 1)) (n : ℕ) :
    HasSum (fun k => Ω k * coeff (fun z : ℂ => (1 - z) ^ ((y k : ℂ) * I)) n)
      (coeff (Simag Ω y) n) := by
  set M : ℤ → ℝ := fun k => ‖Ω k‖ * Real.exp (π * |y k| / 2) with hM
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hterm : ∀ k, DifferentiableOn ℂ (fun z : ℂ => Ω k * (1 - z) ^ ((y k : ℂ) * I))
      (ball 0 1) := fun k =>
    (differentiableOn_one_sub_cpow (φ := π / 4) (η := 1) (by positivity)
      (by linarith [Real.pi_pos]) _ |>.mono (ball_subset_Delta (by positivity)
        (by linarith [Real.pi_pos]) one_pos)).const_mul (Ω k)
  have hsumz : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k => Ω k * (1 - z) ^ ((y k : ℂ) * I)) := by
    intro z hz
    refine Summable.of_norm_bounded hΩ fun k => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_one_sub_cpow_imag_le hz (y k)) (norm_nonneg _)
  -- the tail bound
  have htail : ∀ F : Finset ℤ, ‖coeff (Simag Ω y) n -
      ∑ k ∈ F, Ω k * coeff (fun z : ℂ => (1 - z) ^ ((y k : ℂ) * I)) n‖ ≤
      ∑' k : {k // k ∉ F}, M k := by
    intro F
    have hFd : DifferentiableOn ℂ (fun z => ∑ k ∈ F, Ω k * (1 - z) ^ ((y k : ℂ) * I))
        (ball 0 1) := by
      intro z hz
      have := DifferentiableWithinAt.sum (u := F) (fun k _ => hterm k z hz)
      convert this using 1
      funext w; simp [Finset.sum_apply]
    have hFa : AnalyticAt ℂ (fun z => ∑ k ∈ F, Ω k * (1 - z) ^ ((y k : ℂ) * I)) 0 :=
      hFd.analyticAt hb
    have hcF : coeff (fun z => ∑ k ∈ F, Ω k * (1 - z) ^ ((y k : ℂ) * I)) n =
        ∑ k ∈ F, Ω k * coeff (fun z : ℂ => (1 - z) ^ ((y k : ℂ) * I)) n := by
      rw [coeff_sum F (f := fun k z => Ω k * (1 - z) ^ ((y k : ℂ) * I))
        (fun k _ => by exact analyticAt_const.mul (analyticAt_one_sub_cpow _))]
      exact Finset.sum_congr rfl fun k _ => coeff_const_mul _ _ _
    rw [← hcF, ← coeff_sub (hS.analyticAt hb) hFa]
    apply norm_coeff_le_of_ball (hS.sub hFd)
    intro z hz
    rw [Pi.sub_apply]
    have hs := hsumz z hz
    have e : Simag Ω y z - ∑ k ∈ F, Ω k * (1 - z) ^ ((y k : ℂ) * I) =
        ∑' k : {k // k ∉ F}, Ω k * (1 - z) ^ ((y k : ℂ) * I) := by
      rw [Simag, ← hs.sum_add_tsum_compl (s := F), add_sub_cancel_left]; rfl
    rw [e]
    refine (norm_tsum_le_tsum_norm (hs.subtype _).norm).trans ?_
    refine Summable.tsum_le_tsum (fun k => ?_) (hs.subtype _).norm (hΩ.subtype _)
    simp only [Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_one_sub_cpow_imag_le hz (y k)) (norm_nonneg _)
  -- conclude
  have hT : Tendsto (fun F : Finset ℤ => ∑' k : {k // k ∉ F}, M k) atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero M
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun F => norm_nonneg _) (fun F => ?_) hT
  rw [norm_sub_rev]; exact htail F

/-! ### Corollary 3 with infinitely many terms -/

/-- **Corollary 3 with infinitely many purely imaginary exponents.**  If
`f(z) - ∑_k Ω_k (1-z)^{i y_k} = O(|1-z|^A)` in `Δ` (with `A ≤ 1`, both `f` and the sum analytic
in `Δ`) and `∑_k |Ω_k| B(y_k) < ∞`, then
`fₙ = ∑_k Ω_k n^{-iy_k-1}/Γ(-iy_k) + O(n^{-A-1})`. -/
theorem transfer_tsum_imag {f : ℂ → ℂ} {φ η A : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hA : A ≤ 1) (Ω : ℤ → ℂ) (y : ℤ → ℝ)
    (hΩ : Summable (fun k => ‖Ω k‖ * Bimag (y k)))
    (hf : DifferentiableOn ℂ f (Delta φ η)) (hS : DifferentiableOn ℂ (Simag Ω y) (Delta φ η))
    (hO : (fun z => f z - Simag Ω y z) =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ A)) :
    (fun n : ℕ => coeff f n - ∑' k, Ω k * ((n : ℂ) ^ (-((y k : ℂ) * I) - 1) /
        Gamma (-((y k : ℂ) * I)))) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
  have hΔ := Delta_mem_nhds_zero hφ hφ' hη
  have hR := transfer_bigO hφ hφ' hη (hf.sub hS) hO
  have hexp_le : ∀ k, ‖Ω k‖ * Real.exp (π * |y k| / 2) ≤ ‖Ω k‖ * Bimag (y k) := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold Bimag
    have : 1 ≤ 4 * (1 + |y k|) ^ 3 := by nlinarith [abs_nonneg (y k), sq_nonneg (1 + |y k|)]
    nlinarith [Real.exp_pos (π * |y k| / 2)]
  have hΩ' : Summable (fun k => ‖Ω k‖ * Real.exp (π * |y k| / 2)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hexp_le hΩ
  have hball := ball_subset_Delta hφ hφ' hη
  set C := ∑' k, ‖Ω k‖ * Bimag (y k) with hC
  -- the error `∑ Ω_k E_k(n)`
  have herr : (fun n : ℕ => coeff (Simag Ω y) n - ∑' k, Ω k * ((n : ℂ) ^ (-((y k : ℂ) * I) - 1) /
      Gamma (-((y k : ℂ) * I)))) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs1 := hasSum_coeff_Simag hΩ' (hS.mono hball) n
    have hs2 : Summable (fun k => Ω k * ((n : ℂ) ^ (-((y k : ℂ) * I) - 1) /
        Gamma (-((y k : ℂ) * I)))) := by
      refine Summable.of_norm_bounded (hΩ.mul_right (1 / (n : ℝ))) fun k => ?_
      rw [norm_mul, mul_one_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (norm_main_imag_le (y k) hn) (norm_nonneg _)
    rw [← hs1.tsum_eq, ← hs1.summable.tsum_sub hs2]
    have hbd : ∀ k, ‖Ω k * coeff (fun z : ℂ => (1 - z) ^ ((y k : ℂ) * I)) n -
        Ω k * ((n : ℂ) ^ (-((y k : ℂ) * I) - 1) / Gamma (-((y k : ℂ) * I)))‖ ≤
        ‖Ω k‖ * Bimag (y k) * (1 / (n : ℝ) ^ 2) := by
      intro k
      rw [← mul_sub, norm_mul, mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_left (norm_coeff_cpow_imag_sub_le (y k) hn) (norm_nonneg _)
    have hsum3 : Summable (fun k => ‖Ω k‖ * Bimag (y k) * (1 / (n : ℝ) ^ 2)) :=
      hΩ.mul_right _
    calc ‖∑' k, (Ω k * coeff (fun z : ℂ => (1 - z) ^ ((y k : ℂ) * I)) n -
          Ω k * ((n : ℂ) ^ (-((y k : ℂ) * I) - 1) / Gamma (-((y k : ℂ) * I))))‖
        ≤ ∑' k, ‖Ω k‖ * Bimag (y k) * (1 / (n : ℝ) ^ 2) :=
          tsum_of_norm_bounded hsum3.hasSum hbd
      _ = C * (1 / (n : ℝ) ^ 2) := by rw [hC, hΩ.tsum_mul_right]
      _ ≤ C * ‖(n : ℝ) ^ (-A - 1)‖ := by
          apply mul_le_mul_of_nonneg_left _ (tsum_nonneg fun k => by
            exact mul_nonneg (norm_nonneg _) (Bimag_nonneg _))
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), one_div,
            ← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  refine (hR.add herr).congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  simp only
  rw [show (f - Simag Ω y) = fun z => f z - Simag Ω y z from rfl,
    coeff_sub (f := f) (g := Simag Ω y) (hf.analyticAt hΔ) (hS.analyticAt hΔ)]
  ring

/-! ### 2-3 trees -/

/-- **(6.2), 2-3 trees, transfer step.**  Let `ρ ≠ 0` be the singularity (`ρ = 1/φ`) and
`g(z) = f(ρz)`.  If, in a `Δ`-domain,
`g(z) = c log(1/(1-z)) + ∑_k Ω_k (1-z)^{2ikπ/λ} + O(|1-z|)`
with `∑_k |Ω_k| B(2πk/λ) < ∞` (and the sum analytic in `Δ`), then
`ρⁿ fₙ = c/n + (1/n) ∑_k ω_k e^{-2πik (log n)/λ} + O(n^{-2})`, `ω_k = Ω_k / Γ(-2ikπ/λ)`,
i.e. `ρⁿ fₙ = c/n + ω((log n)/λ)/n + O(1/n²)` with the Fourier series `ω(x) = ∑ ω_k e^{-2πikx}`.
(In (6.2a) the paper writes `(1-z)` in the sum where `(1-φz)` is meant.) -/
theorem twoThree_transfer {f : ℂ → ℂ} {ρ c : ℂ} (hρ : ρ ≠ 0) {φ η lam : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (Ω : ℤ → ℂ)
    (hΩ : Summable (fun k : ℤ => ‖Ω k‖ * Bimag (2 * π * k / lam)))
    (hf : DifferentiableOn ℂ (fun z => f (ρ * z)) (Delta φ η))
    (hS : DifferentiableOn ℂ (Simag Ω (fun k => 2 * π * k / lam)) (Delta φ η))
    (hO : (fun z => f (ρ * z) - c * -log (1 - z) - Simag Ω (fun k => 2 * π * k / lam) z)
      =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ (1 : ℝ))) :
    (fun n : ℕ => ρ ^ n * coeff f n - c / n - (1 / (n : ℂ)) * ∑' k : ℤ,
        Ω k / Gamma (-(((2 * π * k / lam : ℝ) : ℂ) * I)) *
          exp (-(2 * π * k * Real.log n / lam : ℝ) * I)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
  set y : ℤ → ℝ := fun k => 2 * π * k / lam with hy
  have hΔ := Delta_mem_nhds_zero hφ hφ' hη
  set g : ℂ → ℂ := fun z => f (ρ * z) - c * -log (1 - z) with hg
  have hgd : DifferentiableOn ℂ g (Delta φ η) :=
    hf.sub ((differentiableOn_neg_log_one_sub_Delta hφ (by linarith)).const_mul c)
  have hT := transfer_tsum_imag hφ hφ' hη le_rfl Ω y hΩ hgd hS hO
  rw [show (-(1 : ℝ) - 1) = -(2 : ℝ) by norm_num] at hT
  refine hT.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcl : AnalyticAt ℂ (fun z : ℂ => c * -log (1 - z)) 0 :=
    analyticAt_const.mul analyticAt_neg_log_one_sub
  simp only [hg]
  rw [coeff_sub (f := fun z => f (ρ * z)) (hf.analyticAt hΔ) hcl, coeff_const_mul,
    coeff_neg_log_one_sub hn, ← pow_mul_coeff_scale hρ hΔ hf]
  have e : ∀ k : ℤ, Ω k * ((n : ℂ) ^ (-((y k : ℂ) * I) - 1) / Gamma (-((y k : ℂ) * I))) =
      1 / (n : ℂ) * (Ω k / Gamma (-(((2 * π * k / lam : ℝ) : ℂ) * I)) *
        exp (-(2 * π * k * Real.log n / lam : ℝ) * I)) := by
    intro k
    rw [Complex.cpow_sub _ _ hn0, Complex.cpow_one, Complex.cpow_def_of_ne_zero hn0,
      ← Complex.natCast_log]
    simp only [hy]
    have : (Real.log n : ℂ) * -(((2 * π * k / lam : ℝ) : ℂ) * I) =
        -((2 * π * k * Real.log n / lam : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    field_simp
  simp only [e]
  rw [tsum_mul_left]
  ring

end SingularityAnalysis
