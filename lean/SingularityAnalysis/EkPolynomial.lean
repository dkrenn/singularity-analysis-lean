module

public import SingularityAnalysis.Prop1Explicit
public import SingularityAnalysis.Theorem3B

/-!
# Theorem 3B: `E_k(x)` is a polynomial of degree `≤ k`

`E3B γ δ k x = [u^k] (1 - xu)^γ (1 + (1/x) log(1 - xu))^δ`.  Substituting `w = xu`,
`E_k(x) = x^k [w^k] (1-w)^γ (1 + y log(1-w))^δ` with `y = 1/x`, and
`[w^k] (1-w)^γ (1 + y ℓ(w))^δ = ∑_{j ≤ k} q_{k,j} y^j` with
`q_{k,j} = ∑_{i ≤ k} [w^i](1-w)^γ · (δ choose j) · [w^{k-i}] ℓ(w)^j`, `ℓ(w) = log(1-w)`,
because `ℓ(w)^j = O(w^j)`.  Hence `E_k(x) = ∑_{j ≤ k} q_{k,j} x^{k-j}` for `x ≠ 0`, a
polynomial of degree `≤ k` with leading coefficient `q_{k,0} = (-1)^k (γ choose k)`; its degree
is exactly `k` when `γ ∉ ℕ` (the paper's hypothesis).
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Taylor expansion with `dslope` remainder (purely algebraic) -/

lemma taylor_iterate_dslope (g : ℂ → ℂ) (M : ℕ) (s : ℂ) :
    g s = ∑ j ∈ Finset.range (M + 1), (Function.swap dslope 0)^[j] g 0 * s ^ j +
      s ^ (M + 1) * (Function.swap dslope 0)^[M + 1] g s := by
  induction M generalizing g with
  | zero =>
    have h := sub_smul_dslope g 0 s
    simp only [sub_zero, smul_eq_mul] at h
    simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq, pow_zero, mul_one,
      pow_one, Function.iterate_one, Function.swap]
    rw [h]; ring
  | succ M ih =>
    have h := sub_smul_dslope g 0 s
    simp only [sub_zero, smul_eq_mul] at h
    have h2 := ih (dslope g 0)
    have e1 : ∀ j, (Function.swap dslope 0)^[j + 1] g =
        (Function.swap dslope 0)^[j] (dslope g 0) := fun j => Function.iterate_succ_apply _ _ _
    rw [Finset.sum_range_succ', e1 (M + 1)]
    simp only [e1, Function.iterate_zero, id_eq, pow_zero, mul_one]
    calc g s = g 0 + s * dslope g 0 s := by rw [h]; ring
      _ = (∑ j ∈ Finset.range (M + 1),
            (Function.swap dslope 0)^[j] (dslope g 0) 0 * s ^ (j + 1)) + g 0 +
          s ^ (M + 1 + 1) * (Function.swap dslope 0)^[M + 1] (dslope g 0) s := by
        rw [h2, mul_add, Finset.mul_sum]
        have : ∀ j ∈ Finset.range (M + 1), s * ((Function.swap dslope 0)^[j] (dslope g 0) 0 * s ^ j)
            = (Function.swap dslope 0)^[j] (dslope g 0) 0 * s ^ (j + 1) := fun j _ => by ring
        rw [Finset.sum_congr rfl this]; ring

/-! ### Auxiliary coefficient facts -/

lemma coeff_mul_pow_eq_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {N m : ℕ} (h : m < N) :
    coeff (fun w => w ^ N * g w) m = 0 := by
  rw [coeff_mul (f := fun w => w ^ N) (analyticAt_id.pow N) hg]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  rw [coeff_pow, if_neg (by omega), zero_mul]

lemma analyticAt_of_eventually {f : ℂ → ℂ} (h : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ f w) :
    AnalyticAt ℂ f 0 :=
  analyticAt_iff_eventually_differentiableAt.mpr h

lemma eventually_norm_lt_one : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 := by
  have := ball_mem_nhds (0 : ℂ) one_pos
  filter_upwards [this] with w hw using mem_ball_zero_iff.mp hw

lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  left
  have h1 := Complex.abs_re_le_norm w
  have h2 := le_abs_self w.re
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma one_add_mem_slitPlane {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ∈ slitPlane := by
  left
  have h1 := Complex.abs_re_le_norm s
  have h2 := neg_abs_le s.re
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma differentiableAt_ell {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ (fun w : ℂ => log (1 - w)) w :=
  ((differentiableAt_const _).sub differentiableAt_id).clog (one_sub_mem_slitPlane hw)

lemma analyticAt_ell : AnalyticAt ℂ (fun w : ℂ => log (1 - w)) 0 := by
  apply analyticAt_of_eventually
  filter_upwards [eventually_norm_lt_one] with w hw
  exact differentiableAt_ell hw

lemma analyticAt_Bfun (δ : ℂ) : AnalyticAt ℂ (fun s : ℂ => (1 + s) ^ δ) 0 := by
  apply analyticAt_of_eventually
  filter_upwards [eventually_norm_lt_one] with s hs
  exact ((differentiableAt_const _).add differentiableAt_id).cpow_const (one_add_mem_slitPlane hs)

lemma neg_one_pow_mul_prod (γ : ℂ) (j : ℕ) :
    (-1 : ℂ) ^ j * ∏ i ∈ Finset.range j, ((i : ℂ) - γ) = ∏ i ∈ Finset.range j, (γ - i) := by
  have : (-1 : ℂ) ^ j = ∏ _i ∈ Finset.range j, (-1 : ℂ) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _; ring

lemma coeff_Bfun (δ : ℂ) (j : ℕ) : coeff (fun s : ℂ => (1 + s) ^ δ) j = cchoose δ j := by
  have hg : (fun s : ℂ => (1 + s) ^ δ) = fun s => (fun w : ℂ => (1 - w) ^ δ) ((-1) * s) := by
    funext s; congr 1; ring
  rw [hg]
  have h := coeff_comp_mul (h := fun w : ℂ => (1 - w) ^ δ)
    (U := ball 0 1) (ball_mem_nhds 0 one_pos) ?_ (-1) j
  · rw [h, coeff_one_sub_cpow, cchoose, mul_div_assoc']
    congr 1
    rw [neg_one_pow_mul_prod]
  · intro w hw
    exact (((differentiableAt_const _).sub differentiableAt_id).cpow_const
      (one_sub_mem_slitPlane (mem_ball_zero_iff.mp hw))).differentiableWithinAt

lemma ell_eq (w : ℂ) : log (1 - w) = w * dslope (fun w : ℂ => log (1 - w)) 0 w := by
  have h := sub_smul_dslope (fun w : ℂ => log (1 - w)) 0 w
  simp only [sub_zero, smul_eq_mul, Complex.log_one] at h
  rw [h]

lemma coeff_ell_pow_eq_zero {j m : ℕ} (h : m < j) :
    coeff (fun w : ℂ => log (1 - w) ^ j) m = 0 := by
  have e : (fun w : ℂ => log (1 - w) ^ j) =
      fun w => w ^ j * (dslope (fun w : ℂ => log (1 - w)) 0 w) ^ j := by
    funext w; rw [ell_eq w, mul_pow]
  rw [e]
  exact coeff_mul_pow_eq_zero ((analyticAt_dslope analyticAt_ell).pow j) h

/-! ### `[w^m] (1 + y ℓ(w))^δ` is a polynomial in `y` -/

lemma analyticAt_iterate_dslope {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    AnalyticAt ℂ ((Function.swap dslope 0)^[j] g) 0 := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_dslope ih

theorem coeff_B_comp (δ y : ℂ) {m M : ℕ} (hm : m ≤ M) :
    coeff (fun w : ℂ => (1 + y * log (1 - w)) ^ δ) m =
      ∑ j ∈ Finset.range (M + 1), cchoose δ j * y ^ j * coeff (fun w : ℂ => log (1 - w) ^ j) m := by
  set B : ℂ → ℂ := fun s => (1 + s) ^ δ with hB
  set R := (Function.swap dslope 0)^[M + 1] B with hR
  have hBa : AnalyticAt ℂ B 0 := analyticAt_Bfun δ
  have hRa : AnalyticAt ℂ R 0 := analyticAt_iterate_dslope hBa (M + 1)
  have hyl : AnalyticAt ℂ (fun w : ℂ => y * log (1 - w)) 0 := analyticAt_const.mul analyticAt_ell
  have hcomp : AnalyticAt ℂ (fun w : ℂ => R (y * log (1 - w))) 0 :=
    hRa.comp_of_eq hyl (by simp)
  obtain ⟨F1, hF1⟩ : ∃ F : ℂ → ℂ,
      F = fun w => ∑ j ∈ Finset.range (M + 1), cchoose δ j * y ^ j * log (1 - w) ^ j := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : ℂ → ℂ, F = fun w => w ^ (M + 1) *
      ((y * dslope (fun w : ℂ => log (1 - w)) 0 w) ^ (M + 1) * R (y * log (1 - w))) := ⟨_, rfl⟩
  have hF2a : AnalyticAt ℂ (fun w : ℂ => (y * dslope (fun w : ℂ => log (1 - w)) 0 w) ^ (M + 1) *
      R (y * log (1 - w))) 0 :=
    ((analyticAt_const.mul (analyticAt_dslope analyticAt_ell)).pow _).mul hcomp
  have e : (fun w : ℂ => (1 + y * log (1 - w)) ^ δ) = fun w => F1 w + F2 w := by
    funext w
    have h := taylor_iterate_dslope B M (y * log (1 - w))
    simp only [hB] at h
    rw [h, hF1, hF2]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      rw [← coeff_eq_iterate_dslope hBa, coeff_Bfun, mul_pow]; ring
    · have hl : (y * log (1 - w)) ^ (M + 1) =
          w ^ (M + 1) * (y * dslope (fun w : ℂ => log (1 - w)) 0 w) ^ (M + 1) := by
        conv_lhs => rw [ell_eq w]
        ring
      rw [hl, hR, hB]; ring
  have hF1a : AnalyticAt ℂ F1 0 := by
    rw [hF1]
    exact Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (analyticAt_ell.pow j))
  have hF2a' : AnalyticAt ℂ F2 0 := by
    rw [hF2]; exact (analyticAt_id.pow _).mul hF2a
  rw [e, coeff_add hF1a hF2a']
  have h0 : coeff F2 m = 0 := by
    rw [hF2]; exact coeff_mul_pow_eq_zero hF2a (by omega)
  rw [h0, add_zero, hF1,
    coeff_sum (f := fun j (w : ℂ) => cchoose δ j * y ^ j * log (1 - w) ^ j) _
      (fun j _ => by exact analyticAt_const.mul (analyticAt_ell.pow j))]
  apply Finset.sum_congr rfl; intro j _
  rw [coeff_const_mul]

/-! ### The polynomial -/

/-- `q_{k,j} = ∑_{i ≤ k} [w^i](1-w)^γ · (δ choose j) · [w^{k-i}] log(1-w)^j`. -/
def qE (γ δ : ℂ) (k j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), coeff (fun w : ℂ => (1 - w) ^ γ) i * cchoose δ j *
    coeff (fun w : ℂ => log (1 - w) ^ j) (k - i)

lemma analyticAt_B_comp (δ y : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => (1 + y * log (1 - w)) ^ δ) 0 :=
  (analyticAt_Bfun δ).comp_of_eq (analyticAt_const.mul analyticAt_ell) (by simp)

theorem coeff_H (γ δ y : ℂ) (k : ℕ) :
    coeff (fun w : ℂ => (1 - w) ^ γ * (1 + y * log (1 - w)) ^ δ) k =
      ∑ j ∈ Finset.range (k + 1), qE γ δ k j * y ^ j := by
  rw [coeff_mul (analyticAt_one_sub_cpow γ) (analyticAt_B_comp δ y)]
  simp_rw [coeff_B_comp δ y (Nat.sub_le k _), Finset.mul_sum, qE, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

lemma E3B_eq_coeff (γ δ : ℂ) (k : ℕ) {x : ℂ} (hx : x ≠ 0) :
    E3B γ δ k x = x ^ k *
      coeff (fun w : ℂ => (1 - w) ^ γ * (1 + x⁻¹ * log (1 - w)) ^ δ) k := by
  unfold E3B
  have e : (fun u : ℂ => (1 - x * u) ^ γ * (1 + log (1 - x * u) / x) ^ δ) =
      fun u => (fun w : ℂ => (1 - w) ^ γ * (1 + x⁻¹ * log (1 - w)) ^ δ) (x * u) := by
    funext u; rw [div_eq_inv_mul]
  rw [e]
  -- differentiability near `0`
  have hc : Tendsto (fun w : ℂ => x⁻¹ * log (1 - w)) (𝓝 0) (𝓝 0) := by
    have ha : AnalyticAt ℂ (fun w : ℂ => x⁻¹ * log (1 - w)) 0 := analyticAt_const.mul analyticAt_ell
    have := ha.continuousAt.tendsto
    simpa using this
  set U : Set ℂ := {w | ‖w‖ < 1 ∧ ‖x⁻¹ * log (1 - w)‖ < 1} with hU
  have hUn : U ∈ 𝓝 (0 : ℂ) := by
    have h2 := hc.eventually (ball_mem_nhds (0 : ℂ) one_pos)
    filter_upwards [eventually_norm_lt_one, h2] with w h1 h2
    exact ⟨h1, mem_ball_zero_iff.mp h2⟩
  refine coeff_comp_mul (h := fun w : ℂ => (1 - w) ^ γ * (1 + x⁻¹ * log (1 - w)) ^ δ) hUn ?_ x k
  intro w ⟨h1, h2⟩
  apply DifferentiableAt.differentiableWithinAt
  exact (((differentiableAt_const _).sub differentiableAt_id).cpow_const
    (one_sub_mem_slitPlane h1)).mul
    (((differentiableAt_const _).add ((differentiableAt_const _).mul
      (differentiableAt_ell h1))).cpow_const (one_add_mem_slitPlane h2))

/-- The polynomial `∑_{j ≤ k} q_{k,j} X^{k-j}`. -/
def E3Bpoly (γ δ : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C (qE γ δ k j) * Polynomial.X ^ (k - j)

theorem E3B_eq_eval (γ δ : ℂ) (k : ℕ) {x : ℂ} (hx : x ≠ 0) :
    E3B γ δ k x = (E3Bpoly γ δ k).eval x := by
  rw [E3B_eq_coeff γ δ k hx, coeff_H, E3Bpoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [inv_pow, show x ^ k = x ^ (k - j) * x ^ j by rw [← pow_add, Nat.sub_add_cancel hjk]]
  field_simp

theorem natDegree_E3Bpoly_le (γ δ : ℂ) (k : ℕ) : (E3Bpoly γ δ k).natDegree ≤ k := by
  unfold E3Bpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

lemma qE_zero (γ δ : ℂ) (k : ℕ) : qE γ δ k 0 = coeff (fun w : ℂ => (1 - w) ^ γ) k := by
  unfold qE
  rw [Finset.sum_eq_single k]
  · simp only [Nat.sub_self, pow_zero, cchoose, Finset.range_zero, Finset.prod_empty,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [coeff_const_fun]; simp
  · intro i hi hik
    have := Finset.mem_range.mp hi
    simp only [pow_zero]
    rw [coeff_const_fun, if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem coeff_E3Bpoly_top (γ δ : ℂ) (k : ℕ) :
    (E3Bpoly γ δ k).coeff k = (-1) ^ k * cchoose γ k := by
  unfold E3Bpoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, Polynomial.coeff_C_mul_X_pow, if_pos rfl, qE_zero, coeff_one_sub_cpow,
      cchoose, mul_div_assoc']
    congr 1
    rw [← neg_one_pow_mul_prod γ k, ← mul_assoc, ← mul_pow]; norm_num
  · intro j hj hj0
    have := Finset.mem_range.mp hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Theorem 3B, supplement:** `E_k(x)` is (for `x ≠ 0`) a polynomial in `x` of degree `≤ k`
with coefficient `(-1)^k (γ choose k)` at `x^k`. -/
theorem E3B_polynomial (γ δ : ℂ) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ P.coeff k = (-1) ^ k * cchoose γ k ∧
      ∀ x : ℂ, x ≠ 0 → E3B γ δ k x = P.eval x :=
  ⟨E3Bpoly γ δ k, natDegree_E3Bpoly_le γ δ k, coeff_E3Bpoly_top γ δ k,
    fun _ hx => E3B_eq_eval γ δ k hx⟩

/-- If `γ ∉ ℕ` (the paper's hypothesis), `E_k` has degree exactly `k`. -/
theorem natDegree_E3Bpoly (γ δ : ℂ) (k : ℕ) (hγ : ∀ j : ℕ, γ ≠ j) :
    (E3Bpoly γ δ k).natDegree = k := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_E3Bpoly_le γ δ k)
  rw [coeff_E3Bpoly_top]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  unfold cchoose
  apply div_ne_zero _ (by exact_mod_cast k.factorial_ne_zero)
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  exact hγ j (sub_eq_zero.mp h)

end SingularityAnalysis
