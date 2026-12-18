module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Singularity analysis of generating functions (Flajolet–Odlyzko 1990): statements

This file states the main results of

  P. Flajolet, A. Odlyzko, *Singularity analysis of generating functions*,
  SIAM J. Discrete Math. 3 (1990), 216–240,

using only Mathlib.  Every theorem below is proved (without `sorry`) in the library
`SingularityAnalysis`; `Solution.lean` imports that library, and Comparator checks that the
declarations there have exactly the statements given here.

The definitions in this file are verbatim copies of those of the library (Comparator checks that
they are identical).  All results carry the numbers of the paper.

## Conventions

* All functions are functions `ℂ → ℂ`; "analytic in `Δ`" is `DifferentiableOn ℂ f (Delta φ η)`
  (on open sets this is the same as analyticity).
* `coeff f n` is the `n`-th Taylor coefficient `[zⁿ] f(z) = f⁽ⁿ⁾(0)/n!` at the origin.
* Logarithms and powers are the principal branches of Mathlib (`Complex.log`, `Complex.cpow`).
* Asymptotic statements near the singularity are taken along `𝓝[Delta φ η] 1`, i.e. for
  `z → 1` with `z ∈ Δ(φ, η)`; statements about coefficients are along `atTop` (`n → ∞`).
  `=O[·]`, `=o[·]`, `~[·]` are Mathlib's `IsBigO`, `IsLittleO`, `IsEquivalent`.

## Deviations from the printed paper

* Proposition 1: the generating function of the `λ_{k,l}` is used literally,
  `λ_{k,l} = [v^k t^l] e^t (1 + vt)^{-1-1/v}`; the printed sign `(-1)^l` in `e_k(α)` must be
  dropped (the printed version is false already for `k = 1`).
* Theorem 3B: the generating function of the polynomials `E_k` is
  `(1 - xu)^γ (1 + (1/x) log(1 - xu))^δ` (sign `+`, the printed `-` is a misprint).
* Theorems 3A, 3B and Corollaries 5, 6 are proved for all complex `α, γ, δ`, without the paper's
  hypotheses `α, γ, δ ∉ {0, 1, 2, …}`; correspondingly, the remainders are stated with real parts
  of the exponents.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section

namespace SingularityAnalysis

/-! ## Definitions -/

/-- The open Δ-domain `Δ(φ, η) = {z : |z| < 1 + η, z ≠ 1, |Arg(z - 1)| > φ}` of (2.5), written
with the equivalent condition `(Re z - 1) sin φ < |Im z| cos φ` (for `0 < φ < π`; see
`mem_Delta_iff_arg` below for the equivalence with the formulation of the paper). -/
def Delta (φ η : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 + η ∧ (z.re - 1) * Real.sin φ < |z.im| * Real.cos φ}

/-- The `n`-th Taylor coefficient `[zⁿ] f(z) = f⁽ⁿ⁾(0) / n!` of `f` at the origin. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

/-- `(1/z) log (1/(1 - z))`, extended by its limit `1` at `z = 0` (the paper uses this function,
which is analytic at `0`, instead of `log (1/(1 - z))`). -/
def logFactor (z : ℂ) : ℂ := dslope (fun w => -log (1 - w)) 0 z

/-- `(1/z) log ((1/z) log (1/(1 - z)))`, extended analytically at `z = 0`. -/
def logLogFactor (z : ℂ) : ℂ := dslope (fun w => log (logFactor w)) 0 z

/-- `G_k(α) = (d/ds)^k (1/Γ(-s)) |_{s = α}`, the numbers `G_k` of (3.17)
(for `α ∈ {0, 1, 2, …}`, `1/Γ(-α) = 0`). -/
def gammaDerivCoeff (k : ℕ) (α : ℂ) : ℂ := iteratedDeriv k (fun s : ℂ => (Gamma (-s))⁻¹) α

/-- The slowly varying factor `L(u) = (log u)^γ (log log u)^δ` of (3.1), on `ℂ`. -/
def Lc (γ δ : ℝ) (u : ℂ) : ℂ := log u ^ (γ : ℂ) * log (log u) ^ (δ : ℂ)

/-- The slowly varying factor `L(x) = (log x)^γ (log log x)^δ` on the reals. -/
def Lr (γ δ : ℝ) (x : ℝ) : ℝ := Real.log x ^ γ * Real.log (Real.log x) ^ δ

/-- The generalized binomial coefficient `(γ choose k) = γ(γ-1)⋯(γ-k+1)/k!` for complex `γ`. -/
def cchoose (γ : ℂ) (k : ℕ) : ℂ := (∏ j ∈ Finset.range k, (γ - j)) / k.factorial

/-- The functions `E_k(x)` of Theorem 3B, defined by
`∑_k E_k(x) u^k = (1 - xu)^γ (1 + (1/x) log(1 - xu))^δ` (sign `+`, see the module docstring).
By `E3B_polynomial`, `E_k` is a polynomial of degree `≤ k` in `x` (for `x ≠ 0`). -/
def E3B (γ δ : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  coeff (fun u => (1 - x * u) ^ γ * (1 + log (1 - x * u) / x) ^ δ) k

/-- Slow variation at `∞` in the sense of conditions (V1), (V2) of Section 4.2 of the paper:
there are `u₀ > 0`, `0 < φ < π/2` and `ε(u) → 0` such that
(V1) `L` is analytic and nonzero in `{u ≠ u₀ : |Arg(u - u₀)| ≤ π - φ}`, and
(V2) for real `u ≥ u₀` and `|θ| ≤ π - φ`: `|L(u e^{iθ})/L(u) - 1| < ε(u)` and
`|L(u log² u)/L(u) - 1| < ε(u)`. -/
structure SlowlyVarying (L : ℂ → ℂ) : Prop where
  exists_data : ∃ u₀ φ : ℝ, ∃ ε : ℝ → ℝ, 0 < u₀ ∧ 0 < φ ∧ φ < π / 2 ∧
    Tendsto ε atTop (𝓝 0) ∧
    -- (V1)
    (∀ u : ℂ, u ≠ u₀ → |arg (u - u₀)| ≤ π - φ → L u ≠ 0 ∧ AnalyticAt ℂ L u) ∧
    -- (V2)
    (∀ θ ∈ Icc (-(π - φ)) (π - φ), ∀ u : ℝ, u₀ ≤ u →
      ‖L (u * exp (θ * I)) / L u - 1‖ < ε u ∧
      ‖L (u * Real.log u ^ 2) / L u - 1‖ < ε u)

/-- A weaker notion of slow variation: (V1) and only the first half of (V2),
`|L(u e^{iθ})/L(u) - 1| < ε(u)`.  Theorem 5 holds under this weaker hypothesis. -/
structure SlowlyVaryingWeak (L : ℂ → ℂ) : Prop where
  exists_data : ∃ u₀ φ : ℝ, ∃ ε : ℝ → ℝ, 0 < u₀ ∧ 0 < φ ∧ φ < π / 2 ∧
    Tendsto ε atTop (𝓝 0) ∧
    -- (V1)
    (∀ u : ℂ, u ≠ u₀ → |arg (u - u₀)| ≤ π - φ → L u ≠ 0 ∧ AnalyticAt ℂ L u) ∧
    -- first half of (V2)
    (∀ θ ∈ Icc (-(π - φ)) (π - φ), ∀ u : ℝ, u₀ ≤ u →
      ‖L (u * exp (θ * I)) / L u - 1‖ < ε u)

/-- `e^t (1 + vt)^{-1-1/v}`, analytically continued to `v = 0` (see `lamGen_eq`). -/
def lamGen (v t : ℂ) : ℂ := exp (t - (v + 1) * dslope (fun w => log (1 + t * w)) 0 v)

/-- `λ_{k,l} = [v^k t^l] e^t (1 + vt)^{-1-1/v}` (Proposition 1). -/
def lamCoeff (k l : ℕ) : ℂ := coeff (fun t => coeff (fun v => lamGen v t) k) l

/-- The rising factorial `(α+1)(α+2)⋯(α+l)`. -/
def risingFrom (α : ℂ) (l : ℕ) : ℂ := ∏ i ∈ Finset.range l, (α + (i + 1))

/-- `e_k(α) = ∑_{l=k}^{2k} λ_{k,l} (α+1)⋯(α+l)` of Proposition 1 (without the printed `(-1)^l`). -/
def eCoeff (k : ℕ) (α : ℂ) : ℂ := ∑ l ∈ Finset.Icc k (2 * k), lamCoeff k l * risingFrom α l

/-- The exponential generating function of 2-regular graphs, `e^{-z/2 - z²/4} / √(1 - z)`
(Example (1.1) of the paper). -/
def twoRegular (z : ℂ) : ℂ := exp (-z / 2 - z ^ 2 / 4) * (1 - z) ^ (-(1 / 2 : ℂ))

/-! ## Sanity checks for the definitions -/

/-- `Delta φ η` coincides with the paper's `{ |z| < 1 + η, z ≠ 1, |Arg (z - 1)| > φ }`. -/
theorem mem_Delta_iff_arg {φ η : ℝ} (hφ : 0 < φ) (hφ' : φ < π) {z : ℂ} :
    z ∈ Delta φ η ↔ ‖z‖ < 1 + η ∧ z ≠ 1 ∧ φ < |arg (z - 1)| := by
  sorry

/-- For `v ≠ 0` (and `1 + vt ≠ 0`), `lamGen v t` is literally `e^t (1 + vt)^{-1-1/v}`. -/
theorem lamGen_eq {v t : ℂ} (hv : v ≠ 0) (h : 1 + v * t ≠ 0) :
    lamGen v t = exp t * (1 + v * t) ^ (-1 - 1 / v) := by
  sorry

/-! ## Section 2: the basic transfer theorems -/

/-- **Proposition 1.**  For every complex `α` and every `m`,
`[zⁿ](1 - z)^α = n^{-α-1}/Γ(-α) · ∑_{k<m} e_k(α)/n^k + O(n^{-Re α-1-m})`,
with `e_k(α) = ∑_{l=k}^{2k} λ_{k,l} (α+1)⋯(α+l)`, `e_0 = 1`. -/
theorem proposition1 (α : ℂ) (m : ℕ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α) n -
        (n : ℂ) ^ (-α - 1) / Gamma (-α) * ∑ k ∈ Finset.range m, eCoeff k α / (n : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1 - m)) := by
  sorry

/-- **Equation (2.2)**, for all `α ∈ ℂ`:
`[zⁿ](1-z)^α = n^{-α-1}/Γ(-α) (1 + α(α+1)/(2n) + α(α+1)(α+2)(3α+1)/(24n²)
  + α²(α+1)²(α+2)(α+3)/(48n³) + O(n^{-4}))`. -/
theorem eq2_2 (α : ℂ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α) n -
        (n : ℂ) ^ (-α - 1) / Gamma (-α) *
          (1 + α * (α + 1) / 2 / n + α * (α + 1) * (α + 2) * (3 * α + 1) / 24 / (n : ℂ) ^ 2 +
            α ^ 2 * (α + 1) ^ 2 * (α + 2) * (α + 3) / 48 / (n : ℂ) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1 - 4)) := by
  sorry

/-- **Theorem 1 (O-transfer).**  If `f` is analytic in `Δ(φ, η)` and
`f(z) = O(|1 - z|^α)` as `z → 1` in `Δ(φ, η)`, then `[zⁿ] f(z) = O(n^{-α-1})`. -/
theorem transfer_bigO {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  sorry

/-- **Corollary 1 (o-transfer).**  If `f` is analytic in `Δ(φ, η)` and
`f(z) = o(|1 - z|^α)` as `z → 1` in `Δ(φ, η)`, then `[zⁿ] f(z) = o(n^{-α-1})`. -/
theorem transfer_littleO {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  sorry

/-- **Corollary 2** (unified form).  If `f` is analytic in `Δ(φ, η)` and
`f(z) = K (1-z)^α + o(|1-z|^α)` as `z → 1` in `Δ`, then
`fₙ = K n^{-α-1}/Γ(-α) + o(n^{-α-1})`.  For `α ∈ {0, 1, 2, …}`, `1/Γ(-α) = 0`, and this is
Corollary 2 (ii): `fₙ = o(n^{-α-1})`. -/
theorem transfer_sim_littleO {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) (K : ℂ)
    (ho : (fun z => f z - K * (1 - z) ^ (α : ℂ)) =o[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n - K * ((n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ))))
      =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  sorry

/-- **Corollary 2 (i)** (`∼`-transfer).  If `α ∉ {0, 1, 2, …}`, `K ≠ 0`, `f` is analytic in
`Δ(φ, η)` and `f(z) ∼ K (1 - z)^α` as `z → 1` in `Δ`, then `fₙ ∼ K n^{-α-1} / Γ(-α)`. -/
theorem transfer_isEquivalent {f : ℂ → ℂ} {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2)
    (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η)) {K : ℂ} (hK : K ≠ 0)
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => K * (1 - z) ^ (α : ℂ))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => K * ((n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)))) := by
  sorry

/-- **Corollary 3** (formula (2.27b)).  If `f` is analytic in `Δ(φ, η)` and
`f(z) = ∑_j c_j (1-z)^{α_j} + O(|1-z|^A)` as `z → 1` in `Δ`, then
`fₙ = ∑_j c_j [zⁿ](1-z)^{α_j} + O(n^{-A-1})`. -/
theorem transfer_sum {f : ℂ → ℂ} {φ η A : ℝ} {m : ℕ} (c α : Fin m → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - ∑ j, c j * (1 - z) ^ α j) =O[𝓝[Delta φ η] 1]
      (fun z => ‖1 - z‖ ^ A)) :
    (fun n : ℕ => coeff f n - ∑ j, c j * coeff (fun z : ℂ => (1 - z) ^ α j) n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-A - 1)) := by
  sorry

/-! ## Section 3: a general asymptotic scale -/

/-- **Theorem 2** (`O`-transfer for the scale `(1-z)^α L(1/(1-z))`,
`L(u) = (log u)^γ (log log u)^δ`, `α, γ, δ` real). -/
theorem theorem2 {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) := by
  sorry

/-- **Corollary 4** (`o`-transfer for the same scale). -/
theorem corollary4 {f : ℂ → ℂ} {φ η α γ δ : ℝ} (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖Lc γ δ (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * Lr γ δ n) := by
  sorry

/-- **Theorem 3A.**  For all complex `α, γ` and every `M`,
`[zⁿ] (1-z)^α ((1/z) log(1/(1-z)))^γ
   = n^{-α-1} (log n)^γ (∑_{k<M} (-1)^k (γ choose k) G_k(α) / log^k n + O(log^{-M} n))`.
The paper's hypothesis `α, γ ∉ {0, 1, 2, …}` is not needed. -/
theorem theorem3A (α γ : ℂ) (M : ℕ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α * logFactor z ^ γ) n -
        (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
          ∑ k ∈ Finset.range M, (-1) ^ k * cchoose γ k * gammaDerivCoeff k α /
            ((Real.log n : ℝ) : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - M)) := by
  sorry

/-- **Theorem 3B.**  For all complex `α, γ, δ` and every `M`,
`[zⁿ] (1-z)^α ((1/z) log(1/(1-z)))^γ ((1/z) log((1/z) log(1/(1-z))))^δ
   = n^{-α-1} (log n)^γ (log log n)^δ
       (∑_{k<M} G_k(α) E_k(log log n) / (log n · log log n)^k + O(log^{-M} n))`.
The paper's hypotheses `α, γ, δ ∉ {0, 1, 2, …}` are not needed. -/
theorem theorem3B (α γ δ : ℂ) (M : ℕ) :
    (fun n : ℕ => coeff (fun z => (1 - z) ^ α * logFactor z ^ γ * logLogFactor z ^ δ) n -
        (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
          ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
          ∑ k ∈ Finset.range M, gammaDerivCoeff k α *
            E3B γ δ k ((Real.log (Real.log n) : ℝ) : ℂ) /
            (((Real.log n * Real.log (Real.log n) : ℝ)) : ℂ) ^ k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - M) *
          Real.log (Real.log n) ^ δ.re) := by
  sorry

/-- **Theorem 3B, supplement:** `E_k(x)` is (for `x ≠ 0`) a polynomial in `x` of degree `≤ k`
with coefficient `(-1)^k (γ choose k)` at `x^k`. -/
theorem E3B_polynomial (γ δ : ℂ) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ P.coeff k = (-1) ^ k * cchoose γ k ∧
      ∀ x : ℂ, x ≠ 0 → E3B γ δ k x = P.eval x := by
  sorry

/-- **Corollary 5** (without the paper's hypotheses `α, γ ∉ {0, 1, 2, …}`). -/
theorem corollary5 {f : ℂ → ℂ} {φ η : ℝ} {α γ : ℂ} {m : ℕ} (c : ℕ → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - (1 - z) ^ α * (-log (1 - z)) ^ γ *
        ∑ j ∈ Finset.range m, c j * (-log (1 - z)) ^ (-(j : ℂ)))
      =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ (γ - m)‖)) :
    (fun n : ℕ => coeff f n - (n : ℂ) ^ (-α - 1) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ∑ l ∈ Finset.range m,
          (∑ j ∈ Finset.range (l + 1), c j * (-1) ^ (l - j) * cchoose (γ - j) (l - j) *
            gammaDerivCoeff (l - j) α) / ((Real.log n : ℝ) : ℂ) ^ l)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ (γ.re - m)) := by
  sorry

/-- **Corollary 6** (without the paper's hypotheses `α, γ ∉ {0, 1, 2, …}`). -/
theorem corollary6 {f : ℂ → ℂ} {φ η : ℝ} {α γ δ : ℂ} {m : ℕ} (c : ℕ → ℂ) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : (fun z => f z - (1 - z) ^ α * (-log (1 - z)) ^ γ * log (-log (1 - z)) ^ δ *
        ∑ j ∈ Finset.range m, c j * log (-log (1 - z)) ^ (-(j : ℂ)))
      =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α.re * ‖(-log (1 - z)) ^ γ‖ *
        ‖log (-log (1 - z)) ^ (δ - m)‖)) :
    (fun n : ℕ => coeff f n - (n : ℂ) ^ (-α - 1) / Gamma (-α) * ((Real.log n : ℝ) : ℂ) ^ γ *
        ((Real.log (Real.log n) : ℝ) : ℂ) ^ δ *
        ∑ j ∈ Finset.range m, c j / ((Real.log (Real.log n) : ℝ) : ℂ) ^ j)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α.re - 1) * Real.log n ^ γ.re *
        Real.log (Real.log n) ^ (δ.re - m)) := by
  sorry

/-! ## Section 4: extensions -/

/-- **Theorem 4** (large functions).  If `f` is analytic in the unit disc and
`f(z) = O(|1 - z|^α)` uniformly in the disc, with `α < -1`, then `[zⁿ] f(z) = O(n^{-α-1})`. -/
theorem transfer_large {f : ℂ → ℂ} {α : ℝ} (hα : α < -1)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hO : f =O[𝓟 (ball (0 : ℂ) 1)] (fun z => ‖1 - z‖ ^ α)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1)) := by
  sorry

/-- **Theorem 5**, `O`-part, for `L` slowly varying in the sense of (V1), (V2). -/
theorem theorem5_bigO {f L : ℂ → ℂ} (hL : SlowlyVarying L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
  sorry

/-- **Theorem 5**, `o`-part, for `L` slowly varying in the sense of (V1), (V2). -/
theorem theorem5_littleO {f L : ℂ → ℂ} (hL : SlowlyVarying L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
  sorry

/-- **Theorem 5**, `∼`-part (`α ∉ {0, 1, 2, …}`), for `L` slowly varying in the sense of
(V1), (V2). -/
theorem theorem5_isEquivalent {f L : ℂ → ℂ} (hL : SlowlyVarying L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ (α : ℂ) * L (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)) * L n) := by
  sorry

/-- **Theorem 5**, `O`-part, under the weaker hypothesis `SlowlyVaryingWeak`. -/
theorem theorem5_bigO_weak {f L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hO : f =O[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
  sorry

/-- **Theorem 5**, `o`-part, under the weaker hypothesis `SlowlyVaryingWeak`. -/
theorem theorem5_littleO_weak {f L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) {φ η α : ℝ} (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (ho : f =o[𝓝[Delta φ η] 1] (fun z => ‖1 - z‖ ^ α * ‖L (1 / (1 - z))‖)) :
    (fun n : ℕ => coeff f n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-α - 1) * ‖L n‖) := by
  sorry

/-- **Theorem 5**, `∼`-part (`α ∉ {0, 1, 2, …}`), under the weaker hypothesis
`SlowlyVaryingWeak`. -/
theorem theorem5_isEquivalent_weak {f L : ℂ → ℂ} (hL : SlowlyVaryingWeak L) {φ η α : ℝ}
    (hφ : 0 < φ) (hφ' : φ < π / 2) (hη : 0 < η) (hf : DifferentiableOn ℂ f (Delta φ η))
    (hα : ∀ m : ℕ, α ≠ m)
    (hsim : f ~[𝓝[Delta φ η] 1] (fun z => (1 - z) ^ (α : ℂ) * L (1 / (1 - z)))) :
    (fun n : ℕ => coeff f n) ~[atTop]
      (fun n : ℕ => (n : ℂ) ^ ((-α - 1 : ℝ) : ℂ) / Gamma (-(α : ℂ)) * L n) := by
  sorry

/-! ## Section 5: Darboux's method; Example (1.1) -/

/-- **Darboux's lemma (5.2).**  If `g` is analytic in `|z| < 1` and `g^{(k)}` extends
continuously to `|z| ≤ 1`, then `[zⁿ] g = o(n^{-k})`. -/
theorem darboux_lemma {g G : ℂ → ℂ} (k : ℕ) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hG : ContinuousOn G (closedBall 0 1)) (hGg : EqOn G (iteratedDeriv k g) (ball 0 1)) :
    (fun n : ℕ => coeff g n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-(k : ℝ))) := by
  sorry

/-- **Example (1.1b)**, leading term: the number `fₙ = n! [zⁿ] e^{-z/2-z²/4}/√(1-z)` of
2-regular graphs on `n` labelled vertices satisfies `[zⁿ] … ∼ e^{-3/4} / √(π n)`. -/
theorem twoRegular_isEquivalent :
    (fun n : ℕ => coeff twoRegular n) ~[atTop]
      (fun n : ℕ => exp (-3 / 4) * (n : ℂ) ^ (-(1 / 2 : ℂ)) / Gamma (1 / 2)) := by
  sorry

end SingularityAnalysis
