module

public import SingularityAnalysis.Corollaries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Shared definitions

Definitions used by several parts of the formalization (`logFactor`, `logLogFactor`,
`gammaDerivCoeff`, `Lc`, `Lr`, `cchoose`, `E3B`, `SlowlyVarying`).  Originally this file
contained `sorry`-stubs for the then open results; all of them are now proved in their own files
(see the comments below), and this file contains no `sorry` any more.
-/

open Complex Set Filter Topology Metric Asymptotics
open scoped Real

@[expose] public noncomputable section
namespace SingularityAnalysis

/-! ### Auxiliary functions -/

/-- `(1/z) log (1/(1 - z))`, extended by its limit `1` at `z = 0`
(it is analytic at `0`, which is why the paper uses it instead of `log (1/(1-z))`). -/
def logFactor (z : ℂ) : ℂ := dslope (fun w => -log (1 - w)) 0 z

/-- `(1/z) log ((1/z) log (1/(1 - z)))`, extended analytically at `z = 0`. -/
def logLogFactor (z : ℂ) : ℂ := dslope (fun w => log (logFactor w)) 0 z

/-- `G_k(α) = (d/ds)^k (1/Γ(-s)) |_{s = α}`  (the numbers `G_k` of (3.17)). -/
def gammaDerivCoeff (k : ℕ) (α : ℂ) : ℂ := iteratedDeriv k (fun s : ℂ => (Gamma (-s))⁻¹) α

/-- The slowly varying factor `L(u) = (log u)^γ (log log u)^δ` of (3.1), on `ℂ`. -/
def Lc (γ δ : ℝ) (u : ℂ) : ℂ := log u ^ (γ : ℂ) * log (log u) ^ (δ : ℂ)

/-- The slowly varying factor `L(x) = (log x)^γ (log log x)^δ` on the reals. -/
def Lr (γ δ : ℝ) (x : ℝ) : ℝ := Real.log x ^ γ * Real.log (Real.log x) ^ δ

/-- The generalized binomial coefficient `(γ choose k) = γ(γ-1)⋯(γ-k+1)/k!` for complex `γ`. -/
def cchoose (γ : ℂ) (k : ℕ) : ℂ := (∏ j ∈ Finset.range k, (γ - j)) / k.factorial

/-! ### Proposition 1 -/

-- `proposition1`: see `SingularityAnalysis/Proposition1.lean` (literal `λ_{k,l}`, all `α`).

/-! ### Theorems 3A and 3B -/

/-- The polynomials `E_k(x)` of Theorem 3B: `∑_k E_k(x) u^k = (1 - xu)^γ (1 + (1/x) log(1 - xu))^δ`.
**Note:** the paper prints `(1 - (1/x) log(1 - xu))^δ`; the sign `+` is forced by the proof
(see `README.md`). -/
def E3B (γ δ : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  coeff (fun u => (1 - x * u) ^ γ * (1 + log (1 - x * u) / x) ^ δ) k

-- `theorem3B`: see `SingularityAnalysis/Theorem3B.lean` (without integrality hypotheses).

-- `corollary6`: see `SingularityAnalysis/Corollary6.lean` (without integrality hypotheses).

/-! ### Theorem 5: slowly varying functions -/

/-- Slow variation at `∞` in the sense of (V1), (V2) of Section 4.2. -/
structure SlowlyVarying (L : ℂ → ℂ) : Prop where
  exists_data : ∃ u₀ φ : ℝ, ∃ ε : ℝ → ℝ, 0 < u₀ ∧ 0 < φ ∧ φ < π / 2 ∧
    Tendsto ε atTop (𝓝 0) ∧
    -- (V1)
    (∀ u : ℂ, u ≠ u₀ → |arg (u - u₀)| ≤ π - φ → L u ≠ 0 ∧ AnalyticAt ℂ L u) ∧
    -- (V2)
    (∀ θ ∈ Icc (-(π - φ)) (π - φ), ∀ u : ℝ, u₀ ≤ u →
      ‖L (u * exp (θ * I)) / L u - 1‖ < ε u ∧
      ‖L (u * Real.log u ^ 2) / L u - 1‖ < ε u)

/-- A weaker notion of slow variation: (V1) and only the first half of (V2)
(`L(u e^{iθ}) ∼ L(u)` uniformly in `θ`).  The second half of (V2), `L(u log² u) ∼ L(u)`,
is not needed for Theorem 5 (see `theorem5_bigO_weak` etc.). -/
structure SlowlyVaryingWeak (L : ℂ → ℂ) : Prop where
  exists_data : ∃ u₀ φ : ℝ, ∃ ε : ℝ → ℝ, 0 < u₀ ∧ 0 < φ ∧ φ < π / 2 ∧
    Tendsto ε atTop (𝓝 0) ∧
    -- (V1)
    (∀ u : ℂ, u ≠ u₀ → |arg (u - u₀)| ≤ π - φ → L u ≠ 0 ∧ AnalyticAt ℂ L u) ∧
    -- first half of (V2)
    (∀ θ ∈ Icc (-(π - φ)) (π - φ), ∀ u : ℝ, u₀ ≤ u →
      ‖L (u * exp (θ * I)) / L u - 1‖ < ε u)

lemma SlowlyVarying.toWeak {L : ℂ → ℂ} (hL : SlowlyVarying L) : SlowlyVaryingWeak L := by
  obtain ⟨u0, φL, ε, h0, hφ, hφ', hε, hV1, hV2⟩ := hL.exists_data
  exact ⟨u0, φL, ε, h0, hφ, hφ', hε, hV1, fun θ hθ u hu => (hV2 θ hθ u hu).1⟩

-- `theorem5_bigO`: see `SingularityAnalysis/Theorem5.lean`.

-- `theorem5_littleO`: see `SingularityAnalysis/Theorem5.lean`.

-- `theorem5_isEquivalent`: see `SingularityAnalysis/Theorem5.lean`.

end SingularityAnalysis
