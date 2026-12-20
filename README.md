# Singularity Analysis in Lean 4

Formalization of

> P. Flajolet, A. Odlyzko, *Singularity analysis of generating functions*,
> SIAM J. Discrete Math. **3** (1990), no. 2, 216–240 [FO90].

in Lean 4 with Mathlib (Mathlib tag `v4.36.0`, toolchain `leanprover/lean4:v4.36.0`).

The results are listed below in the order of the paper. For each result the Lean name and the
file are given. Where the formalized statement differs from the printed one, the formalized
statement is given, followed by a paragraph "Deviations" and a sketch of the modified proof.
All proofs are complete: no step is left unproved (in Lean such a gap would be marked by the
placeholder `sorry`), and no axioms beyond the standard ones of Lean's logic are used.

## Layout

* `README.md` — this file: building, conventions, and all results of the paper with Lean names,
  files, deviations from the paper and proof sketches
* `lean/` — the Lean project (`lakefile.toml`, `SingularityAnalysis.lean`, `SingularityAnalysis/`,
  `Axioms.lean`)
* `lean/Challenge.lean` — the main results stated using Mathlib only (with `sorry`);
  `lean/Solution.lean` imports the library, which proves them; `lean/comparator.json` lists the
  compared theorems
* `lean/formalization.yaml` — metadata (scope, sources, deviations, use of AI)
* `LICENSE` — Apache License 2.0

## Building

```bash
cd lean
lake exe cache get          # Mathlib cache (if reachable); otherwise lake builds Mathlib itself (~1 h)
lake build
lake env lean Axioms.lean   # prints the axioms of the main theorems
lake comparator             # checks Solution against Challenge (needs `bwrap`)
```

`lake build` completes without errors. All main theorems listed in `Axioms.lean` depend,
according to `#print axioms`, only on `propext`, `Classical.choice` and `Quot.sound` (no `sorry`,
no additional axioms). `Challenge.lean` states 25 of the main results using Mathlib only;
`lake comparator` confirms that the library (imported by `Solution.lean`) proves exactly these
statements, with the same definitions and only these three axioms.

## How this formalization was made

All Lean code (definitions, statements and proofs) and this README were written by
an AI agent (Claude, Anthropic) under the direction of Daniel Krenn, who chose the scope and
decided how statements of the paper that are ambiguous or misprinted are to be read. The
proofs are checked by the Lean kernel; the correspondence with the paper, including all
deviations, is documented below and in `lean/formalization.yaml`.

## Conventions of the formalization

**Coefficients:** for every $`f\colon\mathbb{C}\to\mathbb{C}`$ (`coeff` in `Basic.lean`),

```math
[z^{n}]f := \frac{f^{(n)}(0)}{n!};
```

for $`f`$ analytic at $`0`$ this is the Taylor coefficient.

**$`\Delta`$-domain:** open, $`\Delta(\varphi,\eta)=\{z : |z|\lt1+\eta,\ (\mathrm{Re}\,z-1)\sin\varphi\lt|\mathrm{Im}\,z|\cos\varphi\}`$ (`Delta`); this is the same as $`\{|z|\lt1+\eta,\ z\neq1,\ |\mathrm{Arg}(z-1)|\gt\varphi\}`$ (`mem_Delta_iff_arg`). The hypothesis is always $`\texttt{DifferentiableOn}\;\mathbb{C}\;f\;(\texttt{Delta}\;\varphi\;\eta)`$ with $`0\lt\varphi\lt\pi/2`$, $`\eta\gt0`$. The paper requires analyticity on the closed set $`\Delta\setminus\{1\}`$; the formalized hypothesis is therefore weaker, and the theorems are (slightly) stronger.

**Asymptotics:** $`f\ \texttt{=O[}\mathcal N\texttt{[Delta}\;\varphi\;\eta\texttt{] 1]}\ g`$ means $`f=O(g)`$ as $`z\to1`$ in $`\Delta`$; `=O[atTop]`, `=o[atTop]`, `~[atTop]` as $`n\to\infty`$.

**Logarithms, powers:** principal branches (Mathlib `Complex.log`, `cpow`). In Theorems 3A/3B, as in the paper, the factors

```math
\mathsf{L}(z)=\frac1z\log\frac1{1-z}\quad(\texttt{logFactor}),\qquad
\mathsf{LL}(z)=\frac1z\log\Bigl(\frac1z\log\frac1{1-z}\Bigr)\quad(\texttt{logLogFactor})
```

are used; they are analytic at $`0`$ (extended continuously at $`z=0`$).

**Notation:** $`G_k(\alpha)=\frac{d^k}{ds^k}\frac1{\Gamma(-s)}\big|_{s=\alpha}`$ (`gammaDerivCoeff`), $`\binom{\gamma}{k}`$ for complex $`\gamma`$ (`cchoose`), $`L(u)=(\log u)^\gamma(\log\log u)^\delta`$ on $`\mathbb{C}`$ (`Lc`) resp. on $`\mathbb{R}`$ (`Lr`). In Mathlib, $`\Gamma`$ equals $`0`$ at the poles $`0,-1,-2,\dots`$; hence $`1/\Gamma(-\alpha)=0`$ for $`\alpha\in\mathbb{N}`$, as it should be mathematically.

## Section 2 of the paper: the basic transfer theorem

### Equations (2.1), (2.2): coefficients of $`(1-z)^\alpha`$

**Lean:** `coeff_one_sub_cpow`, `tendsto_coeff_one_sub_cpow`, `coeff_one_sub_cpow_sub_isLittleO_complex`; `eq2_2`, `eCoeff_one`, `eCoeff_two`, `eCoeff_three`. **File:** `Binomial.lean`, `ComplexAlpha.lean`, `Prop1Explicit.lean`.

**Status:** proved (for all $`\alpha\in\mathbb{C}`$), including the explicit values $`e_1,e_2,e_3`$.

(2.1) is formalized exactly, $`[z^{n}](1-z)^\alpha=\prod_{j\lt n}(j-\alpha)/n!`$.

The leading term $`n^{\alpha+1}[z^{n}](1-z)^\alpha\to1/\Gamma(-\alpha)`$ (`tendsto_coeff_one_sub_cpow`) is proved directly from (2.1) and Euler’s limit formula for $`\Gamma`$ (see Theorem 3A); it is the starting point of the identification of the Hankel integrals, from which Proposition 1 and (2.2) follow.

**Equation (2.2).** For all $`\alpha\in\mathbb{C}`$,

```math
\begin{gathered}
[z^{n}](1-z)^\alpha=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}\Bigl(1+\frac{\alpha(\alpha+1)}{2n}
+\frac{\alpha(\alpha+1)(\alpha+2)(3\alpha+1)}{24n^2}\\
+\frac{\alpha^2(\alpha+1)^2(\alpha+2)(\alpha+3)}{48n^3}\Bigr)+O\bigl(n^{-\mathrm{Re}\,\alpha-5}\bigr).
\end{gathered}
```

**Deviations.**

In the paper the error appears as $`O(n^{-4})`$ inside the bracket; for $`\alpha\notin\mathbb{N}`$ this is equivalent. For $`\alpha\in\mathbb{N}`$ the right-hand side is $`0+O(\cdot)`$, and the statement remains true.

**Proof.**

Proposition 1 with $`m=4`$ and $`e_1,e_2,e_3`$ from $`e_k=\sum_{l=k}^{2k}\lambda_{k,l}(\alpha+1)\cdots(\alpha+l)`$. The $`\lambda_{k,l}`$ for $`k\le3`$ are computed from the closed form $`\lambda_{k,l}=[u^k]\,A(u)^{l-k}(1+u)^{-1}/(l-k)!`$, $`A(u)=1-\log(1+u)/u`$ (`lamCoeff_eq`): $`\lambda_{1,1}=-1`$, $`\lambda_{1,2}=\frac12`$; $`\lambda_{2,2}=1`$, $`\lambda_{2,3}=-\frac56`$, $`\lambda_{2,4}=\frac18`$; $`\lambda_{3,3}=-1`$, $`\lambda_{3,4}=\frac{13}{12}`$, $`\lambda_{3,5}=-\frac7{24}`$, $`\lambda_{3,6}=\frac1{48}`$. For this a Cauchy product formula $`[u^n](fg)=\sum_{i\le n}[u^i]f\,[u^{n-i}]g`$ for $`f,g`$ analytic at $`0`$ was proved (`coeff_mul`, via $`\mathrm{dslope}`$), together with $`[u^n]\log(1+u)=-(-1)^n/n`$ from Mathlib.

### Proposition 1

**Lean:** `proposition1`, `lamGen`, `lamGen_eq`, `lamCoeff`, `coeffV_eq_sum`, `eCoeff`, `proposition1_literal_false`. **File:** `Prop1Algebra.lean`, `Proposition1.lean`.

**Status:** proved, with corrected sign; the misprint is shown formally.

**Proposition 1.** Let $`\lambda_{k,l}=[v^kt^l]\,e^t(1+vt)^{-1-1/v}`$ and $`e_k(\alpha)=\sum_{l=k}^{2k}\lambda_{k,l}\,(\alpha+1)(\alpha+2)\cdots(\alpha+l)`$. Then for *all* $`\alpha\in\mathbb{C}`$ and all $`m\in\mathbb{N}`$

```math
[z^{n}](1-z)^\alpha=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}\sum_{k\lt m}\frac{e_k(\alpha)}{n^k}
+O\bigl(n^{-\mathrm{Re}\,\alpha-1-m}\bigr),
```

with $`e_0=1`$. Moreover $`[v^k]\,e^t(1+vt)^{-1-1/v}=\sum_{l=k}^{2k}\lambda_{k,l}t^l`$ for all $`t`$, so $`\lambda_{k,l}=0`$ outside $`k\le l\le 2k`$.

**Deviations.**

- (2.4) reads $`e_k(\alpha)=\sum_l(-1)^l\lambda_{k,l}(\alpha+1)\cdots(\alpha+l)`$. The factor $`(-1)^l`$ is a misprint: with $`\lambda_{1,1}=-1`$, $`\lambda_{1,2}=\frac12`$ the printed formula gives $`e_1=(\alpha+1)(\alpha+4)/2`$ instead of $`\alpha(\alpha+1)/2`$. `proposition1_literal_false` proves formally that the printed version is already false for $`\alpha=\frac12`$, $`m=2`$. The Hankel proof of the paper (§3) yields the formula without $`(-1)^l`$: the term $`t^l`$ gives $`(-1)^l/\Gamma(-\alpha-l)=(\alpha+1)\cdots(\alpha+l)/\Gamma(-\alpha)`$, so the sign $`(-1)^l`$ is already absorbed by the Hankel formula.

- The condition $`\alpha\notin\{0,1,2,\dots\}`$ is dropped.

- $`\lambda_{k,l}`$ is defined literally: `lamGen v t` is $`e^t(1+vt)^{-1-1/v}`$, continuously extended at $`v=0`$ (`lamGen_eq` shows the literal formula for $`v\neq0`$), and `lamCoeff k l` is $`[t^l]\,[v^k]\,`$`lamGen v t`.

**Proof sketch (as in the paper, §3, (3.20)–(3.21)).**

Cauchy’s formula on a Hankel-type contour, substitution $`z=1+t/n`$: $`n^{\alpha+1}[z^{n}](1-z)^\alpha=\frac1{2\pi i}\int(-t)^\alpha(1+t/n)^{-n-1}\,dt`$. Decomposition $`e^t(1+t/n)^{-n-1}=\exp\bigl(tA(t/n)\bigr)/(1+t/n)`$ with $`A(u)=1-\log(1+u)/u`$; hence $`[v^k]`$ is a polynomial in $`t`$ of degree between $`k`$ and $`2k`$ (`coeffV_eq`). Uniform remainder in $`1/n`$ by Cauchy estimates in $`v`$ on the circle of radius $`1/(4(1+|t|)^2)`$ (`norm_lamGen_sub_le`). Termwise integration with the Hankel formula $`\frac1{2\pi i}\int(-t)^{\alpha}t^le^{-t}\,dt=(-1)^l/\Gamma(-\alpha-l)`$, i.e. the case $`k=0`$ of the Hankel formula of Theorem 3A, $`I_0(\alpha+l)=1/\Gamma(-\alpha-l)`$ (`hankel_zero_eq`), together with the identity $`(-1)^l/\Gamma(-\alpha-l)=(\alpha+1)\cdots(\alpha+l)/\Gamma(-\alpha)`$ (`inv_Gamma_neg_add_nat`).

### Theorem 1 ($`O`$-transfer)

**Lean:** `transfer_bigO`. **File:** `Transfer.lean` (auxiliary: `Basic.lean`, `Contour.lean`, `Estimates.lean`).

**Status:** proved; statement as in the paper (with open $`\Delta`$, see Conventions).

```math
f=O(|1-z|^\alpha)\ (z\to1\text{ in }\Delta),\ \alpha\in\mathbb{R}
\quad\Longrightarrow\quad [z^{n}]f=O(n^{-\alpha-1}).
```

**Deviation in the proof.**

The paper integrates over a circle of radius $`1/n`$ around $`1`$, two rays and an outer circular arc. Formalized is a *$`\Delta`$-contour*: apex $`1-1/n`$, two segments to a fixed point $`P`$ resp. $`\bar P`$ with $`\mathrm{Re}\,P\gt1`$, arc $`|z|=|P|`$. Cauchy’s formula for this contour (`coeff_eq_deltaContourInt`) is proved via the Taylor decomposition $`f(z)=\sum_{k\le n}f_kz^k+z^{n+1}g(z)`$, $`f_k=[z^k]f`$, with $`g`$ analytic in $`\Delta`$ (iterated `dslope`), i.e. $`f(z)/z^{n+1}=\sum_{k\lt n}f_kz^{k-n-1}+g(z)+f_n/z`$. The first two terms have the primitive $`\sum_{k\lt n}f_kz^{k-n}/(k-n)+G(z)`$, where $`G(z)=z\int_0^1g(tz)\,dt`$ is a primitive of $`g`$ on the star-shaped $`\Delta`$-domain (`exists_primitive_of_starConvex`); so their integral over the closed contour vanishes. The remaining integral is $`\oint dz/z=2\pi i`$ (`deltaContourInt_inv`): on the two segments, which lie in $`\mathrm{Re}\,z\gt0`$, $`\log`$ is a primitive, and they contribute $`\log P-\log\bar P=2i\arg P`$; the arc contributes $`(2\pi-2\arg P)i`$. Hence the contour integral of $`f(z)/z^{n+1}`$ is $`2\pi i\,f_n`$. The step “local $`O`$ $`\Rightarrow`$ global $`O`$” (2.7) is `exists_global_bound`. The estimates (2.9)–(2.14) are the same (`edge_bounds`, `one_div_pow_le_exp`, `integral_edge_le`).

**Second proof with the paper’s contour.**

`transfer_bigO_paper` (`PaperTheorem2.lean`): the same statement, proved as the special case $`\gamma=\delta=0`$ of `theorem2_paper`, i.e. with the circle of radius $`1/n`$ around $`1`$, two rays and an outer arc as in the paper.

**Supplement: complex $`\alpha`$.**

`transfer_bigO_complex` (`ComplexAlpha.lean`): $`f=O(|(1-z)^\alpha|)\Rightarrow[z^{n}]f=O(|n^{-\alpha-1}|)`$ for $`\alpha\in\mathbb{C}`$ (equivalent to the real version with $`\mathrm{Re}\,\alpha`$, since $`|(1-z)^\alpha|\asymp|1-z|^{\mathrm{Re}\,\alpha}`$ in $`\Delta`$).

### Corollary 1 ($`o`$-transfer)

**Lean:** `transfer_littleO`; complex: `transfer_littleO_complex`; with the paper’s contour: `transfer_littleO_paper`. **File:** `Transfer.lean`, `ComplexAlpha.lean`, `PaperTheorem2.lean`.

**Status:** proved; statement as in the paper. Second proof with the paper’s contour ($`\gamma=\delta=0`$ in `corollary4_paper`).

### Corollary 2 ($`\sim`$-transfer)

**Lean:** `transfer_sim_littleO`, `transfer_isEquivalent`, `coeff_one_sub_cpow_sub_isLittleO`; complex: `transfer_sim_littleO_complex`, `transfer_isEquivalent_complex`, `coeff_one_sub_cpow_sub_isLittleO_complex`. **File:** `Corollaries.lean`, `ComplexAlpha.lean`.

**Status:** proved; statement reformulated.

**Corollary 2.** Let $`\alpha\in\mathbb{R}`$ (resp. $`\alpha\in\mathbb{C}`$), $`K\in\mathbb{C}`$.

1.  If $`f(z)-K(1-z)^\alpha=o(|1-z|^\alpha)`$, then $`[z^{n}]f-K\,n^{-\alpha-1}/\Gamma(-\alpha)=o(n^{-\alpha-1})`$ (`transfer_sim_littleO`).

2.  If in addition $`K\neq0`$, $`\alpha\notin\mathbb{N}`$ and $`f\sim K(1-z)^\alpha`$, then $`[z^{n}]f\sim K\,n^{-\alpha-1}/\Gamma(-\alpha)`$ (`transfer_isEquivalent`).

**Deviations.**

The two cases of the paper ($`\alpha\notin\mathbb{N}`$: $`\sim`$; $`\alpha\in\mathbb{N}`$: $`o(n^{-\alpha-1})`$) are combined in (i), since $`1/\Gamma(-\alpha)=0`$ for $`\alpha\in\mathbb{N}`$.

**Proof.**

Corollary 1 applied to $`f-K(1-z)^\alpha`$ gives $`[z^{n}]f-K\,[z^{n}](1-z)^\alpha=o(n^{-\alpha-1})`$. The leading term of $`[z^{n}](1-z)^\alpha`$ comes from `coeff_one_sub_cpow_sub_isLittleO` (complex $`\alpha`$: `coeff_one_sub_cpow_sub_isLittleO_complex`), i.e. $`[z^{n}](1-z)^\alpha=n^{-\alpha-1}/\Gamma(-\alpha)+o(n^{-\alpha-1})`$; this is the limit `tendsto_coeff_one_sub_cpow` (derived from the exact formula (2.1) and Euler’s limit formula, see Theorem 3A) multiplied by $`n^{-\alpha-1}`$. For $`\alpha\in\mathbb{N}`$ both $`1/\Gamma(-\alpha)`$ and, for $`n\gt\alpha`$, $`[z^{n}](1-z)^\alpha`$ vanish, so (i) reads $`[z^{n}]f=o(n^{-\alpha-1})`$. (ii) follows from (i), since $`K/\Gamma(-\alpha)\neq0`$.

### Corollary 3 ($`\Sigma`$-transfer)

**Lean:** `transfer_sum`. **File:** `Corollaries.lean`.

**Status:** proved; slightly generalized.

```math
f=\sum_{j\lt m}c_j(1-z)^{\alpha_j}+O(|1-z|^A)
\;\Longrightarrow\;
[z^{n}]f=\sum_{j\lt m}c_j\,[z^{n}](1-z)^{\alpha_j}+O(n^{-A-1}),
```

i.e. the form (2.27b) with exact binomial coefficients; $`c_j,\alpha_j\in\mathbb{C}`$ arbitrary (no ordering of the $`\alpha_j`$ needed), $`A\in\mathbb{R}`$.

**Form (2.27c).** Under the same hypothesis (`corollary3_expansion`, `PaperForms2.lean`)

```math
[z^{n}]f=\sum_{j\lt m}\ \sum_{k\lt\lceil A-\mathrm{Re}\,\alpha_j\rceil}
\frac{c_j\,e_k(\alpha_j)}{\Gamma(-\alpha_j)}\,n^{-\alpha_j-k-1}+O(n^{-A-1}),
```

i.e. a sum of terms $`c'_i n^{-\alpha'_i-1}`$ with $`\alpha'_i\in\{\alpha_j\}+\mathbb{N}`$ and $`\mathrm{Re}\,\alpha'_i\lt A`$, as in (2.27c), with explicitly given $`c'_i`$.

**Proof.**

`transfer_sum` and, for each $`j`$, Proposition 1 with $`m=\lceil A-\mathrm{Re}\,\alpha_j\rceil`$; the error $`O(n^{-\mathrm{Re}\,\alpha_j-1-m})`$ is $`O(n^{-A-1})`$.

## Section 3: a general asymptotic scale

### Theorem 2

**Lean:** `theorem2` (weighted proof), `theorem2_paper` (proof of the paper), `theorem2_of_theorem5` (from Theorem 5). **File:** `LogScale.lean`, `Weighted.lean`; `PaperContour.lean`, `PaperTheorem2.lean`; `SlowlyVaryingLog.lean`.

**Status:** proved three times; statement as in the paper ($`\alpha,\gamma,\delta\in\mathbb{R}`$).

```math
f=O\Bigl(|1-z|^\alpha\,\Bigl|L\Bigl(\frac1{1-z}\Bigr)\Bigr|\Bigr)
\;\Longrightarrow\;[z^{n}]f=O\bigl(n^{-\alpha-1}L(n)\bigr),\qquad
L(u)=(\log u)^\gamma(\log\log u)^\delta.
```

**First proof (`theorem2`): weighted transfer theorem.**

Instead of splitting at $`t=\log^2n`$, the following is proved in general (`transfer_bigO_weighted`, `transfer_littleO_weighted`): if $`w\gt0`$ is a *Potter weight*, i.e. $`w(y)\le C\max(y/x,x/y)^\kappa w(x)`$ for all $`x,y\gt0`$ (`PotterWeight`), then

```math
f=O\bigl(|1-z|^\alpha w(1/|1-z|)\bigr)\;\Longrightarrow\;[z^{n}]f=O\bigl(n^{-\alpha-1}w(n)\bigr),
```

and likewise for $`o`$. Theorem 2 follows with $`w(x)=\log(x+e^e)^\gamma\log\log(x+e^e)^\delta`$ (`logWeight`), which is comparable to $`|L(1/(1-z))|`$ and $`L(n)`$.

**Second proof (`theorem2_paper`): as in the paper, (3.3)–(3.9).**

Contour as in the paper: circular arc $`|z-1|=1/n`$, rays $`z=1+\omega t/n`$, $`1\le t\le En`$, outer arc (`paperContourInt`). Cauchy’s formula for it follows from `paperContourInt_eq_deltaContourInt`: on two open convex half-regions (`halfRegion`) the function $`f(z)/z^{n+1}`$ has primitives, so the integrals over “circular arc + ray” and “segment from the apex $`1-1/n`$” coincide. The estimates:

- Circle: $`|1-z|=1/n`$, so $`M_1(n)=\sup_{|u|=n}|L(u)|=O(L(n))`$ (3.3).

- Rays, $`1\le t\le\log^2n`$: $`M_2(n)=O(L(n))`$, more precisely $`w(n/t)\le 2^{|\gamma|+|\delta|}w(n)`$ (`eventually_logWeight_div_le`) (3.5).

- Rays, $`t\gt\log^2n`$: crude bound for $`L`$ and $`(1+t\cos\psi/n)^{-n}\le e^3e^{-t\cos\psi/2}`$; the contribution is super-polynomially small (3.7).

- Far from $`1`$ and outer arc: exponentially small (3.9).

The only difference from the paper: instead of “$`|L(u)|`$ is linearly bounded”, $`|L(u)|\le C|u|^{|\gamma|+|\delta|}`$ is used (the paper itself remarks that $`|u|^\varepsilon`$ suffices). The core is stated separately as `paper_raw`: if $`|f(z)|\le C'|1-z|^\alpha w(1/|1-z|)`$ near $`1`$, then $`|f_n|\le(C'A+\varepsilon)\,n^{-\alpha-1}w(n)`$ for large $`n`$, with $`A`$ depending only on $`\varphi,\eta,\alpha,\gamma,\delta`$; the part far from $`1`$ is only bounded by $`\varepsilon\,n^{-\alpha-1}w(n)`$. From this follow `theorem2_paper` ($`\varepsilon=1`$) and `corollary4_paper`.

**Third proof: as a special case of Theorem 5.**

`theorem2_of_theorem5`, likewise `corollary4_of_theorem5` (`SlowlyVaryingLog.lean`). The core is `slowlyVarying_Lcc`: $`L(u)=(\log u)^\gamma(\log\log u)^\delta`$ is slowly varying in the sense of (V1), (V2) for all $`\gamma,\delta\in\mathbb{C}`$, with $`\varphi=\pi/3`$, see Theorem 5. As a by-product, Theorem 5 also gives a $`\sim`$-transfer for this scale (`theorem2_isEquivalent`): for $`\alpha\in\mathbb{R}\setminus\mathbb{N}`$, $`\gamma,\delta\in\mathbb{C}`$, $`f\sim(1-z)^\alpha L(\frac1{1-z})`$ implies $`[z^{n}]f\sim n^{-\alpha-1}L(n)/\Gamma(-\alpha)`$.

**Supplement: complex exponents.**

`theorem2_complex` (`ComplexExponents.lean`): for $`\alpha,\gamma,\delta\in\mathbb{C}`$ and $`L(u)=(\log u)^\gamma(\log\log u)^\delta`$ (principal branches, `Lcc`),

```math
f=O\Bigl((1-z)^\alpha L\Bigl(\frac1{1-z}\Bigr)\Bigr)\;\Longrightarrow\;
[z^{n}]f=O\bigl(n^{-\alpha-1}L(n)\bigr).
```

Proof: $`|w^\gamma|=|w|^{\mathrm{Re}\,\gamma}e^{-\arg w\,\mathrm{Im}\,\gamma}`$ and $`|\arg w|\le\pi`$, hence $`e^{-\pi|\mathrm{Im}\,\gamma|}\le|w^\gamma|/|w|^{\mathrm{Re}\,\gamma}\le e^{\pi|\mathrm{Im}\,\gamma|}`$ (for $`w\neq0`$); this reduces everything to `theorem2` with $`\mathrm{Re}\,\alpha,\mathrm{Re}\,\gamma,\mathrm{Re}\,\delta`$.

### Corollary 4

**Lean:** `corollary4` (weighted), `corollary4_paper` (paper’s contour); complex: `corollary4_complex`. **File:** `LogScale.lean`, `PaperTheorem2.lean`, `ComplexExponents.lean`.

**Status:** proved twice; statement as in the paper; additionally for $`\alpha,\gamma,\delta\in\mathbb{C}`$.

The proof with the paper’s contour: given $`\varepsilon\gt0`$, the $`o`$-hypothesis gives $`|f(z)|\le C'|1-z|^\alpha w(1/|1-z|)`$ near $`1`$ with $`C'=\varepsilon/(2(A+1))`$; `paper_raw` with $`\varepsilon/2`$ gives $`|f_n|\le\varepsilon\,n^{-\alpha-1}w(n)`$ for large $`n`$.

### Theorem 3A

**Lean:** `theorem3A`; Hankel integrals: `hankel`, `hankel_eq_gammaDerivCoeff`. **File:** `Theorem3A.lean` (auxiliary: `HankelSetup.lean`, `HankelIntegral.lean`, `HankelEdge.lean`, `HankelEdgeInt.lean`).

**Status:** proved; statement reformulated and generalized.

**Theorem 3A.** For all $`\alpha,\gamma\in\mathbb{C}`$ and all $`M\in\mathbb{N}`$, with $`f(z)=(1-z)^\alpha\mathsf{L}(z)^\gamma`$,

```math
[z^{n}]f=n^{-\alpha-1}(\log n)^\gamma\sum_{k\lt M}
\frac{(-1)^k\binom{\gamma}{k}G_k(\alpha)}{(\log n)^k}
+O\bigl(n^{-\mathrm{Re}\,\alpha-1}(\log n)^{\mathrm{Re}\,\gamma-M}\bigr).
```

**Deviations.**

- The hypothesis $`\alpha,\gamma\notin\{0,1,2,\dots\}`$ is dropped.

- Instead of $`f_n\sim\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}(\log n)^\gamma\bigl(1+\sum_{k\ge1}C_k/\log^kn\bigr)`$ with $`C_k=(-1)^k\binom\gamma k\Gamma(-\alpha)G_k(\alpha)`$, the expansion is multiplied out ($`G_0=1/\Gamma(-\alpha)`$) and stated with an explicit error term for every $`M`$. For $`\alpha\notin\mathbb{N}`$ this is equivalent, and it avoids dividing by $`1/\Gamma(-\alpha)`$, which is impossible for $`\alpha\in\mathbb{N}`$.

**Proof sketch.**

As in the paper (Cauchy’s formula, Hankel contour, (3.13)–(3.17)), with the following changes: contour with corner $`P_n=1-1/n+(1+i)/4`$ (edges with fixed directions $`(1\pm i)/4`$), splitting at $`r=\log n`$ instead of $`\log^2n`$, uniform remainder estimate for $`(1-\log(-t)/\log n)^\gamma`$ (`exists_binomial_remainder`). The Hankel formula $`G_k=\frac1{2\pi i}\int_H(-t)^\alpha\log^k(-t)e^{-t}dt`$ is not proved separately. For $`\gamma=0`$ the raw form of Theorem 3A gives $`n^{\alpha+1}[z^{n}](1-z)^\alpha\to I_0(\alpha)`$. Independently, `tendsto_coeff_one_sub_cpow` (`Binomial.lean`) gives $`n^{\alpha+1}[z^{n}](1-z)^\alpha\to1/\Gamma(-\alpha)`$: with $`s=-\alpha`$, the exact formula (2.1) (`coeff_one_sub_cpow`) gives $`n^{\alpha+1}[z^{n}](1-z)^\alpha=n^{1-s}\prod_{j\lt n}(s+j)/n!=\frac{n}{s+n}\cdot\frac1{\Gamma_n(s)}`$ with Euler’s sequence $`\Gamma_n(s)=n^s\,n!/\prod_{j\le n}(s+j)`$ (Mathlib `GammaSeq`), and Euler’s limit formula $`\Gamma_n(s)\to\Gamma(s)`$ (`GammaSeq_tendsto_Gamma`) gives the claim for $`\alpha\notin\mathbb{N}`$. For $`\alpha\in\mathbb{N}`$ the product contains the factor $`\alpha-\alpha=0`$ as soon as $`n\gt\alpha`$, so the coefficients vanish eventually, and $`1/\Gamma(-\alpha)=0`$. Uniqueness of limits gives $`I_0(\alpha)=1/\Gamma(-\alpha)`$ (`hankel_zero_eq`); differentiation under the integral sign gives $`I_k=\partial_\alpha^kI_0=G_k`$ (`hankel_eq_gammaDerivCoeff`). Proposition 1 and (2.2) are proved afterwards from this identification and are not used here.

**Literal form.**

`theorem3A_paperForm`, `theorem3A_isEquivalent` (`PaperForms2.lean`): for $`\alpha\notin\mathbb{N}`$ and $`\gamma\in\mathbb{C}`$ there is $`h(n)=O((\log n)^{-M})`$ with

```math
[z^{n}]f=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}(\log n)^\gamma
\Bigl[\sum_{k\lt M}\frac{C_k}{(\log n)^k}+h(n)\Bigr],\qquad
C_k=(-1)^k\binom\gamma k\Gamma(-\alpha)G_k(\alpha),\ C_0=1,
```

in particular $`[z^{n}]f\sim n^{-\alpha-1}(\log n)^\gamma/\Gamma(-\alpha)`$. The paper’s hypothesis $`\gamma\notin\mathbb{N}`$ is not needed.

### Theorem 3B

**Lean:** `theorem3B`, `E3B`; polynomial: `E3B_polynomial`, `E3Bpoly`, `natDegree_E3Bpoly`. **File:** `Theorem3B.lean` (auxiliary: `LogLogSetup.lean`, `TaylorUniform.lean`, `EdgeGeneric.lean`, `Theorem3BPointwise.lean`, `Theorem3BTail.lean`); `EkPolynomial.lean`.

**Status:** proved; sign corrected, statement reformulated and generalized.

**Theorem 3B.** Let $`\sum_{k\ge0}E_k(x)u^k=(1-xu)^\gamma\bigl(1+\tfrac1x\log(1-xu)\bigr)^\delta`$. For all $`\alpha,\gamma,\delta\in\mathbb{C}`$ and all $`M\in\mathbb{N}`$, with $`f(z)=(1-z)^\alpha\mathsf{L}(z)^\gamma\mathsf{LL}(z)^\delta`$,

```math
\begin{gathered}
[z^{n}]f=n^{-\alpha-1}(\log n)^\gamma(\log\log n)^\delta
\sum_{k\lt M}\frac{G_k(\alpha)\,E_k(\log\log n)}{(\log n\,\log\log n)^k}\\
+O\bigl(n^{-\mathrm{Re}\,\alpha-1}(\log n)^{\mathrm{Re}\,\gamma-M}(\log\log n)^{\mathrm{Re}\,\delta}\bigr).
\end{gathered}
```

**Deviations.**

- Generating function of the $`E_k`$: “$`+`$” instead of “$`-`$” before $`\frac1x\log(1-xu)`$ (misprint).

- No hypothesis $`\alpha,\gamma,\delta\notin\mathbb{N}`$; multiplied-out form as in Theorem 3A (in the paper $`e_k(x)=\Gamma(-\alpha)G_k(\alpha)E_k(x)`$).

**Supplement.** For all $`\gamma,\delta\in\mathbb{C}`$ and $`k\in\mathbb{N}`$ there is a polynomial $`P_k`$ of degree $`\le k`$ with coefficient $`(-1)^k\binom{\gamma}{k}`$ at $`x^k`$ and $`E_k(x)=P_k(x)`$ for all $`x\neq0`$ (`E3B_polynomial`). For $`\gamma\notin\mathbb{N}`$, $`P_k`$ has degree exactly $`k`$ (`natDegree_E3Bpoly`); hence $`e_k=\Gamma(-\alpha)G_k(\alpha)E_k`$ is a polynomial of degree $`k`$ as well, provided $`\Gamma(-\alpha)G_k(\alpha)\neq0`$.

**Proof.**

With $`w=xu`$ and $`y=1/x`$ we have $`E_k(x)=x^k\,[w^k](1-w)^\gamma(1+y\,\ell(w))^\delta`$, $`\ell(w)=\log(1-w)`$. The Taylor decomposition $`(1+s)^\delta=\sum_{j\le k}\binom\delta j s^j+s^{k+1}R(s)`$ and $`\ell(w)^j=O(w^j)`$ give $`[w^k](1-w)^\gamma(1+y\ell)^\delta=\sum_{j\le k}q_{k,j}y^j`$ with $`q_{k,j}=\sum_{i\le k}[w^i](1-w)^\gamma\binom\delta j[w^{k-i}]\ell^j`$ (`coeff_H`); hence $`E_k(x)=\sum_{j\le k}q_{k,j}x^{k-j}`$, and $`q_{k,0}=[w^k](1-w)^\gamma=(-1)^k\binom\gamma k`$. The degree statement of the paper ($`\deg e_k=k`$) requires $`\gamma\notin\mathbb{N}`$; for $`\gamma\in\{0,\dots,k-1\}`$ the degree is smaller.

**Proof sketch (Theorem 3B).**

As for 3A. In addition: $`\mathsf{LL}`$ is defined on $`\mathbb{C}\setminus[1,\infty)`$ and takes values in the slit plane (integral representation $`\mathsf{L}(z)=\int_0^1(1-tz)^{-1}dt`$, hence $`\mathrm{sgn}\,\mathrm{Im}\,\mathsf{L}(z)=\mathrm{sgn}\,\mathrm{Im}\,z`$). On the edges, (3.19) is used; the remainder of $`(1-v)^\gamma(1+\log(1-v)/x)^\delta`$ in $`v`$ is controlled uniformly in $`x=\log\log n\ge4`$ by Cauchy estimates (`norm_sub_taylor_le`).

**Literal form.**

`theorem3B_paperForm`, `theorem3B_isEquivalent` (`PaperForms2.lean`): for $`\alpha\notin\mathbb{N}`$ and $`\gamma,\delta\in\mathbb{C}`$ there is $`h(n)=O((\log n)^{-M})`$ with

```math
[z^{n}]f=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}(\log n)^\gamma(\log\log n)^\delta
\Bigl[\sum_{k\lt M}\frac{e_k(\log\log n)}{(\log n\,\log\log n)^k}+h(n)\Bigr],
```

$`e_k(x)=\Gamma(-\alpha)G_k(\alpha)E_k(x)`$ (`e3B`), $`e_0=1`$; in particular $`[z^{n}]f\sim n^{-\alpha-1}(\log n)^\gamma(\log\log n)^\delta/\Gamma(-\alpha)`$.

### Corollary 5

**Lean:** `corollary5`. **File:** `Corollary5.lean`.

**Status:** proved; statement reformulated and generalized.

**Corollary 5.** Let $`\Lambda=\log\frac1{1-z}`$, $`\alpha,\gamma\in\mathbb{C}`$, $`c_j\in\mathbb{C}`$. If

```math
f(z)-(1-z)^\alpha\Lambda^\gamma\sum_{j\lt m}c_j\Lambda^{-j}
=O\bigl(|1-z|^{\mathrm{Re}\,\alpha}\,|\Lambda^{\gamma-m}|\bigr)\qquad(z\to1\text{ in }\Delta),
```

then

```math
[z^{n}]f=n^{-\alpha-1}(\log n)^\gamma\sum_{l\lt m}\frac{c'_l}{(\log n)^l}
+O\bigl(n^{-\mathrm{Re}\,\alpha-1}(\log n)^{\mathrm{Re}\,\gamma-m}\bigr)
```

with

```math
c'_l=\sum_{j\le l}c_j(-1)^{l-j}\binom{\gamma-j}{l-j}G_{l-j}(\alpha).
```

**Deviations.**

No hypothesis $`\alpha,\gamma\notin\mathbb{N}`$; the coefficients (in the paper “computable from 3A”) are given explicitly, multiplied out with the factor $`1/\Gamma(-\alpha)`$; the $`O`$-hypothesis is written in norm form (equivalent to $`O(|1-z|^{\alpha}\Lambda^{\gamma-m})`$ in $`\Delta`$).

**Proof sketch.**

As in the paper: replacing $`\Lambda^{\gamma-j}`$ by $`\mathsf{L}^{\gamma-j}`$ costs $`O(|1-z|^{\mathrm{Re}\,\alpha+1}|\Lambda|^{\mathrm{Re}\,\gamma-j})`$; the errors are transferred with Theorem 2, the main terms with Theorem 3A.

**Literal form (3.22).**

`corollary5_paperForm` (`PaperForms.lean`): if for $`z\in\Delta`$ near $`1`$

```math
f(z)=(1-z)^\alpha\Lambda^\gamma\Bigl[\sum_{j\lt m}c_j\Lambda^{-j}+g(z)\Bigr],\qquad
g(z)=O\bigl(|\Lambda|^{-m}\bigr),
```

then there is $`h`$ with $`h(n)=O((\log n)^{-m})`$ and

```math
[z^{n}]f=n^{-\alpha-1}(\log n)^\gamma\Bigl[\sum_{l\lt m}\frac{c'_l}{(\log n)^l}+h(n)\Bigr]
\quad\text{for large }n,
```

for all $`\alpha,\gamma\in\mathbb{C}`$. Proof: $`|(1-z)^\alpha|\le e^{\pi|\mathrm{Im}\,\alpha|}|1-z|^{\mathrm{Re}\,\alpha}`$ and $`|\Lambda^\gamma|\,|\Lambda|^{-m}=|\Lambda^{\gamma-m}|`$ lead to the hypothesis of Corollary 5; its error term is divided by $`|n^{-\alpha-1}(\log n)^\gamma| =n^{-\mathrm{Re}\,\alpha-1}(\log n)^{\mathrm{Re}\,\gamma}`$.

### Corollary 6

**Lean:** `corollary6`. **File:** `Corollary6.lean`.

**Status:** proved; statement reformulated and generalized.

**Corollary 6.** Let $`\Lambda=\log\frac1{1-z}`$, $`\alpha,\gamma,\delta\in\mathbb{C}`$. If

```math
f(z)-(1-z)^\alpha\Lambda^\gamma(\log\Lambda)^\delta\sum_{j\lt m}c_j(\log\Lambda)^{-j}
=O\bigl(|1-z|^{\mathrm{Re}\,\alpha}|\Lambda^\gamma|\,|(\log\Lambda)^{\delta-m}|\bigr),
```

then

```math
[z^{n}]f=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}(\log n)^\gamma(\log\log n)^\delta
\sum_{j\lt m}\frac{c_j}{(\log\log n)^j}
+O\bigl(n^{-\mathrm{Re}\,\alpha-1}(\log n)^{\mathrm{Re}\,\gamma}(\log\log n)^{\mathrm{Re}\,\delta-m}\bigr).
```

**Deviations.**

No hypothesis $`\alpha,\gamma\notin\mathbb{N}`$; error in norm form.

**Proof sketch.**

Replace $`\Lambda^\gamma(\log\Lambda)^{\delta-j}`$ by $`\mathsf{L}^\gamma\mathsf{LL}^{\delta-j}`$ (error $`O(|1-z|^{\mathrm{Re}\,\alpha+1}\cdots)`$, `norm_cor6_diff`); transfer the error with Theorem 2; each main term with Theorem 3B for $`M=1`$, whose error $`O((\log n)^{-1})`$ is smaller than any power of $`\log\log n`$.

**Literal form (3.23).**

`corollary6_paperForm` (`PaperForms.lean`): for $`\alpha\notin\mathbb{N}`$ (as in the paper) and $`\gamma,\delta\in\mathbb{C}`$: if $`f(z)=(1-z)^\alpha\Lambda^\gamma(\log\Lambda)^\delta\bigl[\sum_{j\lt m}c_j(\log\Lambda)^{-j}+g(z)\bigr]`$, $`g(z)=O(|\log\Lambda|^{-m})`$, then

```math
[z^{n}]f=\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}(\log n)^\gamma(\log\log n)^\delta
\Bigl[\sum_{j\lt m}\frac{c_j}{(\log\log n)^j}+h(n)\Bigr],\qquad h(n)=O\bigl((\log\log n)^{-m}\bigr).
```

Here $`\alpha\notin\mathbb{N}`$ is necessary: for $`\alpha\in\mathbb{N}`$ the prefactor is $`0`$, and the bracket form cannot hold; Corollary 6 covers that case.

## Section 4: extensions

### Theorem 4 (large functions)

**Lean:** `transfer_large`. **File:** `LargeFunctions.lean`.

**Status:** proved; hypothesis uniform on $`|z|\lt1`$.

**Theorem 4.** Let $`f`$ be analytic in $`|z|\lt1`$, $`\alpha\lt-1`$, and $`|f(z)|\le C|1-z|^\alpha`$ for *all* $`|z|\lt1`$. Then $`[z^{n}]f=O(n^{-\alpha-1})`$.

**Deviations.**

The paper says “as $`z\to1`$ in this domain”. In this local reading the theorem is false (counterexample $`f(z)=(1+z)^{-10}`$, $`\alpha=-2`$). In Flajolet–Sedgewick \[FS09, Note VI.10, p. 392\] the result appears as a note (“Transfer of large negative exponents”), with the hypothesis $`f(z)=O((1-z)^{-\alpha})`$, $`\alpha\gt1`$, required *in the whole of the open disc*; with $`\alpha\mapsto-\alpha`$ this is exactly the uniform version above. Alternatively, the local hypothesis of the paper suffices if $`1`$ is the only singularity on the unit circle (local version below); the counterexample has a singularity at $`z=-1`$.

**Proof.**

As in the paper, circle of radius $`1-1/n`$.

**Theorem 4, local version.** Let $`f`$ be analytic on a set containing $`\{|z|\le1\}\setminus\{1\}`$ (i.e. $`1`$ is the only singularity on the unit circle), $`\alpha\lt-1`$, and $`f(z)=O(|1-z|^\alpha)`$ as $`z\to1`$ in $`|z|\lt1`$ (local hypothesis as in the paper). Then $`[z^{n}]f=O(n^{-\alpha-1})`$.

**Lean:** `transfer_large_local`. **File:** `PaperForms2.lean`.

**Proof.**

Near $`1`$ the bound holds by hypothesis; on the compact set $`\{|z|\le1,\ |1-z|\ge\delta\}`$ the function $`f`$ is continuous, hence bounded, and there $`|1-z|^\alpha\ge2^\alpha`$. Hence $`|f(z)|\le C|1-z|^\alpha`$ on all of $`|z|\lt1`$, and the uniform version of Theorem 4 gives the claim.

### Theorem 5 (slowly varying functions)

**Lean:** `SlowlyVarying`; `theorem5_bigO`, `theorem5_littleO`, `theorem5_isEquivalent`; weaker version: `SlowlyVaryingWeak`, `theorem5_bigO_weak`, `theorem5_littleO_weak`, `theorem5_isEquivalent_weak`. **File:** `Statements.lean`, `Theorem5Setup.lean`, `Theorem5.lean`.

**Status:** proved; hypotheses (V1), (V2) literally.

For $`L`$ slowly varying in the sense of (V1), (V2) and $`\alpha\in\mathbb{R}`$:

```math
\begin{aligned}
f=O\bigl(|1-z|^\alpha|L(\tfrac1{1-z})|\bigr)&\;\Rightarrow\;[z^{n}]f=O(n^{-\alpha-1}|L(n)|),\\
f=o\bigl(|1-z|^\alpha|L(\tfrac1{1-z})|\bigr)&\;\Rightarrow\;[z^{n}]f=o(n^{-\alpha-1}|L(n)|),\\
f\sim(1-z)^\alpha L(\tfrac1{1-z}),\ \alpha\notin\mathbb{N}&\;\Rightarrow\;
[z^{n}]f\sim\frac{n^{-\alpha-1}}{\Gamma(-\alpha)}L(n).
\end{aligned}
```

**Deviations.**

In the $`\sim`$-statement, $`\alpha\notin\mathbb{N}`$ is required explicitly (otherwise the right-hand side is $`0`$). Otherwise as in the paper.

**Proof sketch (different from the indicated “adaptation of Corollary 1”).**

1.  (V1) and the first half of (V2) imply $`\ell(u)=uL'(u)/L(u)\to0`$ on the real axis (`SVData.tendsto_logDer`): a Cauchy estimate for $`w\mapsto L(we^{i\tau})/L(w)`$ on the circle $`|w-u|=u/4`$ gives $`|\ell(ue^{i\tau})-\ell(u)|\le32\eta`$; the fundamental theorem of calculus in the angle variable, $`L(ue^{i\theta})/L(u)-1=\int_0^\theta i\ell(ue^{i\tau})L(ue^{i\tau})/L(u)\,d\tau`$, then gives $`|\ell(u)|\le C\eta`$.

2.  Grönwall: $`|L(y)-L(x)|\le|L(x)|(\max(y/x,x/y)^\kappa-1)`$ for large $`x,y`$ and every $`\kappa\gt0`$ (`exists_gronwall`); hence $`x\mapsto|L(\max(x,X))|`$ is a Potter weight.

3.  $`O`$/$`o`$: the weighted transfers from Theorem 2.

4.  $`\sim`$: master estimate for $`f(z)-L(n)(1-z)^\alpha`$ with $`|L(\tfrac1{1-z})-L(n)|\le\varepsilon|L(n)|\,(nr+\tfrac1{nr})`$, $`r=|1-z|`$ (`exists_near_diff`), and $`L(n)[z^{n}](1-z)^\alpha\sim n^{-\alpha-1}L(n)/\Gamma(-\alpha)`$.

The second half of (V2), $`L(u\log^2u)\sim L(u)`$, is *not* used.

**Theorem 5, weaker hypothesis.** All three statements already hold if $`L`$ satisfies only (V1) and the first half of (V2), i.e. $`L(ue^{i\theta})/L(u)\to1`$ uniformly for $`|\theta|\le\pi-\varphi`$ (`SlowlyVaryingWeak`, `theorem5_bigO_weak` etc.). The versions with (V1), (V2) follow (`SlowlyVarying.toWeak`).

**Supplement.** For all $`\gamma,\delta\in\mathbb{C}`$, $`L(u)=(\log u)^\gamma(\log\log u)^\delta`$ (principal branches) is slowly varying in the sense of (V1), (V2) (`slowlyVarying_Lcc`, `SlowlyVaryingLog.lean`). Hence Theorem 2 and Corollary 4 are special cases of Theorem 5 (`theorem2_of_theorem5`, `corollary4_of_theorem5`).

**Remark.**

This is not stated in the paper; §4.2 only remarks that slowly varying functions capture the features of $`\log`$, $`\log\log`$, etc.

**Proof sketch.**

Choose $`\varphi=\pi/3`$ and $`u_0`$ large.

- (V1): for $`|\mathrm{Arg}(u-u_0)|\le\pi-\varphi`$ we have $`\cos\mathrm{Arg}(u-u_0)\ge-\frac12`$, hence $`|u|^2\ge(|u-u_0|-u_0/2)^2+\frac34u_0^2`$, so $`|u|\ge u_0/2`$; moreover $`u`$ does not lie on $`(-\infty,0]`$. For $`u_0\ge2e^2`$ we get $`\mathrm{Re}\,\log u\ge2`$, so $`\log u`$ and $`\log\log u`$ lie in the slit plane; $`L`$ is analytic and $`\neq0`$ there.

- (V2): if $`\log v=\ell(1+x)`$ with $`\ell=\log u\ge e`$ real, $`|x|\le\frac13`$ and $`K|x|\le1`$, $`K=\frac32|\gamma|+\frac94|\delta|`$, then $`L(v)/L(u)=\exp(\gamma D_1+\delta D_2)`$ with $`D_1=\log(1+x)`$, $`D_2=\log(1+D_1/\log\ell)`$, and $`|\gamma D_1+\delta D_2|\le K|x|\le1`$, so $`|L(v)/L(u)-1|\le2K|x|`$ (`Lcc_ratio_le`; $`|e^w-1|\le2|w|`$ for $`|w|\le1`$). Without $`K|x|\le1`$ this fails, e.g. for $`\gamma=10`$, $`\delta=0`$, $`x=\frac13`$. For $`v=ue^{i\theta}`$ we have $`x=i\theta/\ell`$, for $`v=u\log^2u`$ we have $`x=2\log\ell/\ell`$; both are $`\le g(u)=(\pi+2\log\log u)/\log u\to0`$. $`u_0`$ is chosen so large that $`g(u)\le\min(\frac13,\frac1{K+1})`$ for $`u\ge u_0`$; this gives $`|x|\le\frac13`$ and $`K|x|\le1`$ for both substitutions. As $`\varepsilon(u)`$ we take $`2K(\pi+2\log\log u)/\log u+1/u`$.

## Section 5: comparison with Darboux and Tauberian methods

### Restricted Darboux form (5.1)

**Lean:** `darboux_form`, `taylor_iterate_dslope'`. **File:** `Applications.lean`.

**Status:** proved.

**Theorem (5.1).** Let $`h`$ be analytic in $`|z|\lt1+\eta`$, $`\beta\in\mathbb{C}`$, and $`c_j=[s^j]\,h(1-s)`$ (Taylor coefficients of $`h`$ at $`1`$ in powers of $`1-z`$). Then for $`f(z)=h(z)(1-z)^\beta`$ and every $`J\in\mathbb{N}`$

```math
[z^{n}]f=\sum_{j\lt J}\ \sum_{k\lt J-j}\frac{c_j\,e_k(\beta+j)}{\Gamma(-\beta-j)}\,n^{-\beta-j-k-1}
+O\bigl(n^{-\mathrm{Re}\,\beta-J-1}\bigr).
```

**Remark.**

The paper says this form is “directly covered by Corollary 4 and (2.27c)”; apparently Corollary 3 is meant (to which (2.27c) belongs), since Corollary 4 concerns the $`\log`$ scale.

**Proof.**

Taylor expansion $`h(1-s)=\sum_{j\lt J}c_js^j+s^JR(s)`$ with $`R`$ analytic (iterated `dslope`), hence $`f(z)=\sum_{j\lt J}c_j(1-z)^{\beta+j}+O(|1-z|^{\mathrm{Re}\,\beta+J})`$ in $`\Delta`$; then `corollary3_expansion`.

### Example (1.1): 2-regular graphs

**Lean:** `twoRegular_coeff`, `twoRegular_isEquivalent`. **File:** `Applications.lean`.

**Status:** proved.

For $`f(z)=e^{-z/2-z^2/4}/\sqrt{1-z}`$,

```math
[z^{n}]f=\frac{e^{-3/4}}{\sqrt\pi}\Bigl(n^{-1/2}-\frac58\,n^{-3/2}\Bigr)+O(n^{-5/2}),
\qquad[z^{n}]f\sim\frac{e^{-3/4}}{\sqrt{\pi n}},
```

i.e. (1.1b) with $`c=-\frac5{8\sqrt\pi}`$. Proof: (5.1) with $`\beta=-\frac12`$, $`J=2`$, $`c_0=c_1=e^{-3/4}`$, $`e_1(-\frac12)=-\frac18`$, $`\Gamma(-\frac12)=-2\sqrt\pi`$.

### Darboux’s lemma (5.2)

**Lean:** `darboux_lemma`, `coeff_tendsto_zero_of_continuousOn`. **File:** `Darboux.lean`.

**Status:** proved.

**Lemma (5.2).** If $`g`$ is analytic in $`|z|\lt1`$ and $`g^{(k)}`$ extends continuously to $`|z|\le1`$, then $`[z^{n}]g=o(n^{-k})`$.

**Deviation.**

“$`k`$ times continuously differentiable on $`|z|=1`$” is made precise as: the $`k`$-th complex derivative has a continuous extension to the closed disc.

**Proof.**

$`[z^{n+k}]g=[z^n]g^{(k)}\cdot n!/(n+k)!`$ and $`n!/(n+k)!\le2^k(n+k)^{-k}`$. For $`h=g^{(k)}`$ (continuous on $`|z|\le1`$) we have $`[z^n]h\to0`$ (a substitute for Riemann–Lebesgue without Fourier analysis): given $`\varepsilon\gt0`$, choose $`r\lt1`$ with $`|h(z)-h(rz)|\le\varepsilon/3`$ on $`|z|\lt1`$ (uniform continuity); a Cauchy estimate gives $`|1-r^n|\,|[z^n]h|\le\varepsilon/3`$, and $`r^n|[z^n]h|\le r^n\max|h|\to0`$.

### Comparison Darboux/transfer

**Lean:** `darboux_vs_transfer`. **File:** `Darboux.lean`.

**Status:** proved.

For $`g(z)=(1-z)^{k+1/2}`$ (exactly $`k`$ times continuously differentiable on $`|z|\le1`$), Darboux gives $`g_n=o(n^{-k})`$, transfer gives $`g_n=O(n^{-k-3/2})`$, and the latter is sharp: $`g_n\neq o(n^{-k-3/2})`$. This formalizes the paper’s remark that transfer gives the better bound here.

### Not formalized

Example (5.3) (natural boundary, Pólya–Carlson theorem), Tauberian theorems and example (5.4) (Greene–Knuth) are not formalized.

## Section 6: applications (transfer steps)

In all applications the singular expansion is assumed *as a hypothesis*; what is formalized is the step to the coefficients. The derivations of the singular expansions are not formalized.

### Singularity at $`\rho`$

**Lean:** `coeff_scale`, `pow_mul_coeff_scale`, `transfer_bigO_scaled`. **File:** `Applications.lean`.

$`[z^n]f(z)=\rho^{-n}[z^n]f(\rho z)`$; hence all transfers hold for a singularity at $`\rho\neq0`$, applied to $`g(z)=f(\rho z)`$.

### 2-3 trees (6.1), (6.2)

**Lean:** `twoThree_transfer`; in general `transfer_tsum_imag`; uniform bound `norm_coeff_cpow_imag_sub_le`. **File:** `InfiniteTransfer.lean`.

**Status:** transfer step proved.

**Corollary 3 with infinitely many terms.** Let $`\Omega_k\in\mathbb{C}`$, $`y_k\in\mathbb{R}`$ ($`k\in\mathbb{Z}`$) with $`\sum_k|\Omega_k|B(y_k)\lt\infty`$, $`B(y)=4(1+|y|)^3e^{\pi|y|/2}`$, and $`S(z)=\sum_k\Omega_k(1-z)^{iy_k}`$ analytic in $`\Delta`$. If $`f-S=O(|1-z|^A)`$ in $`\Delta`$ with $`A\le1`$, then

```math
[z^{n}]f=\sum_k\Omega_k\frac{n^{-iy_k-1}}{\Gamma(-iy_k)}+O(n^{-A-1}).
```

**Core: uniform version of Proposition 1 on the imaginary axis.**

For all $`y\in\mathbb{R}`$, $`n\ge1`$: $`\bigl|[z^n](1-z)^{iy}-n^{-iy-1}/\Gamma(-iy)\bigr|\le B(y)/n^2`$. Proof: $`[z^n](1-z)^{iy}=\frac{-iy}{n}\prod_{j\lt n}(1-\frac{iy}{j})`$; Euler’s limit formula $`1/\Gamma(-iy)=\lim_m(-iy)\prod_{j\le m}(1-\frac{iy}{j})\,m^{iy}`$; the partial products are bounded by $`e^{\pi|y|/2}`$ (Euler’s sine product: $`\prod(1+y^2/j^2)=\sinh(\pi y)/(\pi y)`$); for $`n\ge2(1+|y|)^2`$ the tail product $`\prod_{j=n}^m(1-\frac{iy}{j})(m/n)^{iy}`$ is $`1+O((y^2+|y|)/n)`$ (logarithms and the Euler–Mascheroni sequences); for smaller $`n`$ the trivial bound suffices.

**Application (6.2).**

With $`g(z)=f(z/\phi)`$: if $`g(z)=c\log\frac1{1-z}+\sum_k\Omega_k(1-z)^{2ik\pi/\lambda}+O(|1-z|)`$, then

```math
\phi^{-n}f_n=\frac cn+\frac1n\sum_k\omega_k\,e^{-2\pi ik(\log n)/\lambda}+O(n^{-2}),\qquad
\omega_k=\frac{\Omega_k}{\Gamma(-2ik\pi/\lambda)},
```

i.e. (6.2b) with $`\omega(x)=\sum_k\omega_ke^{-2\pi ikx}`$.

**Remarks.**

(a) In (6.2a) the sum contains $`(1-z)`$; $`(1-\phi z)`$ is meant. (b) The summability condition $`\sum|\Omega_k|B(y_k)\lt\infty`$ is not explicit in the paper, which only speaks of a “fast converging Fourier series”. Since $`|1/\Gamma(-iy)|\approx\sqrt{|y|}\,e^{\pi|y|/2}`$, it corresponds roughly to $`\sum_k|\omega_k|(1+|k|)^{7/2}\lt\infty`$. (c) Analyticity of the sum in $`\Delta`$ is assumed (it is part of the statement that the expansion holds in a sector).

### Height of binary trees (6.3), (6.4)

**Lean:** `height_transfer`. **File:** `Applications.lean`.

If $`f(z/4)=c\log\frac1{1-z}+c_0+O(|1-z|^a)`$ in $`\Delta`$, then $`4^{-n}f_n=c/n+O(n^{-a-1})`$.

**Remark (possible misprint).**

(6.4a) has $`O((1-4z)^{1/4+\varepsilon})`$, but (6.4b) has $`O(n^{-5/4+\varepsilon})`$; (6.4b) matches $`a=\frac14-\varepsilon`$. With $`a=\frac14+\varepsilon`$ one would even get $`O(n^{-5/4-\varepsilon})`$.

### $`k`$-d trees (6.5)

**Lean:** `kdTree_transfer`. **File:** `Applications.lean`.

If $`f(z)=c(1-z)^{-\beta}+O(|1-z|^{-2})`$ in $`\Delta`$, $`\beta\lt3`$, then $`f_n=\frac c{\Gamma(\beta)}n^{\beta-1}+O(n)`$.

### Common subexpressions / dags (6.6), (6.7)

**Lean:** `dag_transfer`. **File:** `Applications.lean`.

If $`f(z/4)=(1-z)^{-1/2}L^{-1/2}\bigl(c+O(1/|L|)\bigr)`$, $`L=\log\frac1{1-z}`$, then $`4^{-n}f_n=n^{-1/2}(\log n)^{-1/2}\bigl(c/\Gamma(\frac12)+O(1/\log n)\bigr)`$, i.e. $`4^{-n}f_n=\frac c{\sqrt{\pi n\log n}}\bigl[1+O(\frac1{\log n})\bigr]`$ (via `corollary5_paperForm`, the “trivially amended” Corollary 5).

### Longest cycle (6.8), (6.9)

**Lean:** `longestCycle_transfer`. **File:** `Applications.lean`.

If $`f(z)=G(1-z)^{-2}+o(|1-z|^{-2})`$ in $`\Delta`$, then $`f_n=Gn+o(n)`$.

### Not formalized

Odd-even merge (6.10)–(6.14) and limit distributions ($`P(z,u)=\exp(uG(z))`$) are not formalized.

## Files

All Lean files are in `lean/SingularityAnalysis/`.

| File | Contents |
|---|---|
| `Basic.lean` | Δ-domain, coefficients, global bound |
| `Contour.lean` | contour integrals, Cauchy's formula along the Δ-contour |
| `Estimates.lean` | estimates on the edges and the arc |
| `Transfer.lean` | Theorem 1, Corollary 1 |
| `Binomial.lean` | `(1−z)^α`: exact coefficients, leading term |
| `Corollaries.lean` | Corollaries 2, 3 |
| `LargeFunctions.lean` | Theorem 4 |
| `Weighted.lean` | uniform master estimate, Potter weights, weighted transfers |
| `LogScale.lean` | Theorem 2, Corollary 4 |
| `HankelSetup.lean` | `logFactor` on `ℂ \ [1,∞)`, contour with corner `Pₙ`, Cauchy's formula |
| `HankelIntegral.lean` | Hankel integrals `I_k(α)`, bounds, `∂_α I_k = I_{k+1}` |
| `HankelEdge.lean` | pointwise estimates on the edges |
| `HankelEdgeInt.lean` | integrated edge estimate |
| `Theorem3A.lean` | arc, raw theorem, identification `I_k = G_k`, Theorem 3A |
| `Corollary5.lean` | Corollary 5 |
| `ComplexAlpha.lean` | Theorem 1, Corollaries 1, 2 for complex α |
| `LogLogSetup.lean`, `TaylorUniform.lean`, `EdgeGeneric.lean` | `logLogFactor`, uniform Taylor remainders, generic edge estimate |
| `Theorem3BPointwise.lean`, `Theorem3BTail.lean`, `Theorem3B.lean` | Theorem 3B |
| `Corollary6.lean` | Corollary 6 |
| `Prop1Algebra.lean`, `Proposition1.lean` | `λ_{k,l}`, `e_k`, Proposition 1 |
| `Theorem5Setup.lean`, `Theorem5.lean` | slowly varying functions, Theorem 5 |
| `PaperContour.lean`, `PaperTheorem2.lean` | the paper's contour (circle + rays), Theorem 2 as in the paper |
| `Prop1Explicit.lean` | Cauchy product for `coeff`, `λ_{k,l}` for k ≤ 3, `e₁, e₂, e₃`, (2.2) |
| `EkPolynomial.lean` | `E_k` of Theorem 3B as a polynomial |
| `ComplexExponents.lean` | Theorem 2, Corollary 4 with complex exponents |
| `PaperForms.lean` | Corollaries 5, 6 in the form (3.22), (3.23) |
| `PaperForms2.lean` | Theorem 4 (local version), Theorems 3A/3B in the paper's form, (2.27c) |
| `SlowlyVaryingLog.lean` | `(log u)^γ (log log u)^δ` satisfies (V1), (V2); Theorem 2 as a special case of Theorem 5 |
| `Applications.lean` | scaling, Darboux form (5.1), example (1.1), transfer steps of §6 |
| `Darboux.lean` | Darboux's lemma (5.2), comparison with transfer |
| `InfiniteTransfer.lean` | uniform Proposition 1 on iℝ, Corollary 3 with infinitely many terms, 2-3 trees |
| `Statements.lean` | shared definitions (`logFactor`, `E3B`, `SlowlyVarying`, `SlowlyVaryingWeak`, …) |
| `lean/Axioms.lean` | `#print axioms` for the main theorems |
| `lean/Challenge.lean`, `lean/Solution.lean` | statements for Comparator / the library as solution |

## References

* [FO90] P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions*,
  SIAM J. Discrete Math. **3** (1990), no. 2, 216–240.
  [doi:10.1137/0403019](https://doi.org/10.1137/0403019)
* [FS09] P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  Cambridge, 2009.

## License

Apache License 2.0, see `LICENSE`.
