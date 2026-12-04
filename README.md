# Spectral Factorization of Latin-Square Algebras

Formally verified algebraic identities in Lean 4 / Mathlib.

## Central result

The characteristic polynomial of the left-multiplication matrix in each of the four 4-dimensional algebras built from reduced Latin squares of order 4 factors as:

$$\det(\mu I - L_v^{(k)}) = (\mu^2 - 2v_0\mu + \hat{h}_0) \cdot (\mu^2 - 2v_0\mu + \hat{h}_k)$$

where the **spectral forms** $\hat{h}_k(v) = \sum_j S_H[k,j] \cdot v_j^2$ are the Walsh–Hadamard transform of the squared coordinate vector, and $S_H$ is the unique non-symmetric Hadamard matrix of order 4.

All theorems are proved over a **generic commutative ring** `R` — no analysis, no approximation, no field extension. Every proof is by the `ring` tactic after unfolding definitions.

## Structure

| Part | Content | Theorems |
|------|---------|----------|
| **I** | Spectral factorization (4 individual + 1 parametric) | 5 |
| **I cont.** | Walsh sum identity, Parseval identity | 2 |
| **II** | Determinant factorization (μ = 0) | 5 |
| **III** | Euler's four-square identity (ℍ norm) | 1 |
| **IV** | Cross-product identities, Walsh convolution | 3 |
| **V** | Composition norms: Brahmagupta (ℂ), Degen (𝕆) | 2 |
| **VI** | Right-multiplication determinant factorization | 4 |
| **VII** | Clifford relations for ℍ (3 squares + 3 anticommutators) | 6 |
| **VIII** | B(γ) transposed-doubling determinant | 1 |
| **IX** | Spectral gap decomposition (Δ_k as sums of squares) | 11 |
| | **Total** | **40** |

## Files

```
Challenge.lean    — 40 theorem statements with sorry placeholders
Solution.lean     — 40 complete proofs (0 sorry)
lakefile.toml     — depends only on Mathlib v4.36.0
lean-toolchain    — Lean 4.36.0
```

## Build

```bash
lake update    # fetch Mathlib (cached)
lake build     # builds Challenge + Solution
```

Solution.lean compiles with **0 sorry** and **0 warnings**.

## Context

The four reduced Latin squares of order 4 are:

- **L₀**: Cayley table of V₄ = ℤ₂×ℤ₂ → quaternion algebra A₀ = ℍ
- **L₁, L₂, L₃**: three inequivalent ℤ₄ labelings → split algebras

The Hadamard sign matrix $S_H$ has rows equal to the characters of V₄. Crucially, $S_H$ is **not** symmetric: $S_H[1,2] = +1$ but $S_H[2,1] = -1$. This asymmetry distinguishes the four spectral forms.

## Why this is not a routine computation

The characteristic polynomial of an arbitrary 4×4 matrix has 4 independent coefficients. The factorization into two quadratics sharing their linear term (−2v₀μ) is a non-trivial constraint: 4 coefficients are determined by 2 spectral forms plus the shared scalar v₀. This holds for all four algebras simultaneously, organized by $S_H$.

**Consequences:** uniform parametrization across 4 algebras, spectral gaps as sums of squares, norm multiplicativity (Euler/Degen) as corollaries, and detection of the unique non-symmetric Hadamard matrix of order 4.

## Related work

- Albuquerque–Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999), §4
- Horadam, *Hadamard Matrices and Their Applications*, Springer (2007), Ch. 1

Whether this specific combination of Latin squares, Walsh–Hadamard transforms, and characteristic polynomials has appeared before is unknown to the authors. A systematic literature search has not been performed.

## License

MIT
