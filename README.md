# Spectral Factorization of Latin-Square Algebras

Formally verified algebraic identities in Lean 4 / Mathlib.

## Central result

The characteristic polynomial of the left-multiplication matrix in each of the four 4-dimensional algebras built from reduced Latin squares of order 4 factors as:

$$\det(\mu I - L_v^{(k)}) = (\mu^2 - 2v_0\mu + \hat{h}_0) \cdot (\mu^2 - 2v_0\mu + \hat{h}_k)$$

where the **spectral forms** $\hat{h}_k(v) = \sum_j S_H[k,j] \cdot v_j^2$ are the Walsh–Hadamard transform of the squared coordinate vector, and $S_H$ is the unique non-symmetric Hadamard matrix of order 4.

All theorems are proved over a **generic commutative ring** `R` — no analysis, no approximation, no field extension. Every proof is by the `ring` tactic after unfolding definitions.

## What to audit

Only `Challenge.lean`, which imports **only Mathlib**: it defines the left-multiplication matrices and spectral forms, and states 40 theorems (with `sorry`). If you believe `Challenge.lean` says what the description above says, then a successful comparator run certifies that `Solution.lean` proves all 40 theorems using only the axioms `propext`, `Quot.sound`, `Classical.choice` — without your having to read the proof code.

`Solution.lean` restates the definitions verbatim and proves every theorem by `unfold ... ; ring`. The comparator rebuilds both modules, exports them with `lean4export`, compares the statements, checks the axioms, and replays the proofs through the Lean kernel.

## Run it

```bash
./verify.sh
```

(Linux; downloads comparator, lean4export and landrun pinned to this project's toolchain, fetches the Mathlib cache, and runs the check. Expected final output: `Your solution is okay!`)

The same script runs in CI on every push — see `.github/workflows/comparator.yml`.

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
Challenge.lean       — 40 theorem statements with sorry placeholders
Solution.lean        — 40 complete proofs (0 sorry)
comparator.json      — Palomar comparator configuration
formalization.yaml   — provenance metadata (v0.4 format)
verify.sh            — independent verification script
lakefile.toml        — depends only on Mathlib v4.36.0
lean-toolchain       — Lean 4.36.0
```

## Context

The four reduced Latin squares of order 4 are:

- **L₀**: Cayley table of V₄ = ℤ₂×ℤ₂ → quaternion algebra A₀ = ℍ
- **L₁, L₂, L₃**: three inequivalent ℤ₄ labelings → split algebras

The Hadamard sign matrix $S_H$ has rows equal to the characters of V₄. Crucially, $S_H$ is **not** symmetric: $S_H[1,2] = +1$ but $S_H[2,1] = -1$. This asymmetry distinguishes the four spectral forms.

## Completeness

There are exactly **4 reduced Latin squares of order 4** (McKay–Meynert–Myrvold, J. Combin. Des. 15 (2007)). This submission covers all four — it is a complete classification of the spectral behavior of this family, not a selection of examples.

## Why this is not a routine computation

The characteristic polynomial of an arbitrary 4×4 matrix has 4 independent coefficients. The factorization into two quadratics **sharing their linear term** (−2v₀μ) is a non-trivial constraint: 4 coefficients are determined by 2 spectral forms plus the shared scalar v₀. This holds for all four algebras simultaneously.

The sign matrix $S_H$ is **not postulated** — it emerges from the computation. The fact that it is Hadamard (and the unique non-symmetric one of order 4) is a structural consequence, not an input.

**Unexpected connection:** the characters of $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ organize the spectral structure of algebras built from $\mathbb{Z}_4$ labelings, even though $V_4 \not\cong \mathbb{Z}_4$.

## Open question

There are 56 reduced Latin squares of order 5. Does an analogous spectral factorization hold for the corresponding 5-dimensional algebras? If so, what replaces $S_H$?

## Related work

- Albuquerque–Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999), pp. 188–224 — shows ℍ and 𝕆 are twisted group algebras of $V_4$ and $V_4 \times \mathbb{Z}_2$
- Horadam, *Hadamard Matrices and Their Applications*, Princeton University Press (2007) — Walsh–Hadamard transforms, Ch. 3
- McKay–Meynert–Myrvold, *Small Latin squares, quasigroups, and loops*, J. Combin. Des. **15** (2007), pp. 98–119 — enumeration of reduced Latin squares

A targeted search in J. Algebra, J. Combin. Des., and Discrete Mathematics for "Latin square" + "characteristic polynomial" + "Walsh" or "Hadamard" returned no matches. Whether this result has appeared elsewhere is unknown to the authors.

## License

MIT
