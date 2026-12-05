# Spectral Algebra of Latin-Square Algebras over GF(4)

Formally verified in Lean 4 / Mathlib. Palomar submission.

## Central result

The characteristic polynomial of the left-multiplication matrix in each of the
four 4-dimensional algebras built from reduced Latin squares of order 4 factors as:

$$\det(\mu I - L_v^{(k)}) = (\mu^2 - 2v_0\mu + \hat{h}_0) \cdot (\mu^2 - 2v_0\mu + \hat{h}_k)$$

where the **spectral forms** $\hat{h}_k(v) = \sum_j S_H[k,j] \cdot v_j^2$ are the
Walsh–Hadamard transform of the squared coordinate vector, and $S_H$ is the
character table of $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$.

**Central novelty**: this factorization extends uniformly from the group algebra
$A_0 \cong \mathbb{H}$ (quaternions) to the three **quasigroup algebras**
$A_1, A_2, A_3$. This extension does not follow from classical representation
theory (Frobenius, Dedekind).

## Structure: 7 theorems + 12 lemmas in 3 chapters

### Chapter 1 — The sign matrix (combinatorics, ℤ)

| ID | Name | Statement |
|----|------|-----------|
| **T1** | `row_orthogonality` | $S_H \cdot S_H^T = 4I$ |
| **T2** | `column_group` | Columns of $S_H$ form $V_4$ under Hadamard product |
| **T3** | `chirality` | $S_H \neq S_H^T$ |
| L1 | `col_orthogonality` | $S_H^T \cdot S_H = 4I$ |
| L2 | `levi_civita` | Antisymmetric part = $2\varepsilon_{ijk}$ |
| L3 | `det_SH` | $\det(S_H) = -16$ |

### Chapter 2 — Spectral algebra (CommRing R)

| ID | Name | Statement |
|----|------|-----------|
| **T4** | `spectral_factorization` | $\det(\mu I - L_v^{(k)}) = \text{two quadratics}$ for all $k$ |
| **T5** | `euler_four_square` | $\|u \cdot w\|^2 = \|u\|^2 \cdot \|w\|^2$ |
| **T6** | `quaternion_associativity` | $(a \cdot b) \cdot c = a \cdot (b \cdot c)$ in $\mathbb{H}$ |
| L4 | `walsh_sum` | $\sum \hat{h}_k = 4v_0^2$ |
| L5 | `signature` | $\hat{h}_1+\hat{h}_2+\hat{h}_3-\hat{h}_0 = 2(v_0^2-v_1^2-v_2^2-v_3^2)$ |
| L6 | `parseval` | $\sum \hat{h}_k^2 = 4\sum v_j^4$ |
| L7 | `column_sum` | $\sum_k S_H[k,j] = 4\delta_{j,0}$ |
| L8 | `decomposition` | $\hat{h}_k - \eta = 2v_{\tau(k)}^2$ |
| L9 | `nonassoc_witness` | $A_1$ is NOT associative (defect = 2) |
| L10 | `hamilton_ijk` | $i^2 = j^2 = k^2 = -1$ |

### Chapter 3 — The vacuum quintic (ℤ)

| ID | Name | Statement |
|----|------|-----------|
| **T7** | `vacuum_factorization` | $2(u-1)(3u-1)^2 P(u) = \text{degree-8}$ |
| L11 | `quintic_P0` | $P(0) = -1$ |
| L12 | `quintic_not_democratic` | $3^5 P(1/3) = 1536 \neq 0$ |

## What to audit

Only `Challenge.lean` (~400 lines). It imports only Mathlib and states
7 theorems + 12 lemmas with `sorry`. If you agree `Challenge.lean` says what
the description above says, then a successful Comparator run certifies that
`Solution.lean` proves all 19 statements from the three standard Lean axioms.

## Proof strategies

- **Chapter 1**: `fin_cases` + `decide` (finite enumeration over ℤ)
- **Chapter 2**: `unfold ... ; ring` (polynomial identities over CommRing R)
- **Chapter 3**: `unfold ... ; ring` / `norm_num` (polynomial arithmetic)

## Run it

```bash
./verify.sh
```

Expected output: `Your solution is okay!`

## Additional content (not Palomar-registered)

| File | Content | Theorems |
|------|---------|----------|
| `Corollaries.lean` / `CorollariesSol.lean` | Extended results | 43 |
| `Structural.lean` / `StructuralSol.lean` | Structural properties | 31 |
| `QuaternionBridge.lean` | Link to Mathlib ℍ[R] | 6 |
| `Genos/` | Deep modules (Core, Genesis, LeftMul, Chirality) | 98 |

## Prior art

Euler's four-square identity is already in Mathlib (`sum_four_sq_mul_sum_four_sq`).
Our version arises as a corollary of the spectral factorization and is included
to demonstrate its explanatory power, not as an independent contribution.

The spectral factorization itself — and its extension to quasigroup algebras —
has no identified prior source (searched J. Algebra, J. Combin. Des.,
Discrete Math for "Latin square" + "characteristic polynomial" + "Walsh/Hadamard").

## Related repos

- [polykrate/Numen](https://github.com/polykrate/Numen) — Physics applications (SM, gauge, GUT) in Lean 4
- [polykrate/genos-explore](https://github.com/polykrate/genos-explore) — Python exploration scripts

## References

- McKay–Meynert–Myrvold, *Small Latin squares*, J. Combin. Des. **15** (2007)
- Albuquerque–Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999)
- Yagunov, *Latin squares and Hurwitz theorem*, MPI preprint (2008)
- Horadam, *Hadamard Matrices and Their Applications*, Princeton (2007)

## License

Apache-2.0
