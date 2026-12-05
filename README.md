# Spectral Factorization of Latin-Square Algebras over V₄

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

## Palomar submission: 10 theorems + 18 lemmas in 3 chapters + prologue

### Prologue — The first principle

| ID | Name | Statement |
|----|------|-----------|
| **T0** | `CD.first_principle` | S_H is a character table of V₄ AND S_H is chiral (CD column ordering) |

### Chapter 1 — The sign matrix (combinatorics, ℤ)

| ID | Name | Statement |
|----|------|-----------|
| **T1** | `row_orthogonality` | $S_H \cdot S_H^T = 4I$ |
| **T2** | `column_group` | Columns of $S_H$ form $V_4$ under Hadamard product |
| **T3** | `chirality` | $S_H \neq S_H^T$ |
| L1 | `col_orthogonality` | $S_H^T \cdot S_H = 4I$ |
| L2 | `levi_civita` | Antisymmetric part = $2\varepsilon_{ijk}$ |
| L3 | `det_SH` | $\det(S_H) = -16$ |
| **L15** | `cd_genesis` | $S_H = \sigma_{23} \cdot (H_2 \otimes H_2)$ — Frobenius twist |
| L16 | `charV4_symm` | $H_2 \otimes H_2$ is symmetric (unlike $S_H$) |
| L17 | `frobenius_order3` | $\tau \circ \tau \circ \tau = \mathrm{id}$ |
| **L18** | `S_squared` | $S_H^2 = 4 P_\tau$ (matrix square encodes Frobenius) |
| **T8** | `period6` | $S_H^6 = 64 I_4$, period $= |{\rm Aut}(V_4)| = 6$ |

### Chapter 2 — Spectral algebra (CommRing R)

| ID | Name | Statement |
|----|------|-----------|
| **T9** | `char_poly_SH` | $\det(lI - S_H) = (l^2-4)(l^2+2l+4)$ |
| **T4** | `spectral_factorization` | $\det(\mu I - L_v^{(k)}) = \text{two quadratics}$ for all $k$ |
| **T5** | `euler_four_square` | $\|u \cdot w\|^2 = \|u\|^2 \cdot \|w\|^2$ |
| **T6** | `quaternion_associativity` | $(a \cdot b) \cdot c = a \cdot (b \cdot c)$ in $\mathbb{H}$ |
| L4 | `walsh_sum` | $\sum \hat{h}_k = 4v_0^2$ |
| L5 | `parseval` | $\sum \hat{h}_k^2 = 4\sum v_j^4$ |
| L6 | `decomposition` | $\hat{h}_k - \eta = 2v_{\tau(k)}^2$ |
| L7 | `column_sum` | $\sum_k S_H[k,j] = 4\delta_{j,0}$ |
| L8 | `hamilton_ijk` | $i^2 = j^2 = k^2 = -1$ |
| L9 | `nonassoc_witness` | $A_1$ is NOT associative (defect = 2) |
| L10 | `split_zero_divisor` | $A_1$ has zero divisors at $v=(0,1,1,0)$ |
| L11 | `delta_nilpotent` | $\delta_1^2 = 0$ (nilpotent deformation) |
| L12 | `democratic_implies_equal` | $\hat{h}_1=\hat{h}_2=\hat{h}_3 \Rightarrow v_1^2=v_2^2=v_3^2$ |

### Chapter 3 — The vacuum quintic (ℤ)

| ID | Name | Statement |
|----|------|-----------|
| **T7** | `vacuum_factorization` | $2(u-1)(3u-1)^2 P(u) = \text{degree-8}$ |
| L13 | `quintic_P0` | $P(0) = -1$ |
| L14 | `quintic_not_democratic` | $3^5 P(1/3) = 1536 \neq 0$ |

## Project structure

```
spectral-factorization/
├── Challenge.lean          # Palomar: 28 statements (sorry)        465 lines
├── Solution.lean           # Palomar: 28 proofs (0 sorry)          367 lines
├── comparator.json         # Palomar comparator config
├── formalization.yaml      # Palomar metadata
├── lakefile.toml           # Lean 4.35.0, Mathlib v4.35.0
└── lean-toolchain          # leanprover/lean4:v4.35.0
```

## What to audit

Only `Challenge.lean` (~465 lines). It imports only `Mathlib.Tactic.Ring` and states
10 theorems + 18 lemmas with `sorry`. If you agree `Challenge.lean` says what
the description above says, then a successful Comparator run certifies that
`Solution.lean` proves all 28 statements using only `propext` and `Quot.sound`.

## Proof strategies

- **Prologue + Chapter 1**: `revert; decide` (finite enumeration over `Fin 4 → ℤ`)
- **Chapter 2**: `unfold ... ; ring` (polynomial identities over `CommRing R`)
- **Chapter 3**: `unfold ... ; ring` / `norm_num` (polynomial arithmetic)

## Axiom trace

| Axiom | Used by |
|-------|---------|
| `propext` | 28/28 theorems |
| `Quot.sound` | 9/28 theorems (ring-based proofs) |
| `Classical.choice` | 0/28 (not used — all proofs are constructive) |

## Run locally

```bash
# Build Palomar submission
lake build Challenge Solution

# Build everything
lake build
```

## Prior art

Euler's four-square identity is already in Mathlib (`sum_four_sq_mul_sum_four_sq`).
Our version arises as a corollary of the spectral factorization and is included
to demonstrate its explanatory power, not as an independent contribution.

The spectral factorization itself — and its extension to quasigroup algebras —
has no identified prior source (searched J. Algebra, J. Combin. Des.,
Discrete Math for "Latin square" + "characteristic polynomial" + "Walsh/Hadamard").

## References

- McKay–Meynert–Myrvold, *Small Latin squares*, J. Combin. Des. **15** (2007)
- Albuquerque–Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999)
- Horadam, *Hadamard Matrices and Their Applications*, Princeton (2007)

## License

Apache-2.0
