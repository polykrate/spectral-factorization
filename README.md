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

## Palomar submission: 9 theorems + 18 lemmas in 3 chapters

### Chapter 1 — The sign matrix (combinatorics, ℤ)

| ID | Name | Statement |
|----|------|-----------|
| **T1** | `row_orthogonality` | $S_H \cdot S_H^T = 4I$ |
| **T2** | `column_group` | Columns of $S_H$ form $V_4$ under Hadamard product |
| **T3** | `chirality` | $S_H \neq S_H^T$ |
| L1 | `col_orthogonality` | $S_H^T \cdot S_H = 4I$ |
| L2 | `levi_civita` | Antisymmetric part = $2\varepsilon_{ijk}$ |
| L3 | `det_SH` | $\det(S_H) = -16$ |
| **L15** | `cd_genesis` | $S_H = \sigma_{23} \cdot (H_2 \otimes H_2)$ — Frobenius twist of character table |
| L16 | `charV4_symm` | $H_2 \otimes H_2$ is symmetric (unlike $S_H$) |
| L17 | `frobenius_order3` | $\tau \circ \tau \circ \tau = \mathrm{id}$ (Frobenius has period 3) |
| **L18** | `S_squared` | $S_H^2 = 4 P_\tau$ (matrix square encodes Frobenius) |
| **T8** | `period6` | $S_H^6 = 64 I_4$, i.e. $(S_H/2)^6 = I$ (period $= \|{\rm Aut}(V_4)\| = 6$) |

### Chapter 2 — Spectral algebra (CommRing R)

| ID | Name | Statement |
|----|------|-----------|
| **T9** | `char_poly_SH` | $\det(lI - S_H) = (l^2-4)(l^2+2l+4)$ — cyclotomic eigenvalues |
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

## Discovery: composition orientations = Hamming code

The sign matrix $S_H$ is not arbitrary — it is the first non-trivial stage of the
Cayley–Dickson cocycle tower. At the next stage (dimension 8, octonions), the
7 lines of the Fano plane $\mathrm{PG}(2, \mathbb{F}_2)$ can each be oriented
$\pm 1$, giving $2^7 = 128$ twisted algebras. The key discovery:

> **Theorem** ([`Fano.comp_iff_hamming`](Fano/Hamming.lean)):
> An orientation $\sigma \in \mathbb{F}_2^7$ gives a **composition algebra**
> if and only if $\sigma$ is a codeword of the **[7,4,3] Hamming code**.

Equivalently: $\sigma$ is composition $\iff H \cdot \sigma = 0 \pmod{2}$, where

$$H = \begin{pmatrix} 0 & 1 & 1 & 1 & 1 & 0 & 0 \\ 1 & 0 & 1 & 1 & 0 & 1 & 0 \\ 1 & 1 & 0 & 1 & 0 & 0 & 1 \end{pmatrix}$$

and the columns of $H$ are exactly the 7 nonzero vectors of $\mathbb{F}_2^3$.

**Corollaries** (also proved in Lean):
- Exactly 16 composition orientations (`comp_count_16`)
- Minimum distance 3: flipping 1 or 2 lines always breaks composition (`hamming_min_dist_3`)
- The composition set is a linear code closed under XOR

This connects **algebra** (composition property), **combinatorics** (Fano plane),
and **coding theory** (Hamming code) in a single formally verified theorem.

## Project structure

```
spectral-factorization/
├── Challenge.lean          # Palomar: 27 statements (sorry)        464 lines
├── Solution.lean           # Palomar: 27 proofs (0 sorry)          366 lines
├── comparator.json         # Palomar comparator config
├── Corollaries.lean        # 43 extended results (sorry)           648 lines
├── CorollariesSol.lean     # 43 proofs (0 sorry)                   532 lines
├── Structural.lean         # 19 structural properties (sorry)      220 lines
├── StructuralSol.lean      # 26 proofs (0 sorry)                   339 lines
├── QuaternionBridge.lean   # Link to Mathlib ℍ[R] (6 thms)         87 lines
├── Genos/                  # Deep theory modules
│   ├── Core.lean           # Latin squares, S_H, spectral forms    127 lines
│   ├── Genesis.lean        # F₂ → GF(4) → V₄ construction         342 lines
│   ├── LeftMul.lean        # Left-multiplication matrices           147 lines
│   └── Chirality.lean      # Chirality & orientation theory         528 lines
├── Fano/
│   └── Hamming.lean        # Composition = Hamming [7,4,3] (3 thms) 133 lines
├── verify.sh               # Local comparator verification
└── scripts/
    ├── verify-comparator.sh
    └── check-lean-sources.py
```

**Theorem count by module:**

| Module | Theorems | Sorry | Lines |
|--------|----------|-------|-------|
| Challenge / Solution | 27 | 0 | 830 |
| Corollaries / CorollariesSol | 43 | 0 | 1180 |
| Structural / StructuralSol | 26 | 0 | 559 |
| QuaternionBridge | 6 | 0 | 87 |
| Genos (4 files) | 93 | 0 | 1144 |
| Fano/Hamming | 3 | 0 | 133 |
| **Total** | **190** | **0** | **3861** |

## What to audit

Only `Challenge.lean` (~460 lines). It imports only Mathlib and states
9 theorems + 18 lemmas with `sorry`. If you agree `Challenge.lean` says what
the description above says, then a successful Comparator run certifies that
`Solution.lean` proves all 27 statements from the three standard Lean axioms.

## Proof strategies

- **Chapter 1**: `revert; decide` (finite enumeration over Fin 4 → ℤ)
- **Genesis/Periodicity**: `revert; decide` (matrix powers, Frobenius cycle)
- **Chapter 2**: `unfold ... ; ring` (polynomial identities over CommRing R)
- **Chapter 3**: `unfold ... ; ring` / `norm_num` (polynomial arithmetic)
- **Fano/Hamming**: `native_decide` (exhaustive search over 128 orientations)

## Run locally

```bash
# Build everything
lake build

# Build Palomar submission only
lake build Challenge Solution

# Build Hamming code proof
lake build Fano

# Run comparator verification (requires internet for first run)
./verify.sh
```

## Open research questions

### Immediate (within reach)

1. **Cayley–Dickson tower formalization**: $S_H$ is the level-2 Cayley–Dickson
   cocycle (proved computationally in Python, `cocycle_tower.py`). Can we formalize
   the recursive CD doubling formula in Lean and prove $\varepsilon_2 = S_H$?

2. **Spectral factorization in dimension 8**: The characteristic polynomial of
   octonion left-multiplication matrices factors differently — the spectral forms
   acquire **quartic cross-terms** (the $T_{(a,b),(c,d)}$ tensor). What is the
   factorization pattern for the 16 composition octonions vs the 112 non-composition ones?

3. **Crystal orbit structure**: The 128 orientations split into 10 orbits under
   $\mathrm{GL}(3, \mathbb{F}_2)$ with sizes (1,7,21,28,7,7,28,21,7,1).
   The 4 composition orbits (sizes 1,7,7,1) form the Hamming code.
   Can we prove the orbit decomposition and stabilizer orders in Lean?

### Medium-term

4. **Clifford deformation**: A single-line flip deforms the Clifford relation
   $\{L_a, L_b\} = -2\delta_{ab}I$ to $\{L_a, L_b\} = -2\delta_{ab}I + D_{ab}$
   where $D_{ab} \neq 0$ only for the 12 pairs connecting the flipped line to
   its complement. Can we formalize this deformation theory?

5. **Dimension 16 (sedenions)**: The wall structure — associativity breaks at
   dim 8, composition and alternativity break at dim 16. The alternativity test
   requires cross-term analysis: 336/1680 violations for the standard sedenion.
   What is the analogue of the Hamming code at the sedenion level?

6. **Hamming code as error-correcting structure**: The minimum distance 3 means
   single-line flips can be *detected and corrected*. Is there a physical or
   algebraic interpretation of "error correction" on the Fano plane?

### Long-term

7. **Generalized spectral factorization**: Does the characteristic polynomial
   factorization extend to the full CD tower? At each level $n$, the cocycle
   satisfies C1–C4 (unit, norm, antisymmetry, cyclic). The spectral forms should
   be controlled by a Walsh–Hadamard-like transform, but the structure constants
   become non-diagonal at dimension 8.

8. **Connection to physics**: The sign matrix $S_H$ organizes the gauge structure
   of the Standard Model (see [polykrate/Numen](https://github.com/polykrate/Numen)).
   The Hamming code structure suggests that the composition property has an
   information-theoretic interpretation. Can the error-correcting capacity of
   the Hamming code be related to gauge anomaly cancellation?

## Prior art

Euler's four-square identity is already in Mathlib (`sum_four_sq_mul_sum_four_sq`).
Our version arises as a corollary of the spectral factorization and is included
to demonstrate its explanatory power, not as an independent contribution.

The spectral factorization itself — and its extension to quasigroup algebras —
has no identified prior source (searched J. Algebra, J. Combin. Des.,
Discrete Math for "Latin square" + "characteristic polynomial" + "Walsh/Hadamard").

The Hamming code characterization of composition orientations appears to be new.
The fact that there are exactly 16 composition octonions out of 128 orientations
is known (see e.g. Conway–Smith, *On Quaternions and Octonions*), but the
identification of this set with the [7,4,3] Hamming code — and in particular
the parity check matrix whose columns biject with $\mathrm{PG}(2, \mathbb{F}_2)$
— has no identified prior source.

## References

- McKay–Meynert–Myrvold, *Small Latin squares*, J. Combin. Des. **15** (2007)
- Albuquerque–Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999)
- Yagunov, *Latin squares and Hurwitz theorem*, MPI preprint (2008)
- Horadam, *Hadamard Matrices and Their Applications*, Princeton (2007)
- Conway–Smith, *On Quaternions and Octonions*, A.K. Peters (2003)
- Hamming, *Error detecting and error correcting codes*, Bell Syst. Tech. J. **29** (1950)

## License

Apache-2.0
