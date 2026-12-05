# Spectral Factorization of Latin-Square Algebras

Formally verified algebraic identities in Lean 4 / Mathlib.

## Central result

The characteristic polynomial of the left-multiplication matrix in each of the four 4-dimensional algebras built from reduced Latin squares of order 4 factors as:

$$\det(\mu I - L_v^{(k)}) = (\mu^2 - 2v_0\mu + \hat{h}_0) \cdot (\mu^2 - 2v_0\mu + \hat{h}_k)$$

where the **spectral forms** $\hat{h}_k(v) = \sum_j S_H[k,j] \cdot v_j^2$ are the Walsh–Hadamard transform of the squared coordinate vector, and $S_H$ is the unique non-symmetric normalized Hadamard matrix of order 4 (first row and column all $+1$), up to transposition.

**Central novelty**: this factorization extends uniformly from the group algebra $A_0 \cong \mathbb{H}$ (twisted group algebra of $V_4$) to the three **quasigroup algebras** $A_1, A_2, A_3$ (built from $\mathbb{Z}_4$ Latin-square labelings), with the same organizing matrix $S_H$. This extension to non-group algebras does not follow from classical representation theory (Frobenius, Dedekind). The composition algebra norm identities (Euler, Brahmagupta, Degen) arise as corollaries and are included to demonstrate the explanatory power of the factorization; Mathlib contains independent formalizations of these classical identities.

All theorems are proved over a **generic commutative ring** `R` — no analysis, no approximation, no field extension. Every proof is by the `ring` tactic after unfolding definitions.

## What to audit

Only `Challenge.lean` (~290 lines), which imports **only Mathlib**: it defines the left-multiplication matrices and spectral forms, and states 12 core theorems (with `sorry`). If you believe `Challenge.lean` says what the description above says, then a successful comparator run certifies that `Solution.lean` proves all 12 theorems using only the axioms `propext`, `Quot.sound`, `Classical.choice` — without your having to read the proof code.

`Solution.lean` restates the definitions verbatim and proves every theorem by `unfold ... ; ring`. The comparator rebuilds both modules, exports them with `lean4export`, compares the statements, checks the axioms, and replays the proofs through the Lean kernel.

## Run it

```bash
./verify.sh
```

(Linux; downloads comparator, lean4export and landrun pinned to this project's toolchain, fetches the Mathlib cache, and runs the check. Expected final output: `Your solution is okay!`)

The same script runs in CI on every push — see `.github/workflows/comparator.yml`.

## Structure

The submission is organized into a **core** (Palomar-registered) and **corollaries** (companion):

### Core (12 theorems — `Challenge.lean` / `Solution.lean`)

| Part | Content | Theorems |
|------|---------|----------|
| **I** | Spectral factorization (4 algebras: ℍ, A₁, A₂, A₃) | 4 |
| **II** | Spectral inversion (inverse WHT) + Parseval | 2 |
| **III** | Minkowski emergence + spectral floor | 2 |
| **IV** | Algebraic structure: ℍ associativity (∀a,b,c), A₁ non-associativity witness | 2 |
| **V** | Dynamics & bridge: Cayley-Hamilton A₁ + Hamilton's i²=j²=k²=−1 | 2 |
| | **Core total** | **12** |

### Corollaries (29 theorems — `Corollaries.lean` / `CorollariesSol.lean`)

| Group | Content | Theorems |
|-------|---------|----------|
| **Composition norms** | Brahmagupta (ℂ) + Degen (𝕆) + Euler four-square (ℍ) | 3 |
| **Det & spectral** | ℍ det, bridge, cross-product, Walsh convolution | 4 |
| **Geometric** | Gap witness, gap sum, Pythagorean norm, sym/anti orthogonality | 4 |
| **P(x;v) structure** | Chirality e₃, spectral product e₄, bilinear Parseval, cyclic permutation | 4 |
| **Walsh sum** | ĥ₀+ĥ₁+ĥ₂+ĥ₃ = 4v₀² (demoted from core) | 1 |
| **Completeness** | det_factorization A₁/A₂/A₃, Cayley-Hamilton for ℍ | 4 |
| **Hadamard** | Full S_H·S_Hᵀ = 4·I₄ (all 4 components) | 1 |
| **Chirality** | S_H ≠ S_Hᵀ witness | 1 |
| **S₃ symmetry** | 3 Weyl reflections: transpositions of (v₁,v₂,v₃) permute (ĥ₁,ĥ₂,ĥ₃) | 3 |
| **Spectral differences** | Gap differences ĥᵢ−ĥⱼ = 2(v²−v²) + asymmetry SOS | 2 |
| **Ordered structure** | Spectral floor inequality ĥ_k ≥ η + timelike positivity (over `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`) | 2 |
| | **Corollary total** | **29** |

## Files

```
Challenge.lean       — 12 core theorem statements with sorry placeholders
Solution.lean        — 12 complete proofs (0 sorry)
Corollaries.lean     — 29 corollary theorem statements with sorry
CorollariesSol.lean  — 29 complete proofs (0 sorry)
comparator.json      — Palomar comparator configuration (12 core theorems)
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

There are exactly **4 reduced Latin squares of order 4** (McKay–Meynert–Myrvold, J. Combin. Des. 15 (2007)). This submission covers all four: the formal content verifies algebraic identities for each of the four explicitly entered multiplication tables. The enumeration of reduced Latin squares is established by McKay et al. and is not reproved here.

## Why this is not a routine computation

The characteristic polynomial of an arbitrary 4×4 matrix has 4 independent coefficients. The factorization into two quadratics **sharing their linear term** (−2v₀μ) is a non-trivial constraint: 4 coefficients are determined by 2 spectral forms plus the shared scalar v₀. This holds for all four algebras simultaneously.

The sign matrix $S_H$ is **not postulated** — it emerges from the computation. The fact that it is Hadamard (and the unique non-symmetric normalized Hadamard matrix of order 4, up to transposition) is a structural consequence, not an input.

**Unexpected connection:** the characters of $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ organize the spectral structure of algebras built from $\mathbb{Z}_4$ labelings, even though $V_4 \not\cong \mathbb{Z}_4$.

## The characteristic polynomial P(x;v) = Π(x − ĥ_k)

The four spectral forms are roots of a **master polynomial** whose coefficients are the elementary symmetric polynomials in {ĥ₀, ĥ₁, ĥ₂, ĥ₃}:

$$P(x;v) = x^4 - e_1 x^3 + e_2 x^2 - e_3 x + e_4$$

| Coefficient | Formula | Origin | Formalised |
|-------------|---------|--------|------------|
| **e₁** | $4v_0^2$ | Walsh sum: column-sum property of S_H | `walsh_sum` ✓ |
| **e₂** | $6v_0^4 - 2(v_1^4+v_2^4+v_3^4)$ | Newton identity: $(e_1^2 - p_2)/2$ | Derivable from `walsh_sum` + `parseval` |
| **e₃** | $4v_0^6 - 4v_0^2\Sigma v_j^4 + 8v_1^2 v_2^2 v_3^2$ | **Chirality**: volume form squared | `chirality_e3` ✓ |
| **e₄** | $(v_0^4{+}v_1^4{-}v_2^4{-}v_3^4)^2 - 4(v_0^2 v_1^2{-}v_2^2 v_3^2)^2$ | **Topology**: difference of squares, vanishes on Clifford tori | `spectral_product` ✓ |

These are **not constants** — they are polynomial functions of $v$ that characterise the position of $v$ in the Genos:
- **e₁** measures how "scalar" $v$ is (depends only on $v_0$);
- **e₃** encodes chirality (vanishes iff $v$ lies in a coordinate plane; on $S^2$, reduces to $8v_1^2 v_2^2 v_3^2$);
- **e₄** encodes topology (vanishes iff $v$ is a zero-divisor in some split algebra, i.e., lies on a Clifford torus).

## Spectral oracle and Hopf fibrations

The spectral forms define an **oracle** for algebraic computations. For any algebra $A_k$, the triple $(v_0, \hat{h}_0, \hat{h}_k)$ determines:

| Query | Spectral answer |
|-------|----------------|
| $\det(L_v)$ | $\hat{h}_0 \cdot \hat{h}_k$ |
| Invertibility of $v$ | $\hat{h}_0 \neq 0$ and $\hat{h}_k \neq 0$ |
| Eigenvalues of $L_v$ | $v_0 \pm \sqrt{v_0^2 - \hat{h}_0}$ and $v_0 \pm \sqrt{v_0^2 - \hat{h}_k}$ |
| $v^n$ for any $n$ | $O(\log n)$ via spectral Cayley–Hamilton (`cayley_hamilton_A1`) |

The inverse WHT (`spectral_inversion`) recovers $v_j^2 = \frac{1}{4} \sum_k S_H^T[j,k] \cdot \hat{h}_k$, closing the loop.

**Geometric structure on S³:** the three zero-divisor loci $T_k = \{v \in S^3 : \hat{h}_k(v) = 0\}$ are the three **Clifford tori** of $S^3$. Each corresponds to the equator of a **Hopf fibration** $S^3 \to S^2$ (one for each imaginary quaternion direction). Together they cut $S^3$ into **8 octants** of equal volume, with vertices at the 8 points $(\pm\frac{1}{2}, \pm\frac{1}{2}, \pm\frac{1}{2}, \pm\frac{1}{2})$ — the vertices of a regular hyperoctahedron inscribed in $S^3$. This geometric structure is not visible from quaternions alone; it requires the three split algebras.

## Open question

There are 56 reduced Latin squares of order 5. Does an analogous spectral factorization hold for the corresponding 5-dimensional algebras? If so, what replaces $S_H$?

## Related work

- Albuquerque–Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999), pp. 188–224 — shows ℍ and 𝕆 are twisted group algebras of $V_4$ and $V_4 \times \mathbb{Z}_2$
- Horadam, *Hadamard Matrices and Their Applications*, Princeton University Press (2007) — Walsh–Hadamard transforms, Ch. 3
- McKay–Meynert–Myrvold, *Small Latin squares, quasigroups, and loops*, J. Combin. Des. **15** (2007), pp. 98–119 — enumeration of reduced Latin squares

A targeted search in J. Algebra, J. Combin. Des., and Discrete Mathematics for "Latin square" + "characteristic polynomial" + "Walsh" or "Hadamard" returned no matches. The spectral factorization for the four reduced Latin squares of order 4—and in particular its extension from the quaternion algebra A₀ to the quasigroup algebras A₁, A₂, A₃—is first established in this repository.

## License

Apache-2.0
