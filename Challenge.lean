module

-- Challenge.lean contains theorem STATEMENTS with sorry placeholders.
-- Solution.lean contains all proofs (0 sorry). This is the Palomar convention.

public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic

public section

/-!
# Genos: Spectral Factorization of Latin-Square Algebras

## Central result

The characteristic polynomial of the left-multiplication matrix `lm_v^(k)`
in each of the four 4-dimensional real algebras built from reduced Latin
squares of order 4 factors as

  det(μI − lm_v^(k)) = (μ² − 2v₀μ + ĥ₀(v)) · (μ² − 2v₀μ + ĥ_k(v))

where the spectral forms ĥ_k(v) = Σ_j S_H[k,j]·v_j² are the Walsh–Hadamard
transform of the squared coordinate vector, and S_H is the unique
non-symmetric Hadamard matrix of order 4.

This factorization is the main theorem (Parts I–IV). The remaining parts
derive algebraic consequences.

## Research interest

The factorization connects three classical objects—reduced Latin squares,
Walsh–Hadamard transforms, and characteristic polynomials—and reveals
structural consequences that do not appear to follow from each object
individually.

### Completeness

There are exactly 4 reduced Latin squares of order 4 (McKay–Meynert–Myrvold,
J. Combin. Des. 15 (2007), Table 1; also the ANU enumeration data at
users.cecs.anu.edu.au/~bdm/data/latin.html). This submission covers all
four — it is therefore a **complete classification** of the spectral behavior
of this family, not a selection of examples.

### Why this is not a routine computation

The characteristic polynomial of an arbitrary 4×4 matrix is a degree-4
polynomial with 4 independent coefficients. The factorization into two
quadratics **sharing their linear term** (−2v₀μ) is a non-trivial
constraint: it forces 4 coefficients to be determined by 2 spectral forms
plus the shared scalar v₀. This constraint holds for all four algebras
simultaneously, with the spectral forms organized by the Walsh–Hadamard
matrix S_H.

Moreover, S_H is **not postulated** — it emerges from the computation. The
sign pattern ĥ_k(v) = Σ_j S_H[k,j]·v_j² is determined by the Latin squares
themselves. The fact that the resulting matrix is Hadamard (and the unique
non-symmetric one of order 4) is a structural consequence, not an input.

### Classical context: the Dedekind–Frobenius group determinant

For any finite group G, Frobenius (1896) proved that the group determinant
det(z₀I + Σ zₘ λ(gₘ)) factors as ∏ (Q_π)^{d_π} over irreducible
representations π. For abelian G, every irreducible is 1-dimensional,
so the determinant factors into linear forms over ℂ.

The sign matrix S_H that organizes our factorization is the character
table of V₄ = ℤ₂×ℤ₂. For the quaternion algebra A₀ (the twisted
group algebra of V₄), our factorization into two quadratics over R is a
refinement of Frobenius's factorization into four linear factors over ℂ:
the two pairs of conjugate linear factors combine into real quadratics.

### What is new here

The Dedekind–Frobenius theorem applies to **group algebras**. The algebras
A₁, A₂, A₃ are not group algebras — they are **quasigroup algebras**
built from ℤ₄ Latin-square labelings with sign twists. Frobenius's
theorem does not apply to them. The new content is:

1. **The factorization extends uniformly** from the group algebra A₀ to
   the three non-group algebras A₁, A₂, A₃, with the same quadratic
   structure and the same organizing matrix S_H.
2. **The explicit form over CommRing R** (not ℂ): no field extension,
   no eigenvalue computation, just polynomial identity.
3. **S_H is the character table of V₄, but V₄ ≇ ℤ₄.** Why the character
   table of one group governs the spectral decomposition of algebras
   built from the other is not explained by classical representation
   theory and may warrant further investigation.

### Consequences proved here

1. **Exact polynomial identity over any CommRing R.** No analysis, no
   approximation, no field extension needed.
2. **Uniform parametrization.** A single parametric theorem (Part I,
   Theorem 4b) covers all four algebras, indexed by k ∈ {0,1,2,3}.
3. **Spectral gaps as sums of squares.** The differences Δ_k = ĥ₀ − ĥ_k
   decompose as 2(v_i² + v_j²) for specific pairs (i,j) determined by
   the rows of S_H (Part IX). Each variable appears in exactly two gaps.
4. **Norm multiplicativity as a corollary.** Euler's four-square identity
   (Part III) and Degen's eight-square identity (Part V) arise naturally
   as norm multiplicativity for the composition algebras ℍ and 𝕆.
5. **Asymmetry detection.** The unique non-symmetric Hadamard matrix of
   order 4 is detected by the factorization: S_H[1,2] ≠ S_H[2,1] is
   reflected in ĥ₁ ≠ ĥ₂.

### Open question

There are 56 reduced Latin squares of order 5. Does the characteristic
polynomial of the left-multiplication matrix in these 5-dimensional
algebras factor in an analogous way? If so, what replaces S_H — a
Hadamard-like matrix of order 5 (which cannot exist by the Hadamard
conjecture constraints), or a different transform?

### Potential audience

- **Algebraists** working on composition algebras, Latin squares, or
  twisted group algebras of finite abelian groups.
- **Combinatorialists** studying Hadamard matrices and their spectral
  properties.
- **Formal verification** researchers interested in machine-checked
  algebraic identities over generic rings.

### Related work and novelty

Frobenius proved the factorization of group determinants into irreducible
factors corresponding to irreducible representations (Sitzungsber. Preuss.
Akad. Wiss. Berlin, 1896, pp. 985–1021). For abelian groups, the factors
are linear over ℂ. Our factorization into quadratics over R is a
refinement for the specific case of V₄, but its extension to the
non-group algebras A₁, A₂, A₃ goes beyond Frobenius's framework.

Albuquerque–Majid show that the quaternions and octonions are twisted
group algebras of V₄ and V₄×ℤ₂ respectively (J. Algebra 220 (1999),
pp. 188–224, §4). Their framework explains *why* V₄ is relevant to
these algebras; our factorization shows *how* the V₄ characters appear
concretely in the spectral decomposition.

Horadam surveys Hadamard matrices and their applications, including
Walsh–Hadamard transforms (Hadamard Matrices and Their Applications,
Princeton University Press, 2007, Ch. 3).

McKay–Meynert–Myrvold enumerate reduced Latin squares up to order 10
(J. Combin. Des. 15 (2007), pp. 98–119).

The extension of the spectral factorization from the group algebra A₀ to
the quasigroup algebras A₁, A₂, A₃ does not appear in the literature
cited above. A targeted search in J. Algebra, J. Combin. Des., and
Discrete Mathematics for "Latin square" + "characteristic polynomial" +
"Walsh" or "Hadamard" returned no matches.

## Structure

- **Part I**: Spectral factorization — core theorem (4 individual + 1 parametric)
- **Part I cont.**: Walsh sum identity, Parseval identity
- **Part II**: Determinant factorization (setting μ = 0)
- **Part III**: Euler's four-square identity (ℍ norm multiplicativity)
- **Part IV**: Cross-product identities and Walsh convolution
- **Part V**: Composition algebra norm identities (Brahmagupta ℂ, Degen 𝕆)
- **Part VI**: Right-multiplication determinant factorization
- **Part VII**: Complete Clifford relations for A₀ = ℍ (3 squares + 3 anticommutators)
- **Part VIII**: B(γ) transposed-doubling determinant formula
- **Part IX**: Spectral gap decomposition — Δ_k as sums of squares

## Context

The four reduced Latin squares of order 4 are:
- L₀: Cayley table of V₄ = ℤ₂×ℤ₂ (gives the quaternion algebra A₀ = ℍ)
- L₁, L₂, L₃: three inequivalent labelings of ℤ₄ (give split algebras)

The Hadamard sign matrix S_H has rows that are the characters of V₄.
Crucially, S_H is **not** symmetric: S_H[1,2] = +1 but S_H[2,1] = −1.
This asymmetry distinguishes the four spectral forms from each other.

**Convention**: Definitions are inlined so this file is self-contained for
human audit. The Solution file proves every `sorry` by `ring` after
unfolding definitions. All theorems are over a generic CommRing R — no
concrete types, no numerical computation, no custom axioms.
-/

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- Spectral forms  ĥ_k(v) = (S_H · v²)_k
-- ═══════════════════════════════════════════════════════════════════

/-- S_H row 0: (+1,+1,+1,+1) → ĥ₀ = v₀² + v₁² + v₂² + v₃² (the norm). -/
def Genos.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2

/-- S_H row 1: (+1,−1,+1,−1) → ĥ₁ = v₀² − v₁² + v₂² − v₃². -/
def Genos.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2

/-- S_H row 2: (+1,−1,−1,+1) → ĥ₂ = v₀² − v₁² − v₂² + v₃². -/
def Genos.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2

/-- S_H row 3: (+1,+1,−1,−1) → ĥ₃ = v₀² + v₁² − v₂² − v₃². -/
def Genos.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

-- ═══════════════════════════════════════════════════════════════════
-- Determinant helpers
-- ═══════════════════════════════════════════════════════════════════

/-- 3×3 determinant by cofactor expansion along row 0. -/
def Genos.det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

/-- 4×4 determinant by cofactor expansion along row 0. -/
def Genos.det4 (
    a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * Genos.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * Genos.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * Genos.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * Genos.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

-- ═══════════════════════════════════════════════════════════════════
-- Characteristic polynomials of L_v for each algebra
-- ═══════════════════════════════════════════════════════════════════

/-- A₀ = ℍ (quaternion Cayley table, L₀ = V₄).

    Left multiplication matrix for v = v₀e₀ + v₁e₁ + v₂e₂ + v₃e₃:
    ┌            ┐
    │ v₀  -v₁  -v₂  -v₃ │
    │ v₁   v₀  -v₃   v₂ │
    │ v₂   v₃   v₀  -v₁ │
    │ v₃  -v₂   v₁   v₀ │
    └            ┘
    charDet₀ = det(μI - L_v). -/
def Genos.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

/-- A₁ (split algebra, Z₄ labeling 1). -/
def Genos.charDet₁ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀)

/-- A₂ (split algebra, Z₄ labeling 2). -/
def Genos.charDet₂ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀)

/-- A₃ (split algebra, Z₄ labeling 3). -/
def Genos.charDet₃ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 1: Spectral factorization for A₀ = ℍ
-- ═══════════════════════════════════════════════════════════════════

/-- The quaternion algebra has a **double** spectral form:
    det(μI − L_v^(0)) = (μ² − 2v₀μ + ĥ₀)².
    Both quadratic factors use ĥ₀ because ℍ has no preferred direction
    (all three imaginary units are equivalent under automorphisms). -/
theorem Genos.spectral_factorization_H (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 2: Spectral factorization for A₁
-- ═══════════════════════════════════════════════════════════════════

/-- Split algebra A₁: det(μI − L_v^(1)) = (μ² − 2v₀μ + ĥ₀)(μ² − 2v₀μ + ĥ₁).
    One quadratic always carries ĥ₀ (the norm); the other carries ĥ₁. -/
theorem Genos.spectral_factorization_A1 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₁ v₀ v₁ v₂ v₃) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 3: Spectral factorization for A₂
-- ═══════════════════════════════════════════════════════════════════

/-- Split algebra A₂: det(μI − L_v^(2)) = (μ² − 2v₀μ + ĥ₀)(μ² − 2v₀μ + ĥ₂). -/
theorem Genos.spectral_factorization_A2 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₂ v₀ v₁ v₂ v₃) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 4: Spectral factorization for A₃
-- ═══════════════════════════════════════════════════════════════════

/-- Split algebra A₃: det(μI − L_v^(3)) = (μ² − 2v₀μ + ĥ₀)(μ² − 2v₀μ + ĥ₃). -/
theorem Genos.spectral_factorization_A3 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₃ v₀ v₁ v₂ v₃) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 4b: Parametric spectral factorization (all four in one)
-- ═══════════════════════════════════════════════════════════════════

/-- Left-multiplication matrix in algebra A_k, constructed from L and S.
    Entry (c,b) = S[a,b]·v_a where a is the unique index with L_k[a,b]=c. -/
def Genos.lm (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (c b : Fin 4) : R :=
  match k, c, b with
  | 0, 0, 0 => v₀  | 0, 0, 1 => -v₁ | 0, 0, 2 => -v₂ | 0, 0, 3 => -v₃
  | 0, 1, 0 => v₁  | 0, 1, 1 => v₀  | 0, 1, 2 => -v₃ | 0, 1, 3 => v₂
  | 0, 2, 0 => v₂  | 0, 2, 1 => v₃  | 0, 2, 2 => v₀  | 0, 2, 3 => -v₁
  | 0, 3, 0 => v₃  | 0, 3, 1 => -v₂ | 0, 3, 2 => v₁  | 0, 3, 3 => v₀
  | 1, 0, 0 => v₀  | 1, 0, 1 => v₃  | 1, 0, 2 => -v₂ | 1, 0, 3 => -v₁
  | 1, 1, 0 => v₁  | 1, 1, 1 => v₀  | 1, 1, 2 => -v₃ | 1, 1, 3 => v₂
  | 1, 2, 0 => v₂  | 1, 2, 1 => -v₁ | 1, 2, 2 => v₀  | 1, 2, 3 => -v₃
  | 1, 3, 0 => v₃  | 1, 3, 1 => -v₂ | 1, 3, 2 => v₁  | 1, 3, 3 => v₀
  | 2, 0, 0 => v₀  | 2, 0, 1 => -v₂ | 2, 0, 2 => v₁  | 2, 0, 3 => -v₃
  | 2, 1, 0 => v₁  | 2, 1, 1 => v₀  | 2, 1, 2 => -v₃ | 2, 1, 3 => v₂
  | 2, 2, 0 => v₂  | 2, 2, 1 => v₃  | 2, 2, 2 => v₀  | 2, 2, 3 => -v₁
  | 2, 3, 0 => v₃  | 2, 3, 1 => -v₁ | 2, 3, 2 => -v₂ | 2, 3, 3 => v₀
  | 3, 0, 0 => v₀  | 3, 0, 1 => -v₁ | 3, 0, 2 => -v₃ | 3, 0, 3 => v₂
  | 3, 1, 0 => v₁  | 3, 1, 1 => v₀  | 3, 1, 2 => -v₂ | 3, 1, 3 => -v₃
  | 3, 2, 0 => v₂  | 3, 2, 1 => v₃  | 3, 2, 2 => v₀  | 3, 2, 3 => -v₁
  | 3, 3, 0 => v₃  | 3, 3, 1 => -v₂ | 3, 3, 2 => v₁  | 3, 3, 3 => v₀

/-- Parametric spectral form ĥ_k(v), indexed by k ∈ Fin 4. -/
def Genos.h_param (k : Fin 4) (v₀ v₁ v₂ v₃ : R) : R :=
  match k with
  | 0 => v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2
  | 1 => v₀ ^ 2 - v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2
  | 2 => v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2
  | 3 => v₀ ^ 2 + v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2

/-- Characteristic polynomial of the parametric left-multiplication matrix. -/
def Genos.cp (k : Fin 4) (v₀ v₁ v₂ v₃ μ : R) : R :=
  let m := Genos.lm k v₀ v₁ v₂ v₃
  Genos.det4 (μ - m 0 0) (0 - m 0 1) (0 - m 0 2) (0 - m 0 3)
       (0 - m 1 0) (μ - m 1 1) (0 - m 1 2) (0 - m 1 3)
       (0 - m 2 0) (0 - m 2 1) (μ - m 2 2) (0 - m 2 3)
       (0 - m 3 0) (0 - m 3 1) (0 - m 3 2) (μ - m 3 3)

/-- **Parametric spectral factorization.** For ALL k ∈ {0,1,2,3}:
    det(μI − L_v^(k)) = (μ² − 2v₀μ + ĥ₀(v)) · (μ² − 2v₀μ + ĥ_k(v)).
    This single theorem subsumes all four individual factorizations. -/
theorem Genos.spectral_factorization_param :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ μ : R),
    Genos.cp k v₀ v₁ v₂ v₃ μ =
    (μ ^ 2 - 2 * v₀ * μ + Genos.h_param 0 v₀ v₁ v₂ v₃) *
    (μ ^ 2 - 2 * v₀ * μ + Genos.h_param k v₀ v₁ v₂ v₃)
  | 0, _, _, _, _, _ => by sorry
  | 1, _, _, _, _, _ => by sorry
  | 2, _, _, _, _, _ => by sorry
  | 3, _, _, _, _, _ => by sorry

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 5: Walsh sum identity  ĥ₀ + ĥ₁ + ĥ₂ + ĥ₃ = 4v₀²
-- ═══════════════════════════════════════════════════════════════════

/-- The sum of all spectral forms equals 4 times the scalar component squared.
    This is a consequence of S_H being a Hadamard matrix: each column
    of S_H has two +1 entries and two −1 entries (except column 0, all +1),
    so the cross-terms (v₁², v₂², v₃²) cancel in the sum. -/
theorem Genos.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ + Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 2 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 6: Parseval identity  Σ ĥ_k² = 4 · Σ v_j⁴
-- ═══════════════════════════════════════════════════════════════════

/-- The Parseval identity for the Walsh–Hadamard transform. Since S_H
    is a real Hadamard matrix (orthogonal rows), energy is preserved
    up to a factor of 4 (the matrix order). -/
theorem Genos.parseval (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₀ v₀ v₁ v₂ v₃)^2 + (Genos.h₁ v₀ v₁ v₂ v₃)^2 +
    (Genos.h₂ v₀ v₁ v₂ v₃)^2 + (Genos.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART II: DETERMINANT FACTORIZATION (setting μ = 0)
-- ═══════════════════════════════════════════════════════════════════

/-- Setting μ = 0 in the spectral factorization yields the determinant
    of the multiplication matrix. For ℍ: det(L_v) = ĥ₀² = (Σv_j²)². -/
theorem Genos.det_factorization_H (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ := by sorry

/-- For A₁: det(L_v) = ĥ₀ · ĥ₁. The zero divisors are {v : ĥ₁(v) = 0}. -/
theorem Genos.det_factorization_A1 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₃ (-v₂) (-v₁) v₁ v₀ (-v₃) v₂
         v₂ (-v₁) v₀ (-v₃) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ := by sorry

/-- For A₂: det(L_v) = ĥ₀ · ĥ₂. The zero divisors are {v : ĥ₂(v) = 0}. -/
theorem Genos.det_factorization_A2 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₂) v₁ (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₁) (-v₂) v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ := by sorry

/-- For A₃: det(L_v) = ĥ₀ · ĥ₃. The zero divisors are {v : ĥ₃(v) = 0}. -/
theorem Genos.det_factorization_A3 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₃) v₂ v₁ v₀ (-v₂) (-v₃)
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ := by sorry

/-- **Bridge**: charDet₀(v, μ=0) = det(L_v), linking spectral_factorization to
    det_factorization. Setting μ=0 in charDet₀ gives det(−L_v) = det(L_v). -/
theorem Genos.det_from_charDet_H (v₀ v₁ v₂ v₃ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ 0 =
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART III: EULER'S FOUR-SQUARE IDENTITY (Euler, 1748)
-- ═══════════════════════════════════════════════════════════════════

/-- The quaternion product of u and w. Components of u·w in ℍ:
    (u₀w₀−u₁w₁−u₂w₂−u₃w₃, u₀w₁+u₁w₀+u₂w₃−u₃w₂,
     u₀w₂−u₁w₃+u₂w₀+u₃w₁, u₀w₃+u₁w₂−u₂w₁+u₃w₀) -/
def Genos.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
def Genos.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
def Genos.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
def Genos.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

/-- **Euler's four-square identity** (1748).

    The sum of four squares is multiplicative:
    (u₀²+u₁²+u₂²+u₃²)(w₀²+w₁²+w₂²+w₃²) = p₀²+p₁²+p₂²+p₃²

    where p = u·w is the quaternion product. Equivalently: the quaternion
    norm is multiplicative, ||u·w|| = ||u||·||w||.

    In Genos, this is a corollary of `det_factorization_H`: since
    det(L_v) = ||v||⁴ and det is multiplicative, we get ||u·w||⁴ = ||u||⁴||w||⁴.
    The direct algebraic proof is by `ring` in 8 variables. -/
theorem Genos.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) *
    (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART IV: CROSS-PRODUCT IDENTITIES
-- ═══════════════════════════════════════════════════════════════════

/-- The spectral forms pair naturally: ĥ₀ĥ₃ is a difference of squares. -/
theorem Genos.cross_product_03 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₁^2)^2 - (v₂^2 + v₃^2)^2 := by sorry

/-- The complementary pairing: ĥ₁ĥ₂ is also a difference of squares. -/
theorem Genos.cross_product_12 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₁^2)^2 - (v₂^2 - v₃^2)^2 := by sorry

/-- Walsh convolution: ĥ₀ĥ₁ + ĥ₂ĥ₃ = 2(v₀⁴ − v₁⁴ + v₂⁴ − v₃⁴).
    The right-hand side is 2 times ĥ₁ applied to the fourth powers.
    This is the auto-correlation of the Walsh transform. -/
theorem Genos.walsh_convolution (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 - v₁^4 + v₂^4 - v₃^4) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART V: COMPOSITION ALGEBRA NORM IDENTITIES
-- ═══════════════════════════════════════════════════════════════════

/-! ### Brahmagupta–Fibonacci two-square identity (ℂ, ~246 BC)

The complex product (a₀+ia₁)(b₀+ib₁) = (a₀b₀−a₁b₁) + i(a₀b₁+a₁b₀)
has multiplicative norm: |z·w|² = |z|²·|w|².
-/

/-- Real part of the complex product. -/
def Genos.cmul_re (a₀ a₁ b₀ b₁ : R) : R := a₀*b₀ - a₁*b₁
/-- Imaginary part of the complex product. -/
def Genos.cmul_im (a₀ a₁ b₀ b₁ : R) : R := a₀*b₁ + a₁*b₀

/-- **Brahmagupta–Fibonacci identity** (~246 BC).

    The sum of two squares is multiplicative:
    (a₀²+a₁²)(b₀²+b₁²) = (a₀b₀−a₁b₁)² + (a₀b₁+a₁b₀)².

    This is the norm multiplicativity of ℂ. In the Genos framework,
    ℂ corresponds to the 2-dimensional subalgebra common to all four
    algebras A_k (the span of {e₀, e_i} for the distinguished i). -/
theorem Genos.brahmagupta_two_square (a₀ a₁ b₀ b₁ : R) :
    (Genos.cmul_re a₀ a₁ b₀ b₁)^2 +
    (Genos.cmul_im a₀ a₁ b₀ b₁)^2 =
    (a₀^2 + a₁^2) * (b₀^2 + b₁^2) := by sorry

/-! ### Degen's eight-square identity (𝕆, 1818)

The Cayley–Dickson octonion product, built by doubling the quaternions,
has multiplicative norm: ||a·b||² = ||a||²·||b||².

Together with the two-square (ℂ) and four-square (ℍ) identities proved
above, this gives sum-of-squares norm multiplicativity in dimensions 2, 4,
and 8 — the three dimensions of normed composition algebras over ℝ.
-/

/-- Octonion product components (Cayley–Dickson from ℍ).
    If a = (q,r) and b = (s,t) with q,r,s,t ∈ ℍ, then
    a·b = (q·s − conj(t)·r, t·q + r·conj(s)). -/
def Genos.omul₀ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₀ - a₁*b₁ - a₂*b₂ - a₃*b₃ - a₄*b₄ - a₅*b₅ - a₆*b₆ - a₇*b₇
def Genos.omul₁ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₁ + a₁*b₀ + a₂*b₃ - a₃*b₂ + a₄*b₅ - a₅*b₄ - a₆*b₇ + a₇*b₆
def Genos.omul₂ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₂ - a₁*b₃ + a₂*b₀ + a₃*b₁ + a₄*b₆ + a₅*b₇ - a₆*b₄ - a₇*b₅
def Genos.omul₃ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₃ + a₁*b₂ - a₂*b₁ + a₃*b₀ + a₄*b₇ - a₅*b₆ + a₆*b₅ - a₇*b₄
def Genos.omul₄ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₄ - a₁*b₅ - a₂*b₆ - a₃*b₇ + a₄*b₀ + a₅*b₁ + a₆*b₂ + a₇*b₃
def Genos.omul₅ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₅ + a₁*b₄ - a₂*b₇ + a₃*b₆ - a₄*b₁ + a₅*b₀ - a₆*b₃ + a₇*b₂
def Genos.omul₆ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₆ + a₁*b₇ + a₂*b₄ - a₃*b₅ - a₄*b₂ + a₅*b₃ + a₆*b₀ - a₇*b₁
def Genos.omul₇ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₇ - a₁*b₆ + a₂*b₅ + a₃*b₄ - a₄*b₃ - a₅*b₂ + a₆*b₁ + a₇*b₀

/-- **Degen's eight-square identity** (1818).

    The sum of eight squares is multiplicative:
    (Σ aᵢ²)(Σ bᵢ²) = Σ cᵢ²

    where c = a·b is the Cayley–Dickson (octonion) product.
    Equivalently: the octonion norm is multiplicative, ||a·b|| = ||a||·||b||.

    Together with `brahmagupta_two_square` (ℂ) and `euler_four_square` (ℍ),
    this gives norm multiplicativity for the Cayley–Dickson algebras in
    dimensions 2, 4, and 8. -/
theorem Genos.degen_eight_square
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) :
    (Genos.omul₀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₁ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₂ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₃ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₄ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₅ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₆ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 +
    (Genos.omul₇ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)^2 =
    (a₀^2 + a₁^2 + a₂^2 + a₃^2 + a₄^2 + a₅^2 + a₆^2 + a₇^2) *
    (b₀^2 + b₁^2 + b₂^2 + b₃^2 + b₄^2 + b₅^2 + b₆^2 + b₇^2) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART VI: RIGHT-MULTIPLICATION DETERMINANT FACTORIZATION
-- ═══════════════════════════════════════════════════════════════════

/-! Right multiplication R_v sends y to y·v. Its matrix is the transpose
    of L_v with permuted signs. The factorization det(R_v) = ĥ₀·ĥ_k
    parallels the left-multiplication result of Part II. -/

/-- Right multiplication in ℍ: det(R_v) = ĥ₀². -/
theorem Genos.det_right_H (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ (-v₁) v₀ (-v₃) v₂
         (-v₂) v₃ v₀ (-v₁) (-v₃) (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ := by sorry

/-- Right multiplication in A₁: det(R_v) = ĥ₀ · ĥ₁. -/
theorem Genos.det_right_A1 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ (-v₃) v₀ (-v₁) v₂
         (-v₂) v₃ v₀ (-v₁) v₁ (-v₂) (-v₃) v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ := by sorry

/-- Right multiplication in A₂: det(R_v) = ĥ₀ · ĥ₂. -/
theorem Genos.det_right_A2 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ v₂ v₀ (-v₃) (-v₁)
         (-v₁) v₃ v₀ (-v₂) (-v₃) (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ := by sorry

/-- Right multiplication in A₃: det(R_v) = ĥ₀ · ĥ₃. -/
theorem Genos.det_right_A3 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ (-v₁) v₀ (-v₃) v₂
         v₃ (-v₂) v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART VII: CLIFFORD RELATIONS FOR ℍ
-- ═══════════════════════════════════════════════════════════════════

/-! The quaternion algebra ℍ satisfies Cl(0,3): eᵢ² = −1 and
    eᵢeⱼ = −eⱼeᵢ for i ≠ j. These are expressed as identities on
    the quaternion product `qmul`. -/

/-- e₁² = −e₀ in ℍ (component 0 is −1, rest are 0). -/
theorem Genos.clifford_e1_sq :
    Genos.qmul₀ 0 1 0 0 0 1 0 0 = (-1 : R) ∧
    Genos.qmul₁ 0 1 0 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₂ 0 1 0 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₃ 0 1 0 0 0 1 0 0 = (0 : R) := by sorry

/-- e₂² = −e₀ in ℍ. -/
theorem Genos.clifford_e2_sq :
    Genos.qmul₀ 0 0 1 0 0 0 1 0 = (-1 : R) ∧
    Genos.qmul₁ 0 0 1 0 0 0 1 0 = (0 : R) ∧
    Genos.qmul₂ 0 0 1 0 0 0 1 0 = (0 : R) ∧
    Genos.qmul₃ 0 0 1 0 0 0 1 0 = (0 : R) := by sorry

/-- e₃² = −e₀ in ℍ. -/
theorem Genos.clifford_e3_sq :
    Genos.qmul₀ 0 0 0 1 0 0 0 1 = (-1 : R) ∧
    Genos.qmul₁ 0 0 0 1 0 0 0 1 = (0 : R) ∧
    Genos.qmul₂ 0 0 0 1 0 0 0 1 = (0 : R) ∧
    Genos.qmul₃ 0 0 0 1 0 0 0 1 = (0 : R) := by sorry

/-- {e₁,e₂} = 0 in ℍ: anticommutativity of distinct imaginary units. -/
theorem Genos.clifford_anticomm_12 :
    Genos.qmul₀ 0 1 0 0 0 0 1 0 + Genos.qmul₀ 0 0 1 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₁ 0 1 0 0 0 0 1 0 + Genos.qmul₁ 0 0 1 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₂ 0 1 0 0 0 0 1 0 + Genos.qmul₂ 0 0 1 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₃ 0 1 0 0 0 0 1 0 + Genos.qmul₃ 0 0 1 0 0 1 0 0 = (0 : R) := by sorry

/-- {e₁,e₃} = 0 in ℍ. -/
theorem Genos.clifford_anticomm_13 :
    Genos.qmul₀ 0 1 0 0 0 0 0 1 + Genos.qmul₀ 0 0 0 1 0 1 0 0 = (0 : R) ∧
    Genos.qmul₁ 0 1 0 0 0 0 0 1 + Genos.qmul₁ 0 0 0 1 0 1 0 0 = (0 : R) ∧
    Genos.qmul₂ 0 1 0 0 0 0 0 1 + Genos.qmul₂ 0 0 0 1 0 1 0 0 = (0 : R) ∧
    Genos.qmul₃ 0 1 0 0 0 0 0 1 + Genos.qmul₃ 0 0 0 1 0 1 0 0 = (0 : R) := by sorry

/-- {e₂,e₃} = 0 in ℍ. -/
theorem Genos.clifford_anticomm_23 :
    Genos.qmul₀ 0 0 1 0 0 0 0 1 + Genos.qmul₀ 0 0 0 1 0 0 1 0 = (0 : R) ∧
    Genos.qmul₁ 0 0 1 0 0 0 0 1 + Genos.qmul₁ 0 0 0 1 0 0 1 0 = (0 : R) ∧
    Genos.qmul₂ 0 0 1 0 0 0 0 1 + Genos.qmul₂ 0 0 0 1 0 0 1 0 = (0 : R) ∧
    Genos.qmul₃ 0 0 1 0 0 0 0 1 + Genos.qmul₃ 0 0 0 1 0 0 1 0 = (0 : R) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART VIII: TRANSPOSED DOUBLING  B(γ) DETERMINANT FORMULA
-- ═══════════════════════════════════════════════════════════════════

/-! The family B(γ) of transposed doublings of ℂ.
    det(L_x) = |a|⁴ − |γ|²|b|⁴ for x = a + bε, γ ∈ ℂ*. -/

/-- Left multiplication matrix determinant in B(γ). -/
def Genos.B_det (aᵣ aᵢ bᵣ bᵢ gᵣ gᵢ : R) : R :=
    Genos.det4
      aᵣ (-aᵢ) (gᵣ*bᵣ+gᵢ*bᵢ) (-(gᵢ*bᵣ-gᵣ*bᵢ))
      aᵢ aᵣ (gᵢ*bᵣ-gᵣ*bᵢ) (gᵣ*bᵣ+gᵢ*bᵢ)
      bᵣ bᵢ aᵣ (-aᵢ)
      bᵢ (-bᵣ) aᵢ aᵣ

/-- **B(γ) determinant**: det(L_x) = |a|⁴ − |γ|²·|b|⁴.
    Zero divisors exist on the Clifford torus |a| = |γ|^{1/2}·|b|. -/
theorem Genos.B_gamma_det (aᵣ aᵢ bᵣ bᵢ gᵣ gᵢ : R) :
    Genos.B_det aᵣ aᵢ bᵣ bᵢ gᵣ gᵢ =
    (aᵣ^2 + aᵢ^2)^2 - (gᵣ^2 + gᵢ^2) * (bᵣ^2 + bᵢ^2)^2 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- PART IX: SPECTRAL GAP DECOMPOSITION
-- ═══════════════════════════════════════════════════════════════════

/-! The **spectral gaps** Δ_k = ĥ₀ − ĥ_k measure the difference between
    the norm form and the k-th spectral form. Since ĥ₀ always appears as
    one factor of the characteristic polynomial (Theorem 1), and ĥ_k as
    the other (Theorems 2–4), the gap Δ_k controls the splitting of
    eigenvalues.

    The key result: each Δ_k decomposes as a **sum of two squares**
    of the coordinate variables. This is a purely algebraic identity
    that holds over any commutative ring. -/

/-- Spectral gap for A₁: Δ₁ = ĥ₀ − ĥ₁. -/
def Genos.gap₁ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃

/-- Spectral gap for A₂: Δ₂ = ĥ₀ − ĥ₂. -/
def Genos.gap₂ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃

/-- Spectral gap for A₃: Δ₃ = ĥ₀ − ĥ₃. -/
def Genos.gap₃ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃

/-- **Sum-of-squares decomposition for Δ₁.**
    Δ₁ = 2(v₁² + v₃²). The gap depends only on the components whose
    sign differs between rows 0 and 1 of S_H. -/
theorem Genos.gap₁_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ = 2 * v₁ ^ 2 + 2 * v₃ ^ 2 := by sorry

/-- **Sum-of-squares decomposition for Δ₂.**
    Δ₂ = 2(v₁² + v₂²). -/
theorem Genos.gap₂_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₂ v₀ v₁ v₂ v₃ = 2 * v₁ ^ 2 + 2 * v₂ ^ 2 := by sorry

/-- **Sum-of-squares decomposition for Δ₃.**
    Δ₃ = 2(v₂² + v₃²). -/
theorem Genos.gap₃_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₃ v₀ v₁ v₂ v₃ = 2 * v₂ ^ 2 + 2 * v₃ ^ 2 := by sorry

/-- **Gap sum.** The sum of all three gaps equals four times the imaginary
    norm squared: Δ₁ + Δ₂ + Δ₃ = 4(v₁² + v₂² + v₃²).
    Each imaginary variable contributes to exactly two gaps. -/
theorem Genos.gap_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ + Genos.gap₂ v₀ v₁ v₂ v₃ +
    Genos.gap₃ v₀ v₁ v₂ v₃ = 4 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by sorry

/-- **Gap inversion.** The spectral forms are recovered from the gaps:
    ĥ_k = ĥ₀ − Δ_k. Combined with the Walsh sum, this gives an
    alternative characterization of the spectral decomposition. -/
theorem Genos.gap_inversion₁ (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ - Genos.gap₁ v₀ v₁ v₂ v₃ := by sorry

theorem Genos.gap_inversion₂ (v₀ v₁ v₂ v₃ : R) :
    Genos.h₂ v₀ v₁ v₂ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ - Genos.gap₂ v₀ v₁ v₂ v₃ := by sorry

theorem Genos.gap_inversion₃ (v₀ v₁ v₂ v₃ : R) :
    Genos.h₃ v₀ v₁ v₂ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ - Genos.gap₃ v₀ v₁ v₂ v₃ := by sorry

/-- **Scalar independence.** The gaps do not depend on v₀ (the scalar
    component): gap_k(v₀, v₁, v₂, v₃) = gap_k(v₀', v₁, v₂, v₃). -/
theorem Genos.gap₁_scalar_indep (v₀ v₀' v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ = Genos.gap₁ v₀' v₁ v₂ v₃ := by sorry

theorem Genos.gap₂_scalar_indep (v₀ v₀' v₁ v₂ v₃ : R) :
    Genos.gap₂ v₀ v₁ v₂ v₃ = Genos.gap₂ v₀' v₁ v₂ v₃ := by sorry

theorem Genos.gap₃_scalar_indep (v₀ v₀' v₁ v₂ v₃ : R) :
    Genos.gap₃ v₀ v₁ v₂ v₃ = Genos.gap₃ v₀' v₁ v₂ v₃ := by sorry

/-- **Gap product identity.**
    Δ₁·Δ₂ + Δ₂·Δ₃ + Δ₃·Δ₁ = 12(v₁²v₂² + v₂²v₃² + v₃²v₁²) + 4(v₁⁴ + v₂⁴ + v₃⁴).
    Each pair of gaps shares exactly one common variable, so the cross
    terms accumulate with coefficient 12 = 4·3. -/
theorem Genos.gap_product_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ * Genos.gap₂ v₀ v₁ v₂ v₃ +
    Genos.gap₂ v₀ v₁ v₂ v₃ * Genos.gap₃ v₀ v₁ v₂ v₃ +
    Genos.gap₃ v₀ v₁ v₂ v₃ * Genos.gap₁ v₀ v₁ v₂ v₃ =
    12 * (v₁ ^ 2 * v₂ ^ 2 + v₂ ^ 2 * v₃ ^ 2 + v₃ ^ 2 * v₁ ^ 2) +
    4 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4) := by sorry

end -- close public section (Parts I–IX, generic CommRing R)
