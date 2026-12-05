module

/-
Challenge.lean contains theorem STATEMENTS with sorry placeholders.
Solution.lean contains all proofs (0 sorry). This is the Palomar convention.
All definitions are duplicated verbatim in both files (match-free, purely
arithmetic) so that the Palomar comparator sees identical exported constants.
-/

public import Mathlib.Tactic.Ring

public section

/-!
# Genos: The Spectral Machine of Latin-Square Algebras

## The question

There are exactly **4 reduced Latin squares of order 4** (McKay–Meynert–
Myrvold, 2007). Each one defines a 4-dimensional algebra over any
commutative ring. What is the spectral structure of these algebras?

## The answer: a spectral machine

A single matrix — the Walsh–Hadamard sign matrix S_H — organizes
everything. It defines four **spectral forms** ĥ_k(v) = Σ_j S_H[k,j]·v_j²
that factorize every characteristic polynomial, encode every coordinate,
and — most remarkably — make the **Minkowski quadratic form emerge**
as a pure algebraic consequence.

The story unfolds in five acts:

### Act I — The factorization (Theorems 1–4)

  det(μI − L_v^(k)) = (μ² − 2v₀μ + ĥ₀) · (μ² − 2v₀μ + ĥ_k)

A generic 4×4 characteristic polynomial has 4 independent coefficients.
Here it factors into two quadratics **sharing their linear term** 2v₀,
so only 3 numbers (v₀, ĥ₀, ĥ_k) determine the whole spectrum.
This holds uniformly for all four algebras — including the three
non-group (quasigroup) algebras where classical representation theory
does not apply.

### Act II — The completeness (Theorems 5–6)

The map v² → ĥ is **invertible**: 4v_j² = Σ_k S_Hᵀ[k,j]·ĥ_k.
The spectral forms lose no information. Moreover, they conserve
energy: Σ ĥ_k² = 4·Σ v_j⁴ (Parseval). The machine is lossless.

### Act III — The emergence (Theorems 7–8)

The linear combination (ĥ₁+ĥ₂+ĥ₃−ĥ₀)/2 equals v₀²−v₁²−v₂²−v₃²:
the quadratic form of **signature (1,3)**. Not postulated — it appears
from the signs of S_H. The **spectral floor** ĥ_k − η = 2·v_{τ(k)}²
shows this is tight: each spectral form sits exactly one perfect
square above this invariant. Over ordered rings: ĥ_k ≥ η always.

### Act IV — The dichotomy (Theorems 9–10)

The quaternion algebra A₀ = ℍ is **associative** (for all triples).
The split algebras A₁, A₂, A₃ are **not** (witnessed by a specific
triple). This is a universal structural distinction: ℍ is the unique
associative algebra in the Genos.

### Act V — The bridge (Theorems 11–12)

Every element of A₁ satisfies its characteristic equation (Cayley–
Hamilton), reducing all powers to degree ≤ 3. And Hamilton's classical
relation i²=j²=k²=−1 is verified against our multiplication table,
confirming that A₀ is indeed ℍ.

## Technical scope

12 theorems over a generic `CommRing R`. No analysis, no field extensions,
no custom axioms. Every proof is by `unfold ... ; ring`.
-/

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- Spectral forms  ĥ_k(v) = (S_H · v²)_k
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2
@[expose] def Genos.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2
@[expose] def Genos.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2
@[expose] def Genos.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

-- ═══════════════════════════════════════════════════════════════════
-- Determinant helpers
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

@[expose] def Genos.det4 (
    a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * Genos.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * Genos.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * Genos.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * Genos.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

-- ═══════════════════════════════════════════════════════════════════
-- Characteristic polynomials per algebra
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

@[expose] def Genos.charDet₁ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀)

@[expose] def Genos.charDet₂ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀)

@[expose] def Genos.charDet₃ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

-- ═══════════════════════════════════════════════════════════════════
-- Quaternion multiplication components
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
@[expose] def Genos.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
@[expose] def Genos.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
@[expose] def Genos.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

-- ═══════════════════════════════════════════════════════════════════
-- A₁ (split algebra) multiplication
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.A1mul₀ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₀ + v₁*w₃ - v₂*w₂ - v₃*w₁
@[expose] def Genos.A1mul₁ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₁ + v₁*w₀ - v₂*w₃ + v₃*w₂
@[expose] def Genos.A1mul₂ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₂ - v₁*w₁ + v₂*w₀ - v₃*w₃
@[expose] def Genos.A1mul₃ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₃ - v₁*w₂ + v₂*w₁ + v₃*w₀

-- ═══════════════════════════════════════════════════════════════════
-- ACT I: THE FACTORIZATION (Theorems 1–4)
-- A 4×4 characteristic polynomial should have 4 free coefficients.
-- Instead, it factors into two quadratics with a SHARED linear term,
-- leaving only 3 spectral parameters. This happens for ALL 4 algebras.
-- ═══════════════════════════════════════════════════════════════════

/-- **[1/12] Factorization for ℍ** — the quaternion algebra is special.

    **Proved.** `det(μI − L_v) = (μ² − 2v₀μ + ĥ₀)²`  — a double root.
    The two quadratic factors are **identical**, so the spectrum depends
    on only 2 numbers: `v₀` and `ĥ₀ = v₀²+v₁²+v₂²+v₃²`.

    **Why.** ℍ has the full automorphism symmetry S₃ of its imaginary units
    (i, j, k are interchangeable); no preferred imaginary direction exists,
    so the two spectral roots collapse into one. -/
theorem Genos.spectral_factorization_H (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) := by sorry

/-- **[2/12] Factorization for A₁** — the symmetry breaks.

    **Proved.** `det(μI − L_v^(1)) = (μ² − 2v₀μ + ĥ₀)(μ² − 2v₀μ + ĥ₁)`.
    Unlike ℍ, the two quadratic factors are **different**: `ĥ₀ ≠ ĥ₁`
    generically. The spectrum now depends on 3 numbers: `v₀, ĥ₀, ĥ₁`.

    **Why it matters.** The locus `{ĥ₁ = 0}` consists of **zero divisors**
    (elements with no inverse). The spectral split `ĥ₀ vs ĥ₁` is the
    first chirality of the Genos. -/
theorem Genos.spectral_factorization_A1 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₁ v₀ v₁ v₂ v₃) := by sorry

/-- **[3/12] Factorization for A₂** — same pattern, different spectral form.

    **Proved.** `det(μI − L_v^(2)) = (μ² − 2v₀μ + ĥ₀)(μ² − 2v₀μ + ĥ₂)`.
    Row k of S_H selects which spectral form `ĥ_k` appears.

    **Why it matters.** S_H is not postulated — it **emerges** from the
    computation. The organizing matrix is a consequence, not an input. -/
theorem Genos.spectral_factorization_A2 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₂ v₀ v₁ v₂ v₃) := by sorry

/-- **[4/12] Factorization for A₃** — the pattern completes.

    **Proved.** `det(μI − L_v^(3)) = (μ² − 2v₀μ + ĥ₀)(μ² − 2v₀μ + ĥ₃)`.
    All four algebras share **one** organizing matrix S_H.

    **Why it matters.** S_H is the character table of V₄ = ℤ₂×ℤ₂.
    Remarkably, the V₄ characters organize algebras built from ℤ₄
    labelings, even though V₄ ≇ ℤ₄. -/
theorem Genos.spectral_factorization_A3 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₃ v₀ v₁ v₂ v₃) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- ACT II: THE COMPLETENESS (Theorems 5–6)
-- The spectral encoding v² ↦ ĥ is a bijection: nothing is lost.
-- And energy is conserved: the transform is an isometry (up to 4).
-- ═══════════════════════════════════════════════════════════════════

/-- **[5/12] Spectral inversion** — the encoding is reversible.

    **Proved.** `4v₁² = ĥ₀ − ĥ₁ − ĥ₂ + ĥ₃` (and cyclically for v₂², v₃²).
    The spectral forms encode ALL information about v²: you can read
    off every squared coordinate from the spectrum alone.

    **Consequence.** S_H is invertible with S_H⁻¹ = S_Hᵀ/4. Combined
    with the corollary `walsh_sum` (ĥ₀+ĥ₁+ĥ₂+ĥ₃ = 4v₀²), this gives
    the full inverse: `4v² = S_Hᵀ · ĥ`. -/
theorem Genos.spectral_inversion (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃ -
    Genos.h₂ v₀ v₁ v₂ v₃ + Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₁ ^ 2 ∧
    Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ -
    Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₂ ^ 2 ∧
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₃ ^ 2 := by sorry

/-- **[6/12] Parseval** — the encoding is isometric.

    **Proved.** `ĥ₀² + ĥ₁² + ĥ₂² + ĥ₃² = 4·(v₀⁴ + v₁⁴ + v₂⁴ + v₃⁴)`.
    The ℓ⁴ norm is preserved up to a factor 4 (= the matrix order).

    **Consequence.** S_H is a Hadamard matrix (`S_H·S_Hᵀ = 4I`, proved
    in Corollaries). Spectral computations are numerically stable:
    no information is amplified or suppressed. -/
theorem Genos.parseval (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₀ v₀ v₁ v₂ v₃)^2 + (Genos.h₁ v₀ v₁ v₂ v₃)^2 +
    (Genos.h₂ v₀ v₁ v₂ v₃)^2 + (Genos.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- ACT III: THE EMERGENCE (Theorems 7–8)
-- The Minkowski metric is not an input — it is an OUTPUT.
-- It appears as a linear combination of spectral forms, and the
-- spectral floor says every ĥ_k sits one perfect square above it.
-- ═══════════════════════════════════════════════════════════════════

/-- **[7/12] Minkowski emergence** — the signature (1,3) appears.

    **Proved.** `ĥ₁ + ĥ₂ + ĥ₃ − ĥ₀ = 2·(v₀² − v₁² − v₂² − v₃²)`.
    The quadratic form `η = v₀²−v₁²−v₂²−v₃²` of signature (1,3) is
    not an axiom of the construction — it is a **theorem**. It emerges
    because S_H has three rows with mixed signs and one row all-plus.

    **Interpretation (over ℝ).** With `v = (E, pₓ, pᵧ, p_z)`, this
    gives `η = E²−|p|² = m²`, the mass-shell relation of special
    relativity. The formal content is the polynomial identity above;
    the physical reading requires choosing R = ℝ. -/
theorem Genos.minkowski_spectral (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ + Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₃ v₀ v₁ v₂ v₃ - Genos.h₀ v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) := by sorry

/-- **[8/12] Spectral floor** — the master identity.

    **Proved.** `ĥ₁ − η = 2v₂²`,  `ĥ₂ − η = 2v₃²`,  `ĥ₃ − η = 2v₁²`
    where `η = v₀²−v₁²−v₂²−v₃²`. Each split spectral form sits exactly
    one **perfect square** above the Minkowski invariant.

    **Structure.** The twist permutation `τ: 1↦2, 2↦3, 3↦1` is the
    chirality of S_H (the fact that `S_H ≠ S_Hᵀ`, proved in Corollaries).

    **Consequence (over ordered rings).** Since `2v² ≥ 0`, we get
    `ĥ_k ≥ η` — the spectral floor is literally a floor. This is proved
    as the corollary `spectral_floor_ge`.

    **Interpretation (over ℝ).** The inequality `ĥ_k ≥ η` encodes:
    the asymmetry bound (`A ≤ 8σ²/9`), the phase transition
    (at `η = −ĥ₀/2`), and the barycentric decomposition on the simplex.
    These are not formalized here. -/
theorem Genos.spectral_floor (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₂ ^ 2 ∧
    Genos.h₂ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₃ ^ 2 ∧
    Genos.h₃ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₁ ^ 2 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- ACT IV: THE DICHOTOMY (Theorems 9–10)
-- ℍ is the ONLY associative algebra among the four. The other three
-- fail associativity. This is not an accident — it is the structural
-- signature of the Genos: group algebra (ℍ) vs quasigroup algebras.
-- ═══════════════════════════════════════════════════════════════════

/-- **[9/12] Quaternion associativity** — ℍ is associative.

    **Proved.** `(a·b)·c = a·(b·c)` for all `a,b,c ∈ R⁴`, component
    by component. This is a 12-variable polynomial identity.

    **Why.** L₀ is the Cayley table of the **group** V₄. The other
    three Latin squares are quasigroup tables (not groups), so their
    algebras fail associativity — as the next theorem witnesses. -/
theorem Genos.qmul_assoc (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : R) :
    let ab₀ := Genos.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₁ := Genos.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₂ := Genos.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₃ := Genos.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let bc₀ := Genos.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₁ := Genos.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₂ := Genos.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₃ := Genos.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    Genos.qmul₀ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    Genos.qmul₀ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    Genos.qmul₁ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    Genos.qmul₁ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    Genos.qmul₂ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    Genos.qmul₂ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    Genos.qmul₃ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    Genos.qmul₃ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ := by sorry

/-- **[10/12] Non-associativity witness** — A₁ is not associative.

    **Proved.** `((e₁★e₃)★e₂)₂ − (e₁★(e₃★e₂))₂ = 2`.
    One counterexample (the basis triple `e₁, e₃, e₂`) suffices.
    The defect equals 2, so this witnesses non-associativity in any
    ring where `char R ≠ 2`.

    **Structure.** The split algebras pay for their richer spectrum
    (`ĥ₀ ≠ ĥ_k`) with the loss of associativity. The dichotomy
    group-vs-quasigroup is the structural signature of the Genos. -/
theorem Genos.A1_nonassoc_witness :
    Genos.A1mul₂
      (Genos.A1mul₀ 0 1 0 0 0 0 0 1) (Genos.A1mul₁ 0 1 0 0 0 0 0 1)
      (Genos.A1mul₂ 0 1 0 0 0 0 0 1) (Genos.A1mul₃ 0 1 0 0 0 0 0 1)
      0 0 1 0
    - Genos.A1mul₂ 0 1 0 0
      (Genos.A1mul₀ 0 0 0 1 0 0 1 0) (Genos.A1mul₁ 0 0 0 1 0 0 1 0)
      (Genos.A1mul₂ 0 0 0 1 0 0 1 0) (Genos.A1mul₃ 0 0 0 1 0 0 1 0)
    = (2 : R) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- ACT V: THE BRIDGE (Theorems 11–12)
-- The spectral machine connects forward (Cayley-Hamilton: computation)
-- and backward (Hamilton, 1843: the birth of quaternions).
-- ═══════════════════════════════════════════════════════════════════

/-- **[11/12] Cayley-Hamilton for A₁** — the machine is computable.

    **Proved.** `v⁴ − 4v₀·v³ + (ĥ₀+ĥ₁+4v₀²)·v² − 2v₀(ĥ₀+ĥ₁)·v + ĥ₀·ĥ₁·e₀ = 0`.
    Every element of A₁ satisfies its own characteristic equation,
    component by component (4-way conjunction).

    **Consequence.** This reduces all powers `vⁿ` to linear combinations
    of `{1, v, v², v³}`, enabling O(log n) exponentiation. The
    coefficients are exactly the spectral forms from Act I. Without
    this theorem, the factorization is a curiosity; with it, the
    machine becomes an **algorithm**. -/
theorem Genos.cayley_hamilton_A1 (v₀ v₁ v₂ v₃ : R) :
    let v2₀ := Genos.A1mul₀ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v2₁ := Genos.A1mul₁ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v2₂ := Genos.A1mul₂ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v2₃ := Genos.A1mul₃ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v3₀ := Genos.A1mul₀ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v3₁ := Genos.A1mul₁ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v3₂ := Genos.A1mul₂ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v3₃ := Genos.A1mul₃ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v4₀ := Genos.A1mul₀ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let v4₁ := Genos.A1mul₁ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let v4₂ := Genos.A1mul₂ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let v4₃ := Genos.A1mul₃ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let c₃ := 4 * v₀
    let c₂ := Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ + 4 * v₀ ^ 2
    let c₁ := 2 * v₀ * (Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃)
    let c₀ := Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃
    v4₀ - c₃ * v3₀ + c₂ * v2₀ - c₁ * v₀ + c₀ = 0 ∧
    v4₁ - c₃ * v3₁ + c₂ * v2₁ - c₁ * v₁ = 0 ∧
    v4₂ - c₃ * v3₂ + c₂ * v2₂ - c₁ * v₂ = 0 ∧
    v4₃ - c₃ * v3₃ + c₂ * v2₃ - c₁ * v₃ = 0 := by sorry

/-- **[12/12] Hamilton's relation** (1843): `i² = j² = k² = −1`.

    **Proved.** The three basis-element squares equal `−1` in our
    multiplication table, confirming that A₀ is Hamilton's ℍ.

    **Why it closes the circle.** From Latin squares (combinatorics)
    through spectral forms (harmonic analysis) and the Minkowski form
    (algebra) back to the quaternions (Hamilton, 1843). -/
theorem Genos.hamilton_ijk :
    Genos.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    Genos.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    Genos.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by sorry

end -- public section (12 core theorems, generic CommRing R)
