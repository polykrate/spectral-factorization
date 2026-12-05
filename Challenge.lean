module

/-
Challenge.lean — theorem STATEMENTS with sorry placeholders.
Solution.lean — all proofs (0 sorry). This is the Palomar convention.
All definitions are duplicated verbatim in both files so the
Palomar comparator sees identical exported constants.
-/

public import Mathlib.Tactic.Ring

public section

/-!
# Spectral Algebra of Latin-Square Algebras over GF(4)

**One datum.  Three chapters.  Seven theorems.  Twelve lemmas.**

## Subject

The Walsh–Hadamard transform on V₄ = Z₂ × Z₂ applied to quadratic forms
yields a *spectral decomposition* of four composition algebras of dimension 4.
Every identity proved here — from Parseval to Euler's four-square theorem —
is a consequence of a single 4×4 sign matrix S_H.

## The datum

The 4×4 sign matrix S_H is the **character table of V₄ = Z₂ × Z₂**.
Combined with the 4 reduced Latin squares of order 4 (McKay–Meynert–Myrvold,
2007), it defines four 4-dimensional algebras over any commutative ring.

                ┌                    ┐
                │ +1  +1  +1  +1 │
        S_H  =  │ +1  −1  +1  −1 │
                │ +1  −1  −1  +1 │
                │ +1  +1  −1  −1 │
                └                    ┘

**Key property:** S_H is NOT symmetric (S_H[1,2] ≠ S_H[2,1]).

The **spectral forms** ĥ_k(v) = Σ_j S_H[k,j]·v_j² are the Walsh–Hadamard
transform of the quadratic distribution (v₀², v₁², v₂², v₃²).

## The three chapters

**Chapter 1 — The sign matrix** (finite combinatorics, over ℤ).
  T1 row_orthogonality, T2 column_group, T3 chirality.
  L1 col_orthogonality, L2 levi_civita, L3 det_SH.

**Chapter 2 — Spectral algebra** (polynomial algebra, over any CommRing R).
  T4 spectral_factorization, T5 euler_four_square, T6 quaternion_associativity.
  L4 walsh_sum, L5 signature, L6 parseval, L7 column_sum,
  L8 decomposition, L9 nonassoc_witness, L10 hamilton_ijk.

**Chapter 3 — The vacuum quintic** (polynomial arithmetic).
  T7 vacuum_factorization.
  L11 quintic_P0, L12 quintic_not_democratic.

## Proof strategies (see Solution.lean)

- Chapter 1: `fin_cases` + `decide` (enumerate the 16 or 64 entries).
- Chapter 2: `unfold ... ; ring` (polynomial identities over CommRing R).
- Chapter 3: `unfold ... ; ring` or `norm_num`.
-/


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 1 definitions (over ℤ and Fin 4)
-- ═══════════════════════════════════════════════════════════════════

/-- Hadamard sign matrix S_H — the character table of V₄ = Z₂ × Z₂. -/
def G.S : Fin 4 → Fin 4 → ℤ
  | 0, 0 =>  1 | 0, 1 =>  1 | 0, 2 =>  1 | 0, 3 =>  1
  | 1, 0 =>  1 | 1, 1 => -1 | 1, 2 =>  1 | 1, 3 => -1
  | 2, 0 =>  1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 =>  1
  | 3, 0 =>  1 | 3, 1 =>  1 | 3, 2 => -1 | 3, 3 => -1

/-- Antisymmetric part doubled: 2A[i,j] = S[i,j] − S[j,i]. -/
def G.twoA (i j : Fin 4) : ℤ := G.S i j - G.S j i

/-- V₄ = Z₂² addition table (Cayley table of the Klein four-group). -/
def G.V4 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 2 definitions (over any CommRing R)
-- ═══════════════════════════════════════════════════════════════════

variable {R : Type*} [CommRing R]

/-- Spectral form ĥ₀(v) = v₀²+v₁²+v₂²+v₃² (the norm). -/
def G.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2
/-- Spectral form ĥ₁(v) = v₀²−v₁²+v₂²−v₃². -/
def G.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2
/-- Spectral form ĥ₂(v) = v₀²−v₁²−v₂²+v₃². -/
def G.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2
/-- Spectral form ĥ₃(v) = v₀²+v₁²−v₂²−v₃². -/
def G.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

/-- 3×3 determinant (Sarrus expansion). -/
def G.det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

/-- 4×4 determinant (cofactor expansion along row 0). -/
def G.det4 (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * G.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * G.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * G.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * G.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

/-- Characteristic polynomial of algebra A₀ = ℍ. -/
def G.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

/-- Characteristic polynomial of algebra A₁ (split). -/
def G.charDet₁ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀)

/-- Characteristic polynomial of algebra A₂ (split). -/
def G.charDet₂ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀)

/-- Characteristic polynomial of algebra A₃ (split). -/
def G.charDet₃ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

/-- Quaternion product component 0 (algebra A₀ = ℍ). -/
def G.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
/-- Quaternion product component 1. -/
def G.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
/-- Quaternion product component 2. -/
def G.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
/-- Quaternion product component 3. -/
def G.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

/-- A₁ product component 0 (consistent with charDet₁). -/
def G.A1mul₀ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₀ + v₃*w₁ - v₂*w₂ - v₁*w₃
/-- A₁ product component 1. -/
def G.A1mul₁ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₁*w₀ + v₀*w₁ - v₃*w₂ + v₂*w₃
/-- A₁ product component 2. -/
def G.A1mul₂ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₂*w₀ - v₁*w₁ + v₀*w₂ - v₃*w₃
/-- A₁ product component 3. -/
def G.A1mul₃ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₃*w₀ - v₂*w₁ + v₁*w₂ + v₀*w₃


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 3 definitions
-- ═══════════════════════════════════════════════════════════════════

/-- Vacuum quintic: P(u) = 27u⁵ − 133u⁴ + 206u³ − 106u² + 39u − 1. -/
def G.P (u : R) : R := 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1


-- ═══════════════════════════════════════════════════════════════════
--
--   CHAPTER 1 : THE SIGN MATRIX
--
--   Combinatorics on 16 integers.  Everything is decidable.
--
-- ═══════════════════════════════════════════════════════════════════

-- ─── T1. Row orthogonality ──────────────────────────────────────

/-- **Theorem 1 [T1]. Row orthogonality** — S_H is a Hadamard matrix.

    S_H · S_Hᵀ = 4·I₄.  The rows of S_H are pairwise orthogonal
    with squared norm 4 — the defining property of a 4×4 Hadamard matrix. -/
theorem G.row_orthogonality (k l : Fin 4) :
    G.S k 0 * G.S l 0 + G.S k 1 * G.S l 1 +
    G.S k 2 * G.S l 2 + G.S k 3 * G.S l 3 =
    if k = l then 4 else 0 := by sorry

/-- **[L1]. Column orthogonality** — S_Hᵀ · S_H = 4·I₄. -/
lemma G.col_orthogonality (i j : Fin 4) :
    G.S 0 i * G.S 0 j + G.S 1 i * G.S 1 j +
    G.S 2 i * G.S 2 j + G.S 3 i * G.S 3 j =
    if i = j then 4 else 0 := by sorry

-- ─── T2. Column group ───────────────────────────────────────────

/-- **Theorem 2 [T2]. Column group.**

    Under componentwise (Hadamard) multiplication, the columns of S_H
    form a group isomorphic to V₄ = Z₂ × Z₂.  The group structure
    is **intrinsic** to the matrix — it is not imposed. -/
theorem G.column_group :
    ∀ (l i j : Fin 4), G.S l i * G.S l j = G.S l (G.V4 i j) := by sorry

-- ─── T3. Chirality ──────────────────────────────────────────────

/-- **Theorem 3 [T3]. Chirality.**

    S_H is NOT symmetric: S_H[1,2] = +1 ≠ −1 = S_H[2,1].
    This asymmetry has combinatorial content — its restriction
    to {1,2,3} recovers the Levi-Civita tensor (see L2). -/
theorem G.chirality : G.S 1 2 ≠ G.S 2 1 := by sorry

/-- **[L2]. Levi-Civita** — the antisymmetric part of S_H|_{1,2,3} is 2·ε. -/
lemma G.levi_civita :
    G.twoA 1 2 = 2 ∧ G.twoA 2 3 = 2 ∧ G.twoA 3 1 = 2 := by sorry

/-- **[L3]. det(S_H) = −16.** Negative because S_H is not symmetric. -/
lemma G.det_SH :
    G.S 0 0 * (G.S 1 1 * (G.S 2 2 * G.S 3 3 - G.S 2 3 * G.S 3 2) -
               G.S 1 2 * (G.S 2 1 * G.S 3 3 - G.S 2 3 * G.S 3 1) +
               G.S 1 3 * (G.S 2 1 * G.S 3 2 - G.S 2 2 * G.S 3 1)) -
    G.S 0 1 * (G.S 1 0 * (G.S 2 2 * G.S 3 3 - G.S 2 3 * G.S 3 2) -
               G.S 1 2 * (G.S 2 0 * G.S 3 3 - G.S 2 3 * G.S 3 0) +
               G.S 1 3 * (G.S 2 0 * G.S 3 2 - G.S 2 2 * G.S 3 0)) +
    G.S 0 2 * (G.S 1 0 * (G.S 2 1 * G.S 3 3 - G.S 2 3 * G.S 3 1) -
               G.S 1 1 * (G.S 2 0 * G.S 3 3 - G.S 2 3 * G.S 3 0) +
               G.S 1 3 * (G.S 2 0 * G.S 3 1 - G.S 2 1 * G.S 3 0)) -
    G.S 0 3 * (G.S 1 0 * (G.S 2 1 * G.S 3 2 - G.S 2 2 * G.S 3 1) -
               G.S 1 1 * (G.S 2 0 * G.S 3 2 - G.S 2 2 * G.S 3 0) +
               G.S 1 2 * (G.S 2 0 * G.S 3 1 - G.S 2 1 * G.S 3 0))
    = -16 := by sorry


-- ═══════════════════════════════════════════════════════════════════
--
--   CHAPTER 2 : SPECTRAL ALGEBRA
--
--   Polynomial identities over any commutative ring R.
--
-- ═══════════════════════════════════════════════════════════════════

-- ─── T4. Spectral factorization ─────────────────────────────────

/-- **Theorem 4 [T4]. Spectral factorization.**

    For each algebra A_k (k = 0,1,2,3), the characteristic polynomial
    of the left-multiplication matrix factors as:

      det(μI − L_v^(k)) = (μ² − 2v₀μ + ĥ₀) · (μ² − 2v₀μ + ĥ_k)

    For k = 0 (quaternions), the two factors are identical.
    For k = 1,2,3 (split algebras), they differ — the spectral split
    `ĥ₀ vs ĥ_k` is the organizing structure of the Genos. -/
theorem G.spectral_factorization (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) ∧
    G.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₁ v₀ v₁ v₂ v₃) ∧
    G.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₂ v₀ v₁ v₂ v₃) ∧
    G.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₃ v₀ v₁ v₂ v₃)
    := by sorry

/-- **[L4]. Walsh sum** — ĥ₀+ĥ₁+ĥ₂+ĥ₃ = 4v₀².
    The all-plus row of S_H dominates the sum. -/
lemma G.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    G.h₀ v₀ v₁ v₂ v₃ + G.h₁ v₀ v₁ v₂ v₃ +
    G.h₂ v₀ v₁ v₂ v₃ + G.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 2 := by sorry

/-- **[L5]. Signature** — ĥ₁+ĥ₂+ĥ₃−ĥ₀ = 2(v₀²−v₁²−v₂²−v₃²).
    A quadratic form of signature (1,3) emerges from S_H. -/
lemma G.signature (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ + G.h₂ v₀ v₁ v₂ v₃ +
    G.h₃ v₀ v₁ v₂ v₃ - G.h₀ v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) := by sorry

/-- **[L6]. Parseval** — Σ ĥ_k² = 4·Σ v_j⁴.  The spectral encoding
    is isometric (preserves the ℓ⁴ norm up to factor 4). -/
lemma G.parseval (v₀ v₁ v₂ v₃ : R) :
    (G.h₀ v₀ v₁ v₂ v₃)^2 + (G.h₁ v₀ v₁ v₂ v₃)^2 +
    (G.h₂ v₀ v₁ v₂ v₃)^2 + (G.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by sorry

/-- **[L7]. Column sum** — column j=0 sums to 4; columns j≥1 sum to 0. -/
lemma G.column_sum (j : Fin 4) :
    G.S 0 j + G.S 1 j + G.S 2 j + G.S 3 j =
    if j = 0 then 4 else 0 := by sorry

/-- **[L8]. Decomposition** — ĥ_k − η = 2v_{τ(k)}² where τ: 1→2, 2→3, 3→1.
    Each spectral form sits one perfect square above the
    signature invariant η = v₀²−v₁²−v₂²−v₃². -/
lemma G.decomposition (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₂ ^ 2 ∧
    G.h₂ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₃ ^ 2 ∧
    G.h₃ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₁ ^ 2 := by sorry

-- ─── T5. Euler's four-square identity ───────────────────────────

/-- **Theorem 5 [T5]. Euler's four-square identity** (1748).

    The quaternion norm is multiplicative: ‖u·w‖² = ‖u‖²·‖w‖².
    This is a 16-term polynomial identity, a consequence of the
    spectral factorization for A₀ = ℍ. -/
theorem G.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (G.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) *
    (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by sorry

-- ─── T6. Quaternion associativity ───────────────────────────────

/-- **Theorem 6 [T6]. Quaternion associativity.**

    A₀ (built from L₀, the Cayley table of V₄) is associative:
    (a·b)·c = a·(b·c) for all a,b,c ∈ R⁴.  This is a 12-variable
    polynomial identity identifying A₀ with ℍ. -/
theorem G.quaternion_associativity (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : R) :
    let ab₀ := G.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₁ := G.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₂ := G.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₃ := G.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let bc₀ := G.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₁ := G.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₂ := G.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₃ := G.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    G.qmul₀ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₀ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    G.qmul₁ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₁ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    G.qmul₂ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₂ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    G.qmul₃ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₃ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ := by sorry

/-- **[L9]. Non-associativity witness** — A₁ is NOT associative.

    (e₁★(e₃★e₂))₂ − ((e₁★e₃)★e₂)₂ = 2.
    One counterexample suffices. The defect 2 witnesses
    non-associativity in any ring with char R ≠ 2. -/
lemma G.nonassoc_witness :
    G.A1mul₂ 0 1 0 0
      (G.A1mul₀ 0 0 0 1 0 0 1 0) (G.A1mul₁ 0 0 0 1 0 0 1 0)
      (G.A1mul₂ 0 0 0 1 0 0 1 0) (G.A1mul₃ 0 0 0 1 0 0 1 0)
    - G.A1mul₂
      (G.A1mul₀ 0 1 0 0 0 0 0 1) (G.A1mul₁ 0 1 0 0 0 0 0 1)
      (G.A1mul₂ 0 1 0 0 0 0 0 1) (G.A1mul₃ 0 1 0 0 0 0 0 1)
      0 0 1 0
    = (2 : R) := by sorry

/-- **[L10]. Hamilton's relation** (1843): i²=j²=k²=−1 in A₀. -/
lemma G.hamilton_ijk :
    G.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by sorry


-- ═══════════════════════════════════════════════════════════════════
--
--   CHAPTER 3 : THE VACUUM QUINTIC
--
--   Polynomial arithmetic.
--
-- ═══════════════════════════════════════════════════════════════════

-- ─── T7. Vacuum factorization ───────────────────────────────────

/-- **Theorem 7 [T7]. Vacuum factorization.**

    On the symmetric locus (b = c = √((1−a²)/2)), the stationarity
    equation of the spectral action factors as:
      2(u−1)(3u−1)²·P(u) = [degree-8 polynomial in u]
    where u = a² and P is the irreducible quintic. -/
theorem G.vacuum_factorization (u : R) :
    2 * (u - 1) * (3 * u - 1) ^ 2 * G.P u =
    486 * u^8 - 3204 * u^7 + 8076 * u^6 - 10004 * u^5
    + 7032 * u^4 - 3084 * u^3 + 788 * u^2 - 92 * u + 2 := by sorry

/-- **[L11]. P(0) = −1.** The product of the five roots is 1/27. -/
lemma G.quintic_P0 : G.P (0 : ℤ) = -1 := by sorry

/-- **[L12]. 3⁵·P(1/3) = 1536 ≠ 0.** The democratic point u=1/3
    (equal squared components) is NOT a vacuum — the quintic
    breaks this symmetry. -/
lemma G.quintic_not_democratic :
    27 * (1 : ℤ)^5 - 133 * (1 : ℤ)^4 * 3 + 206 * (1 : ℤ)^3 * 9
    - 106 * (1 : ℤ)^2 * 27 + 39 * (1 : ℤ) * 81 - 243 = 1536 := by sorry

end -- close public section (7 theorems + 12 lemmas)
