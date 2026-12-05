module

/-
Challenge.lean — theorem STATEMENTS with sorry placeholders.
Solution.lean — all proofs (0 sorry). This is the Palomar convention.

Both files define all constants inline (self-contained).
-/

public import Mathlib.Tactic.Ring

public section

-- ═══════════════════════════════════════════════════════════════════
-- DEFINITIONS  —  Chapter 1 (over ℤ and Fin 4)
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

/-!
# Spectral Algebra of Latin-Square Algebras over GF(4)

**One datum.  Three chapters.  Seven theorems.  Twelve lemmas.**

The Walsh–Hadamard transform on V₄ = Z₂ × Z₂ applied to quadratic forms
yields a *spectral decomposition* of four composition algebras of dimension 4.
Every identity proved here — from Parseval to Euler's four-square theorem —
is a consequence of a single 4×4 sign matrix S_H.

**Chapter 1 — The sign matrix** (finite combinatorics, over ℤ).
  T1 row_orthogonality, T2 column_group, T3 chirality.
  L1 col_orthogonality, L2 levi_civita, L3 det_SH.

**Chapter 2 — Spectral algebra** (polynomial algebra, over any CommRing R).
  T4 spectral_factorization, T5 euler_four_square, T6 quaternion_associativity.
  L4–L10.

**Chapter 3 — The vacuum quintic** (polynomial arithmetic).
  T7 vacuum_factorization, L11 quintic_P0, L12 quintic_not_democratic.
-/

-- ═══════════════════════════════════════════════════════════════════
-- DEFINITIONS  —  Chapters 2–3 (over any CommRing R)
-- ═══════════════════════════════════════════════════════════════════

variable {R : Type*} [CommRing R]

def G.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2
def G.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2
def G.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2
def G.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

def G.det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

def G.det4 (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * G.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * G.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * G.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * G.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

def G.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)
def G.charDet₁ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀)
def G.charDet₂ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀)
def G.charDet₃ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

def G.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
def G.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
def G.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
def G.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

def G.A1mul₀ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₀*w₀ + v₃*w₁ - v₂*w₂ - v₁*w₃
def G.A1mul₁ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₁*w₀ + v₀*w₁ - v₃*w₂ + v₂*w₃
def G.A1mul₂ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₂*w₀ - v₁*w₁ + v₀*w₂ - v₃*w₃
def G.A1mul₃ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₃*w₀ - v₂*w₁ + v₁*w₂ + v₀*w₃

/-- Vacuum quintic: P(u) = 27u⁵ − 133u⁴ + 206u³ − 106u² + 39u − 1. -/
def G.P (u : R) : R := 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1

-- ═══════════════════════════════════════════════════════════════════
--   CHAPTER 1 : THE SIGN MATRIX — sorry
-- ═══════════════════════════════════════════════════════════════════

theorem G.row_orthogonality (k l : Fin 4) :
    G.S k 0 * G.S l 0 + G.S k 1 * G.S l 1 +
    G.S k 2 * G.S l 2 + G.S k 3 * G.S l 3 =
    if k = l then 4 else 0 := by sorry

lemma G.col_orthogonality (i j : Fin 4) :
    G.S 0 i * G.S 0 j + G.S 1 i * G.S 1 j +
    G.S 2 i * G.S 2 j + G.S 3 i * G.S 3 j =
    if i = j then 4 else 0 := by sorry

theorem G.column_group :
    ∀ (l i j : Fin 4), G.S l i * G.S l j = G.S l (G.V4 i j) := by sorry

theorem G.chirality : G.S 1 2 ≠ G.S 2 1 := by sorry

lemma G.levi_civita :
    G.twoA 1 2 = 2 ∧ G.twoA 2 3 = 2 ∧ G.twoA 3 1 = 2 := by sorry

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
--   CHAPTER 2 : SPECTRAL ALGEBRA — sorry
-- ═══════════════════════════════════════════════════════════════════

theorem G.spectral_factorization (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) ∧
    G.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₁ v₀ v₁ v₂ v₃) ∧
    G.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₂ v₀ v₁ v₂ v₃) ∧
    G.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₃ v₀ v₁ v₂ v₃) := by sorry

lemma G.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    G.h₀ v₀ v₁ v₂ v₃ + G.h₁ v₀ v₁ v₂ v₃ +
    G.h₂ v₀ v₁ v₂ v₃ + G.h₃ v₀ v₁ v₂ v₃ = 4 * v₀ ^ 2 := by sorry

lemma G.signature (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ + G.h₂ v₀ v₁ v₂ v₃ +
    G.h₃ v₀ v₁ v₂ v₃ - G.h₀ v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) := by sorry

lemma G.parseval (v₀ v₁ v₂ v₃ : R) :
    (G.h₀ v₀ v₁ v₂ v₃)^2 + (G.h₁ v₀ v₁ v₂ v₃)^2 +
    (G.h₂ v₀ v₁ v₂ v₃)^2 + (G.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by sorry

lemma G.column_sum (j : Fin 4) :
    G.S 0 j + G.S 1 j + G.S 2 j + G.S 3 j =
    if j = 0 then 4 else 0 := by sorry

lemma G.decomposition (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₂ ^ 2 ∧
    G.h₂ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₃ ^ 2 ∧
    G.h₃ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₁ ^ 2 := by sorry

theorem G.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (G.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by sorry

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

lemma G.nonassoc_witness :
    G.A1mul₂ 0 1 0 0
      (G.A1mul₀ 0 0 0 1 0 0 1 0) (G.A1mul₁ 0 0 0 1 0 0 1 0)
      (G.A1mul₂ 0 0 0 1 0 0 1 0) (G.A1mul₃ 0 0 0 1 0 0 1 0)
    - G.A1mul₂
      (G.A1mul₀ 0 1 0 0 0 0 0 1) (G.A1mul₁ 0 1 0 0 0 0 0 1)
      (G.A1mul₂ 0 1 0 0 0 0 0 1) (G.A1mul₃ 0 1 0 0 0 0 0 1)
      0 0 1 0
    = (2 : R) := by sorry

lemma G.hamilton_ijk :
    G.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by sorry

-- ═══════════════════════════════════════════════════════════════════
--   CHAPTER 3 : THE VACUUM QUINTIC — sorry
-- ═══════════════════════════════════════════════════════════════════

theorem G.vacuum_factorization (u : R) :
    2 * (u - 1) * (3 * u - 1) ^ 2 * G.P u =
    486 * u^8 - 3204 * u^7 + 8076 * u^6 - 10004 * u^5
    + 7032 * u^4 - 3084 * u^3 + 788 * u^2 - 92 * u + 2 := by sorry

lemma G.quintic_P0 : G.P (0 : ℤ) = -1 := by sorry

lemma G.quintic_not_democratic :
    27 * (1 : ℤ)^5 - 133 * (1 : ℤ)^4 * 3 + 206 * (1 : ℤ)^3 * 9
    - 106 * (1 : ℤ)^2 * 27 + 39 * (1 : ℤ) * 81 - 243 = 1536 := by sorry

end
