module

/-
Solution.lean — all proofs (0 sorry).
Every sorry from Challenge.lean is discharged here.
All definitions are duplicated verbatim from Challenge.lean.
-/

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

public section

/-!
# Spectral Algebra of Latin-Square Algebras over GF(4) — Solutions

**7 theorems + 12 lemmas.  0 sorry.**

Proof strategies:
- Chapter 1 (ℤ, Fin 4): `fin_cases` + `decide`.
- Chapter 2 (CommRing R): `unfold ... ; ring`.
- Chapter 3 (ℤ / CommRing R): `unfold ... ; ring` / `norm_num`.
-/


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 1 definitions (identical to Challenge.lean)
-- ═══════════════════════════════════════════════════════════════════

def G.S : Fin 4 → Fin 4 → ℤ
  | 0, 0 =>  1 | 0, 1 =>  1 | 0, 2 =>  1 | 0, 3 =>  1
  | 1, 0 =>  1 | 1, 1 => -1 | 1, 2 =>  1 | 1, 3 => -1
  | 2, 0 =>  1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 =>  1
  | 3, 0 =>  1 | 3, 1 =>  1 | 3, 2 => -1 | 3, 3 => -1

def G.twoA (i j : Fin 4) : ℤ := G.S i j - G.S j i

def G.V4 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 2 definitions (identical to Challenge.lean)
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

def G.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
def G.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
def G.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
def G.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

def G.A1mul₀ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₀ + v₃*w₁ - v₂*w₂ - v₁*w₃
def G.A1mul₁ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₁*w₀ + v₀*w₁ - v₃*w₂ + v₂*w₃
def G.A1mul₂ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₂*w₀ - v₁*w₁ + v₀*w₂ - v₃*w₃
def G.A1mul₃ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₃*w₀ - v₂*w₁ + v₁*w₂ + v₀*w₃


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 3 definitions (identical to Challenge.lean)
-- ═══════════════════════════════════════════════════════════════════

def G.P (u : R) : R := 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1


-- ═══════════════════════════════════════════════════════════════════
--
--   CHAPTER 1 : THE SIGN MATRIX  — Proofs by fin_cases + decide
--
-- ═══════════════════════════════════════════════════════════════════

theorem G.row_orthogonality (k l : Fin 4) :
    G.S k 0 * G.S l 0 + G.S k 1 * G.S l 1 +
    G.S k 2 * G.S l 2 + G.S k 3 * G.S l 3 =
    if k = l then 4 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [G.S]

lemma G.col_orthogonality (i j : Fin 4) :
    G.S 0 i * G.S 0 j + G.S 1 i * G.S 1 j +
    G.S 2 i * G.S 2 j + G.S 3 i * G.S 3 j =
    if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [G.S]

theorem G.column_group :
    ∀ (l i j : Fin 4), G.S l i * G.S l j = G.S l (G.V4 i j) := by
  intro l i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [G.S, G.V4]

theorem G.chirality : G.S 1 2 ≠ G.S 2 1 := by decide

lemma G.levi_civita :
    G.twoA 1 2 = 2 ∧ G.twoA 2 3 = 2 ∧ G.twoA 3 1 = 2 := by
  exact ⟨by decide, by decide, by decide⟩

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
    = -16 := by decide


-- ═══════════════════════════════════════════════════════════════════
--
--   CHAPTER 2 : SPECTRAL ALGEBRA  — Proofs by unfold ... ; ring
--
-- ═══════════════════════════════════════════════════════════════════

theorem G.spectral_factorization (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) ∧
    G.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₁ v₀ v₁ v₂ v₃) ∧
    G.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₂ v₀ v₁ v₂ v₃) ∧
    G.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₃ v₀ v₁ v₂ v₃) := by
  constructor
  · unfold G.charDet₀ G.det4 G.det3 G.h₀; ring
  constructor
  · unfold G.charDet₁ G.det4 G.det3 G.h₀ G.h₁; ring
  constructor
  · unfold G.charDet₂ G.det4 G.det3 G.h₀ G.h₂; ring
  · unfold G.charDet₃ G.det4 G.det3 G.h₀ G.h₃; ring

lemma G.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    G.h₀ v₀ v₁ v₂ v₃ + G.h₁ v₀ v₁ v₂ v₃ +
    G.h₂ v₀ v₁ v₂ v₃ + G.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 2 := by
  unfold G.h₀ G.h₁ G.h₂ G.h₃; ring

lemma G.signature (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ + G.h₂ v₀ v₁ v₂ v₃ +
    G.h₃ v₀ v₁ v₂ v₃ - G.h₀ v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) := by
  unfold G.h₀ G.h₁ G.h₂ G.h₃; ring

lemma G.parseval (v₀ v₁ v₂ v₃ : R) :
    (G.h₀ v₀ v₁ v₂ v₃)^2 + (G.h₁ v₀ v₁ v₂ v₃)^2 +
    (G.h₂ v₀ v₁ v₂ v₃)^2 + (G.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by
  unfold G.h₀ G.h₁ G.h₂ G.h₃; ring

lemma G.column_sum (j : Fin 4) :
    G.S 0 j + G.S 1 j + G.S 2 j + G.S 3 j =
    if j = 0 then 4 else 0 := by
  fin_cases j <;> simp [G.S]

lemma G.decomposition (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₂ ^ 2 ∧
    G.h₂ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₃ ^ 2 ∧
    G.h₃ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₁ ^ 2 := by
  constructor
  · unfold G.h₁; ring
  constructor
  · unfold G.h₂; ring
  · unfold G.h₃; ring

theorem G.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (G.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) *
    (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by
  unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring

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
    G.qmul₃ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ := by
  constructor
  · unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring
  constructor
  · unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring
  constructor
  · unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring
  · unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring

lemma G.nonassoc_witness :
    G.A1mul₂ 0 1 0 0
      (G.A1mul₀ 0 0 0 1 0 0 1 0) (G.A1mul₁ 0 0 0 1 0 0 1 0)
      (G.A1mul₂ 0 0 0 1 0 0 1 0) (G.A1mul₃ 0 0 0 1 0 0 1 0)
    - G.A1mul₂
      (G.A1mul₀ 0 1 0 0 0 0 0 1) (G.A1mul₁ 0 1 0 0 0 0 0 1)
      (G.A1mul₂ 0 1 0 0 0 0 0 1) (G.A1mul₃ 0 1 0 0 0 0 0 1)
      0 0 1 0
    = (2 : R) := by
  unfold G.A1mul₀ G.A1mul₁ G.A1mul₂ G.A1mul₃; ring

lemma G.hamilton_ijk :
    G.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by
  constructor
  · unfold G.qmul₀; ring
  constructor
  · unfold G.qmul₀; ring
  · unfold G.qmul₀; ring


-- ═══════════════════════════════════════════════════════════════════
--
--   CHAPTER 3 : THE VACUUM QUINTIC  — Proofs by ring / norm_num
--
-- ═══════════════════════════════════════════════════════════════════

theorem G.vacuum_factorization (u : R) :
    2 * (u - 1) * (3 * u - 1) ^ 2 * G.P u =
    486 * u^8 - 3204 * u^7 + 8076 * u^6 - 10004 * u^5
    + 7032 * u^4 - 3084 * u^3 + 788 * u^2 - 92 * u + 2 := by
  unfold G.P; ring

lemma G.quintic_P0 : G.P (0 : ℤ) = -1 := by
  unfold G.P; norm_num

lemma G.quintic_not_democratic :
    27 * (1 : ℤ)^5 - 133 * (1 : ℤ)^4 * 3 + 206 * (1 : ℤ)^3 * 9
    - 106 * (1 : ℤ)^2 * 27 + 39 * (1 : ℤ) * 81 - 243 = 1536 := by
  norm_num

end -- close public section (7 theorems + 12 lemmas, 0 sorry)
