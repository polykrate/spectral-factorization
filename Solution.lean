module

public import Mathlib.Tactic.Ring

/-!
# Spectral Factorization — Solution (0 sorry)

Every `sorry` stub from `Challenge.lean` is replaced here by a machine-checked proof.
The file is self-contained: it repeats every definition so it compiles independently.
-/

public section

-- ═══════════════════════════════════════════════════════════════════
-- PROLOGUE
-- ═══════════════════════════════════════════════════════════════════

def CD.conj₂ : Fin 2 → ℤ
  | 0 => 1 | 1 => -1

def CD.eps₀ : Fin 1 → Fin 1 → ℤ
  | 0, 0 => 1

def CD.eps₁ : Fin 2 → Fin 2 → ℤ
  | 0, 0 => 1  | 0, 1 => 1
  | 1, 0 => 1  | 1, 1 => -1

def CD.eps₂ : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1

def CD.xor₄ : Fin 4 → Fin 4 → Fin 4
  | 0, j => j | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

theorem CD.first_principle :
    (∀ k a b : Fin 4, CD.eps₂ k (CD.xor₄ a b) = CD.eps₂ k a * CD.eps₂ k b) ∧
    (CD.eps₂ 1 2 ≠ CD.eps₂ 2 1) := by decide

-- ═══════════════════════════════════════════════════════════════════
-- CHAPTER 1
-- ═══════════════════════════════════════════════════════════════════

def G.S : Fin 4 → Fin 4 → ℤ := CD.eps₂
def G.V4 : Fin 4 → Fin 4 → Fin 4 := CD.xor₄
def G.twoA (i j : Fin 4) : ℤ := G.S i j - G.S j i

theorem G.row_orthogonality (k l : Fin 4) :
    G.S k 0 * G.S l 0 + G.S k 1 * G.S l 1 +
    G.S k 2 * G.S l 2 + G.S k 3 * G.S l 3 =
    if k = l then 4 else 0 := by
  revert k l; decide

theorem G.column_group :
    ∀ (l i j : Fin 4), G.S l i * G.S l j = G.S l (G.V4 i j) := by
  decide

theorem G.chirality : G.S 1 2 ≠ G.S 2 1 := by decide

lemma G.col_orthogonality (i j : Fin 4) :
    G.S 0 i * G.S 0 j + G.S 1 i * G.S 1 j +
    G.S 2 i * G.S 2 j + G.S 3 i * G.S 3 j =
    if i = j then 4 else 0 := by
  revert i j; decide

lemma G.levi_civita :
    G.twoA 1 2 = 2 ∧ G.twoA 2 3 = 2 ∧ G.twoA 3 1 = 2 := by decide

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

-- Genesis and periodicity ——————————————————————————————————

def G.sigma23 : Fin 4 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2

def G.tau : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1

def G.charV4 : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1

def G.matmul (A B : Fin 4 → Fin 4 → ℤ) (k j : Fin 4) : ℤ :=
  A k 0 * B 0 j + A k 1 * B 1 j + A k 2 * B 2 j + A k 3 * B 3 j

def G.Spow2 : Fin 4 → Fin 4 → ℤ := G.matmul G.S G.S
def G.Spow3 : Fin 4 → Fin 4 → ℤ := G.matmul G.S G.Spow2
def G.Spow6 : Fin 4 → Fin 4 → ℤ := G.matmul G.Spow3 G.Spow3

lemma G.cd_genesis (k j : Fin 4) :
    G.S k j = G.charV4 (G.sigma23 k) j := by
  revert k j; decide

lemma G.charV4_symm (k j : Fin 4) :
    G.charV4 k j = G.charV4 j k := by
  revert k j; decide

lemma G.frobenius_order3 (k : Fin 4) :
    G.tau (G.tau (G.tau k)) = k := by
  revert k; decide

lemma G.S_squared (k j : Fin 4) :
    G.Spow2 k j = if k = G.tau j then 4 else 0 := by
  revert k j; decide

theorem G.period6 (k j : Fin 4) :
    G.Spow6 k j = if k = j then 64 else 0 := by
  revert k j; decide

-- ═══════════════════════════════════════════════════════════════════
-- CHAPTER 2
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

-- T9 ——————————————————————————————————————————————

theorem G.char_poly_SH (l : R) :
    G.det4 (l - 1) (-1) (-1) (-1)
           (-1) (l + 1) (-1) (1)
           (-1) (1) (l + 1) (-1)
           (-1) (-1) (1) (l + 1)
    = (l ^ 2 - 4) * (l ^ 2 + 2 * l + 4) := by
  unfold G.det4 G.det3; ring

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

def G.delta1_00 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_01 (v₀ v₁ v₂ v₃ : R) : R := v₁ + v₃
def G.delta1_02 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_03 (v₀ v₁ v₂ v₃ : R) : R := -(v₁ + v₃)
def G.delta1_20 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_21 (v₀ v₁ v₂ v₃ : R) : R := -(v₁ + v₃)
def G.delta1_22 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_23 (v₀ v₁ v₂ v₃ : R) : R := v₁ + v₃

-- T4 ——————————————————————————————————————————————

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

-- T5 ——————————————————————————————————————————————

theorem G.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (G.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by
  unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring

-- T6 ——————————————————————————————————————————————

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
  · show G.qmul₀ (G.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃)
         (G.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) c₀ c₁ c₂ c₃ =
         G.qmul₀ a₀ a₁ a₂ a₃ (G.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
         (G.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
    unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring
  constructor
  · show G.qmul₁ (G.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃)
         (G.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) c₀ c₁ c₂ c₃ =
         G.qmul₁ a₀ a₁ a₂ a₃ (G.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
         (G.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
    unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring
  constructor
  · show G.qmul₂ (G.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃)
         (G.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) c₀ c₁ c₂ c₃ =
         G.qmul₂ a₀ a₁ a₂ a₃ (G.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
         (G.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
    unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring
  · show G.qmul₃ (G.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃)
         (G.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) (G.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) c₀ c₁ c₂ c₃ =
         G.qmul₃ a₀ a₁ a₂ a₃ (G.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
         (G.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃) (G.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃)
    unfold G.qmul₀ G.qmul₁ G.qmul₂ G.qmul₃; ring

-- L4–L12 ——————————————————————————————————————————————

lemma G.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    G.h₀ v₀ v₁ v₂ v₃ + G.h₁ v₀ v₁ v₂ v₃ +
    G.h₂ v₀ v₁ v₂ v₃ + G.h₃ v₀ v₁ v₂ v₃ = 4 * v₀ ^ 2 := by
  unfold G.h₀ G.h₁ G.h₂ G.h₃; ring

lemma G.parseval (v₀ v₁ v₂ v₃ : R) :
    (G.h₀ v₀ v₁ v₂ v₃)^2 + (G.h₁ v₀ v₁ v₂ v₃)^2 +
    (G.h₂ v₀ v₁ v₂ v₃)^2 + (G.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by
  unfold G.h₀ G.h₁ G.h₂ G.h₃; ring

lemma G.decomposition (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₂ ^ 2 ∧
    G.h₂ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₃ ^ 2 ∧
    G.h₃ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₁ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold G.h₁; ring
  · unfold G.h₂; ring
  · unfold G.h₃; ring

lemma G.column_sum (j : Fin 4) :
    G.S 0 j + G.S 1 j + G.S 2 j + G.S 3 j =
    if j = 0 then 4 else 0 := by
  revert j; decide

lemma G.hamilton_ijk :
    G.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold G.qmul₀ <;> ring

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

lemma G.split_zero_divisor :
    G.h₁ (0:R) 1 1 0 = 0 ∧ G.h₀ (0:R) 1 1 0 = 2 := by
  constructor
  · unfold G.h₁; ring
  · unfold G.h₀; ring

lemma G.delta_nilpotent (v₀ v₁ v₂ v₃ : R) :
    G.delta1_01 v₀ v₁ v₂ v₃ + G.delta1_21 v₀ v₁ v₂ v₃ = 0 ∧
    G.delta1_03 v₀ v₁ v₂ v₃ + G.delta1_23 v₀ v₁ v₂ v₃ = 0 ∧
    G.delta1_01 v₀ v₁ v₂ v₃ * G.delta1_01 v₀ v₁ v₂ v₃ +
    G.delta1_03 v₀ v₁ v₂ v₃ * G.delta1_03 v₀ v₁ v₂ v₃ =
    2 * (v₁ + v₃) ^ 2 ∧
    G.h₀ v₀ v₁ v₂ v₃ - G.h₁ v₀ v₁ v₂ v₃ = 2 * (v₁ ^ 2 + v₃ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold G.delta1_01 G.delta1_21; ring
  · unfold G.delta1_03 G.delta1_23; ring
  · unfold G.delta1_01 G.delta1_03; ring
  · unfold G.h₀ G.h₁; ring

lemma G.democratic_implies_equal (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ = G.h₂ v₀ v₁ v₂ v₃ →
    G.h₂ v₀ v₁ v₂ v₃ = G.h₃ v₀ v₁ v₂ v₃ →
    2 * v₂ ^ 2 = 2 * v₃ ^ 2 ∧ 2 * v₃ ^ 2 = 2 * v₁ ^ 2 := by
  unfold G.h₁ G.h₂ G.h₃
  intro h12 h23
  constructor
  · exact sub_eq_zero.mp
      ((show 2 * v₂ ^ 2 - 2 * v₃ ^ 2 =
        (v₀ ^ 2 - v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2) -
        (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2) by ring).trans
        (sub_eq_zero.mpr h12))
  · exact sub_eq_zero.mp
      ((show 2 * v₃ ^ 2 - 2 * v₁ ^ 2 =
        (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2) -
        (v₀ ^ 2 + v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) by ring).trans
        (sub_eq_zero.mpr h23))

-- ═══════════════════════════════════════════════════════════════════
-- CHAPTER 3
-- ═══════════════════════════════════════════════════════════════════

def G.P (u : R) : R := 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1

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


end
