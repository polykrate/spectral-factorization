module

import Genos.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# Chirality — Intrinsic parity violation from the Genos

Three interlocking theorems proved symbolically:

1. **Self-dual vanishing** (chirality): The antisymmetric part of each
   spectral projector has zero self-dual components ⟹ parity violation is structural.

2. **Lightlike identity**: For each algebra A_k, the boost and rotation
   content of the antisymmetric part of `G.lm` are exactly equal
   ⟹ under Wick rotation, the Genos lives on the light cone.

3. **Levi-Civita**: The antisymmetric part of `G.S_H` on the generation
   block {1,2,3} is the totally antisymmetric tensor ε_{ijk}
   ⟹ the arrow of time is encoded in the sign matrix.

Together: **S_H = character table of V₄ (mass) + ε_{ijk} (time)**.
-/

namespace Chirality

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- HELPER: matrix square of left-multiplication
-- ═══════════════════════════════════════════════════════════════════

/-- (lm²)_{ij} = Σ_a lm_{ia} · lm_{aj} — the matrix square of `G.lm`. -/
def lm_sq (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (i j : Fin 4) : R :=
  G.lm k v₀ v₁ v₂ v₃ i 0 * G.lm k v₀ v₁ v₂ v₃ 0 j +
  G.lm k v₀ v₁ v₂ v₃ i 1 * G.lm k v₀ v₁ v₂ v₃ 1 j +
  G.lm k v₀ v₁ v₂ v₃ i 2 * G.lm k v₀ v₁ v₂ v₃ 2 j +
  G.lm k v₀ v₁ v₂ v₃ i 3 * G.lm k v₀ v₁ v₂ v₃ 3 j

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 1: LIGHTLIKE IDENTITY
-- ═══════════════════════════════════════════════════════════════════

/-- **Lightlike identity.**

    For each algebra A_k, the antisymmetric part of the left-multiplication
    matrix has equal boost and rotation content:

    (lm₀₁−lm₁₀)² + (lm₀₂−lm₂₀)² + (lm₀₃−lm₃₀)²
      = (lm₁₂−lm₂₁)² + (lm₁₃−lm₃₁)² + (lm₂₃−lm₃₂)²

    Under Wick rotation so(4) → so(3,1), this means the Genos
    is a **null (lightlike) element** of the Lorentz algebra. -/
theorem lightlike :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    (G.lm k v₀ v₁ v₂ v₃ 0 1 - G.lm k v₀ v₁ v₂ v₃ 1 0) ^ 2 +
    (G.lm k v₀ v₁ v₂ v₃ 0 2 - G.lm k v₀ v₁ v₂ v₃ 2 0) ^ 2 +
    (G.lm k v₀ v₁ v₂ v₃ 0 3 - G.lm k v₀ v₁ v₂ v₃ 3 0) ^ 2 =
    (G.lm k v₀ v₁ v₂ v₃ 1 2 - G.lm k v₀ v₁ v₂ v₃ 2 1) ^ 2 +
    (G.lm k v₀ v₁ v₂ v₃ 1 3 - G.lm k v₀ v₁ v₂ v₃ 3 1) ^ 2 +
    (G.lm k v₀ v₁ v₂ v₃ 2 3 - G.lm k v₀ v₁ v₂ v₃ 3 2) ^ 2
  | 0, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 2: SELF-DUAL VANISHING (CHIRALITY)
-- ═══════════════════════════════════════════════════════════════════

/-- **Self-dual vanishing, component σ₁.**

    For each k, the first self-dual component of the projector numerator
    N_k = −(lm² − 2v₀·lm + h_k·I) vanishes:

    (lm²₀₁ − lm²₁₀ + lm²₂₃ − lm²₃₂) = 2v₀·(lm₀₁ − lm₁₀ + lm₂₃ − lm₃₂)

    This implies A₀₁ + A₂₃ = 0 for the overlap matrix S, i.e., the
    self-dual su(2)_L component vanishes. Only su(2)_R survives. -/
theorem chirality_sd1 :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    lm_sq k v₀ v₁ v₂ v₃ 0 1 - lm_sq k v₀ v₁ v₂ v₃ 1 0 +
    lm_sq k v₀ v₁ v₂ v₃ 2 3 - lm_sq k v₀ v₁ v₂ v₃ 3 2 =
    2 * v₀ * (G.lm k v₀ v₁ v₂ v₃ 0 1 - G.lm k v₀ v₁ v₂ v₃ 1 0 +
              G.lm k v₀ v₁ v₂ v₃ 2 3 - G.lm k v₀ v₁ v₂ v₃ 3 2)
  | 0, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring

/-- **Self-dual vanishing, component σ₂.**
    (lm²₀₂ − lm²₂₀ − lm²₁₃ + lm²₃₁) = 2v₀·(lm₀₂ − lm₂₀ − lm₁₃ + lm₃₁) -/
theorem chirality_sd2 :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    lm_sq k v₀ v₁ v₂ v₃ 0 2 - lm_sq k v₀ v₁ v₂ v₃ 2 0 -
    lm_sq k v₀ v₁ v₂ v₃ 1 3 + lm_sq k v₀ v₁ v₂ v₃ 3 1 =
    2 * v₀ * (G.lm k v₀ v₁ v₂ v₃ 0 2 - G.lm k v₀ v₁ v₂ v₃ 2 0 -
              G.lm k v₀ v₁ v₂ v₃ 1 3 + G.lm k v₀ v₁ v₂ v₃ 3 1)
  | 0, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring

/-- **Self-dual vanishing, component σ₃.**
    (lm²₀₃ − lm²₃₀ + lm²₁₂ − lm²₂₁) = 2v₀·(lm₀₃ − lm₃₀ + lm₁₂ − lm₂₁) -/
theorem chirality_sd3 :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    lm_sq k v₀ v₁ v₂ v₃ 0 3 - lm_sq k v₀ v₁ v₂ v₃ 3 0 +
    lm_sq k v₀ v₁ v₂ v₃ 1 2 - lm_sq k v₀ v₁ v₂ v₃ 2 1 =
    2 * v₀ * (G.lm k v₀ v₁ v₂ v₃ 0 3 - G.lm k v₀ v₁ v₂ v₃ 3 0 +
              G.lm k v₀ v₁ v₂ v₃ 1 2 - G.lm k v₀ v₁ v₂ v₃ 2 1)
  | 0, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 3: LEVI-CIVITA STRUCTURE OF S_H
-- ═══════════════════════════════════════════════════════════════════

/-- **S_H antisymmetric part on generations = Levi-Civita tensor.**
    The asymmetry S_H[1,2] − S_H[2,1] = 2 encodes ε₁₂₃ = +1. -/
theorem SH_levi_civita_12 : G.S_H 1 2 - G.S_H 2 1 = 2 := by decide
theorem SH_levi_civita_13 : G.S_H 1 3 - G.S_H 3 1 = -2 := by decide
theorem SH_levi_civita_23 : G.S_H 2 3 - G.S_H 3 2 = 2 := by decide

/-- **S_H is symmetric on the 0-row/column (lepton sector).** -/
theorem SH_symmetric_01 : G.S_H 0 1 = G.S_H 1 0 := by decide
theorem SH_symmetric_02 : G.S_H 0 2 = G.S_H 2 0 := by decide
theorem SH_symmetric_03 : G.S_H 0 3 = G.S_H 3 0 := by decide

/-- **S_H symmetric part on generations = character table of V₄.** -/
theorem SH_sym_diag : ∀ k : Fin 4, G.S_H k k = (if k = 0 then 1 else -1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide

/-- **Decomposition: S_H = char_table(V₄) + ε.**
    For the generation block: S_H[i,j] + S_H[j,i] = 2·δ_{ij}·S_H[i,i]
    for i,j ∈ {1,2,3}, i.e., the symmetric part is diagonal. -/
theorem SH_gen_sym_vanishes_12 : G.S_H 1 2 + G.S_H 2 1 = 0 := by decide
theorem SH_gen_sym_vanishes_13 : G.S_H 1 3 + G.S_H 3 1 = 0 := by decide
theorem SH_gen_sym_vanishes_23 : G.S_H 2 3 + G.S_H 3 2 = 0 := by decide

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 4: FROBENIUS NORM = 4·h₀
-- ═══════════════════════════════════════════════════════════════════

/-- **Frobenius norm of lm.**
    For every algebra A_k: Tr(lm^T · lm) = 4·h₀(v) = 4·||v||². -/
theorem lm_frobenius :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    G.lm k v₀ v₁ v₂ v₃ 0 0 * G.lm k v₀ v₁ v₂ v₃ 0 0 +
    G.lm k v₀ v₁ v₂ v₃ 0 1 * G.lm k v₀ v₁ v₂ v₃ 0 1 +
    G.lm k v₀ v₁ v₂ v₃ 0 2 * G.lm k v₀ v₁ v₂ v₃ 0 2 +
    G.lm k v₀ v₁ v₂ v₃ 0 3 * G.lm k v₀ v₁ v₂ v₃ 0 3 +
    G.lm k v₀ v₁ v₂ v₃ 1 0 * G.lm k v₀ v₁ v₂ v₃ 1 0 +
    G.lm k v₀ v₁ v₂ v₃ 1 1 * G.lm k v₀ v₁ v₂ v₃ 1 1 +
    G.lm k v₀ v₁ v₂ v₃ 1 2 * G.lm k v₀ v₁ v₂ v₃ 1 2 +
    G.lm k v₀ v₁ v₂ v₃ 1 3 * G.lm k v₀ v₁ v₂ v₃ 1 3 +
    G.lm k v₀ v₁ v₂ v₃ 2 0 * G.lm k v₀ v₁ v₂ v₃ 2 0 +
    G.lm k v₀ v₁ v₂ v₃ 2 1 * G.lm k v₀ v₁ v₂ v₃ 2 1 +
    G.lm k v₀ v₁ v₂ v₃ 2 2 * G.lm k v₀ v₁ v₂ v₃ 2 2 +
    G.lm k v₀ v₁ v₂ v₃ 2 3 * G.lm k v₀ v₁ v₂ v₃ 2 3 +
    G.lm k v₀ v₁ v₂ v₃ 3 0 * G.lm k v₀ v₁ v₂ v₃ 3 0 +
    G.lm k v₀ v₁ v₂ v₃ 3 1 * G.lm k v₀ v₁ v₂ v₃ 3 1 +
    G.lm k v₀ v₁ v₂ v₃ 3 2 * G.lm k v₀ v₁ v₂ v₃ 3 2 +
    G.lm k v₀ v₁ v₂ v₃ 3 3 * G.lm k v₀ v₁ v₂ v₃ 3 3 =
    4 * G.h 0 v₀ v₁ v₂ v₃
  | 0, v₀, v₁, v₂, v₃ => by simp only [G.lm, G.h]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [G.lm, G.h]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [G.lm, G.h]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [G.lm, G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 5: DETERMINANT = h₀ · h_k
-- ═══════════════════════════════════════════════════════════════════

/-- **Determinant of lm = h₀ · h_k.**
    Equivalent to spectral factorization at μ = 0, but stated directly. -/
theorem lm_det :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    G.cp k v₀ v₁ v₂ v₃ 0 =
    G.h 0 v₀ v₁ v₂ v₃ * G.h k v₀ v₁ v₂ v₃
  | 0, v₀, v₁, v₂, v₃ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 6: PFAFFIAN OF ANTISYMMETRIC PART OF lm
-- ═══════════════════════════════════════════════════════════════════

/-- **Pfaffian of the antisymmetric part of lm.**

    Pf(A_lm₀) = v₁² + v₂² + v₃²  (= h₀ − v₀²)
    Pf(A_lm₁) = v₂²
    Pf(A_lm₂) = v₃²
    Pf(A_lm₃) = v₁²

    Each split algebra A_k selects exactly ONE squared variable v_j²
    in its Pfaffian — the one where S_H[k,j] flips sign. -/
theorem lm_pfaffian_0 (v₀ v₁ v₂ v₃ : R) :
    (G.lm 0 v₀ v₁ v₂ v₃ 0 1 - G.lm 0 v₀ v₁ v₂ v₃ 1 0) *
    (G.lm 0 v₀ v₁ v₂ v₃ 2 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 2) -
    (G.lm 0 v₀ v₁ v₂ v₃ 0 2 - G.lm 0 v₀ v₁ v₂ v₃ 2 0) *
    (G.lm 0 v₀ v₁ v₂ v₃ 1 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 1) +
    (G.lm 0 v₀ v₁ v₂ v₃ 0 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 0) *
    (G.lm 0 v₀ v₁ v₂ v₃ 1 2 - G.lm 0 v₀ v₁ v₂ v₃ 2 1) =
    4 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by simp only [G.lm]; ring

theorem lm_pfaffian_1 (v₀ v₁ v₂ v₃ : R) :
    (G.lm 1 v₀ v₁ v₂ v₃ 0 1 - G.lm 1 v₀ v₁ v₂ v₃ 1 0) *
    (G.lm 1 v₀ v₁ v₂ v₃ 2 3 - G.lm 1 v₀ v₁ v₂ v₃ 3 2) -
    (G.lm 1 v₀ v₁ v₂ v₃ 0 2 - G.lm 1 v₀ v₁ v₂ v₃ 2 0) *
    (G.lm 1 v₀ v₁ v₂ v₃ 1 3 - G.lm 1 v₀ v₁ v₂ v₃ 3 1) +
    (G.lm 1 v₀ v₁ v₂ v₃ 0 3 - G.lm 1 v₀ v₁ v₂ v₃ 3 0) *
    (G.lm 1 v₀ v₁ v₂ v₃ 1 2 - G.lm 1 v₀ v₁ v₂ v₃ 2 1) =
    4 * v₂ ^ 2 := by simp only [G.lm]; ring

theorem lm_pfaffian_2 (v₀ v₁ v₂ v₃ : R) :
    (G.lm 2 v₀ v₁ v₂ v₃ 0 1 - G.lm 2 v₀ v₁ v₂ v₃ 1 0) *
    (G.lm 2 v₀ v₁ v₂ v₃ 2 3 - G.lm 2 v₀ v₁ v₂ v₃ 3 2) -
    (G.lm 2 v₀ v₁ v₂ v₃ 0 2 - G.lm 2 v₀ v₁ v₂ v₃ 2 0) *
    (G.lm 2 v₀ v₁ v₂ v₃ 1 3 - G.lm 2 v₀ v₁ v₂ v₃ 3 1) +
    (G.lm 2 v₀ v₁ v₂ v₃ 0 3 - G.lm 2 v₀ v₁ v₂ v₃ 3 0) *
    (G.lm 2 v₀ v₁ v₂ v₃ 1 2 - G.lm 2 v₀ v₁ v₂ v₃ 2 1) =
    4 * v₃ ^ 2 := by simp only [G.lm]; ring

theorem lm_pfaffian_3 (v₀ v₁ v₂ v₃ : R) :
    (G.lm 3 v₀ v₁ v₂ v₃ 0 1 - G.lm 3 v₀ v₁ v₂ v₃ 1 0) *
    (G.lm 3 v₀ v₁ v₂ v₃ 2 3 - G.lm 3 v₀ v₁ v₂ v₃ 3 2) -
    (G.lm 3 v₀ v₁ v₂ v₃ 0 2 - G.lm 3 v₀ v₁ v₂ v₃ 2 0) *
    (G.lm 3 v₀ v₁ v₂ v₃ 1 3 - G.lm 3 v₀ v₁ v₂ v₃ 3 1) +
    (G.lm 3 v₀ v₁ v₂ v₃ 0 3 - G.lm 3 v₀ v₁ v₂ v₃ 3 0) *
    (G.lm 3 v₀ v₁ v₂ v₃ 1 2 - G.lm 3 v₀ v₁ v₂ v₃ 2 1) =
    4 * v₁ ^ 2 := by simp only [G.lm]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 7: CHARACTER MULTIPLICATIVITY OF S_H
-- ═══════════════════════════════════════════════════════════════════

/-- **Character multiplicativity.**

    `S_H[k,a] · S_H[k,b] = S_H[k, L₀(a,b)]` for all k, a, b.

    This says S_H is a **character table** of the group (L₀, V₄):
    each row k is a group homomorphism χ_k : V₄ → {±1} satisfying
    χ_k(a) · χ_k(b) = χ_k(a ⊕ b).

    **This is the algebraic root of the lightlike identity** (Theorem 1):
    lightlike holds for ANY Latin square as long as the sign matrix
    satisfies this multiplicativity condition. -/
theorem SH_char_mul :
    ∀ (k a b : Fin 4), G.S_H k a * G.S_H k b = G.S_H k (G.L 0 a b) := by
  decide

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 8: ROW AND COLUMN ORTHOGONALITY (HADAMARD PROPERTY)
-- ═══════════════════════════════════════════════════════════════════

/-- **Row orthogonality.**

    `Σ_j S_H[i,j] · S_H[k,j] = 4·δ_{ik}`.

    This is the Schur orthogonality relation for V₄ characters.
    It implies that ||lm_k||²_F = 4||v||² (Theorem 4) whenever
    the sign matrix has orthogonal rows. -/
theorem SH_row_orthogonal :
    ∀ (i k : Fin 4),
    G.S_H i 0 * G.S_H k 0 + G.S_H i 1 * G.S_H k 1 +
    G.S_H i 2 * G.S_H k 2 + G.S_H i 3 * G.S_H k 3 =
    if i = k then 4 else 0 := by
  decide

/-- **Column orthogonality.**

    `Σ_i S_H[i,a] · S_H[i,b] = 4·δ_{ab}`.

    Dual to row orthogonality: S_H is orthogonal on both sides. -/
theorem SH_col_orthogonal :
    ∀ (a b : Fin 4),
    G.S_H 0 a * G.S_H 0 b + G.S_H 1 a * G.S_H 1 b +
    G.S_H 2 a * G.S_H 2 b + G.S_H 3 a * G.S_H 3 b =
    if a = b then 4 else 0 := by
  decide

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 9: DETERMINANT OF S_H
-- ═══════════════════════════════════════════════════════════════════

/-- **det(S_H) = −16.**

    The sign matrix has determinant −16 = −2⁴, confirming it is
    NOT a symmetric Hadamard matrix (which would have det = ±16).
    The sign is fixed by the Levi-Civita structure ε_{ijk}. -/
theorem SH_det :
    G.S_H 0 0 * (G.S_H 1 1 * (G.S_H 2 2 * G.S_H 3 3 - G.S_H 2 3 * G.S_H 3 2) -
                  G.S_H 1 2 * (G.S_H 2 1 * G.S_H 3 3 - G.S_H 2 3 * G.S_H 3 1) +
                  G.S_H 1 3 * (G.S_H 2 1 * G.S_H 3 2 - G.S_H 2 2 * G.S_H 3 1)) -
    G.S_H 0 1 * (G.S_H 1 0 * (G.S_H 2 2 * G.S_H 3 3 - G.S_H 2 3 * G.S_H 3 2) -
                  G.S_H 1 2 * (G.S_H 2 0 * G.S_H 3 3 - G.S_H 2 3 * G.S_H 3 0) +
                  G.S_H 1 3 * (G.S_H 2 0 * G.S_H 3 2 - G.S_H 2 2 * G.S_H 3 0)) +
    G.S_H 0 2 * (G.S_H 1 0 * (G.S_H 2 1 * G.S_H 3 3 - G.S_H 2 3 * G.S_H 3 1) -
                  G.S_H 1 1 * (G.S_H 2 0 * G.S_H 3 3 - G.S_H 2 3 * G.S_H 3 0) +
                  G.S_H 1 3 * (G.S_H 2 0 * G.S_H 3 1 - G.S_H 2 1 * G.S_H 3 0)) -
    G.S_H 0 3 * (G.S_H 1 0 * (G.S_H 2 1 * G.S_H 3 2 - G.S_H 2 2 * G.S_H 3 1) -
                  G.S_H 1 1 * (G.S_H 2 0 * G.S_H 3 2 - G.S_H 2 2 * G.S_H 3 0) +
                  G.S_H 1 2 * (G.S_H 2 0 * G.S_H 3 1 - G.S_H 2 1 * G.S_H 3 0))
    = -16 := by
  decide

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 10: TRACE OF lm² (Newton's identity)
-- ═══════════════════════════════════════════════════════════════════

/-- **Trace of the matrix square lm².**

    `Tr(lm_k²) + 2ĥ₀ + 2ĥ_k = 8v₀²`

    This is Newton's second power-sum identity applied to the
    spectral factorization: since the char poly factors as
    (μ²−2v₀μ+ĥ₀)(μ²−2v₀μ+ĥ_k), the trace of the square is
    p₂ = s₁² − 2s₂ = 16v₀² − 2(4v₀²+ĥ₀+ĥ_k) = 8v₀² − 2ĥ₀ − 2ĥ_k.

    For the split algebras this simplifies beautifully:
      Tr(lm₁²) = 4(v₀²−v₂²), Tr(lm₂²) = 4(v₀²−v₃²), Tr(lm₃²) = 4(v₀²−v₁²)
    — each traces out exactly its **complex axis**. -/
theorem lm_sq_trace :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    lm_sq k v₀ v₁ v₂ v₃ 0 0 + lm_sq k v₀ v₁ v₂ v₃ 1 1 +
    lm_sq k v₀ v₁ v₂ v₃ 2 2 + lm_sq k v₀ v₁ v₂ v₃ 3 3 =
    8 * v₀ ^ 2 - 2 * G.h 0 v₀ v₁ v₂ v₃ - 2 * G.h k v₀ v₁ v₂ v₃
  | 0, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm, G.h]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm, G.h]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm, G.h]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [lm_sq, G.lm, G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 11: FROBENIUS NORM OF ANTISYMMETRIC PART (quaternion only)
-- ═══════════════════════════════════════════════════════════════════

/-- **Frobenius = 2·Pfaffian for the quaternion algebra (k=0).**

    For A₀ only (the quaternion algebra): ||A_lm₀||²_F = 2·Pf(lm₀−lm₀ᵀ).
    This is because A₀ is **individually** anti-self-dual (SD=0).

    For the split algebras k=1,2,3, the SD part of lm_k is nonzero;
    it only vanishes in the OVERLAP MATRIX S = Σ_k P_k (Theorems 2–3).
    This is a **Level 2** (Genos-specific) identity — it distinguishes
    the quaternion algebra from the split algebras. -/
theorem lm_antisym_frobenius_quat (v₀ v₁ v₂ v₃ : R) :
    (G.lm 0 v₀ v₁ v₂ v₃ 0 1 - G.lm 0 v₀ v₁ v₂ v₃ 1 0) ^ 2 +
    (G.lm 0 v₀ v₁ v₂ v₃ 0 2 - G.lm 0 v₀ v₁ v₂ v₃ 2 0) ^ 2 +
    (G.lm 0 v₀ v₁ v₂ v₃ 0 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 0) ^ 2 +
    (G.lm 0 v₀ v₁ v₂ v₃ 1 2 - G.lm 0 v₀ v₁ v₂ v₃ 2 1) ^ 2 +
    (G.lm 0 v₀ v₁ v₂ v₃ 1 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 1) ^ 2 +
    (G.lm 0 v₀ v₁ v₂ v₃ 2 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 2) ^ 2 =
    2 * ((G.lm 0 v₀ v₁ v₂ v₃ 0 1 - G.lm 0 v₀ v₁ v₂ v₃ 1 0) *
         (G.lm 0 v₀ v₁ v₂ v₃ 2 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 2) -
         (G.lm 0 v₀ v₁ v₂ v₃ 0 2 - G.lm 0 v₀ v₁ v₂ v₃ 2 0) *
         (G.lm 0 v₀ v₁ v₂ v₃ 1 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 1) +
         (G.lm 0 v₀ v₁ v₂ v₃ 0 3 - G.lm 0 v₀ v₁ v₂ v₃ 3 0) *
         (G.lm 0 v₀ v₁ v₂ v₃ 1 2 - G.lm 0 v₀ v₁ v₂ v₃ 2 1)) := by
  simp only [G.lm]; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 12: UNIFIED ALGEBRA — RANK-1 NILPOTENT DECOMPOSITION
-- ═══════════════════════════════════════════════════════════════════

/-- **Deformation from quaternions.**
    δ_k = lm_k − lm_0 : the difference between algebra k and the quaternions.
    For k=0 this is identically 0. For k=1,2,3 it is a rank-1 matrix. -/
def delta (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (i j : Fin 4) : R :=
  G.lm k v₀ v₁ v₂ v₃ i j - G.lm 0 v₀ v₁ v₂ v₃ i j

/-- **Nilpotency: δ_k² = 0.**

    The deformation from quaternions is NILPOTENT for every algebra:
    (δ_k · δ_k)_{ij} = Σ_a δ_k(i,a) · δ_k(a,j) = 0.

    This holds because δ_k = u ⊗ ρ (rank 1) with ρ · u = 0 (orthogonality),
    so δ² = u(ρ·u)ρ = 0.

    **Consequence:** lm_k² = H² + H·δ_k + δ_k·H  (no higher-order terms).
    The overlap matrix S is LINEAR in the deformations. -/
theorem delta_sq_zero :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (i j : Fin 4),
    delta k v₀ v₁ v₂ v₃ i 0 * delta k v₀ v₁ v₂ v₃ 0 j +
    delta k v₀ v₁ v₂ v₃ i 1 * delta k v₀ v₁ v₂ v₃ 1 j +
    delta k v₀ v₁ v₂ v₃ i 2 * delta k v₀ v₁ v₂ v₃ 2 j +
    delta k v₀ v₁ v₂ v₃ i 3 * delta k v₀ v₁ v₂ v₃ 3 j = 0 := by
  intro k v₀ v₁ v₂ v₃ i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [delta, G.lm]

/-- **Rank 1 structure:** δ_k has at most 2 nonzero rows.
    Row i is nonzero only for i ∈ {0, m(k)} where m(k) is the complex axis.
    Moreover, those two rows are equal and opposite: δ_k[0,j] = −δ_k[m(k),j].
    This proves δ_k = (e₀ − e_{m(k)}) ⊗ ρ_k. -/
theorem delta_rank1_antisym :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (j : Fin 4),
    delta k v₀ v₁ v₂ v₃ 0 j + delta k v₀ v₁ v₂ v₃ (G.complex_axis k) j = 0 := by
  intro k v₀ v₁ v₂ v₃ j
  fin_cases k <;> fin_cases j <;> simp [delta, G.lm, G.complex_axis] <;> ring

/-- **Sparsity:** δ_k vanishes on the non-participating rows.
    If i ∉ {0, m(k)} then δ_k[i,j] = 0.
    This, together with `delta_rank1_antisym`, fully characterises δ_k
    as a rank-1 outer product (e₀ − e_{m(k)}) ⊗ ρ_k(v). -/
theorem delta_zero_off_axis :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (i j : Fin 4),
    i ≠ 0 → i ≠ G.complex_axis k →
    delta k v₀ v₁ v₂ v₃ i j = 0 := by
  intro k v₀ v₁ v₂ v₃ i j hi0 him
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [delta, G.lm, G.complex_axis]

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 13: BRIDGE — h_k is the S_H dot product
-- ═══════════════════════════════════════════════════════════════════

/-- **h(k,v) = Σ_j S[k,j] · v_j²** (bridge between G.h and G.S).

    The spectral form h_k was defined case-by-case in Core.lean.
    This theorem proves it equals the S_H–weighted sum of squares,
    connecting the analytic definition to the sign matrix.
    For instance: h₁ = v₀²−v₁²+v₂²−v₃² = Σ S_H[1,j]·v_j². -/
theorem h_eq_SH_dot :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    G.h k v₀ v₁ v₂ v₃ =
    G.S k 0 * v₀ ^ 2 + G.S k 1 * v₁ ^ 2 +
    G.S k 2 * v₂ ^ 2 + G.S k 3 * v₃ ^ 2 := by
  intro k v₀ v₁ v₂ v₃
  fin_cases k <;> simp [G.h, G.S] <;> ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 14: complex_axis is the UNIQUE positive generation index
-- ═══════════════════════════════════════════════════════════════════

/-- **For k ≠ 0, S_H[k, m(k)] = +1** (the complex axis is the survivor).

    Among generations {1,2,3}, each split algebra k has exactly one
    index j where S_H[k,j] = +1 (the other two have S_H = −1).
    That unique positive index IS the complex axis m(k). -/
theorem complex_axis_positive :
    ∀ (k : Fin 4), k ≠ 0 → G.S_H k (G.complex_axis k) = 1 := by
  decide

/-- The other two generation indices have S_H = −1. -/
theorem complex_axis_others_negative :
    ∀ (k j : Fin 4), k ≠ 0 → j ≠ 0 → j ≠ G.complex_axis k →
    G.S_H k j = -1 := by
  decide

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 15: (M_k²)_SD = 0 — deep form of chirality
-- ═══════════════════════════════════════════════════════════════════

/-- (lm - v₀I)² = "M_k squared". Defined as a matrix product. -/
def M_sq (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (i j : Fin 4) : R :=
  (G.lm k v₀ v₁ v₂ v₃ i 0 - if 0 = i then v₀ else 0) *
    (G.lm k v₀ v₁ v₂ v₃ 0 j - if 0 = j then v₀ else 0) +
  (G.lm k v₀ v₁ v₂ v₃ i 1 - if 1 = i then v₀ else 0) *
    (G.lm k v₀ v₁ v₂ v₃ 1 j - if 1 = j then v₀ else 0) +
  (G.lm k v₀ v₁ v₂ v₃ i 2 - if 2 = i then v₀ else 0) *
    (G.lm k v₀ v₁ v₂ v₃ 2 j - if 2 = j then v₀ else 0) +
  (G.lm k v₀ v₁ v₂ v₃ i 3 - if 3 = i then v₀ else 0) *
    (G.lm k v₀ v₁ v₂ v₃ 3 j - if 3 = j then v₀ else 0)

/-- **Self-dual vanishing of M² (deep chirality).**

    Let M_k = lm_k − v₀I (the traceless part of left-multiplication).
    Then for ALL k, the three self-dual components of M_k² vanish:

    (M²₀₁ − M²₁₀) + (M²₂₃ − M²₃₂) = 0  (σ₁)
    (M²₀₂ − M²₂₀) − (M²₁₃ − M²₃₁) = 0  (σ₂)
    (M²₀₃ − M²₃₀) + (M²₁₂ − M²₂₁) = 0  (σ₃)

    This is STRONGER than chirality_sd1/2/3: it doesn't involve v₀,
    and it says M² (not lm²) has vanishing SD projection.

    The chirality theorems follow as a corollary:
    lm² = v₀²I + 2v₀M + M² ⟹ (lm²)_A = 2v₀·M_A + (M²)_A
    Since (M²)_SD = 0: (lm²)_{A,SD} = 2v₀·M_{A,SD} = 2v₀·(lm)_{A,SD} ∎ -/
theorem M_sq_sd1 :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    (M_sq k v₀ v₁ v₂ v₃ 0 1 - M_sq k v₀ v₁ v₂ v₃ 1 0) +
    (M_sq k v₀ v₁ v₂ v₃ 2 3 - M_sq k v₀ v₁ v₂ v₃ 3 2) = 0
  | k, v₀, v₁, v₂, v₃ => by
    fin_cases k <;> simp [M_sq, G.lm] <;> ring

theorem M_sq_sd2 :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    (M_sq k v₀ v₁ v₂ v₃ 0 2 - M_sq k v₀ v₁ v₂ v₃ 2 0) -
    (M_sq k v₀ v₁ v₂ v₃ 1 3 - M_sq k v₀ v₁ v₂ v₃ 3 1) = 0
  | k, v₀, v₁, v₂, v₃ => by
    fin_cases k <;> simp [M_sq, G.lm] <;> ring

theorem M_sq_sd3 :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    (M_sq k v₀ v₁ v₂ v₃ 0 3 - M_sq k v₀ v₁ v₂ v₃ 3 0) +
    (M_sq k v₀ v₁ v₂ v₃ 1 2 - M_sq k v₀ v₁ v₂ v₃ 2 1) = 0
  | k, v₀, v₁, v₂, v₃ => by
    fin_cases k <;> simp [M_sq, G.lm] <;> ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 16: Quaternion characteristic polynomial is a perfect square
-- ═══════════════════════════════════════════════════════════════════

/-- **The quaternion char poly is a perfect square.**

    det(μI − lm₀) = (μ² − 2v₀μ + h₀)² — the eigenvalues are doubly degenerate.
    This is the degeneracy that the nilpotent perturbation δ_k splits.

    Combined with `spectral_factorization` for k ≠ 0, this explains WHY
    the char poly factors into two quadratics: the nilpotent δ_k lifts
    h₀ → h_k in one of the two squared factors. -/
theorem quat_cp_square :
    ∀ (v₀ v₁ v₂ v₃ μ : R),
    G.cp 0 v₀ v₁ v₂ v₃ μ =
    (μ ^ 2 - 2 * v₀ * μ + G.h 0 v₀ v₁ v₂ v₃) ^ 2 := by
  intro v₀ v₁ v₂ v₃ μ
  simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring

end Chirality
