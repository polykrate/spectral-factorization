module

/-
Solution.lean contains all proofs (0 sorry).
Every sorry from Challenge.lean is discharged by ring after unfolding definitions.
All definitions are duplicated verbatim from Challenge.lean (match-free, purely
arithmetic) so that the Palomar comparator sees identical exported constants.
-/

public import Mathlib.Tactic.Ring

public section

/-!
# Genos Spectral Structure — Solution (12 core theorems)

Every `sorry` from `Challenge.lean` is discharged here by `ring` after
unfolding definitions. All proofs are purely algebraic over a generic
commutative ring R.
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
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_factorization_H (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₀ Genos.det4 Genos.det3 Genos.h₀; ring

theorem Genos.spectral_factorization_A1 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₁ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₁ Genos.det4 Genos.det3 Genos.h₀ Genos.h₁; ring

theorem Genos.spectral_factorization_A2 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₂ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₂ Genos.det4 Genos.det3 Genos.h₀ Genos.h₂; ring

theorem Genos.spectral_factorization_A3 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₃ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₃ Genos.det4 Genos.det3 Genos.h₀ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- ACT II: THE COMPLETENESS (Theorems 5–6)
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_inversion (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃ -
    Genos.h₂ v₀ v₁ v₂ v₃ + Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₁ ^ 2 ∧
    Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ -
    Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₂ ^ 2 ∧
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₃ ^ 2 := by
  constructor
  · unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring
  constructor
  · unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring
  · unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.parseval (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₀ v₀ v₁ v₂ v₃)^2 + (Genos.h₁ v₀ v₁ v₂ v₃)^2 +
    (Genos.h₂ v₀ v₁ v₂ v₃)^2 + (Genos.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- ACT III: THE EMERGENCE (Theorems 7–8)
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.signature_identity (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ + Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₃ v₀ v₁ v₂ v₃ - Genos.h₀ v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.spectral_floor (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₂ ^ 2 ∧
    Genos.h₂ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₃ ^ 2 ∧
    Genos.h₃ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₁ ^ 2 := by
  constructor
  · unfold Genos.h₁; ring
  constructor
  · unfold Genos.h₂; ring
  · unfold Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- ACT IV: THE DICHOTOMY (Theorems 9–10)
-- ═══════════════════════════════════════════════════════════════════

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
    Genos.qmul₃ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ := by
  constructor
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃; ring
  constructor
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃; ring
  constructor
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃; ring
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃; ring

theorem Genos.A1_nonassoc_witness :
    Genos.A1mul₂
      (Genos.A1mul₀ 0 1 0 0 0 0 0 1) (Genos.A1mul₁ 0 1 0 0 0 0 0 1)
      (Genos.A1mul₂ 0 1 0 0 0 0 0 1) (Genos.A1mul₃ 0 1 0 0 0 0 0 1)
      0 0 1 0
    - Genos.A1mul₂ 0 1 0 0
      (Genos.A1mul₀ 0 0 0 1 0 0 1 0) (Genos.A1mul₁ 0 0 0 1 0 0 1 0)
      (Genos.A1mul₂ 0 0 0 1 0 0 1 0) (Genos.A1mul₃ 0 0 0 1 0 0 1 0)
    = (2 : R) := by
  unfold Genos.A1mul₀ Genos.A1mul₁ Genos.A1mul₂ Genos.A1mul₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- ACT V: THE BRIDGE (Theorems 11–12)
-- ═══════════════════════════════════════════════════════════════════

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
    v4₃ - c₃ * v3₃ + c₂ * v2₃ - c₁ * v₃ = 0 := by
  constructor
  · unfold Genos.A1mul₀ Genos.A1mul₁ Genos.A1mul₂ Genos.A1mul₃
         Genos.h₀ Genos.h₁; ring
  constructor
  · unfold Genos.A1mul₀ Genos.A1mul₁ Genos.A1mul₂ Genos.A1mul₃
         Genos.h₀ Genos.h₁; ring
  constructor
  · unfold Genos.A1mul₀ Genos.A1mul₁ Genos.A1mul₂ Genos.A1mul₃
         Genos.h₀ Genos.h₁; ring
  · unfold Genos.A1mul₀ Genos.A1mul₁ Genos.A1mul₂ Genos.A1mul₃
         Genos.h₀ Genos.h₁; ring

theorem Genos.hamilton_ijk :
    Genos.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    Genos.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    Genos.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₀; ring
  · unfold Genos.qmul₀; ring

end -- public section (12 core theorems, generic CommRing R)
