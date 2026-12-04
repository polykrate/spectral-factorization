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
# Genos Spectral Factorization — Solution (39 theorems)

Every `sorry` from `Challenge.lean` is discharged here by `ring` after
unfolding definitions. All proofs are purely algebraic: they normalize
polynomial expressions in a generic commutative ring R. No numerical
computation, no concrete types, no custom axioms — only the three
standard Lean axioms (propext, Classical.choice, Quot.sound) and the
Mathlib `ring` tactic.

This file must be paired with `Challenge.lean`: the Palomar Comparator checks
that every theorem declared in `Challenge` has a matching, proved declaration
in `Solution` with the identical type signature.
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
-- Complex multiplication components
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.cmul_re (a₀ a₁ b₀ b₁ : R) : R := a₀*b₀ - a₁*b₁
@[expose] def Genos.cmul_im (a₀ a₁ b₀ b₁ : R) : R := a₀*b₁ + a₁*b₀

-- ═══════════════════════════════════════════════════════════════════
-- Octonion multiplication components
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.omul₀ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₀ - a₁*b₁ - a₂*b₂ - a₃*b₃ - a₄*b₄ - a₅*b₅ - a₆*b₆ - a₇*b₇
@[expose] def Genos.omul₁ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₁ + a₁*b₀ + a₂*b₃ - a₃*b₂ + a₄*b₅ - a₅*b₄ - a₆*b₇ + a₇*b₆
@[expose] def Genos.omul₂ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₂ - a₁*b₃ + a₂*b₀ + a₃*b₁ + a₄*b₆ + a₅*b₇ - a₆*b₄ - a₇*b₅
@[expose] def Genos.omul₃ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₃ + a₁*b₂ - a₂*b₁ + a₃*b₀ + a₄*b₇ - a₅*b₆ + a₆*b₅ - a₇*b₄
@[expose] def Genos.omul₄ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₄ - a₁*b₅ - a₂*b₆ - a₃*b₇ + a₄*b₀ + a₅*b₁ + a₆*b₂ + a₇*b₃
@[expose] def Genos.omul₅ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₅ + a₁*b₄ - a₂*b₇ + a₃*b₆ - a₄*b₁ + a₅*b₀ - a₆*b₃ + a₇*b₂
@[expose] def Genos.omul₆ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₆ + a₁*b₇ + a₂*b₄ - a₃*b₅ - a₄*b₂ + a₅*b₃ + a₆*b₀ - a₇*b₁
@[expose] def Genos.omul₇ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
                  b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : R) : R :=
    a₀*b₇ - a₁*b₆ + a₂*b₅ + a₃*b₄ - a₄*b₃ - a₅*b₂ + a₆*b₁ + a₇*b₀

-- ═══════════════════════════════════════════════════════════════════
-- B(γ) doubling determinant
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.B_det (aᵣ aᵢ bᵣ bᵢ gᵣ gᵢ : R) : R :=
    Genos.det4
      aᵣ (-aᵢ) (gᵣ*bᵣ+gᵢ*bᵢ) (-(gᵢ*bᵣ-gᵣ*bᵢ))
      aᵢ aᵣ (gᵢ*bᵣ-gᵣ*bᵢ) (gᵣ*bᵣ+gᵢ*bᵢ)
      bᵣ bᵢ aᵣ (-aᵢ)
      bᵢ (-bᵣ) aᵢ aᵣ

-- ═══════════════════════════════════════════════════════════════════
-- Spectral gap functions
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.gap₁ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃

@[expose] def Genos.gap₂ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃

@[expose] def Genos.gap₃ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃

-- ═══════════════════════════════════════════════════════════════════
-- ═══════════════════════════════════════════════════════════════════

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 1: Spectral factorization for A₀ = ℍ
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_factorization_H (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₀ Genos.det4 Genos.det3 Genos.h₀; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 2: Spectral factorization for A₁
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_factorization_A1 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₁ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₁ Genos.det4 Genos.det3 Genos.h₀ Genos.h₁; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 3: Spectral factorization for A₂
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_factorization_A2 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₂ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₂ Genos.det4 Genos.det3 Genos.h₀ Genos.h₂; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 4: Spectral factorization for A₃
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_factorization_A3 (v₀ v₁ v₂ v₃ μ : R) :
    Genos.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2 * v₀ * μ + Genos.h₀ v₀ v₁ v₂ v₃) *
    (μ^2 - 2 * v₀ * μ + Genos.h₃ v₀ v₁ v₂ v₃) := by
  unfold Genos.charDet₃ Genos.det4 Genos.det3 Genos.h₀ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 5: Walsh sum identity
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ + Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 2 := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- THEOREM 6: Parseval identity
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.parseval (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₀ v₀ v₁ v₂ v₃)^2 + (Genos.h₁ v₀ v₁ v₂ v₃)^2 +
    (Genos.h₂ v₀ v₁ v₂ v₃)^2 + (Genos.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART II: Determinant factorization
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.det_factorization_H (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀; ring

theorem Genos.det_factorization_A1 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₃ (-v₂) (-v₁) v₁ v₀ (-v₃) v₂
         v₂ (-v₁) v₀ (-v₃) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₁; ring

theorem Genos.det_factorization_A2 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₂) v₁ (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₁) (-v₂) v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₂; ring

theorem Genos.det_factorization_A3 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₃) v₂ v₁ v₀ (-v₂) (-v₃)
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₃; ring

theorem Genos.det_from_charDet_H (v₀ v₁ v₂ v₃ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ 0 =
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ := by
  unfold Genos.charDet₀ Genos.det4 Genos.det3; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART III: Euler's four-square identity
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) *
    (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by
  unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART IV: Cross-product and Walsh convolution
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.cross_product_03 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₁^2)^2 - (v₂^2 + v₃^2)^2 := by
  unfold Genos.h₀ Genos.h₃; ring

theorem Genos.cross_product_12 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₁^2)^2 - (v₂^2 - v₃^2)^2 := by
  unfold Genos.h₁ Genos.h₂; ring

theorem Genos.walsh_convolution (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 - v₁^4 + v₂^4 - v₃^4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART V: Composition algebra norm identities
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.brahmagupta_two_square (a₀ a₁ b₀ b₁ : R) :
    (Genos.cmul_re a₀ a₁ b₀ b₁)^2 +
    (Genos.cmul_im a₀ a₁ b₀ b₁)^2 =
    (a₀^2 + a₁^2) * (b₀^2 + b₁^2) := by
  unfold Genos.cmul_re Genos.cmul_im; ring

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
    (b₀^2 + b₁^2 + b₂^2 + b₃^2 + b₄^2 + b₅^2 + b₆^2 + b₇^2) := by
  unfold Genos.omul₀ Genos.omul₁ Genos.omul₂ Genos.omul₃
         Genos.omul₄ Genos.omul₅ Genos.omul₆ Genos.omul₇; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART VI: Right-multiplication determinant factorization
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.det_right_H (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ (-v₁) v₀ (-v₃) v₂
         (-v₂) v₃ v₀ (-v₁) (-v₃) (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀; ring

theorem Genos.det_right_A1 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ (-v₃) v₀ (-v₁) v₂
         (-v₂) v₃ v₀ (-v₁) v₁ (-v₂) (-v₃) v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₁; ring

theorem Genos.det_right_A2 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ v₂ v₀ (-v₃) (-v₁)
         (-v₁) v₃ v₀ (-v₂) (-v₃) (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₂; ring

theorem Genos.det_right_A3 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₁ v₂ v₃ (-v₁) v₀ (-v₃) v₂
         v₃ (-v₂) v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART VII: Clifford relations for ℍ
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.clifford_e1_sq :
    Genos.qmul₀ 0 1 0 0 0 1 0 0 = (-1 : R) ∧
    Genos.qmul₁ 0 1 0 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₂ 0 1 0 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₃ 0 1 0 0 0 1 0 0 = (0 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₁; ring
  constructor
  · unfold Genos.qmul₂; ring
  · unfold Genos.qmul₃; ring

theorem Genos.clifford_e2_sq :
    Genos.qmul₀ 0 0 1 0 0 0 1 0 = (-1 : R) ∧
    Genos.qmul₁ 0 0 1 0 0 0 1 0 = (0 : R) ∧
    Genos.qmul₂ 0 0 1 0 0 0 1 0 = (0 : R) ∧
    Genos.qmul₃ 0 0 1 0 0 0 1 0 = (0 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₁; ring
  constructor
  · unfold Genos.qmul₂; ring
  · unfold Genos.qmul₃; ring

theorem Genos.clifford_e3_sq :
    Genos.qmul₀ 0 0 0 1 0 0 0 1 = (-1 : R) ∧
    Genos.qmul₁ 0 0 0 1 0 0 0 1 = (0 : R) ∧
    Genos.qmul₂ 0 0 0 1 0 0 0 1 = (0 : R) ∧
    Genos.qmul₃ 0 0 0 1 0 0 0 1 = (0 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₁; ring
  constructor
  · unfold Genos.qmul₂; ring
  · unfold Genos.qmul₃; ring

theorem Genos.clifford_anticomm_12 :
    Genos.qmul₀ 0 1 0 0 0 0 1 0 + Genos.qmul₀ 0 0 1 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₁ 0 1 0 0 0 0 1 0 + Genos.qmul₁ 0 0 1 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₂ 0 1 0 0 0 0 1 0 + Genos.qmul₂ 0 0 1 0 0 1 0 0 = (0 : R) ∧
    Genos.qmul₃ 0 1 0 0 0 0 1 0 + Genos.qmul₃ 0 0 1 0 0 1 0 0 = (0 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₁; ring
  constructor
  · unfold Genos.qmul₂; ring
  · unfold Genos.qmul₃; ring

theorem Genos.clifford_anticomm_13 :
    Genos.qmul₀ 0 1 0 0 0 0 0 1 + Genos.qmul₀ 0 0 0 1 0 1 0 0 = (0 : R) ∧
    Genos.qmul₁ 0 1 0 0 0 0 0 1 + Genos.qmul₁ 0 0 0 1 0 1 0 0 = (0 : R) ∧
    Genos.qmul₂ 0 1 0 0 0 0 0 1 + Genos.qmul₂ 0 0 0 1 0 1 0 0 = (0 : R) ∧
    Genos.qmul₃ 0 1 0 0 0 0 0 1 + Genos.qmul₃ 0 0 0 1 0 1 0 0 = (0 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₁; ring
  constructor
  · unfold Genos.qmul₂; ring
  · unfold Genos.qmul₃; ring

theorem Genos.clifford_anticomm_23 :
    Genos.qmul₀ 0 0 1 0 0 0 0 1 + Genos.qmul₀ 0 0 0 1 0 0 1 0 = (0 : R) ∧
    Genos.qmul₁ 0 0 1 0 0 0 0 1 + Genos.qmul₁ 0 0 0 1 0 0 1 0 = (0 : R) ∧
    Genos.qmul₂ 0 0 1 0 0 0 0 1 + Genos.qmul₂ 0 0 0 1 0 0 1 0 = (0 : R) ∧
    Genos.qmul₃ 0 0 1 0 0 0 0 1 + Genos.qmul₃ 0 0 0 1 0 0 1 0 = (0 : R) := by
  constructor
  · unfold Genos.qmul₀; ring
  constructor
  · unfold Genos.qmul₁; ring
  constructor
  · unfold Genos.qmul₂; ring
  · unfold Genos.qmul₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART VIII: B(γ) doubling determinant
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.B_gamma_det (aᵣ aᵢ bᵣ bᵢ gᵣ gᵢ : R) :
    Genos.B_det aᵣ aᵢ bᵣ bᵢ gᵣ gᵢ =
    (aᵣ^2 + aᵢ^2)^2 - (gᵣ^2 + gᵢ^2) * (bᵣ^2 + bᵢ^2)^2 := by
  unfold Genos.B_det Genos.det4 Genos.det3; ring

-- ═══════════════════════════════════════════════════════════════════
-- PART IX: Spectral gap decomposition
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.gap₁_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ = 2 * v₁ ^ 2 + 2 * v₃ ^ 2 := by
  unfold Genos.gap₁ Genos.h₀ Genos.h₁; ring

theorem Genos.gap₂_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₂ v₀ v₁ v₂ v₃ = 2 * v₁ ^ 2 + 2 * v₂ ^ 2 := by
  unfold Genos.gap₂ Genos.h₀ Genos.h₂; ring

theorem Genos.gap₃_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₃ v₀ v₁ v₂ v₃ = 2 * v₂ ^ 2 + 2 * v₃ ^ 2 := by
  unfold Genos.gap₃ Genos.h₀ Genos.h₃; ring

theorem Genos.gap_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ + Genos.gap₂ v₀ v₁ v₂ v₃ +
    Genos.gap₃ v₀ v₁ v₂ v₃ = 4 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by
  unfold Genos.gap₁ Genos.gap₂ Genos.gap₃ Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.gap_inversion₁ (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ - Genos.gap₁ v₀ v₁ v₂ v₃ := by
  unfold Genos.gap₁; ring

theorem Genos.gap_inversion₂ (v₀ v₁ v₂ v₃ : R) :
    Genos.h₂ v₀ v₁ v₂ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ - Genos.gap₂ v₀ v₁ v₂ v₃ := by
  unfold Genos.gap₂; ring

theorem Genos.gap_inversion₃ (v₀ v₁ v₂ v₃ : R) :
    Genos.h₃ v₀ v₁ v₂ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ - Genos.gap₃ v₀ v₁ v₂ v₃ := by
  unfold Genos.gap₃; ring

theorem Genos.gap₁_scalar_indep (v₀ v₀' v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ = Genos.gap₁ v₀' v₁ v₂ v₃ := by
  unfold Genos.gap₁ Genos.h₀ Genos.h₁; ring

theorem Genos.gap₂_scalar_indep (v₀ v₀' v₁ v₂ v₃ : R) :
    Genos.gap₂ v₀ v₁ v₂ v₃ = Genos.gap₂ v₀' v₁ v₂ v₃ := by
  unfold Genos.gap₂ Genos.h₀ Genos.h₂; ring

theorem Genos.gap₃_scalar_indep (v₀ v₀' v₁ v₂ v₃ : R) :
    Genos.gap₃ v₀ v₁ v₂ v₃ = Genos.gap₃ v₀' v₁ v₂ v₃ := by
  unfold Genos.gap₃ Genos.h₀ Genos.h₃; ring

theorem Genos.gap_product_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ * Genos.gap₂ v₀ v₁ v₂ v₃ +
    Genos.gap₂ v₀ v₁ v₂ v₃ * Genos.gap₃ v₀ v₁ v₂ v₃ +
    Genos.gap₃ v₀ v₁ v₂ v₃ * Genos.gap₁ v₀ v₁ v₂ v₃ =
    12 * (v₁ ^ 2 * v₂ ^ 2 + v₂ ^ 2 * v₃ ^ 2 + v₃ ^ 2 * v₁ ^ 2) +
    4 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4) := by
  unfold Genos.gap₁ Genos.gap₂ Genos.gap₃ Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

end -- public section (Parts I–IX, generic CommRing R)
