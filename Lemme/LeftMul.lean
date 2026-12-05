module

import Lemme.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# Left Multiplication Matrix — Theorems on the parametric construction

All definitions (`G.lm`, `G.h`, `G.cp`, etc.) live in `Genos.Core`.
This file proves theorems ABOUT those definitions:

- **spectral_factorization**: `∀ k, det(μI − G.lm k v) = (μ²−2v₀μ+ĥ₀)·(μ²−2v₀μ+ĥ_k)`
- **lm_eq_formula**: the flat `G.lm` agrees with the if-then-else formula from G.L and G.S
-/

namespace LeftMul

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- THE PARAMETRIC THEOREM
-- ═══════════════════════════════════════════════════════════════════

/-- **Parametric spectral factorization.**

    For every signed algebra A_k (k ∈ {0,1,2,3}) constructed from
    G.L k and G.S, the characteristic polynomial of the left-multiplication
    matrix factors as:

        det(μI − L_v) = (μ² − 2v₀μ + ĥ₀(v)) · (μ² − 2v₀μ + ĥ_k(v))

    Proof: case-split on k, unfold flat definitions, `ring`. -/
theorem spectral_factorization :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ μ : R),
    G.cp k v₀ v₁ v₂ v₃ μ =
    (μ ^ 2 - 2 * v₀ * μ + G.h 0 v₀ v₁ v₂ v₃) *
    (μ ^ 2 - 2 * v₀ * μ + G.h k v₀ v₁ v₂ v₃)
  | 0, v₀, v₁, v₂, v₃, μ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring
  | 1, v₀, v₁, v₂, v₃, μ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring
  | 2, v₀, v₁, v₂, v₃, μ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring
  | 3, v₀, v₁, v₂, v₃, μ => by simp only [G.cp, G.lm, G.det4, G.det3, G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- INVERSE WALSH-HADAMARD TRANSFORM
-- ═══════════════════════════════════════════════════════════════════

/-- Inverse WHT, j=1: ĥ₀ − ĥ₁ − ĥ₂ + ĥ₃ = 4v₁².
    Together with `walsh_sum` (j=0), these recover each v_j² from the ĥ_k. -/
theorem inverse_walsh_1 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ - G.h 1 v₀ v₁ v₂ v₃ -
    G.h 2 v₀ v₁ v₂ v₃ + G.h 3 v₀ v₁ v₂ v₃ = 4 * v₁ ^ 2 := by
  simp only [G.h]; ring

/-- Inverse WHT, j=2: ĥ₀ + ĥ₁ − ĥ₂ − ĥ₃ = 4v₂². -/
theorem inverse_walsh_2 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ + G.h 1 v₀ v₁ v₂ v₃ -
    G.h 2 v₀ v₁ v₂ v₃ - G.h 3 v₀ v₁ v₂ v₃ = 4 * v₂ ^ 2 := by
  simp only [G.h]; ring

/-- Inverse WHT, j=3: ĥ₀ − ĥ₁ + ĥ₂ − ĥ₃ = 4v₃². -/
theorem inverse_walsh_3 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ - G.h 1 v₀ v₁ v₂ v₃ +
    G.h 2 v₀ v₁ v₂ v₃ - G.h 3 v₀ v₁ v₂ v₃ = 4 * v₃ ^ 2 := by
  simp only [G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- CROSS-PRODUCTS: every ĥ_a · ĥ_b is a difference of two squares
-- ═══════════════════════════════════════════════════════════════════

/-- ĥ₀ĥ₁ = (v₀²+v₂²)² − (v₁²+v₃²)². -/
theorem cross_product_01 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ * G.h 1 v₀ v₁ v₂ v₃ =
    (v₀ ^ 2 + v₂ ^ 2) ^ 2 - (v₁ ^ 2 + v₃ ^ 2) ^ 2 := by
  simp only [G.h]; ring

/-- ĥ₀ĥ₂ = (v₀²+v₃²)² − (v₁²+v₂²)². -/
theorem cross_product_02 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ * G.h 2 v₀ v₁ v₂ v₃ =
    (v₀ ^ 2 + v₃ ^ 2) ^ 2 - (v₁ ^ 2 + v₂ ^ 2) ^ 2 := by
  simp only [G.h]; ring

/-- ĥ₁ĥ₃ = (v₀²−v₃²)² − (v₁²−v₂²)². -/
theorem cross_product_13 (v₀ v₁ v₂ v₃ : R) :
    G.h 1 v₀ v₁ v₂ v₃ * G.h 3 v₀ v₁ v₂ v₃ =
    (v₀ ^ 2 - v₃ ^ 2) ^ 2 - (v₁ ^ 2 - v₂ ^ 2) ^ 2 := by
  simp only [G.h]; ring

/-- ĥ₂ĥ₃ = (v₀²−v₂²)² − (v₁²−v₃²)². -/
theorem cross_product_23 (v₀ v₁ v₂ v₃ : R) :
    G.h 2 v₀ v₁ v₂ v₃ * G.h 3 v₀ v₁ v₂ v₃ =
    (v₀ ^ 2 - v₂ ^ 2) ^ 2 - (v₁ ^ 2 - v₃ ^ 2) ^ 2 := by
  simp only [G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- WALSH AUTO-CORRELATIONS (complementary pairs under V₄)
-- ═══════════════════════════════════════════════════════════════════

/-- ĥ₀ĥ₂ + ĥ₁ĥ₃ = 2(v₀⁴ − v₁⁴ − v₂⁴ + v₃⁴). -/
theorem walsh_convolution_02 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ * G.h 2 v₀ v₁ v₂ v₃ +
    G.h 1 v₀ v₁ v₂ v₃ * G.h 3 v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 4 - v₁ ^ 4 - v₂ ^ 4 + v₃ ^ 4) := by
  simp only [G.h]; ring

/-- ĥ₀ĥ₃ + ĥ₁ĥ₂ = 2(v₀⁴ + v₁⁴ − v₂⁴ − v₃⁴). -/
theorem walsh_convolution_03 (v₀ v₁ v₂ v₃ : R) :
    G.h 0 v₀ v₁ v₂ v₃ * G.h 3 v₀ v₁ v₂ v₃ +
    G.h 1 v₀ v₁ v₂ v₃ * G.h 2 v₀ v₁ v₂ v₃ =
    2 * (v₀ ^ 4 + v₁ ^ 4 - v₂ ^ 4 - v₃ ^ 4) := by
  simp only [G.h]; ring

-- ═══════════════════════════════════════════════════════════════════
-- TRACE OF G.lm
-- ═══════════════════════════════════════════════════════════════════

/-- **Trace of the left-multiplication matrix is 4v₀ for all k.**
    This holds because L_k is reduced (L_k[0,b]=b) and S[0,b]=1,
    so the diagonal entry (b,b) always receives v₀. -/
theorem lm_trace :
    ∀ (k : Fin 4) (v₀ v₁ v₂ v₃ : R),
    G.lm k v₀ v₁ v₂ v₃ 0 0 + G.lm k v₀ v₁ v₂ v₃ 1 1 +
    G.lm k v₀ v₁ v₂ v₃ 2 2 + G.lm k v₀ v₁ v₂ v₃ 3 3 = 4 * v₀
  | 0, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring
  | 1, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring
  | 2, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring
  | 3, v₀, v₁, v₂, v₃ => by simp only [G.lm]; ring

-- ═══════════════════════════════════════════════════════════════════
-- BRIDGE: G.lm agrees with the formula from G.L and G.S
-- ═══════════════════════════════════════════════════════════════════

/-- The if-then-else formula derived from G.L and G.S. -/
def lm_formula (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (c b : Fin 4) : R :=
  (if G.L k 0 b = c then G.S 0 b * v₀ else 0) +
  (if G.L k 1 b = c then G.S 1 b * v₁ else 0) +
  (if G.L k 2 b = c then G.S 2 b * v₂ else 0) +
  (if G.L k 3 b = c then G.S 3 b * v₃ else 0)

/-- The flat definition `G.lm` agrees with the formula from G.L and G.S. -/
theorem lm_eq_formula (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (c b : Fin 4) :
    G.lm k v₀ v₁ v₂ v₃ c b = lm_formula k v₀ v₁ v₂ v₃ c b := by
  fin_cases k <;> fin_cases c <;> fin_cases b <;>
    simp [G.lm, lm_formula, G.L, G.S]

end LeftMul
