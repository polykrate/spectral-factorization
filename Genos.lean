module

public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic

/-!
# Genos: Shared definitions for the spectral factorization library

All definitions used by both Challenge.lean and Solution.lean live here.
This avoids definition duplication between modules, which would cause
the comparator to see different internal match-helper names.
-/

public section

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- Walsh–Hadamard spectral forms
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
-- Parametric left-multiplication matrix and spectral form
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.lm (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (c b : Fin 4) : R :=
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

@[expose] def Genos.h_param (k : Fin 4) (v₀ v₁ v₂ v₃ : R) : R :=
  match k with
  | 0 => v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2
  | 1 => v₀ ^ 2 - v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2
  | 2 => v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2
  | 3 => v₀ ^ 2 + v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2

@[expose] def Genos.cp (k : Fin 4) (v₀ v₁ v₂ v₃ μ : R) : R :=
  let m := Genos.lm k v₀ v₁ v₂ v₃
  Genos.det4 (μ - m 0 0) (0 - m 0 1) (0 - m 0 2) (0 - m 0 3)
       (0 - m 1 0) (μ - m 1 1) (0 - m 1 2) (0 - m 1 3)
       (0 - m 2 0) (0 - m 2 1) (μ - m 2 2) (0 - m 2 3)
       (0 - m 3 0) (0 - m 3 1) (0 - m 3 2) (μ - m 3 3)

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

end
