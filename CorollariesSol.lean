module

/-
CorollariesSol.lean — Proofs for the 43 corollary theorems (0 sorry).
Every sorry from Corollaries.lean is discharged here.
Groups 1–10 use `unfold ... ; ring`; Group 11 uses `nlinarith [sq_nonneg v]`.
-/

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Defs

public section

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- Definitions (duplicated verbatim from Corollaries.lean)
-- ═══════════════════════════════════════════════════════════════════

@[expose] def Genos.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2
@[expose] def Genos.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2
@[expose] def Genos.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2
@[expose] def Genos.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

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

@[expose] def Genos.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  Genos.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

@[expose] def Genos.cmul_re (a₀ a₁ b₀ b₁ : R) : R := a₀*b₀ - a₁*b₁
@[expose] def Genos.cmul_im (a₀ a₁ b₀ b₁ : R) : R := a₀*b₁ + a₁*b₀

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

@[expose] def Genos.gap₁ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃
@[expose] def Genos.gap₂ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃
@[expose] def Genos.gap₃ (v₀ v₁ v₂ v₃ : R) : R :=
    Genos.h₀ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃

@[expose] def Genos.Ssym₀ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ + w₂ + w₃
@[expose] def Genos.Ssym₁ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁
@[expose] def Genos.Ssym₂ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₂
@[expose] def Genos.Ssym₃ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₃

@[expose] def Genos.AH₀ (_ _ _ _ : R) : R := 0
@[expose] def Genos.AH₁ (_ _ w₂ w₃ : R) : R := w₂ - w₃
@[expose] def Genos.AH₂ (_ w₁ _ w₃ : R) : R := -w₁ + w₃
@[expose] def Genos.AH₃ (_ w₁ w₂ _ : R) : R := w₁ - w₂

@[expose] def Genos.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
@[expose] def Genos.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
@[expose] def Genos.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
@[expose] def Genos.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

@[expose] def Genos.SH₀ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ + w₂ + w₃
@[expose] def Genos.SH₁ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ + w₂ - w₃
@[expose] def Genos.SH₂ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ - w₂ + w₃
@[expose] def Genos.SH₃ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ - w₂ - w₃

@[expose] def Genos.SHT₀ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ + w₂ + w₃
@[expose] def Genos.SHT₁ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ - w₂ + w₃
@[expose] def Genos.SHT₂ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ - w₂ - w₃
@[expose] def Genos.SHT₃ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ + w₂ - w₃

-- ═══════════════════════════════════════════════════════════════════
-- PROOFS (43 corollaries, 0 sorry)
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

theorem Genos.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by
  unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃; ring

theorem Genos.det_factorization_H (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀; ring

theorem Genos.det_from_charDet_H (v₀ v₁ v₂ v₃ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ 0 =
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ := by
  unfold Genos.charDet₀ Genos.det4 Genos.det3; ring

theorem Genos.cross_product_01 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₂^2)^2 - (v₁^2 + v₃^2)^2 := by
  unfold Genos.h₀ Genos.h₁; ring

theorem Genos.cross_product_02 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₃^2)^2 - (v₁^2 + v₂^2)^2 := by
  unfold Genos.h₀ Genos.h₂; ring

theorem Genos.cross_product_03 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₁^2)^2 - (v₂^2 + v₃^2)^2 := by
  unfold Genos.h₀ Genos.h₃; ring

theorem Genos.split_product_12 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₁^2)^2 - (v₂^2 - v₃^2)^2 := by
  unfold Genos.h₁ Genos.h₂; ring

theorem Genos.split_product_13 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₃^2)^2 - (v₂^2 - v₁^2)^2 := by
  unfold Genos.h₁ Genos.h₃; ring

theorem Genos.split_product_23 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₂^2)^2 - (v₁^2 - v₃^2)^2 := by
  unfold Genos.h₂ Genos.h₃; ring

theorem Genos.walsh_convolution (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 - v₁^4 + v₂^4 - v₃^4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.walsh_convolution_02 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 - v₁^4 - v₂^4 + v₃^4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.walsh_convolution_03 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 + v₁^4 - v₂^4 - v₃^4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.power_sum_3 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ ^ 3 +
    Genos.h₁ v₀ v₁ v₂ v₃ ^ 3 +
    Genos.h₂ v₀ v₁ v₂ v₃ ^ 3 +
    Genos.h₃ v₀ v₁ v₂ v₃ ^ 3 =
    4 * v₀ ^ 6 + 12 * v₀ ^ 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4)
    + 24 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.gap₁_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ = 2 * v₁ ^ 2 + 2 * v₃ ^ 2 := by
  unfold Genos.gap₁ Genos.h₀ Genos.h₁; ring

theorem Genos.gap_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ + Genos.gap₂ v₀ v₁ v₂ v₃ +
    Genos.gap₃ v₀ v₁ v₂ v₃ = 4 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by
  unfold Genos.gap₁ Genos.gap₂ Genos.gap₃ Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.pythagorean_norm (w₀ w₁ w₂ w₃ : R) :
    (Genos.Ssym₀ w₀ w₁ w₂ w₃)^2 + (Genos.Ssym₁ w₀ w₁ w₂ w₃)^2 +
    (Genos.Ssym₂ w₀ w₁ w₂ w₃)^2 + (Genos.Ssym₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.AH₀ w₀ w₁ w₂ w₃)^2 + (Genos.AH₁ w₀ w₁ w₂ w₃)^2 +
    (Genos.AH₂ w₀ w₁ w₂ w₃)^2 + (Genos.AH₃ w₀ w₁ w₂ w₃)^2 =
    4 * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by
  unfold Genos.Ssym₀ Genos.Ssym₁ Genos.Ssym₂ Genos.Ssym₃
         Genos.AH₀ Genos.AH₁ Genos.AH₂ Genos.AH₃; ring

theorem Genos.sym_anti_orthogonal (w₀ w₁ w₂ w₃ : R) :
    Genos.Ssym₀ w₀ w₁ w₂ w₃ * Genos.AH₀ w₀ w₁ w₂ w₃ +
    Genos.Ssym₁ w₀ w₁ w₂ w₃ * Genos.AH₁ w₀ w₁ w₂ w₃ +
    Genos.Ssym₂ w₀ w₁ w₂ w₃ * Genos.AH₂ w₀ w₁ w₂ w₃ +
    Genos.Ssym₃ w₀ w₁ w₂ w₃ * Genos.AH₃ w₀ w₁ w₂ w₃ = 0 := by
  unfold Genos.Ssym₀ Genos.Ssym₁ Genos.Ssym₂ Genos.Ssym₃
         Genos.AH₀ Genos.AH₁ Genos.AH₂ Genos.AH₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 4: P(x;v) STRUCTURE
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.chirality_e3 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 6 - 4 * v₀ ^ 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4) +
    8 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.spectral_product (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ *
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀ ^ 4 + v₁ ^ 4 - v₂ ^ 4 - v₃ ^ 4) ^ 2 -
    4 * (v₀ ^ 2 * v₁ ^ 2 - v₂ ^ 2 * v₃ ^ 2) ^ 2 := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.spectral_e2 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    6 * v₀ ^ 4 - 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.spectral_polynomial (v₀ v₁ v₂ v₃ x : R) :
    (x - Genos.h₀ v₀ v₁ v₂ v₃) *
    (x - Genos.h₁ v₀ v₁ v₂ v₃) *
    (x - Genos.h₂ v₀ v₁ v₂ v₃) *
    (x - Genos.h₃ v₀ v₁ v₂ v₃) =
    x ^ 4
    - 4 * v₀ ^ 2 * x ^ 3
    + (6 * v₀ ^ 4 - 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4)) * x ^ 2
    - (4 * v₀ ^ 6 - 4 * v₀ ^ 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4)
       + 8 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2) * x
    + ((v₀ ^ 4 + v₁ ^ 4 - v₂ ^ 4 - v₃ ^ 4) ^ 2
       - 4 * (v₀ ^ 2 * v₁ ^ 2 - v₂ ^ 2 * v₃ ^ 2) ^ 2) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.bilinear_parseval (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ u₀ u₁ u₂ u₃ * Genos.h₀ v₀ v₁ v₂ v₃ +
    Genos.h₁ u₀ u₁ u₂ u₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ u₀ u₁ u₂ u₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₃ u₀ u₁ u₂ u₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * (u₀^2 * v₀^2 + u₁^2 * v₁^2 + u₂^2 * v₂^2 + u₃^2 * v₃^2) := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.spectral_cyclic (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₂ v₃ v₁ = Genos.h₂ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₂ v₃ v₁ = Genos.h₃ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₂ v₃ v₁ = Genos.h₁ v₀ v₁ v₂ v₃ := by
  constructor
  · unfold Genos.h₁ Genos.h₂; ring
  constructor
  · unfold Genos.h₂ Genos.h₃; ring
  · unfold Genos.h₃ Genos.h₁; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 5: WALSH SUM (demoted from core)
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ + Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₀ ^ 2 := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.det_factorization_A1 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₃ (-v₂) (-v₁) v₁ v₀ (-v₃) v₂
         v₂ (-v₁) v₀ (-v₃) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ := by
  unfold Genos.det4 Genos.det3 Genos.h₀ Genos.h₁; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 6: COMPLETENESS
-- ═══════════════════════════════════════════════════════════════════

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

theorem Genos.cayley_hamilton_H (v₀ v₁ v₂ v₃ : R) :
    let v2₀ := Genos.qmul₀ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v2₁ := Genos.qmul₁ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v2₂ := Genos.qmul₂ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v2₃ := Genos.qmul₃ v₀ v₁ v₂ v₃ v₀ v₁ v₂ v₃
    let v3₀ := Genos.qmul₀ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v3₁ := Genos.qmul₁ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v3₂ := Genos.qmul₂ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v3₃ := Genos.qmul₃ v2₀ v2₁ v2₂ v2₃ v₀ v₁ v₂ v₃
    let v4₀ := Genos.qmul₀ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let v4₁ := Genos.qmul₁ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let v4₂ := Genos.qmul₂ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let v4₃ := Genos.qmul₃ v3₀ v3₁ v3₂ v3₃ v₀ v₁ v₂ v₃
    let c₃ := 4 * v₀
    let c₂ := 2 * Genos.h₀ v₀ v₁ v₂ v₃ + 4 * v₀ ^ 2
    let c₁ := 4 * v₀ * Genos.h₀ v₀ v₁ v₂ v₃
    let c₀ := (Genos.h₀ v₀ v₁ v₂ v₃) ^ 2
    v4₀ - c₃ * v3₀ + c₂ * v2₀ - c₁ * v₀ + c₀ = 0 ∧
    v4₁ - c₃ * v3₁ + c₂ * v2₁ - c₁ * v₁ = 0 ∧
    v4₂ - c₃ * v3₂ + c₂ * v2₂ - c₁ * v₂ = 0 ∧
    v4₃ - c₃ * v3₃ + c₂ * v2₃ - c₁ * v₃ = 0 := by
  constructor
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃
         Genos.h₀; ring
  constructor
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃
         Genos.h₀; ring
  constructor
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃
         Genos.h₀; ring
  · unfold Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃
         Genos.h₀; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 7: HADAMARD ORTHOGONALITY
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.hadamard_SHSHt_full (w₀ w₁ w₂ w₃ : R) :
    Genos.SH₀ (Genos.SHT₀ w₀ w₁ w₂ w₃) (Genos.SHT₁ w₀ w₁ w₂ w₃)
              (Genos.SHT₂ w₀ w₁ w₂ w₃) (Genos.SHT₃ w₀ w₁ w₂ w₃) =
    4 * w₀ ∧
    Genos.SH₁ (Genos.SHT₀ w₀ w₁ w₂ w₃) (Genos.SHT₁ w₀ w₁ w₂ w₃)
              (Genos.SHT₂ w₀ w₁ w₂ w₃) (Genos.SHT₃ w₀ w₁ w₂ w₃) =
    4 * w₁ ∧
    Genos.SH₂ (Genos.SHT₀ w₀ w₁ w₂ w₃) (Genos.SHT₁ w₀ w₁ w₂ w₃)
              (Genos.SHT₂ w₀ w₁ w₂ w₃) (Genos.SHT₃ w₀ w₁ w₂ w₃) =
    4 * w₂ ∧
    Genos.SH₃ (Genos.SHT₀ w₀ w₁ w₂ w₃) (Genos.SHT₁ w₀ w₁ w₂ w₃)
              (Genos.SHT₂ w₀ w₁ w₂ w₃) (Genos.SHT₃ w₀ w₁ w₂ w₃) =
    4 * w₃ := by
  constructor
  · unfold Genos.SH₀ Genos.SHT₀ Genos.SHT₁ Genos.SHT₂ Genos.SHT₃; ring
  constructor
  · unfold Genos.SH₁ Genos.SHT₀ Genos.SHT₁ Genos.SHT₂ Genos.SHT₃; ring
  constructor
  · unfold Genos.SH₂ Genos.SHT₀ Genos.SHT₁ Genos.SHT₂ Genos.SHT₃; ring
  · unfold Genos.SH₃ Genos.SHT₀ Genos.SHT₁ Genos.SHT₂ Genos.SHT₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 8: CHIRALITY
-- ═══════════════════════════════════════════════════════════════════


theorem Genos.chirality_witness :
    Genos.SH₁ (0:R) 0 1 0 = (1:R) ∧ Genos.SHT₁ (0:R) 0 1 0 = (-1:R) := by
  constructor
  · unfold Genos.SH₁; ring
  · unfold Genos.SHT₁; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 9: S₃ SYMMETRY — Weyl group action
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_swap_12 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₂ v₁ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ ∧
    Genos.h₁ v₀ v₂ v₁ v₃ = Genos.h₃ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₂ v₁ v₃ = Genos.h₂ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₂ v₁ v₃ = Genos.h₁ v₀ v₁ v₂ v₃ := by
  constructor
  · unfold Genos.h₀; ring
  constructor
  · unfold Genos.h₁ Genos.h₃; ring
  constructor
  · unfold Genos.h₂; ring
  · unfold Genos.h₃ Genos.h₁; ring

theorem Genos.spectral_swap_13 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₃ v₂ v₁ = Genos.h₀ v₀ v₁ v₂ v₃ ∧
    Genos.h₁ v₀ v₃ v₂ v₁ = Genos.h₁ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₃ v₂ v₁ = Genos.h₃ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₃ v₂ v₁ = Genos.h₂ v₀ v₁ v₂ v₃ := by
  constructor
  · unfold Genos.h₀; ring
  constructor
  · unfold Genos.h₁; ring
  constructor
  · unfold Genos.h₂ Genos.h₃; ring
  · unfold Genos.h₃ Genos.h₂; ring

theorem Genos.spectral_swap_23 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₃ v₂ = Genos.h₀ v₀ v₁ v₂ v₃ ∧
    Genos.h₁ v₀ v₁ v₃ v₂ = Genos.h₂ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₁ v₃ v₂ = Genos.h₁ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₁ v₃ v₂ = Genos.h₃ v₀ v₁ v₂ v₃ := by
  constructor
  · unfold Genos.h₀; ring
  constructor
  · unfold Genos.h₁ Genos.h₂; ring
  constructor
  · unfold Genos.h₂ Genos.h₁; ring
  · unfold Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 10: SPECTRAL DIFFERENCES & ASYMMETRY
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_gap_diff (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃ = 2 * (v₂ ^ 2 - v₃ ^ 2) ∧
    Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃ = 2 * (v₃ ^ 2 - v₁ ^ 2) ∧
    Genos.h₃ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃ = 2 * (v₁ ^ 2 - v₂ ^ 2) := by
  constructor
  · unfold Genos.h₁ Genos.h₂; ring
  constructor
  · unfold Genos.h₂ Genos.h₃; ring
  · unfold Genos.h₃ Genos.h₁; ring

theorem Genos.asymmetry_sos (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₁ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃) ^ 2 +
    (Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃) ^ 2 +
    (Genos.h₃ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃) ^ 2 =
    4 * ((v₁ ^ 2 - v₂ ^ 2) ^ 2 + (v₂ ^ 2 - v₃ ^ 2) ^ 2 +
         (v₃ ^ 2 - v₁ ^ 2) ^ 2) := by
  unfold Genos.h₁ Genos.h₂ Genos.h₃; ring

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 11: INTER-THEOREM DERIVATIONS & NEW IDENTITIES
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.floor_product (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₁ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) *
    (Genos.h₂ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) *
    (Genos.h₃ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) =
    8 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 := by
  unfold Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.eigenvalue_discriminant (v₀ v₁ v₂ v₃ : R) :
    v₀ ^ 2 - Genos.h₁ v₀ v₁ v₂ v₃ = v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2 ∧
    v₀ ^ 2 - Genos.h₂ v₀ v₁ v₂ v₃ = v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2 ∧
    v₀ ^ 2 - Genos.h₃ v₀ v₁ v₂ v₃ = -(v₁ ^ 2) + v₂ ^ 2 + v₃ ^ 2 := by
  constructor
  · unfold Genos.h₁; ring
  constructor
  · unfold Genos.h₂; ring
  · unfold Genos.h₃; ring

theorem Genos.split_disc_sum (v₀ v₁ v₂ v₃ : R) :
    (v₀ ^ 2 - Genos.h₁ v₀ v₁ v₂ v₃) +
    (v₀ ^ 2 - Genos.h₂ v₀ v₁ v₂ v₃) +
    (v₀ ^ 2 - Genos.h₃ v₀ v₁ v₂ v₃) =
    v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := by
  unfold Genos.h₁ Genos.h₂ Genos.h₃; ring

theorem Genos.det_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 2 * Genos.h₀ v₀ v₁ v₂ v₃ := by
  unfold Genos.h₀ Genos.h₁ Genos.h₂ Genos.h₃; ring

end -- public section (41 corollaries, generic CommRing R)

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 12: ORDERED STRUCTURE — inequality theorems
-- ═══════════════════════════════════════════════════════════════════

section ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem Genos.spectral_floor_ge (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ ≥ v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 ∧
    Genos.h₂ v₀ v₁ v₂ v₃ ≥ v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 ∧
    Genos.h₃ v₀ v₁ v₂ v₃ ≥ v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 := by
  constructor
  · have : Genos.h₁ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₂ ^ 2 := by
      unfold Genos.h₁; ring
    nlinarith [sq_nonneg v₂]
  constructor
  · have : Genos.h₂ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₃ ^ 2 := by
      unfold Genos.h₂; ring
    nlinarith [sq_nonneg v₃]
  · have : Genos.h₃ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) = 2 * v₁ ^ 2 := by
      unfold Genos.h₃; ring
    nlinarith [sq_nonneg v₁]

theorem Genos.spectral_timelike_pos (v₀ v₁ v₂ v₃ : R)
    (hη : v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 ≥ 0) :
    Genos.h₁ v₀ v₁ v₂ v₃ ≥ 0 ∧
    Genos.h₂ v₀ v₁ v₂ v₃ ≥ 0 ∧
    Genos.h₃ v₀ v₁ v₂ v₃ ≥ 0 := by
  obtain ⟨h1, h2, h3⟩ := Genos.spectral_floor_ge v₀ v₁ v₂ v₃
  exact ⟨le_trans hη h1, le_trans hη h2, le_trans hη h3⟩

end ordered
