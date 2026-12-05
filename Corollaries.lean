module

/-
Corollaries.lean — 43 corollaries derived from the 12 core theorems.
These are NOT part of the Palomar-registered submission.
CorollariesSol.lean contains all proofs (0 sorry).

Twelve groups, ordered from classical to novel:

   1. Composition norms      — Brahmagupta (ℂ), Degen (𝕆), Euler (ℍ)
   2. Determinant structure   — det(L_v) = ĥ₀², bridge to charDet, cross-products
   3. Spectral gaps           — Δ_k = ĥ₀−ĥ_k as sums of squares, Pythagorean norm
   4. P(x;v) structure        — e₃ (chirality), e₄ (topology), bilinear Parseval
   5. Walsh sum               — ĥ₀+ĥ₁+ĥ₂+ĥ₃ = 4v₀² (demoted from core)
   6. Completeness            — det A₁/A₂/A₃ + Cayley-Hamilton for ℍ
   7. Hadamard orthogonality  — S_H·S_Hᵀ = 4·I₄ (all 4 components)
   8. Chirality               — S_H ≠ S_Hᵀ (witness)
   9. S₃ symmetry             — Weyl group: transpositions of (v₁,v₂,v₃) permute (ĥ₁,ĥ₂,ĥ₃)
  10. Spectral differences    — ĥᵢ−ĥⱼ = 2(v²−v²) + asymmetry SOS
  11. Derivations & new       — floor product, eigenvalue discriminants, spectral budget
  12. Ordered structure       — ĥ_k ≥ η and timelike positivity (first inequalities)
-/

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Defs

public section

/-!
# Genos: Corollaries of the Spectral Factorization

43 corollaries in **twelve groups**, extending the 12 core theorems.

**Reading guide.** Groups 1–6 are *classical consequences*: composition
norms, determinant structure, spectral gaps, the characteristic polynomial
P(x;v), and completeness (all four Cayley-Hamilton theorems). Groups 7–8
characterize S_H itself: it is Hadamard and **not** symmetric (chiral).
Groups 9–10 explore the **symmetry** of the spectral forms under
permutations of the imaginary coordinates. Group 11 reveals
**inter-theorem relationships**: the floor product, eigenvalue
discriminants, and spectral budget. Group 12 crosses from algebra
to **ordered algebra**: the first inequality theorems (`ĥ_k ≥ η`).

**Proof strategy.** Groups 1–10 are over `CommRing R`, proved by
`unfold ... ; ring`. Group 11 uses `[CommRing R] [LinearOrder R]
[IsStrictOrderedRing R]` and proves inequalities via
`nlinarith [sq_nonneg v]`.
-/

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- Definitions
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

-- Quaternion multiplication (duplicated from core for structural theorems)
@[expose] def Genos.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
@[expose] def Genos.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
@[expose] def Genos.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
@[expose] def Genos.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

-- Walsh–Hadamard transform and transpose (duplicated from core)
@[expose] def Genos.SH₀ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ + w₂ + w₃
@[expose] def Genos.SH₁ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ + w₂ - w₃
@[expose] def Genos.SH₂ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ - w₂ + w₃
@[expose] def Genos.SH₃ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ - w₂ - w₃

@[expose] def Genos.SHT₀ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ + w₂ + w₃
@[expose] def Genos.SHT₁ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ - w₂ + w₃
@[expose] def Genos.SHT₂ (w₀ w₁ w₂ w₃ : R) : R := w₀ + w₁ - w₂ - w₃
@[expose] def Genos.SHT₃ (w₀ w₁ w₂ w₃ : R) : R := w₀ - w₁ + w₂ - w₃

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 1: COMPOSITION ALGEBRA NORM CHAIN  ℂ → ℍ → 𝕆
-- ═══════════════════════════════════════════════════════════════════

/-- **Brahmagupta–Fibonacci** (~246 BC): (a₀²+a₁²)(b₀²+b₁²) = |ab|².
    Norm multiplicativity of ℂ. -/
theorem Genos.brahmagupta_two_square (a₀ a₁ b₀ b₁ : R) :
    (Genos.cmul_re a₀ a₁ b₀ b₁)^2 +
    (Genos.cmul_im a₀ a₁ b₀ b₁)^2 =
    (a₀^2 + a₁^2) * (b₀^2 + b₁^2) := by sorry

/-- **Degen's eight-square** (1818): (Σaᵢ²)(Σbᵢ²) = Σcᵢ².
    Norm multiplicativity of 𝕆. Completes {ℂ,ℍ,𝕆}. -/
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
    (b₀^2 + b₁^2 + b₂^2 + b₃^2 + b₄^2 + b₅^2 + b₆^2 + b₇^2) := by sorry

/-- **Euler four-square** (1748): (Σuᵢ²)(Σwᵢ²) = Σ(u·w)ᵢ².
    Norm multiplicativity of ℍ. Demoted from core to corollary
    during the Part II–III restructuration. -/
theorem Genos.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)^2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 2: DETERMINANT & SPECTRAL STRUCTURE
-- ═══════════════════════════════════════════════════════════════════

/-- ℍ: det(L_v) = ĥ₀² = (Σv_j²)². The quaternion norm is the
    square root of the determinant. -/
theorem Genos.det_factorization_H (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ := by sorry

/-- **Bridge**: charDet₀(v, μ=0) = det(L_v). Links the spectral
    factorization (Part I) to the determinant factorization. -/
theorem Genos.det_from_charDet_H (v₀ v₁ v₂ v₃ : R) :
    Genos.charDet₀ v₀ v₁ v₂ v₃ 0 =
    Genos.det4 v₀ (-v₁) (-v₂) (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ := by sorry

/-- **ĥ₀ĥ₁** = (v₀²+v₂²)² − (v₁²+v₃²)². Difference of squares. -/
theorem Genos.cross_product_01 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₂^2)^2 - (v₁^2 + v₃^2)^2 := by sorry

/-- **ĥ₀ĥ₂** = (v₀²+v₃²)² − (v₁²+v₂²)². Difference of squares. -/
theorem Genos.cross_product_02 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₃^2)^2 - (v₁^2 + v₂^2)^2 := by sorry

/-- **ĥ₀ĥ₃** = (v₀²+v₁²)² − (v₂²+v₃²)². Difference of squares. -/
theorem Genos.cross_product_03 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 + v₁^2)^2 - (v₂^2 + v₃^2)^2 := by sorry

/-- **ĥ₁ĥ₂** = (v₀²−v₁²)² − (v₂²−v₃²)². Split difference of squares. -/
theorem Genos.split_product_12 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₁^2)^2 - (v₂^2 - v₃^2)^2 := by sorry

/-- **ĥ₁ĥ₃** = (v₀²−v₃²)² − (v₂²−v₁²)². Split difference of squares. -/
theorem Genos.split_product_13 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₃^2)^2 - (v₂^2 - v₁^2)^2 := by sorry

/-- **ĥ₂ĥ₃** = (v₀²−v₂²)² − (v₁²−v₃²)². Split difference of squares. -/
theorem Genos.split_product_23 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀^2 - v₂^2)^2 - (v₁^2 - v₃^2)^2 := by sorry

/-- **Walsh convolution (resolvent root 1)**: ĥ₀ĥ₁ + ĥ₂ĥ₃ = 2(S_H·v⁴)₁.
    First root of the resolvent cubic of P(x;v). -/
theorem Genos.walsh_convolution (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 - v₁^4 + v₂^4 - v₃^4) := by sorry

/-- **Resolvent root 2**: ĥ₀ĥ₂ + ĥ₁ĥ₃ = 2(S_H·v⁴)₂.
    Second root of the resolvent cubic. The pairing {02}{13}
    corresponds to element 2 of the Klein four-group. -/
theorem Genos.walsh_convolution_02 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 - v₁^4 - v₂^4 + v₃^4) := by sorry

/-- **Resolvent root 3**: ĥ₀ĥ₃ + ĥ₁ĥ₂ = 2(S_H·v⁴)₃.
    Third root of the resolvent cubic. The pairing {03}{12}
    corresponds to element 3 of the Klein four-group. -/
theorem Genos.walsh_convolution_03 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ =
    2 * (v₀^4 + v₁^4 - v₂^4 - v₃^4) := by sorry

/-- **Third power sum**: p₃ = Σĥ_k³ as explicit polynomial.

    **Proved.** `ĥ₀³+ĥ₁³+ĥ₂³+ĥ₃³ = 4v₀⁶+12v₀²(v₁⁴+v₂⁴+v₃⁴)+24v₁²v₂²v₃²`.
    The Walsh selection rule: only monomials whose imaginary exponents are
    ALL-EVEN or ALL-ODD survive. The ALL-ODD term `24v₁²v₂²v₃²` is the
    **chirality contribution** — it vanishes when any imaginary coord is zero. -/
theorem Genos.power_sum_3 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ ^ 3 +
    Genos.h₁ v₀ v₁ v₂ v₃ ^ 3 +
    Genos.h₂ v₀ v₁ v₂ v₃ ^ 3 +
    Genos.h₃ v₀ v₁ v₂ v₃ ^ 3 =
    4 * v₀ ^ 6 + 12 * v₀ ^ 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4)
    + 24 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 3: SPECTRAL GAPS & PYTHAGOREAN DECOMPOSITION
-- ═══════════════════════════════════════════════════════════════════

/-- **Gap witness**: Δ₁ = 2(v₁²+v₃²). The gap depends only on the
    components whose sign differs between rows 0 and 1 of S_H. -/
theorem Genos.gap₁_sos (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ = 2 * v₁ ^ 2 + 2 * v₃ ^ 2 := by sorry

/-- **Gap sum**: Δ₁+Δ₂+Δ₃ = 4(v₁²+v₂²+v₃²). Each imaginary
    variable contributes to exactly two gaps. -/
theorem Genos.gap_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.gap₁ v₀ v₁ v₂ v₃ + Genos.gap₂ v₀ v₁ v₂ v₃ +
    Genos.gap₃ v₀ v₁ v₂ v₃ = 4 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by sorry

/-- **Pythagorean identity**: ||S_sym·w||² + ||A_H·w||² = 4·||w||².
    The symmetric and antisymmetric parts of S_H are orthogonal
    in the Frobenius sense. -/
theorem Genos.pythagorean_norm (w₀ w₁ w₂ w₃ : R) :
    (Genos.Ssym₀ w₀ w₁ w₂ w₃)^2 + (Genos.Ssym₁ w₀ w₁ w₂ w₃)^2 +
    (Genos.Ssym₂ w₀ w₁ w₂ w₃)^2 + (Genos.Ssym₃ w₀ w₁ w₂ w₃)^2 +
    (Genos.AH₀ w₀ w₁ w₂ w₃)^2 + (Genos.AH₁ w₀ w₁ w₂ w₃)^2 +
    (Genos.AH₂ w₀ w₁ w₂ w₃)^2 + (Genos.AH₃ w₀ w₁ w₂ w₃)^2 =
    4 * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by sorry

/-- **Orthogonality of parts**: ⟨S_sym·w, A_H·w⟩ = 0 for all w. -/
theorem Genos.sym_anti_orthogonal (w₀ w₁ w₂ w₃ : R) :
    Genos.Ssym₀ w₀ w₁ w₂ w₃ * Genos.AH₀ w₀ w₁ w₂ w₃ +
    Genos.Ssym₁ w₀ w₁ w₂ w₃ * Genos.AH₁ w₀ w₁ w₂ w₃ +
    Genos.Ssym₂ w₀ w₁ w₂ w₃ * Genos.AH₂ w₀ w₁ w₂ w₃ +
    Genos.Ssym₃ w₀ w₁ w₂ w₃ * Genos.AH₃ w₀ w₁ w₂ w₃ = 0 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 4: P(x;v) STRUCTURE — the characteristic polynomial
-- P(x;v) = Π(x − ĥ_k) = x⁴ − e₁x³ + e₂x² − e₃x + e₄
-- ═══════════════════════════════════════════════════════════════════

/-- **Chirality formula (e₃)**: the third elementary symmetric polynomial
    of {ĥ₀,ĥ₁,ĥ₂,ĥ₃}. On S² (v₀=0), reduces to 8v₁²v₂²v₃² — the
    square of the imaginary volume form. This is the FIRST coefficient
    of P(x;v) that encodes chirality. -/
theorem Genos.chirality_e3 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 6 - 4 * v₀ ^ 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4) +
    8 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 := by sorry

/-- **Spectral product (e₄)**: the product of all 4 spectral forms,
    as a difference of squares. Vanishes on the 3 Clifford tori
    (zero-divisor geometry). -/
theorem Genos.spectral_product (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ *
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    (v₀ ^ 4 + v₁ ^ 4 - v₂ ^ 4 - v₃ ^ 4) ^ 2 -
    4 * (v₀ ^ 2 * v₁ ^ 2 - v₂ ^ 2 * v₃ ^ 2) ^ 2 := by sorry

/-- **Spectral e₂** — the second elementary symmetric polynomial.

    **Proved.** `Σ_{i<j} ĥᵢ·ĥⱼ = 6v₀⁴ − 2(v₁⁴+v₂⁴+v₃⁴)`.
    This is the **missing coefficient**: e₁ (walsh_sum), e₃ (chirality),
    e₄ (spectral_product) were known; e₂ completes the set.

    **Why.** Newton's identity: e₂ = (e₁² − p₂)/2 where p₂ = Parseval.
    So e₂ = ((4v₀²)² − 4Σv⁴)/2 = 6v₀⁴ − 2Σ'v⁴.

    **Interpretation (over ℝ).** e₂ measures the **interaction energy**
    between the scalar and imaginary parts of the spectrum. -/
theorem Genos.spectral_e2 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₁ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    6 * v₀ ^ 4 - 2 * (v₁ ^ 4 + v₂ ^ 4 + v₃ ^ 4) := by sorry

/-- **THE SPECTRAL POLYNOMIAL** — one identity to rule them all.

    **Proved.** `(x − ĥ₀)(x − ĥ₁)(x − ĥ₂)(x − ĥ₃) = x⁴ − e₁x³ + e₂x² − e₃x + e₄`
    where e₁ = `4v₀²`, e₂ = `6v₀⁴−2Σ'v⁴`, e₃ = chirality, e₄ = spectral product.

    **Why it matters.** This is the CHARACTERISTIC POLYNOMIAL of the spectrum:
    the single polynomial whose roots are exactly {ĥ₀, ĥ₁, ĥ₂, ĥ₃}. Every
    spectral theorem we have proved is a statement about one of its four
    coefficients:
    — `e₁ = 4v₀²` (walsh_sum: **scalar content**)
    — `e₂ = 6v₀⁴−2Σ'v⁴` (spectral_e2: **interaction energy**)
    — `e₃ = 4v₀⁶−4v₀²Σ'v⁴+8v₁²v₂²v₃²` (chirality_e3: **chirality**)
    — `e₄ = (...)²−4(...)²` (spectral_product: **topology**)

    **Interpretation (over ℝ).** The spectrum is the DNA of the Genos:
    P(x;v) = 0 tells you all four spectral forms simultaneously. The
    formal content is the polynomial identity; the physical reading
    requires choosing R = ℝ. -/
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
       - 4 * (v₀ ^ 2 * v₁ ^ 2 - v₂ ^ 2 * v₃ ^ 2) ^ 2) := by sorry

/-- **Bilinear Parseval**: generalizes Parseval (u=v case) to two
    independent vectors. Encodes S_Hᵀ·S_H = 4·I₄ (column orthogonality). -/
theorem Genos.bilinear_parseval (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ u₀ u₁ u₂ u₃ * Genos.h₀ v₀ v₁ v₂ v₃ +
    Genos.h₁ u₀ u₁ u₂ u₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ u₀ u₁ u₂ u₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₃ u₀ u₁ u₂ u₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * (u₀^2 * v₀^2 + u₁^2 * v₁^2 + u₂^2 * v₂^2 + u₃^2 * v₃^2) := by sorry

/-- **Spectral cyclic permutation**: the cyclic permutation
    (v₁,v₂,v₃) → (v₂,v₃,v₁) cyclically permutes (ĥ₁,ĥ₂,ĥ₃)
    while fixing ĥ₀. This is the S_Hᵀ permutation action:
    chirality is a labeling symmetry, not a spectral one. -/
theorem Genos.spectral_cyclic (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₂ v₃ v₁ = Genos.h₂ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₂ v₃ v₁ = Genos.h₃ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₂ v₃ v₁ = Genos.h₁ v₀ v₁ v₂ v₃ := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 5: WALSH SUM (demoted from core)
-- spectral_inversion is now in the core (Part II).
-- ═══════════════════════════════════════════════════════════════════

/-- **Walsh sum** (j=0 case of spectral inversion): the sum of all four
    spectral forms equals 4v₀². This is the column-sum property of S_H.
    Together with spectral_inversion (j=1,2,3, now in core), it proves
    4·v² = S_Hᵀ · ĥ: the Walsh–Hadamard transform is invertible. -/
theorem Genos.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ + Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₂ v₀ v₁ v₂ v₃ + Genos.h₃ v₀ v₁ v₂ v₃ = 4 * v₀ ^ 2 := by sorry

/-- **A₁ det factorization**: det(L_v^(1)) = ĥ₀·ĥ₁ (demoted from core). -/
theorem Genos.det_factorization_A1 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ v₃ (-v₂) (-v₁) v₁ v₀ (-v₃) v₂
         v₂ (-v₁) v₀ (-v₃) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 6: COMPLETENESS — det factorizations + ℍ Cayley-Hamilton
-- ═══════════════════════════════════════════════════════════════════

/-- **A₂ det factorization**: det(L_v^(2)) = ĥ₀·ĥ₂. -/
theorem Genos.det_factorization_A2 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₂) v₁ (-v₃) v₁ v₀ (-v₃) v₂
         v₂ v₃ v₀ (-v₁) v₃ (-v₁) (-v₂) v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ := by sorry

/-- **A₃ det factorization**: det(L_v^(3)) = ĥ₀·ĥ₃. -/
theorem Genos.det_factorization_A3 (v₀ v₁ v₂ v₃ : R) :
    Genos.det4 v₀ (-v₁) (-v₃) v₂ v₁ v₀ (-v₂) (-v₃)
         v₂ v₃ v₀ (-v₁) v₃ (-v₂) v₁ v₀ =
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ := by sorry

/-- **Cayley-Hamilton for ℍ** (double-root version): every quaternion v
    satisfies v⁴ − 4v₀·v³ + (4v₀²+2ĥ₀)·v² − 4v₀ĥ₀·v + ĥ₀²·e₀ = 0.
    The double root ĥ₀ reflects that all three imaginary units are
    equivalent under automorphisms of ℍ. -/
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
    v4₃ - c₃ * v3₃ + c₂ * v2₃ - c₁ * v₃ = 0 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 7: HADAMARD ORTHOGONALITY — S_H·S_Hᵀ = 4·I₄
-- ═══════════════════════════════════════════════════════════════════

/-- **Full Hadamard row-orthogonality**: `S_H · S_Hᵀ = 4·I₄`.

    **Proved.** `(S_H · S_Hᵀ · w)_k = 4·w_k` for all 4 components k.
    This proves S_H is a Hadamard matrix: its rows are mutually
    orthogonal with norm² = 4 (the matrix order). Combined with
    Parseval (core [6/12]), this fully characterizes S_H. -/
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
    4 * w₃ := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 8: CHIRALITY — S_H ≠ S_Hᵀ
-- ═══════════════════════════════════════════════════════════════════

/-- **Chirality witness**: `S_H ≠ S_Hᵀ`.

    **Proved.** `SH₁(0,0,1,0) = 1` but `SHT₁(0,0,1,0) = −1`.
    One concrete evaluation suffices to prove asymmetry. This chirality
    is what produces the twist permutation τ in the spectral floor
    (core [8/12]) and distinguishes the Genos from a symmetric transform. -/
theorem Genos.chirality_witness :
    Genos.SH₁ (0:R) 0 1 0 = (1:R) ∧ Genos.SHT₁ (0:R) 0 1 0 = (-1:R) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 9: S₃ SYMMETRY — Weyl group action
-- Permutations of (v₁,v₂,v₃) permute (ĥ₁,ĥ₂,ĥ₃) while fixing ĥ₀.
-- The 3 transpositions generate S₃ acting on the split spectral forms.
-- Together with spectral_cyclic (Group 4), these prove the full S₃ action.
-- (The identification S₃ = Weyl(A₂) is an interpretation, not formalized.)
-- ═══════════════════════════════════════════════════════════════════

/-- **S₃ swap (v₁↔v₂)**: exchanging v₁ and v₂ swaps ĥ₁ and ĥ₃,
    while fixing ĥ₀ and ĥ₂. This is the Weyl reflection σ₁₂. -/
theorem Genos.spectral_swap_12 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₂ v₁ v₃ = Genos.h₀ v₀ v₁ v₂ v₃ ∧
    Genos.h₁ v₀ v₂ v₁ v₃ = Genos.h₃ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₂ v₁ v₃ = Genos.h₂ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₂ v₁ v₃ = Genos.h₁ v₀ v₁ v₂ v₃ := by sorry

/-- **S₃ swap (v₁↔v₃)**: exchanging v₁ and v₃ swaps ĥ₂ and ĥ₃,
    while fixing ĥ₀ and ĥ₁. This is the Weyl reflection σ₁₃. -/
theorem Genos.spectral_swap_13 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₃ v₂ v₁ = Genos.h₀ v₀ v₁ v₂ v₃ ∧
    Genos.h₁ v₀ v₃ v₂ v₁ = Genos.h₁ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₃ v₂ v₁ = Genos.h₃ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₃ v₂ v₁ = Genos.h₂ v₀ v₁ v₂ v₃ := by sorry

/-- **S₃ swap (v₂↔v₃)**: exchanging v₂ and v₃ swaps ĥ₁ and ĥ₂,
    while fixing ĥ₀ and ĥ₃. This is the Weyl reflection σ₂₃. -/
theorem Genos.spectral_swap_23 (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₃ v₂ = Genos.h₀ v₀ v₁ v₂ v₃ ∧
    Genos.h₁ v₀ v₁ v₃ v₂ = Genos.h₂ v₀ v₁ v₂ v₃ ∧
    Genos.h₂ v₀ v₁ v₃ v₂ = Genos.h₁ v₀ v₁ v₂ v₃ ∧
    Genos.h₃ v₀ v₁ v₃ v₂ = Genos.h₃ v₀ v₁ v₂ v₃ := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 10: SPECTRAL DIFFERENCES & ASYMMETRY
-- The pairwise differences of split spectral forms, and their sum
-- of squares (the algebraic backbone of the asymmetry bound).
-- ═══════════════════════════════════════════════════════════════════

/-- **Spectral gap differences**: the pairwise differences between split
    spectral forms are differences of squared coordinates (via the twist τ).
    ĥ₁−ĥ₂ = 2(v₂²−v₃²), ĥ₂−ĥ₃ = 2(v₃²−v₁²), ĥ₃−ĥ₁ = 2(v₁²−v₂²).
    These identities show that spectral asymmetry is controlled by
    coordinate asymmetry, with a factor of 2. -/
theorem Genos.spectral_gap_diff (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃ = 2 * (v₂ ^ 2 - v₃ ^ 2) ∧
    Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃ = 2 * (v₃ ^ 2 - v₁ ^ 2) ∧
    Genos.h₃ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃ = 2 * (v₁ ^ 2 - v₂ ^ 2) := by sorry

/-- **Asymmetry as sum of squares**: the sum of squared spectral gaps
    equals 4 times the sum of squared coordinate differences. This is
    the algebraic identity behind the asymmetry bound A ≤ 8σ²/9:
    spectral variance = 4 × coordinate variance of v². -/
theorem Genos.asymmetry_sos (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₁ v₀ v₁ v₂ v₃ - Genos.h₂ v₀ v₁ v₂ v₃) ^ 2 +
    (Genos.h₂ v₀ v₁ v₂ v₃ - Genos.h₃ v₀ v₁ v₂ v₃) ^ 2 +
    (Genos.h₃ v₀ v₁ v₂ v₃ - Genos.h₁ v₀ v₁ v₂ v₃) ^ 2 =
    4 * ((v₁ ^ 2 - v₂ ^ 2) ^ 2 + (v₂ ^ 2 - v₃ ^ 2) ^ 2 +
         (v₃ ^ 2 - v₁ ^ 2) ^ 2) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 11: INTER-THEOREM DERIVATIONS & NEW IDENTITIES
-- These theorems show RELATIONSHIPS between parts of the Genos.
-- The spectral floor [8/12] is the master identity: Minkowski [7/12],
-- spectral inversion [5/12], and gap differences all follow from it.
-- ═══════════════════════════════════════════════════════════════════

/-- **Floor product** = `8·v₁²·v₂²·v₃²` (imaginary volume).

    **Proved.** `(ĥ₁−η)(ĥ₂−η)(ĥ₃−η) = 8·v₁²·v₂²·v₃²`.
    The product of the three spectral floor gaps equals 8× the
    "volume" of the imaginary coordinates.

    **Why it matters.** On the imaginary sphere (v₀=0), this equals
    the chirality `e₃`. The spectral floor volume IS the chirality. -/
theorem Genos.floor_product (v₀ v₁ v₂ v₃ : R) :
    (Genos.h₁ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) *
    (Genos.h₂ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) *
    (Genos.h₃ v₀ v₁ v₂ v₃ - (v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) =
    8 * v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 := by sorry

/-- **Eigenvalue discriminant**: `v₀² − ĥ₁ = v₁² − v₂² + v₃²`.

    **Proved.** The eigenvalue discriminant of A₁ is a quadratic form
    of signature (2,1) on the imaginary coordinates. Cyclically:
    `v₀²−ĥ₂ = v₁²+v₂²−v₃²` and `v₀²−ĥ₃ = −v₁²+v₂²+v₃²`.

    **Consequence.** The discriminant is zero when the imaginary coords
    satisfy a "triangle inequality" in the squared variables. -/
theorem Genos.eigenvalue_discriminant (v₀ v₁ v₂ v₃ : R) :
    v₀ ^ 2 - Genos.h₁ v₀ v₁ v₂ v₃ = v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2 ∧
    v₀ ^ 2 - Genos.h₂ v₀ v₁ v₂ v₃ = v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2 ∧
    v₀ ^ 2 - Genos.h₃ v₀ v₁ v₂ v₃ = -(v₁ ^ 2) + v₂ ^ 2 + v₃ ^ 2 := by sorry

/-- **Split discriminant sum**: `(v₀²−ĥ₁)+(v₀²−ĥ₂)+(v₀²−ĥ₃) = v₁²+v₂²+v₃²`.

    **Proved.** The total "spectral budget" of eigenvalue discriminants
    sums to the imaginary norm squared. This is the walsh_sum
    in discriminant language: the four discriminants sum to zero. -/
theorem Genos.split_disc_sum (v₀ v₁ v₂ v₃ : R) :
    (v₀ ^ 2 - Genos.h₁ v₀ v₁ v₂ v₃) +
    (v₀ ^ 2 - Genos.h₂ v₀ v₁ v₂ v₃) +
    (v₀ ^ 2 - Genos.h₃ v₀ v₁ v₂ v₃) =
    v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := by sorry

/-- **Determinant sum** — cross-algebra identity.

    **Proved.** `det(L₀)+det(L₁)+det(L₂)+det(L₃) = 4v₀²·ĥ₀`.
    That is: `ĥ₀²+ĥ₀ĥ₁+ĥ₀ĥ₂+ĥ₀ĥ₃ = ĥ₀·(ĥ₀+ĥ₁+ĥ₂+ĥ₃) = 4v₀²·ĥ₀`.

    **Why.** Combines the det factorizations (det_k = ĥ₀·ĥ_k) with
    the walsh_sum (Σĥ_k = 4v₀²). The first identity that ties
    ALL FOUR algebras together.

    **Interpretation (over ℝ).** The total determinant across all four
    multiplication algebras equals `4E²·‖v‖²`, where E = v₀ is energy
    and ‖v‖² = Σvⱼ² is the Euclidean norm. -/
theorem Genos.det_sum (v₀ v₁ v₂ v₃ : R) :
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₀ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₁ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₂ v₀ v₁ v₂ v₃ +
    Genos.h₀ v₀ v₁ v₂ v₃ * Genos.h₃ v₀ v₁ v₂ v₃ =
    4 * v₀ ^ 2 * Genos.h₀ v₀ v₁ v₂ v₃ := by sorry

end -- public section (41 corollaries, generic CommRing R)

-- ═══════════════════════════════════════════════════════════════════
-- GROUP 12: ORDERED STRUCTURE — inequality theorems
-- Over a LinearOrderedCommRing, the algebraic identity ĥ_k − η = 2v²
-- acquires geometric content: ĥ_k ≥ η (the spectral floor is a floor).
-- These are the FIRST theorems in the Genos framework that use ordering.
-- ═══════════════════════════════════════════════════════════════════

section ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Spectral floor inequality**: over an ordered ring, each split spectral
    form is bounded below by the Minkowski invariant η = v₀²−v₁²−v₂²−v₃².
    Proof: ĥ_k − η = 2·v_{τ(k)}² ≥ 0 since squares are nonneg.
    This is the geometric content of the spectral floor identity.
    Over ℝ with v = (E,p): η = m² (mass squared), and ĥ_k ≥ m² for all k. -/
theorem Genos.spectral_floor_ge (v₀ v₁ v₂ v₃ : R) :
    Genos.h₁ v₀ v₁ v₂ v₃ ≥ v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 ∧
    Genos.h₂ v₀ v₁ v₂ v₃ ≥ v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 ∧
    Genos.h₃ v₀ v₁ v₂ v₃ ≥ v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 := by sorry

/-- **Timelike positivity**: if the Minkowski invariant is nonneg (timelike
    or lightlike: v₀² ≥ v₁²+v₂²+v₃²), then ALL split spectral forms are
    nonneg. This means every split algebra A_k has nonneg determinant
    factor ĥ_k, and in particular det(L_v^(k)) = ĥ₀·ĥ_k ≥ 0.
    Physically: massive particles have all-positive spectral forms. -/
theorem Genos.spectral_timelike_pos (v₀ v₁ v₂ v₃ : R)
    (hη : v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 ≥ 0) :
    Genos.h₁ v₀ v₁ v₂ v₃ ≥ 0 ∧
    Genos.h₂ v₀ v₁ v₂ v₃ ≥ 0 ∧
    Genos.h₃ v₀ v₁ v₂ v₃ ≥ 0 := by sorry

end ordered
