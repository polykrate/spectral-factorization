module

/-
Defs.lean — Shared definitions for Challenge.lean and Solution.lean.

Both the challenge (sorry) and the solution (proofs) import this file
so that the Palomar comparator sees identical exported constants.
Definitions live here; theorem *statements* live in Challenge.lean;
theorem *proofs* live in Solution.lean.

Each definition is followed by evaluation / expansion lemmas.
- Concrete evaluations (G.S, G.V4): proved by `rfl`.
- Symbolic expansions (Chapter 2/3): proved by `unfold`+`ring`,
  avoiding `rfl` which triggers module-export constraints when
  instance elaboration differs between def body and lemma statement.
-/

public import Mathlib.Tactic.Ring

public section

-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 1 definitions (over ℤ and Fin 4)
-- ═══════════════════════════════════════════════════════════════════

/-- Hadamard sign matrix S_H — the character table of V₄ = Z₂ × Z₂. -/
def G.S : Fin 4 → Fin 4 → ℤ
  | 0, 0 =>  1 | 0, 1 =>  1 | 0, 2 =>  1 | 0, 3 =>  1
  | 1, 0 =>  1 | 1, 1 => -1 | 1, 2 =>  1 | 1, 3 => -1
  | 2, 0 =>  1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 =>  1
  | 3, 0 =>  1 | 3, 1 =>  1 | 3, 2 => -1 | 3, 3 => -1

@[simp] lemma G.S_0_0 : G.S 0 0 =  1 := by decide
@[simp] lemma G.S_0_1 : G.S 0 1 =  1 := by decide
@[simp] lemma G.S_0_2 : G.S 0 2 =  1 := by decide
@[simp] lemma G.S_0_3 : G.S 0 3 =  1 := by decide
@[simp] lemma G.S_1_0 : G.S 1 0 =  1 := by decide
@[simp] lemma G.S_1_1 : G.S 1 1 = -1 := by decide
@[simp] lemma G.S_1_2 : G.S 1 2 =  1 := by decide
@[simp] lemma G.S_1_3 : G.S 1 3 = -1 := by decide
@[simp] lemma G.S_2_0 : G.S 2 0 =  1 := by decide
@[simp] lemma G.S_2_1 : G.S 2 1 = -1 := by decide
@[simp] lemma G.S_2_2 : G.S 2 2 = -1 := by decide
@[simp] lemma G.S_2_3 : G.S 2 3 =  1 := by decide
@[simp] lemma G.S_3_0 : G.S 3 0 =  1 := by decide
@[simp] lemma G.S_3_1 : G.S 3 1 =  1 := by decide
@[simp] lemma G.S_3_2 : G.S 3 2 = -1 := by decide
@[simp] lemma G.S_3_3 : G.S 3 3 = -1 := by decide

/-- Antisymmetric part doubled: 2A[i,j] = S[i,j] − S[j,i]. -/
def G.twoA (i j : Fin 4) : ℤ := G.S i j - G.S j i

@[simp] lemma G.twoA_eq (i j : Fin 4) :
    G.twoA i j = G.S i j - G.S j i := by unfold G.twoA; ring

/-- V₄ = Z₂² addition table (Cayley table of the Klein four-group). -/
def G.V4 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

@[simp] lemma G.V4_0_0 : G.V4 0 0 = 0 := by decide
@[simp] lemma G.V4_0_1 : G.V4 0 1 = 1 := by decide
@[simp] lemma G.V4_0_2 : G.V4 0 2 = 2 := by decide
@[simp] lemma G.V4_0_3 : G.V4 0 3 = 3 := by decide
@[simp] lemma G.V4_1_0 : G.V4 1 0 = 1 := by decide
@[simp] lemma G.V4_1_1 : G.V4 1 1 = 0 := by decide
@[simp] lemma G.V4_1_2 : G.V4 1 2 = 3 := by decide
@[simp] lemma G.V4_1_3 : G.V4 1 3 = 2 := by decide
@[simp] lemma G.V4_2_0 : G.V4 2 0 = 2 := by decide
@[simp] lemma G.V4_2_1 : G.V4 2 1 = 3 := by decide
@[simp] lemma G.V4_2_2 : G.V4 2 2 = 0 := by decide
@[simp] lemma G.V4_2_3 : G.V4 2 3 = 1 := by decide
@[simp] lemma G.V4_3_0 : G.V4 3 0 = 3 := by decide
@[simp] lemma G.V4_3_1 : G.V4 3 1 = 2 := by decide
@[simp] lemma G.V4_3_2 : G.V4 3 2 = 1 := by decide
@[simp] lemma G.V4_3_3 : G.V4 3 3 = 0 := by decide


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 2 definitions (over any CommRing R)
-- ═══════════════════════════════════════════════════════════════════

variable {R : Type*} [CommRing R]

/-- Spectral form ĥ₀(v) = v₀²+v₁²+v₂²+v₃² (the norm). -/
def G.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2

lemma G.h₀_eq (v₀ v₁ v₂ v₃ : R) :
    G.h₀ v₀ v₁ v₂ v₃ = v₀^2 + v₁^2 + v₂^2 + v₃^2 := by unfold G.h₀; ring

/-- Spectral form ĥ₁(v) = v₀²−v₁²+v₂²−v₃². -/
def G.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2

lemma G.h₁_eq (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ = v₀^2 - v₁^2 + v₂^2 - v₃^2 := by unfold G.h₁; ring

/-- Spectral form ĥ₂(v) = v₀²−v₁²−v₂²+v₃². -/
def G.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2

lemma G.h₂_eq (v₀ v₁ v₂ v₃ : R) :
    G.h₂ v₀ v₁ v₂ v₃ = v₀^2 - v₁^2 - v₂^2 + v₃^2 := by unfold G.h₂; ring

/-- Spectral form ĥ₃(v) = v₀²+v₁²−v₂²−v₃². -/
def G.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

lemma G.h₃_eq (v₀ v₁ v₂ v₃ : R) :
    G.h₃ v₀ v₁ v₂ v₃ = v₀^2 + v₁^2 - v₂^2 - v₃^2 := by unfold G.h₃; ring

/-- 3×3 determinant (Sarrus expansion). -/
def G.det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

lemma G.det3_eq (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) :
    G.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ =
    a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
    a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
    a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁) := by unfold G.det3; ring

/-- 4×4 determinant (cofactor expansion along row 0). -/
def G.det4 (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * G.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * G.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * G.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * G.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

lemma G.det4_eq (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    G.det4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
      a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ =
    a₀₀ * G.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
    a₀₁ * G.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
    a₀₂ * G.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
    a₀₃ * G.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂ := by unfold G.det4; ring

/-- Characteristic polynomial of algebra A₀ = ℍ. -/
def G.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

lemma G.charDet₀_eq (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₀ v₀ v₁ v₂ v₃ μ =
    G.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀) := by unfold G.charDet₀; ring

/-- Characteristic polynomial of algebra A₁ (split). -/
def G.charDet₁ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀)

lemma G.charDet₁_eq (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₁ v₀ v₁ v₂ v₃ μ =
    G.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀) := by unfold G.charDet₁; ring

/-- Characteristic polynomial of algebra A₂ (split). -/
def G.charDet₂ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀)

lemma G.charDet₂_eq (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₂ v₀ v₁ v₂ v₃ μ =
    G.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀) := by unfold G.charDet₂; ring

/-- Characteristic polynomial of algebra A₃ (split). -/
def G.charDet₃ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

lemma G.charDet₃_eq (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₃ v₀ v₁ v₂ v₃ μ =
    G.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀) := by unfold G.charDet₃; ring

/-- Quaternion product component 0 (algebra A₀ = ℍ). -/
def G.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃

lemma G.qmul₀_eq (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    G.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃ := by unfold G.qmul₀; ring

/-- Quaternion product component 1. -/
def G.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂

lemma G.qmul₁_eq (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    G.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂ := by unfold G.qmul₁; ring

/-- Quaternion product component 2. -/
def G.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁

lemma G.qmul₂_eq (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    G.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁ := by unfold G.qmul₂; ring

/-- Quaternion product component 3. -/
def G.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

lemma G.qmul₃_eq (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    G.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀ := by unfold G.qmul₃; ring

/-- A₁ product component 0 (consistent with charDet₁). -/
def G.A1mul₀ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₀*w₀ + v₃*w₁ - v₂*w₂ - v₁*w₃

lemma G.A1mul₀_eq (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) :
    G.A1mul₀ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ =
    v₀*w₀ + v₃*w₁ - v₂*w₂ - v₁*w₃ := by unfold G.A1mul₀; ring

/-- A₁ product component 1. -/
def G.A1mul₁ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₁*w₀ + v₀*w₁ - v₃*w₂ + v₂*w₃

lemma G.A1mul₁_eq (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) :
    G.A1mul₁ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ =
    v₁*w₀ + v₀*w₁ - v₃*w₂ + v₂*w₃ := by unfold G.A1mul₁; ring

/-- A₁ product component 2. -/
def G.A1mul₂ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₂*w₀ - v₁*w₁ + v₀*w₂ - v₃*w₃

lemma G.A1mul₂_eq (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) :
    G.A1mul₂ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ =
    v₂*w₀ - v₁*w₁ + v₀*w₂ - v₃*w₃ := by unfold G.A1mul₂; ring

/-- A₁ product component 3. -/
def G.A1mul₃ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R :=
    v₃*w₀ - v₂*w₁ + v₁*w₂ + v₀*w₃

lemma G.A1mul₃_eq (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) :
    G.A1mul₃ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ =
    v₃*w₀ - v₂*w₁ + v₁*w₂ + v₀*w₃ := by unfold G.A1mul₃; ring


-- ═══════════════════════════════════════════════════════════════════
-- DATA  —  Chapter 3 definitions
-- ═══════════════════════════════════════════════════════════════════

/-- Vacuum quintic: P(u) = 27u⁵ − 133u⁴ + 206u³ − 106u² + 39u − 1. -/
def G.P (u : R) : R := 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1

lemma G.P_eq (u : R) :
    G.P u = 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1 := by
  unfold G.P; ring

end -- close public section
