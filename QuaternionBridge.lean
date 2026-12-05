module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Quaternion

/-!
# Quaternion Bridge

Formal proof that the Genos quaternion multiplication `qmul₀–qmul₃`
is **exactly** Mathlib's `Quaternion R` multiplication.

This establishes that algebra A₀ in the spectral factorization is
the standard quaternion algebra ℍ[R] = QuaternionAlgebra R (−1) 0 (−1).
-/

open scoped Quaternion

public section

variable {R : Type*} [CommRing R]

-- ═══════════════════════════════════════════════════════════════════
-- Genos quaternion product (copy from Challenge.lean for independence)
-- ═══════════════════════════════════════════════════════════════════

def Genos.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
def Genos.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
def Genos.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
def Genos.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R :=
    u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

-- ═══════════════════════════════════════════════════════════════════
-- The bridge: Genos product = Mathlib Quaternion product
-- ═══════════════════════════════════════════════════════════════════

/-- Embedding R⁴ → ℍ[R]. -/
def Genos.toQuat (v₀ v₁ v₂ v₃ : R) : ℍ[R] := ⟨v₀, v₁, v₂, v₃⟩

/-- **Quaternion Bridge Theorem.**
    The Genos product (qmul₀, qmul₁, qmul₂, qmul₃) is exactly
    Mathlib's quaternion multiplication on ℍ[R].

    In other words: algebra A₀ from the spectral factorization
    IS the standard quaternion algebra. -/
theorem Genos.qmul_eq_quaternion_mul (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.toQuat (Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)
                 (Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)
                 (Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃)
                 (Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) =
    Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃ := by
  simp only [Genos.toQuat, Genos.qmul₀, Genos.qmul₁, Genos.qmul₂, Genos.qmul₃]
  ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> ring

/-- Component-wise: the real part of the quaternion product. -/
theorem Genos.qmul₀_eq_re (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).re := by
  simp [Genos.toQuat, Genos.qmul₀, QuaternionAlgebra.mk_mul_mk]; ring

/-- Component-wise: the i-part of the quaternion product. -/
theorem Genos.qmul₁_eq_imI (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).imI := by
  simp [Genos.toQuat, Genos.qmul₁, QuaternionAlgebra.mk_mul_mk]; ring

/-- Component-wise: the j-part of the quaternion product. -/
theorem Genos.qmul₂_eq_imJ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).imJ := by
  simp [Genos.toQuat, Genos.qmul₂, QuaternionAlgebra.mk_mul_mk]; ring

/-- Component-wise: the k-part of the quaternion product. -/
theorem Genos.qmul₃_eq_imK (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).imK := by
  simp [Genos.toQuat, Genos.qmul₃, QuaternionAlgebra.mk_mul_mk]

/-- The norm of the Genos product equals Mathlib's normSq. -/
theorem Genos.euler_eq_normSq (u₀ u₁ u₂ u₃ : R) :
    u₀^2 + u₁^2 + u₂^2 + u₃^2 =
    (Genos.toQuat u₀ u₁ u₂ u₃).normSq := by
  simp [Genos.toQuat, Quaternion.normSq_def']

end
