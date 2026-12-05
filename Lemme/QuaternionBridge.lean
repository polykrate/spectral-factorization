module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Quaternion
public import Lemme.Corollaries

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

-- Genos.qmul₀–₃ imported from Lemme.Corollaries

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
  unfold Genos.toQuat Genos.qmul₀ Genos.qmul₁ Genos.qmul₂ Genos.qmul₃
  ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> ring

/-- Component-wise: the real part of the quaternion product. -/
theorem Genos.qmul₀_eq_re (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).re := by
  unfold Genos.toQuat Genos.qmul₀; simp [QuaternionAlgebra.mk_mul_mk]; ring

/-- Component-wise: the i-part of the quaternion product. -/
theorem Genos.qmul₁_eq_imI (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).imI := by
  unfold Genos.toQuat Genos.qmul₁; simp [QuaternionAlgebra.mk_mul_mk]; ring

/-- Component-wise: the j-part of the quaternion product. -/
theorem Genos.qmul₂_eq_imJ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).imJ := by
  unfold Genos.toQuat Genos.qmul₂; simp [QuaternionAlgebra.mk_mul_mk]; ring

/-- Component-wise: the k-part of the quaternion product. -/
theorem Genos.qmul₃_eq_imK (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    Genos.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ =
    (Genos.toQuat u₀ u₁ u₂ u₃ * Genos.toQuat w₀ w₁ w₂ w₃).imK := by
  unfold Genos.toQuat Genos.qmul₃; simp [QuaternionAlgebra.mk_mul_mk]

/-- The norm of the Genos product equals Mathlib's normSq. -/
theorem Genos.euler_eq_normSq (u₀ u₁ u₂ u₃ : R) :
    u₀^2 + u₁^2 + u₂^2 + u₃^2 =
    (Genos.toQuat u₀ u₁ u₂ u₃).normSq := by
  simp [Genos.toQuat, Quaternion.normSq_def']

end
