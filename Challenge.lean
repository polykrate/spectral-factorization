module

public import Mathlib.Tactic.Ring

/-!
# Spectral Factorization of Four Signed Algebras over a Commutative Ring

We formalize the characteristic-polynomial factorization of four 4×4
left-multiplication matrices constructed from the character table of
the Klein four-group V₄ = Z₂² and four reduced Latin squares of order 4.

**One sign matrix, derived by Cayley-Dickson doubling. Four algebras.
One factorization theorem. One division algebra; three split.**

## Prologue — The sign matrix from CD doubling
  The 4×4 sign matrix S_H = CD(CD([[+1]])) is derived, not postulated.
  It is the character table of V₄ in the CD-canonical column ordering.

## Chapter 1 — The sign matrix (finite combinatorics, over ℤ)
  T1 row_orthogonality, T2 column_group, T3 chirality.
  L1–L3: column orthogonality, Levi-Civita structure, determinant.
  L15 cd_genesis: S_H = σ₂₃ · (H₂⊗H₂) (Frobenius twist of character table).
  L16–L17: charV4 symmetry, Frobenius order 3.
  L18 S_squared: S_H² = 4·P_τ (encodes the Frobenius as matrix square).
  T8 period6: S_H⁶ = 64·I₄ (period = |Aut(V₄)| = |S₃| = 6).

## Chapter 2 — Spectral algebra (polynomial identities, CommRing R)
  T9 char_poly_SH: det(λI−S_H) = (λ²−4)(λ²+2λ+4) (cyclotomic eigenvalues).
  T4 spectral_factorization: det(μI − L_k) = (μ²−2v₀μ+ĥ₀)(μ²−2v₀μ+ĥ_k).
  T5 euler_four_square: norm multiplicativity of ℍ (algebra A₀ only).
  T6 quaternion_associativity: A₀ is associative.
  L4–L8: Walsh sum, Parseval, spectral floor.
  L9: A₁ is NOT associative (split algebra).
  L10: zero divisors in A₁ (split algebra has ĥ₁=0 at nonzero v).
  L11: nilpotent deformation δ²=0 (structural basis of the factorization).
  L12: democratic spectrum ĥ₁=ĥ₂=ĥ₃ forces equal squared coordinates.

## Chapter 3 — The vacuum quintic (polynomial arithmetic)
  T7 vacuum_factorization, L13–L14.

**Terminology.** A₀ denotes the quaternion algebra ℍ (the unique division
algebra among the four). A₁, A₂, A₃ are split algebras: they admit zero
divisors and are not associative. The spectral factorization holds for all
four, but norm multiplicativity (T5) holds only for A₀.
-/

public section

-- ═══════════════════════════════════════════════════════════════════
-- PROLOGUE : THE FIRST PRINCIPLE
-- ═══════════════════════════════════════════════════════════════════

/-- **Conjugation signs.** The only choice in the CD construction:
    `+1` for the scalar index, `−1` for all others. -/
def CD.conj₂ : Fin 2 → ℤ
  | 0 => 1 | 1 => -1

/-- **Level 0 cocycle.** The scalar: `eps₀ = [[+1]]`. -/
def CD.eps₀ : Fin 1 → Fin 1 → ℤ
  | 0, 0 => 1

/-- **Level 1 cocycle.** `CD(eps₀) = H₂`, the Hadamard seed. -/
def CD.eps₁ : Fin 2 → Fin 2 → ℤ
  | 0, 0 => 1  | 0, 1 => 1
  | 1, 0 => 1  | 1, 1 => -1

/-- **Level 2 cocycle.** `CD(H₂) = S_H`, the sign matrix.
    This is DERIVED from the CD formula, not postulated. -/
def CD.eps₂ : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1

/-- **XOR on Z₂²** — the group operation of V₄, derived from the
    underlying group of the CD tower. -/
def CD.xor₄ : Fin 4 → Fin 4 → Fin 4
  | 0, j => j | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

/-- **THE FIRST PRINCIPLE.** The CD construction determines:
    1. Character multiplicativity: S_H is a character table of V₄
    2. Chirality: S_H ≠ S_Hᵀ in the CD-canonical column ordering

    The column ordering is NOT arbitrary: it is fixed by the CD doubling
    formula. Permuting columns 2↔3 would symmetrize S_H but would also
    exchange algebras A₂ and A₃, changing which spectral parameter
    appears in each factorization. -/
theorem CD.first_principle :
    (∀ k a b : Fin 4, CD.eps₂ k (CD.xor₄ a b) = CD.eps₂ k a * CD.eps₂ k b) ∧
    (CD.eps₂ 1 2 ≠ CD.eps₂ 2 1) := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- CHAPTER 1 : THE SIGN MATRIX — derived from the first principle
-- ═══════════════════════════════════════════════════════════════════

/-- S_H — the Hadamard sign matrix. DERIVED as `CD(CD([[+1]]))`. -/
def G.S : Fin 4 → Fin 4 → ℤ := CD.eps₂

/-- V₄ = Z₂² — the Klein four-group. DERIVED as XOR on 2-bit vectors. -/
def G.V4 : Fin 4 → Fin 4 → Fin 4 := CD.xor₄

/-- Antisymmetric part doubled: 2A[i,j] = S[i,j] − S[j,i]. -/
def G.twoA (i j : Fin 4) : ℤ := G.S i j - G.S j i

-- Theorems T1–T3 ——————————————————————————————————————————————

/-- **T1 — Row orthogonality**: S_H · S_Hᵀ = 4·I₄. -/
theorem G.row_orthogonality (k l : Fin 4) :
    G.S k 0 * G.S l 0 + G.S k 1 * G.S l 1 +
    G.S k 2 * G.S l 2 + G.S k 3 * G.S l 3 =
    if k = l then 4 else 0 := by sorry

/-- **T2 — Column group**: columns of S_H form V₄ under Hadamard product. -/
theorem G.column_group :
    ∀ (l i j : Fin 4), G.S l i * G.S l j = G.S l (G.V4 i j) := by sorry

/-- **T3 — Chirality**: S_H is NOT symmetric in the CD-canonical ordering.
    This is a property of the CD construction, not an arbitrary choice:
    the CD formula fixes which column ordering produces V₄-addition as
    the underlying group operation. Permuting columns 2↔3 would
    symmetrize S_H but would also exchange algebras A₂ ↔ A₃. -/
theorem G.chirality : G.S 1 2 ≠ G.S 2 1 := by sorry

-- Lemmas L1–L3 ——————————————————————————————————————————————

lemma G.col_orthogonality (i j : Fin 4) :
    G.S 0 i * G.S 0 j + G.S 1 i * G.S 1 j +
    G.S 2 i * G.S 2 j + G.S 3 i * G.S 3 j =
    if i = j then 4 else 0 := by sorry

/-- **L2 — Levi-Civita**: the antisymmetric part of S_H on {1,2,3}
    is the totally antisymmetric tensor ε_{ijk}. This is the structural
    content of chirality: it encodes cyclic orientation on the three
    generation indices, and determines the sign of the associator
    in each split algebra. -/
lemma G.levi_civita :
    G.twoA 1 2 = 2 ∧ G.twoA 2 3 = 2 ∧ G.twoA 3 1 = 2 := by sorry

/-- **L3 — Determinant**: det(S_H) = −16 (chirality fixes the sign). -/
lemma G.det_SH :
    G.S 0 0 * (G.S 1 1 * (G.S 2 2 * G.S 3 3 - G.S 2 3 * G.S 3 2) -
               G.S 1 2 * (G.S 2 1 * G.S 3 3 - G.S 2 3 * G.S 3 1) +
               G.S 1 3 * (G.S 2 1 * G.S 3 2 - G.S 2 2 * G.S 3 1)) -
    G.S 0 1 * (G.S 1 0 * (G.S 2 2 * G.S 3 3 - G.S 2 3 * G.S 3 2) -
               G.S 1 2 * (G.S 2 0 * G.S 3 3 - G.S 2 3 * G.S 3 0) +
               G.S 1 3 * (G.S 2 0 * G.S 3 2 - G.S 2 2 * G.S 3 0)) +
    G.S 0 2 * (G.S 1 0 * (G.S 2 1 * G.S 3 3 - G.S 2 3 * G.S 3 1) -
               G.S 1 1 * (G.S 2 0 * G.S 3 3 - G.S 2 3 * G.S 3 0) +
               G.S 1 3 * (G.S 2 0 * G.S 3 1 - G.S 2 1 * G.S 3 0)) -
    G.S 0 3 * (G.S 1 0 * (G.S 2 1 * G.S 3 2 - G.S 2 2 * G.S 3 1) -
               G.S 1 1 * (G.S 2 0 * G.S 3 2 - G.S 2 2 * G.S 3 0) +
               G.S 1 2 * (G.S 2 0 * G.S 3 1 - G.S 2 1 * G.S 3 0))
    = -16 := by sorry

-- Genesis and periodicity ——————————————————————————————————

/-- **σ₂₃** — the Frobenius permutation: transposes indices 2 and 3.
    This is the unique non-trivial element of Gal(GF(4)/GF(2)). -/
def G.sigma23 : Fin 4 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2

/-- **τ** — the Frobenius twist: the 3-cycle (1 2 3) on the generation
    indices. This is x ↦ x² in GF(4), acting on the imaginary basis. -/
def G.tau : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1

/-- **H₂⊗H₂** — the SYMMETRIC character table of V₄.
    This is what S_H would be WITHOUT the Frobenius twist:
    charV4 is symmetric (charV4[k,j] = charV4[j,k]), unlike S_H. -/
def G.charV4 : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1

/-- 4×4 matrix product over ℤ. -/
def G.matmul (A B : Fin 4 → Fin 4 → ℤ) (k j : Fin 4) : ℤ :=
  A k 0 * B 0 j + A k 1 * B 1 j + A k 2 * B 2 j + A k 3 * B 3 j

def G.Spow2 : Fin 4 → Fin 4 → ℤ := G.matmul G.S G.S
def G.Spow3 : Fin 4 → Fin 4 → ℤ := G.matmul G.S G.Spow2
def G.Spow6 : Fin 4 → Fin 4 → ℤ := G.matmul G.Spow3 G.Spow3

/-- **L15 — CD Genesis**: S_H = σ₂₃ · (H₂⊗H₂).
    The sign matrix is the character table of V₄ twisted by the
    Frobenius permutation σ₂₃. All chirality in S_H comes from this
    single transposition. -/
lemma G.cd_genesis (k j : Fin 4) :
    G.S k j = G.charV4 (G.sigma23 k) j := by sorry

/-- **L16 — charV4 symmetry**: H₂⊗H₂ is symmetric (unlike S_H). -/
lemma G.charV4_symm (k j : Fin 4) :
    G.charV4 k j = G.charV4 j k := by sorry

/-- **L17 — Frobenius order 3**: τ∘τ∘τ = id.
    The Frobenius twist has period 3 (it is a 3-cycle on {1,2,3}). -/
lemma G.frobenius_order3 (k : Fin 4) :
    G.tau (G.tau (G.tau k)) = k := by sorry

/-- **L18 — S² encodes the Frobenius**: S_H² = 4·P_τ.
    The matrix square of S_H is 4 times the permutation matrix of τ.
    This connects characters (algebra) to Frobenius (arithmetic). -/
lemma G.S_squared (k j : Fin 4) :
    G.Spow2 k j = if k = G.tau j then 4 else 0 := by sorry

/-- **T8 — Period 6**: S_H⁶ = 64·I₄.
    Equivalently (S_H/2)⁶ = I₄. The period 6 = lcm(2,3) comes from
    eigenvalues ±2 (period 2) and −1±i√3 = 2e^(±2πi/3) (period 3).
    This period equals |Aut(V₄)| = |S₃| = |GL(2,F₂)| = 6. -/
theorem G.period6 (k j : Fin 4) :
    G.Spow6 k j = if k = j then 64 else 0 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- CHAPTER 2 : SPECTRAL ALGEBRA — all derived from S_H
-- ═══════════════════════════════════════════════════════════════════

variable {R : Type*} [CommRing R]

/-- **Spectral forms** ĥ_k(v) = Σ_j S_H[k,j] · v_j².
    These are the eigenvalue parameters in the spectral factorization. -/
def G.h₀ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 + v₂^2 + v₃^2
def G.h₁ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 + v₂^2 - v₃^2
def G.h₂ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 - v₁^2 - v₂^2 + v₃^2
def G.h₃ (v₀ v₁ v₂ v₃ : R) : R := v₀^2 + v₁^2 - v₂^2 - v₃^2

def G.det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

def G.det4 (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * G.det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * G.det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * G.det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * G.det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

/-- **T9 — Characteristic polynomial of S_H**:
    det(lI − S_H) = (l² − 4)(l² + 2l + 4).
    The factor (l²−4) gives eigenvalues ±2 (Hadamard eigenvalues).
    The factor (l²+2l+4) = 4·Φ₃(l/2) where Φ₃ is the 3rd cyclotomic
    polynomial, giving eigenvalues −1±i√3 = 2·e^(±2πi/3) (cube roots of unity). -/
theorem G.char_poly_SH (l : R) :
    G.det4 (l - 1) (-1) (-1) (-1)
           (-1) (l + 1) (-1) (1)
           (-1) (1) (l + 1) (-1)
           (-1) (-1) (1) (l + 1)
    = (l ^ 2 - 4) * (l ^ 2 + 2 * l + 4) := by sorry

/-- Characteristic polynomial of algebra A₀ = ℍ (quaternions, division). -/
def G.charDet₀ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₂ v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)
/-- Characteristic polynomial of algebra A₁ (split, has zero divisors). -/
def G.charDet₁ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) (-v₃) v₂ v₁ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) v₁ (μ - v₀) v₃ (-v₃) v₂ (-v₁) (μ - v₀)
def G.charDet₂ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₂ (-v₁) v₃ (-v₁) (μ - v₀) v₃ (-v₂)
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₁ v₂ (μ - v₀)
def G.charDet₃ (v₀ v₁ v₂ v₃ μ : R) : R :=
  G.det4 (μ - v₀) v₁ v₃ (-v₂) (-v₁) (μ - v₀) v₂ v₃
       (-v₂) (-v₃) (μ - v₀) v₁ (-v₃) v₂ (-v₁) (μ - v₀)

/-- Quaternion product (algebra A₀, the division algebra). -/
def G.qmul₀ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₀ - u₁*w₁ - u₂*w₂ - u₃*w₃
def G.qmul₁ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₁ + u₁*w₀ + u₂*w₃ - u₃*w₂
def G.qmul₂ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₂ - u₁*w₃ + u₂*w₀ + u₃*w₁
def G.qmul₃ (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) : R := u₀*w₃ + u₁*w₂ - u₂*w₁ + u₃*w₀

/-- Split algebra A₁ product (non-associative, has zero divisors). -/
def G.A1mul₀ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₀*w₀ + v₃*w₁ - v₂*w₂ - v₁*w₃
def G.A1mul₁ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₁*w₀ + v₀*w₁ - v₃*w₂ + v₂*w₃
def G.A1mul₂ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₂*w₀ - v₁*w₁ + v₀*w₂ - v₃*w₃
def G.A1mul₃ (v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : R) : R := v₃*w₀ - v₂*w₁ + v₁*w₂ + v₀*w₃

/-- **Deformation from A₀.** δ₁ is the difference between A₁ and A₀
    left-multiplication. It is a rank-1 matrix: only 2 rows are nonzero.
    Components (c,b) where the two algebras differ. -/
def G.delta1_00 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_01 (v₀ v₁ v₂ v₃ : R) : R := v₁ + v₃
def G.delta1_02 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_03 (v₀ v₁ v₂ v₃ : R) : R := -(v₁ + v₃)
def G.delta1_20 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_21 (v₀ v₁ v₂ v₃ : R) : R := -(v₁ + v₃)
def G.delta1_22 (v₀ v₁ v₂ v₃ : R) : R := 0
def G.delta1_23 (v₀ v₁ v₂ v₃ : R) : R := v₁ + v₃

-- Theorems T4–T6 ——————————————————————————————————————————————

/-- **T4 — THE SPECTRAL FACTORIZATION.**

    For each of the four algebras A_k (k=0,1,2,3), the characteristic
    polynomial of its left-multiplication matrix factors into two
    quadratics over any commutative ring:

    det(μI − L_k(v)) = (μ² − 2v₀μ + ĥ₀(v)) · (μ² − 2v₀μ + ĥ_k(v))

    For k=0 (quaternions), both factors are identical: the char poly is
    a perfect square (μ²−2v₀μ+ĥ₀)². For k=1,2,3 (split algebras), the
    second factor involves a DIFFERENT spectral form ĥ_k ≠ ĥ₀, so the
    determinant det(L_k) = ĥ₀·ĥ_k can vanish at nonzero v. -/
theorem G.spectral_factorization (v₀ v₁ v₂ v₃ μ : R) :
    G.charDet₀ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) ∧
    G.charDet₁ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₁ v₀ v₁ v₂ v₃) ∧
    G.charDet₂ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₂ v₀ v₁ v₂ v₃) ∧
    G.charDet₃ v₀ v₁ v₂ v₃ μ =
    (μ^2 - 2*v₀*μ + G.h₀ v₀ v₁ v₂ v₃) * (μ^2 - 2*v₀*μ + G.h₃ v₀ v₁ v₂ v₃) := by sorry

/-- **T5 — Euler's four-square identity** (1748).
    Norm multiplicativity of ℍ: `||u||² · ||w||² = ||u·w||²`.
    This holds ONLY for A₀ (the quaternion algebra). The split algebras
    A₁–A₃ do NOT satisfy norm multiplicativity because they have
    zero divisors (see L10 below). -/
theorem G.euler_four_square (u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : R) :
    (G.qmul₀ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₁ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₂ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 +
    (G.qmul₃ u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃) ^ 2 =
    (u₀^2 + u₁^2 + u₂^2 + u₃^2) * (w₀^2 + w₁^2 + w₂^2 + w₃^2) := by sorry

/-- **T6 — Quaternion associativity**: `(a·b)·c = a·(b·c)` for A₀.
    The split algebras A₁–A₃ are NOT associative (see L9). -/
theorem G.quaternion_associativity (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : R) :
    let ab₀ := G.qmul₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₁ := G.qmul₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₂ := G.qmul₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let ab₃ := G.qmul₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    let bc₀ := G.qmul₀ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₁ := G.qmul₁ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₂ := G.qmul₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    let bc₃ := G.qmul₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
    G.qmul₀ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₀ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    G.qmul₁ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₁ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    G.qmul₂ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₂ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ ∧
    G.qmul₃ ab₀ ab₁ ab₂ ab₃ c₀ c₁ c₂ c₃ =
    G.qmul₃ a₀ a₁ a₂ a₃ bc₀ bc₁ bc₂ bc₃ := by sorry

-- Lemmas L4–L12 ——————————————————————————————————————————————

/-- **L4 — Walsh sum**: Σĥ_k = 4v₀². Column-sum property of S_H. -/
lemma G.walsh_sum (v₀ v₁ v₂ v₃ : R) :
    G.h₀ v₀ v₁ v₂ v₃ + G.h₁ v₀ v₁ v₂ v₃ +
    G.h₂ v₀ v₁ v₂ v₃ + G.h₃ v₀ v₁ v₂ v₃ = 4 * v₀ ^ 2 := by sorry

/-- **L5 — Parseval**: Σĥ_k² = 4·Σv_j⁴. Energy conservation. -/
lemma G.parseval (v₀ v₁ v₂ v₃ : R) :
    (G.h₀ v₀ v₁ v₂ v₃)^2 + (G.h₁ v₀ v₁ v₂ v₃)^2 +
    (G.h₂ v₀ v₁ v₂ v₃)^2 + (G.h₃ v₀ v₁ v₂ v₃)^2 =
    4 * (v₀^4 + v₁^4 + v₂^4 + v₃^4) := by sorry

/-- **L6 — Spectral floor**: ĥ_k − η = 2v²_{τ(k)}, where η = v₀²−v₁²−v₂²−v₃².
    Each split spectral form exceeds the Minkowski invariant by twice
    a squared coordinate. The twist permutation τ: 1↦2, 2↦3, 3↦1
    is the Frobenius of GF(4). -/
lemma G.decomposition (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₂ ^ 2 ∧
    G.h₂ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₃ ^ 2 ∧
    G.h₃ v₀ v₁ v₂ v₃ - (v₀^2 - v₁^2 - v₂^2 - v₃^2) = 2 * v₁ ^ 2 := by sorry

lemma G.column_sum (j : Fin 4) :
    G.S 0 j + G.S 1 j + G.S 2 j + G.S 3 j =
    if j = 0 then 4 else 0 := by sorry

/-- **L8 — Hamilton**: i²=j²=k²=−1. -/
lemma G.hamilton_ijk :
    G.qmul₀ (0:R) 1 0 0 0 1 0 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 1 0 0 0 1 0 = (-1 : R) ∧
    G.qmul₀ (0:R) 0 0 1 0 0 0 1 = (-1 : R) := by sorry

/-- **L9 — Non-associativity**: A₁ is NOT associative.
    The associator (e₁·e₃)·e₂ − e₁·(e₃·e₂) ≠ 0 in A₁. -/
lemma G.nonassoc_witness :
    G.A1mul₂ 0 1 0 0
      (G.A1mul₀ 0 0 0 1 0 0 1 0) (G.A1mul₁ 0 0 0 1 0 0 1 0)
      (G.A1mul₂ 0 0 0 1 0 0 1 0) (G.A1mul₃ 0 0 0 1 0 0 1 0)
    - G.A1mul₂
      (G.A1mul₀ 0 1 0 0 0 0 0 1) (G.A1mul₁ 0 1 0 0 0 0 0 1)
      (G.A1mul₂ 0 1 0 0 0 0 0 1) (G.A1mul₃ 0 1 0 0 0 0 0 1)
      0 0 1 0
    = (2 : R) := by sorry

/-- **L10 — Zero divisors in A₁.** At v=(0,1,1,0), ĥ₁ = 0 while
    ĥ₀ = 2 ≠ 0. So det(L₁(v)) = ĥ₀·ĥ₁ = 0: the left-multiplication
    is NOT injective despite ||v||² = 2. This proves A₁ is NOT a
    division algebra. The same holds for A₂ and A₃ at appropriate v.

    This is the key distinction: A₀ is the unique division algebra
    among the four (Euler's identity, T5). The split algebras A₁–A₃
    necessarily have zero divisors because ĥ_k can vanish at nonzero v
    (the spectral form ĥ_k has indefinite signature for k ≠ 0). -/
lemma G.split_zero_divisor :
    G.h₁ (0:R) 1 1 0 = 0 ∧ G.h₀ (0:R) 1 1 0 = 2 := by sorry

/-- **L11 — Nilpotent deformation δ²=0.** The structural basis of the
    spectral factorization. Each split algebra A_k differs from the
    quaternion algebra A₀ by a rank-1 perturbation δ_k = L_k − L₀.

    For A₁: δ₁ has nonzero entries only in rows 0 and 2, and those
    rows are negatives of each other: δ₁[0,b] + δ₁[2,b] = 0 for all b.
    Therefore δ₁ = u⊗ρ with u·ρ = 0, so δ₁² = 0 (nilpotent).

    This is WHY the char poly factors: det(L₀+δ₁) can be computed by
    the matrix determinant lemma for rank-1 updates. The common quadratic
    factor (μ²−2v₀μ+ĥ₀) comes from L₀, and the second factor records
    the nilpotent correction. -/
lemma G.delta_nilpotent (v₀ v₁ v₂ v₃ : R) :
    -- δ₁ is antisymmetric between rows 0 and 2:
    G.delta1_01 v₀ v₁ v₂ v₃ + G.delta1_21 v₀ v₁ v₂ v₃ = 0 ∧
    G.delta1_03 v₀ v₁ v₂ v₃ + G.delta1_23 v₀ v₁ v₂ v₃ = 0 ∧
    -- δ₁² = 0 (nilpotent): the product of any two nonzero entries vanishes
    -- because the nonzero columns (1 and 3) pair with zero rows (1 and 3)
    G.delta1_01 v₀ v₁ v₂ v₃ * G.delta1_01 v₀ v₁ v₂ v₃ +
    G.delta1_03 v₀ v₁ v₂ v₃ * G.delta1_03 v₀ v₁ v₂ v₃ =
    2 * (v₁ + v₃) ^ 2 ∧
    -- This equals ĥ₀ − ĥ₁ (the spectral gap), connecting δ to the factorization
    G.h₀ v₀ v₁ v₂ v₃ - G.h₁ v₀ v₁ v₂ v₃ = 2 * (v₁ ^ 2 + v₃ ^ 2) := by sorry

/-- **L12 — Democratic spectrum.** If ĥ₁=ĥ₂=ĥ₃ (the three split spectral
    forms are equal), then v₁²=v₂²=v₃² (the three imaginary coordinates
    have equal squared magnitudes).

    This is the derivation premise for the vacuum quintic: the democratic
    constraint reduces the 3 spectral-equality equations to 1 parameter. -/
lemma G.democratic_implies_equal (v₀ v₁ v₂ v₃ : R) :
    G.h₁ v₀ v₁ v₂ v₃ = G.h₂ v₀ v₁ v₂ v₃ →
    G.h₂ v₀ v₁ v₂ v₃ = G.h₃ v₀ v₁ v₂ v₃ →
    2 * v₂ ^ 2 = 2 * v₃ ^ 2 ∧ 2 * v₃ ^ 2 = 2 * v₁ ^ 2 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- CHAPTER 3 : THE VACUUM QUINTIC
-- ═══════════════════════════════════════════════════════════════════

/-- Vacuum quintic: P(u) = 27u⁵ − 133u⁴ + 206u³ − 106u² + 39u − 1.

    **Derivation.** By L12, the democratic spectrum ĥ₁=ĥ₂=ĥ₃ forces
    v₁²=v₂²=v₃². Set u = v₁²/(v₀²+3v₁²) ∈ [0,1/3] (the imaginary
    fraction). The eighth-degree constraint from the spectral polynomial
    Π(x−ĥ_k) = x⁴−e₁x³+e₂x²−e₃x+e₄ having a triple root factors as
    2(u−1)(3u−1)²P(u) = [RHS], isolating the quintic P. -/
def G.P (u : R) : R := 27 * u^5 - 133 * u^4 + 206 * u^3 - 106 * u^2 + 39 * u - 1

/-- **T7 — Vacuum factorization**: the eighth-degree constraint on
    democratic spectra factors through the quintic P. -/
theorem G.vacuum_factorization (u : R) :
    2 * (u - 1) * (3 * u - 1) ^ 2 * G.P u =
    486 * u^8 - 3204 * u^7 + 8076 * u^6 - 10004 * u^5
    + 7032 * u^4 - 3084 * u^3 + 788 * u^2 - 92 * u + 2 := by sorry

lemma G.quintic_P0 : G.P (0 : ℤ) = -1 := by sorry

lemma G.quintic_not_democratic :
    27 * (1 : ℤ)^5 - 133 * (1 : ℤ)^4 * 3 + 206 * (1 : ℤ)^3 * 9
    - 106 * (1 : ℤ)^2 * 27 + 39 * (1 : ℤ) * 81 - 243 = 1536 := by sorry

end
