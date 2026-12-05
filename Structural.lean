module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-
Structural.lean — From computation to structure: the real theorems of the Genos

The 55 existing theorems (12 core + 43 corollaries) are polynomial identities
proved by `ring`. They answer WHAT, not WHY.

This file provides the structural WHY:

  Bloc 1: S_H is a Hadamard matrix (Mathlib Matrix.IsHadamard)
  Bloc 2: S_H is the character table of Z₂×Z₂
  Bloc 3: Spectral forms = Fourier transform of v² over Z₂×Z₂
  Bloc 4: Parseval <-> Hadamard — the genuine structural theorem
  Bloc 5: MOLS(4) — the 3 Latin squares from GF(4) form a complete set

StructuralSol.lean contains all proofs (0 sorry).
-/

open Matrix Finset

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 1: S_H AS A HADAMARD MATRIX
-- ═══════════════════════════════════════════════════════════════════

/-- The Genos sign matrix S_H as a formal `Matrix (Fin 4) (Fin 4) ℤ`.
    This is the character table of Z₂×Z₂, the Walsh–Hadamard matrix of order 4.

    ```
    S_H = ⎡ 1  1  1  1 ⎤
          ⎢ 1 -1  1 -1 ⎥
          ⎢ 1 -1 -1  1 ⎥
          ⎣ 1  1 -1 -1 ⎦
    ``` -/
def Genos.SH_matrix : Matrix (Fin 4) (Fin 4) ℤ := !![
  1,  1,  1,  1;
  1, -1,  1, -1;
  1, -1, -1,  1;
  1,  1, -1, -1]

/-- **Bloc 1 — Main theorem**: S_H is a Hadamard matrix.

    This connects the Genos sign matrix to Mathlib's Hadamard theory.
    It encodes:
    - All entries are ±1 (entries lie in `unitary ℤ`)
    - Row orthogonality: S_H · S_Hᵀ = 4 · I₄
    - Column orthogonality: S_Hᵀ · S_H = 4 · I₄

    Over ℤ, `star = id` so `conjTranspose = transpose`. -/
theorem Genos.SH_isHadamard : Genos.SH_matrix.IsHadamard := by sorry

/-- S_H has ±1 entries. -/
theorem Genos.SH_entries_pm1 (i j : Fin 4) :
    Genos.SH_matrix i j = 1 ∨ Genos.SH_matrix i j = -1 := by sorry

/-- Row orthogonality: S_H · S_Hᵀ = 4 · I₄. -/
theorem Genos.SH_mul_transpose :
    Genos.SH_matrix * Genos.SH_matrix.transpose = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  sorry

/-- Column orthogonality: S_Hᵀ · S_H = 4 · I₄. -/
theorem Genos.SH_transpose_mul :
    Genos.SH_matrix.transpose * Genos.SH_matrix = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  sorry

/-- Chirality: S_H ≠ S_Hᵀ. The matrix is not symmetric: S_H[1,2] = 1 but S_H[2,1] = -1. -/
theorem Genos.SH_ne_transpose : Genos.SH_matrix ≠ Genos.SH_matrix.transpose := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 2: Z₂×Z₂ AND ITS CHARACTER TABLE
-- ═══════════════════════════════════════════════════════════════════

/-- Isomorphism between Fin 4 and Z₂×Z₂ = Fin 2 × Fin 2.
    Maps: 0 ↦ (0,0), 1 ↦ (1,0), 2 ↦ (0,1), 3 ↦ (1,1). -/
def Genos.fin4_to_Z2Z2 : Fin 4 → Fin 2 × Fin 2 :=
  ![((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)),
    ((1 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2))]

/-- Convert (Fin 2 × Fin 2) to Fin 4 via (a,b) ↦ 2a+b, as a lookup table. -/
def Genos.Z2Z2_to_Fin4 : Fin 2 × Fin 2 → Fin 4 :=
  fun g => ![![(0 : Fin 4), 1], ![2, 3]] g.1 g.2

/-- The 4 characters of Z₂×Z₂ as integer-valued functions.
    χ_k(a,b) = (-1)^(k₁·a + k₂·b) where k ↦ (k₁,k₂) via `fin4_to_Z2Z2`.
    Computed concretely as entries of S_H. -/
def Genos.chi (k : Fin 4) (g : Fin 2 × Fin 2) : ℤ :=
  Genos.SH_matrix k (Genos.Z2Z2_to_Fin4 g)

/-- Character orthogonality: ∑_g χ_j(g) · χ_k(g) = 4 · δ_{jk}. -/
theorem Genos.chi_orthogonality (j k : Fin 4) :
    ∑ g : Fin 2 × Fin 2, Genos.chi j g * Genos.chi k g =
    if j = k then 4 else 0 := by sorry

/-- S_H is the character table: S_H[k, j] = χ_k(iso(j)). -/
theorem Genos.SH_eq_character_table (k j : Fin 4) :
    Genos.SH_matrix k j = Genos.chi k (Genos.fin4_to_Z2Z2 j) := by sorry

/-- Characters are multiplicative: χ_k(g + h) = χ_k(g) · χ_k(h),
    where + is the group operation on Z₂×Z₂ (coordinatewise XOR). -/
theorem Genos.chi_multiplicative (k : Fin 4) (g h : Fin 2 × Fin 2) :
    Genos.chi k (g + h) = Genos.chi k g * Genos.chi k h := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 3: SPECTRAL FORMS = FOURIER TRANSFORM
-- ═══════════════════════════════════════════════════════════════════

/-- The spectral form ĥ_k as a matrix-vector product:
    ĥ_k(v) = ∑_j S_H[k,j] · v_j². -/
def Genos.spectral_form (k : Fin 4) (v : Fin 4 → ℤ) : ℤ :=
  ∑ j : Fin 4, Genos.SH_matrix k j * (v j) ^ 2

/-- The spectral form is a Fourier transform: ĥ_k = F[v²]_k
    where F is the Fourier transform over Z₂×Z₂ using character χ_k.

    This says: computing ĥ_k IS computing the k-th Fourier coefficient
    of the function j ↦ v_j² on Z₂×Z₂. -/
theorem Genos.spectral_eq_fourier (k : Fin 4) (v : Fin 4 → ℤ) :
    Genos.spectral_form k v =
    ∑ g : Fin 2 × Fin 2,
      Genos.chi k g * (v (Genos.Z2Z2_to_Fin4 g)) ^ 2 := by sorry

/-- Walsh sum: ĥ₀ + ĥ₁ + ĥ₂ + ĥ₃ = 4v₀².
    This is the zeroth Fourier coefficient: the sum of all characters at the
    identity element equals |G| = 4. -/
theorem Genos.walsh_sum_spectral (v : Fin 4 → ℤ) :
    ∑ k : Fin 4, Genos.spectral_form k v = 4 * (v 0) ^ 2 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 4: THE STRUCTURAL THEOREM — PARSEVAL ↔ HADAMARD
-- ═══════════════════════════════════════════════════════════════════

/-- **The structural theorem (Hadamard → Parseval)**: For ANY Hadamard matrix S
    over ℤ of order n, the Parseval identity holds:

    ∑_k (∑_j S[k,j] · w_j)² = n · ∑_j w_j²

    for all vectors w.

    This is NOT provable by `ring` — it uses the structural property S^T·S = n·I
    from `IsHadamard`. This is the genuine theorem: Hadamard forces Parseval. -/
theorem Genos.hadamard_forces_parseval {n : ℕ} [NeZero n]
    (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.IsHadamard)
    (w : Fin n → ℤ) :
    ∑ k : Fin n, (∑ j : Fin n, S k j * w j) ^ 2 =
    ↑n * ∑ j : Fin n, w j ^ 2 := by sorry

/-- Specialization to n = 4: S_H gives Parseval.
    ∑_k ĥ_k² = 4 · ∑_j v_j⁴. -/
theorem Genos.SH_parseval (v : Fin 4 → ℤ) :
    ∑ k : Fin 4, (Genos.spectral_form k v) ^ 2 =
    4 * ∑ j : Fin 4, (v j) ^ 4 := by sorry

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 5: MOLS(4) — MUTUALLY ORTHOGONAL LATIN SQUARES
-- ═══════════════════════════════════════════════════════════════════

/-- A Latin square: each row and each column is a permutation of Fin 4. -/
def Genos.IsLatinSquare (L : Fin 4 → Fin 4 → Fin 4) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧
  (∀ j, Function.Bijective (fun i => L i j))

/-- Two Latin squares are orthogonal: the map (i,j) ↦ (L₁ i j, L₂ i j)
    is a bijection Fin 4 × Fin 4 → Fin 4 × Fin 4. -/
def Genos.AreOrthogonal (L₁ L₂ : Fin 4 → Fin 4 → Fin 4) : Prop :=
  Function.Bijective (fun p : Fin 4 × Fin 4 => (L₁ p.1 p.2, L₂ p.1 p.2))

/-- M₁ = Klein four-group Cayley table = additive table of GF(4).
    This is L_1(i,j) = 1·i + j = i ⊕ j where ⊕ is XOR.
    Corresponds to algebra 𝔊₀ (quaternions ℍ). -/
def Genos.M1 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- M₂ = GF(4) Latin square: L_ω(i,j) = ω·i + j.
    Uses GF(4) multiplication by ω (primitive element). -/
def Genos.M2 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]]

/-- M₃ = GF(4) Latin square: L_{ω²}(i,j) = ω²·i + j.
    Uses GF(4) multiplication by ω². -/
def Genos.M3 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 0, 3, 2], ![2, 3, 0, 1]]

/-- M₁ is a Latin square. -/
theorem Genos.M1_isLatin : Genos.IsLatinSquare Genos.M1 := by sorry

/-- M₂ is a Latin square. -/
theorem Genos.M2_isLatin : Genos.IsLatinSquare Genos.M2 := by sorry

/-- M₃ is a Latin square. -/
theorem Genos.M3_isLatin : Genos.IsLatinSquare Genos.M3 := by sorry

/-- M₁ and M₂ are orthogonal. -/
theorem Genos.M12_orthogonal : Genos.AreOrthogonal Genos.M1 Genos.M2 := by sorry

/-- M₁ and M₃ are orthogonal. -/
theorem Genos.M13_orthogonal : Genos.AreOrthogonal Genos.M1 Genos.M3 := by sorry

/-- M₂ and M₃ are orthogonal. -/
theorem Genos.M23_orthogonal : Genos.AreOrthogonal Genos.M2 Genos.M3 := by sorry

/-- **Complete set of MOLS(4)**: 3 pairwise orthogonal Latin squares.
    This is the maximum for order 4 (n − 1 = 3).
    They are the 3 non-trivial translates from GF(4):
    M₁ = Klein four-group (base), M₂ = ω-translate, M₃ = ω²-translate.
    This is the combinatorial backbone of the Genos. -/
theorem Genos.complete_MOLS :
    Genos.IsLatinSquare Genos.M1 ∧
    Genos.IsLatinSquare Genos.M2 ∧
    Genos.IsLatinSquare Genos.M3 ∧
    Genos.AreOrthogonal Genos.M1 Genos.M2 ∧
    Genos.AreOrthogonal Genos.M1 Genos.M3 ∧
    Genos.AreOrthogonal Genos.M2 Genos.M3 := by sorry
