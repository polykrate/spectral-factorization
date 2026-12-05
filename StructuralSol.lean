module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Data.Fintype.Card
public meta import Mathlib.Data.Fintype.Basic
public meta import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

/-
StructuralSol.lean — Proofs for the structural theorems. Target: 0 sorry.
-/

open Matrix Finset

-- ═══════════════════════════════════════════════════════════════════
-- DEFINITIONS (duplicated from Structural.lean for independence)
-- ═══════════════════════════════════════════════════════════════════

def Genos.SH_matrix : Matrix (Fin 4) (Fin 4) ℤ := !![
  1,  1,  1,  1;
  1, -1,  1, -1;
  1, -1, -1,  1;
  1,  1, -1, -1]

def Genos.Z2Z2_to_Fin4 : Fin 2 × Fin 2 → Fin 4 :=
  fun g => ![![(0 : Fin 4), 1], ![2, 3]] g.1 g.2

def Genos.fin4_to_Z2Z2 : Fin 4 → Fin 2 × Fin 2 :=
  ![((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)),
    ((1 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2))]

def Genos.chi (k : Fin 4) (g : Fin 2 × Fin 2) : ℤ :=
  Genos.SH_matrix k (Genos.Z2Z2_to_Fin4 g)

def Genos.spectral_form (k : Fin 4) (v : Fin 4 → ℤ) : ℤ :=
  ∑ j : Fin 4, Genos.SH_matrix k j * (v j) ^ 2

def Genos.IsLatinSquare (L : Fin 4 → Fin 4 → Fin 4) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧
  (∀ j, Function.Bijective (fun i => L i j))

def Genos.AreOrthogonal (L₁ L₂ : Fin 4 → Fin 4 → Fin 4) : Prop :=
  Function.Bijective (fun p : Fin 4 × Fin 4 => (L₁ p.1 p.2, L₂ p.1 p.2))

def Genos.M1 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

def Genos.M2 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]]

def Genos.M3 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 0, 3, 2], ![2, 3, 0, 1]]

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 1: S_H AS A HADAMARD MATRIX — PROOFS
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.SH_entries_pm1 (i j : Fin 4) :
    Genos.SH_matrix i j = 1 ∨ Genos.SH_matrix i j = -1 := by
  fin_cases i <;> fin_cases j <;> simp [Genos.SH_matrix] <;> norm_num

theorem Genos.SH_mul_transpose :
    Genos.SH_matrix * Genos.SH_matrix.transpose = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Genos.SH_matrix] <;> norm_num

theorem Genos.SH_transpose_mul :
    Genos.SH_matrix.transpose * Genos.SH_matrix = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Genos.SH_matrix] <;> norm_num

private theorem Genos.SH_entries_unitary (i j : Fin 4) :
    Genos.SH_matrix i j ∈ unitary ℤ := by
  rw [Unitary.mem_iff]
  fin_cases i <;> fin_cases j <;> simp [Genos.SH_matrix, star_trivial] <;> norm_num

private theorem Genos.SH_conjTranspose_eq_transpose :
    Genos.SH_matrix.conjTranspose = Genos.SH_matrix.transpose := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]

theorem Genos.SH_isHadamard : Genos.SH_matrix.IsHadamard := by
  constructor
  · exact Genos.SH_entries_unitary
  · rw [Genos.SH_conjTranspose_eq_transpose, Genos.SH_mul_transpose]
    simp [Fintype.card_fin]
  · rw [Genos.SH_conjTranspose_eq_transpose, Genos.SH_transpose_mul]
    simp [Fintype.card_fin]

theorem Genos.SH_ne_transpose : Genos.SH_matrix ≠ Genos.SH_matrix.transpose := by
  intro h
  have h12 := congr_fun (congr_fun h (1 : Fin 4)) (2 : Fin 4)
  simp [Genos.SH_matrix, Matrix.transpose_apply] at h12

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 2: Z₂×Z₂ AND ITS CHARACTER TABLE — PROOFS
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.chi_orthogonality (j k : Fin 4) :
    ∑ g : Fin 2 × Fin 2, Genos.chi j g * Genos.chi k g =
    if j = k then 4 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [Genos.chi, Genos.Z2Z2_to_Fin4, Genos.SH_matrix,
    Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem Genos.SH_eq_character_table (k j : Fin 4) :
    Genos.SH_matrix k j = Genos.chi k (Genos.fin4_to_Z2Z2 j) := by
  fin_cases k <;> fin_cases j <;>
    simp [Genos.chi, Genos.fin4_to_Z2Z2, Genos.Z2Z2_to_Fin4, Genos.SH_matrix]

theorem Genos.chi_multiplicative (k : Fin 4) (g h : Fin 2 × Fin 2) :
    Genos.chi k (g + h) = Genos.chi k g * Genos.chi k h := by
  suffices ∀ (k : Fin 4) (g1 g2 h1 h2 : Fin 2),
    Genos.chi k ((g1, g2) + (h1, h2)) = Genos.chi k (g1, g2) * Genos.chi k (h1, h2) by
    exact this k g.1 g.2 h.1 h.2
  native_decide

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 3: SPECTRAL FORMS = FOURIER TRANSFORM — PROOFS
-- ═══════════════════════════════════════════════════════════════════

theorem Genos.spectral_eq_fourier (k : Fin 4) (v : Fin 4 → ℤ) :
    Genos.spectral_form k v =
    ∑ g : Fin 2 × Fin 2,
      Genos.chi k g * (v (Genos.Z2Z2_to_Fin4 g)) ^ 2 := by
  unfold Genos.spectral_form Genos.chi Genos.Z2Z2_to_Fin4 Genos.SH_matrix
  simp only [Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one]
  norm_num
  ring

theorem Genos.walsh_sum_spectral (v : Fin 4 → ℤ) :
    ∑ k : Fin 4, Genos.spectral_form k v = 4 * (v 0) ^ 2 := by
  unfold Genos.spectral_form Genos.SH_matrix
  simp only [Fin.sum_univ_four]
  norm_num
  ring

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 4: THE STRUCTURAL THEOREM — PARSEVAL ↔ HADAMARD — PROOFS
-- ═══════════════════════════════════════════════════════════════════

/-- Column orthogonality from Hadamard, expressed entry-wise. -/
private theorem ortho_entry {n : ℕ} [NeZero n]
    (S : Matrix (Fin n) (Fin n) ℤ) (hS : S.IsHadamard)
    (j l : Fin n) :
    ∑ k : Fin n, S k j * S k l = if j = l then (↑n : ℤ) else 0 := by
  have hconj : S.conjTranspose = S.transpose := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  have hortho : S.transpose * S = (↑n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [← hconj, hS.conjTranspose_mul]; simp [Fintype.card_fin]
  have h := congr_fun (congr_fun hortho j) l
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply] at h
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  -- h : ∑ k, S k j * S k l = ↑n * if j = l then 1 else 0
  rw [h]; split <;> simp

theorem Genos.hadamard_forces_parseval {n : ℕ} [NeZero n]
    (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.IsHadamard)
    (w : Fin n → ℤ) :
    ∑ k : Fin n, (∑ j : Fin n, S k j * w j) ^ 2 =
    ↑n * ∑ j : Fin n, w j ^ 2 := by
  simp_rw [sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hrw : ∀ k j l, S k j * w j * (S k l * w l) = S k j * S k l * (w j * w l) := by
    intros; ring
  simp_rw [hrw]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [fun j => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l => S k j * S k l * (w j * w l))]
  simp_rw [← Finset.sum_mul]
  simp_rw [ortho_entry S hS]
  simp only [ite_mul, one_mul, zero_mul]
  simp_rw [Finset.sum_ite_eq Finset.univ]
  simp only [Finset.mem_univ, ite_true]

theorem Genos.SH_parseval (v : Fin 4 → ℤ) :
    ∑ k : Fin 4, (Genos.spectral_form k v) ^ 2 =
    4 * ∑ j : Fin 4, (v j) ^ 4 := by
  simp only [Genos.spectral_form]
  have h := Genos.hadamard_forces_parseval Genos.SH_matrix Genos.SH_isHadamard
    (fun j => (v j) ^ 2)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  simp_rw [show ∀ j : Fin 4, (v j) ^ 4 = ((v j) ^ 2) ^ 2 from fun j => by ring]
  exact h

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 5: MOLS(4) — PROOFS
-- ═══════════════════════════════════════════════════════════════════

private theorem latin_helper (L : Fin 4 → Fin 4 → Fin 4)
    (h_row_inj : ∀ i a b, L i a = L i b → a = b)
    (h_col_inj : ∀ j a b, L a j = L b j → a = b) :
    Genos.IsLatinSquare L := by
  constructor
  · intro i; exact ⟨h_row_inj i, Finite.surjective_of_injective (h_row_inj i)⟩
  · intro j; exact ⟨h_col_inj j, Finite.surjective_of_injective (h_col_inj j)⟩

private theorem ortho_helper (L₁ L₂ : Fin 4 → Fin 4 → Fin 4)
    (h_inj : ∀ a1 b1 a2 b2, (L₁ a1 b1, L₂ a1 b1) = (L₁ a2 b2, L₂ a2 b2) →
      (a1, b1) = (a2, b2)) :
    Genos.AreOrthogonal L₁ L₂ := by
  refine ⟨fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => ?_, ?_⟩
  · exact h_inj a1 b1 a2 b2 h
  · exact Finite.surjective_of_injective
      (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => h_inj a1 b1 a2 b2 h)

theorem Genos.M1_isLatin : Genos.IsLatinSquare Genos.M1 := by
  apply latin_helper
  · intro i a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [Genos.M1]
  · intro j a b h; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [Genos.M1]

theorem Genos.M2_isLatin : Genos.IsLatinSquare Genos.M2 := by
  apply latin_helper
  · intro i a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [Genos.M2]
  · intro j a b h; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [Genos.M2]

theorem Genos.M3_isLatin : Genos.IsLatinSquare Genos.M3 := by
  apply latin_helper
  · intro i a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [Genos.M3]
  · intro j a b h; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [Genos.M3]

theorem Genos.M12_orthogonal : Genos.AreOrthogonal Genos.M1 Genos.M2 := by
  apply ortho_helper; intro a1 b1 a2 b2 h
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp_all [Genos.M1, Genos.M2]

theorem Genos.M13_orthogonal : Genos.AreOrthogonal Genos.M1 Genos.M3 := by
  apply ortho_helper; intro a1 b1 a2 b2 h
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp_all [Genos.M1, Genos.M3]

theorem Genos.M23_orthogonal : Genos.AreOrthogonal Genos.M2 Genos.M3 := by
  apply ortho_helper; intro a1 b1 a2 b2 h
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp_all [Genos.M2, Genos.M3]

theorem Genos.complete_MOLS :
    Genos.IsLatinSquare Genos.M1 ∧
    Genos.IsLatinSquare Genos.M2 ∧
    Genos.IsLatinSquare Genos.M3 ∧
    Genos.AreOrthogonal Genos.M1 Genos.M2 ∧
    Genos.AreOrthogonal Genos.M1 Genos.M3 ∧
    Genos.AreOrthogonal Genos.M2 Genos.M3 :=
  ⟨Genos.M1_isLatin, Genos.M2_isLatin, Genos.M3_isLatin,
   Genos.M12_orthogonal, Genos.M13_orthogonal, Genos.M23_orthogonal⟩

-- ═══════════════════════════════════════════════════════════════════
-- BLOC 6: DEEPER STRUCTURAL PROPERTIES (from WS1-WS6 exploration)
-- ═══════════════════════════════════════════════════════════════════

/-- S_H² = 4 · P_{(1,1)} where P_{(1,1)} permutes 0↔0, 1↔3, 2↔1, 3↔2.
    This is the "chirality twist": S_H is not symmetric, so S_H² ≠ 4I. -/
theorem Genos.SH_squared :
    Genos.SH_matrix * Genos.SH_matrix = (4 : ℤ) •
    !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply,
    smul_eq_mul, Genos.SH_matrix]
  fin_cases i <;> fin_cases j <;> norm_num

/-- det(S_H) = -16, which follows from |det|² = 4⁴ = 256 and the sign. -/
theorem Genos.SH_det :
    Matrix.det Genos.SH_matrix = -16 := by native_decide

/-- The permutation matrices P_g of the regular representation of Z₂². -/
def Genos.perm_matrix (g : Fin 2 × Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    if Genos.Z2Z2_to_Fin4 (Genos.fin4_to_Z2Z2 i + g) = j then 1 else 0

/-- S_H diagonalizes P_g: S_H · P_g · S_Hᵀ/4 = diag(χ₀(g),...,χ₃(g)).
    We state this for each of the 4 group elements. -/
theorem Genos.SH_diag_Pg_00 :
    Genos.SH_matrix * Genos.perm_matrix ((0 : Fin 2), (0 : Fin 2)) *
    Genos.SH_matrix.transpose =
    (4 : ℤ) • Matrix.diagonal (fun k => Genos.chi k ((0 : Fin 2), (0 : Fin 2))) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Genos.SH_matrix, Genos.perm_matrix, Matrix.of_apply,
    Genos.Z2Z2_to_Fin4, Genos.fin4_to_Z2Z2, Genos.chi]
  fin_cases i <;> fin_cases j <;> norm_num

theorem Genos.SH_diag_Pg_01 :
    Genos.SH_matrix * Genos.perm_matrix ((0 : Fin 2), (1 : Fin 2)) *
    Genos.SH_matrix.transpose =
    (4 : ℤ) • Matrix.diagonal (fun k => Genos.chi k ((0 : Fin 2), (1 : Fin 2))) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Genos.SH_matrix, Genos.perm_matrix, Matrix.of_apply,
    Genos.Z2Z2_to_Fin4, Genos.fin4_to_Z2Z2, Genos.chi]
  fin_cases i <;> fin_cases j <;> norm_num

theorem Genos.SH_diag_Pg_10 :
    Genos.SH_matrix * Genos.perm_matrix ((1 : Fin 2), (0 : Fin 2)) *
    Genos.SH_matrix.transpose =
    (4 : ℤ) • Matrix.diagonal (fun k => Genos.chi k ((1 : Fin 2), (0 : Fin 2))) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Genos.SH_matrix, Genos.perm_matrix, Matrix.of_apply,
    Genos.Z2Z2_to_Fin4, Genos.fin4_to_Z2Z2, Genos.chi]
  fin_cases i <;> fin_cases j <;> norm_num

theorem Genos.SH_diag_Pg_11 :
    Genos.SH_matrix * Genos.perm_matrix ((1 : Fin 2), (1 : Fin 2)) *
    Genos.SH_matrix.transpose =
    (4 : ℤ) • Matrix.diagonal (fun k => Genos.chi k ((1 : Fin 2), (1 : Fin 2))) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Genos.SH_matrix, Genos.perm_matrix, Matrix.of_apply,
    Genos.Z2Z2_to_Fin4, Genos.fin4_to_Z2Z2, Genos.chi]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Combined: S_H simultaneously diagonalizes all P_g. -/
theorem Genos.SH_simultaneously_diagonalizes :
    ∀ g : Fin 2 × Fin 2,
    Genos.SH_matrix * Genos.perm_matrix g * Genos.SH_matrix.transpose =
    (4 : ℤ) • Matrix.diagonal (fun k => Genos.chi k g) := by
  intro ⟨g1, g2⟩
  fin_cases g1 <;> fin_cases g2
  · exact Genos.SH_diag_Pg_00
  · exact Genos.SH_diag_Pg_01
  · exact Genos.SH_diag_Pg_10
  · exact Genos.SH_diag_Pg_11
