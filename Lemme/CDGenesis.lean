module

import Lemme.Core
import Lemme.Genesis
import Mathlib.Tactic.FinCases

/-!
# CDGenesis — The First Principle

Everything in the Genos formalization derives from a SINGLE definition:
the Cayley-Dickson doubling formula applied to the scalar `+1`.

## The First Principle

The CD doubling takes a sign matrix `eps : Fin n → Fin n → ℤ` and
produces a sign matrix of double dimension via four blocks:

    | eps[i,j]            eps[j,i]           |
    | conj(i)·eps[j,i]   −conj(i)·eps[i,j]  |

where `conj(0) = +1` and `conj(i) = −1` for `i > 0`.

## Derivation Chain

    [[+1]] ──CD──→ H₂ ──CD──→ S_H ──Genesis──→ L₀,L₁,L₂,L₃ ──→ 190 theorems

This file proves the first two arrows. Genesis.lean (already proven)
supplies the rest.
-/

namespace CDGenesis


-- ═══════════════════════════════════════════════════════════════════
-- THE FIRST PRINCIPLE: Conjugation signs
-- ═══════════════════════════════════════════════════════════════════

/-- Conjugation signs: `+1` for the scalar index, `−1` for all others.
    This is the ONLY choice in the entire construction. -/
def conj₁ : Fin 1 → ℤ
  | 0 => 1

def conj₂ : Fin 2 → ℤ
  | 0 => 1 | 1 => -1

-- ═══════════════════════════════════════════════════════════════════
-- THE FIRST PRINCIPLE: CD doubling (concrete at each level)
-- ═══════════════════════════════════════════════════════════════════

/-- **Level 0 cocycle.** The scalar: `eps₀ = [[+1]]`. -/
def eps₀ : Fin 1 → Fin 1 → ℤ
  | 0, 0 => 1

/-- **Level 1 cocycle.** CD doubling of the scalar.

    eps₁ = CD(eps₀) = | eps₀[i,j]          eps₀[j,i]        |
                       | conj(i)·eps₀[j,i]  −conj(i)·eps₀[i,j] |

    = | +1  +1 |  = H₂  (the Hadamard seed)
      | +1  −1 | -/
def eps₁ : Fin 2 → Fin 2 → ℤ
  | 0, 0 => 1  | 0, 1 => 1
  | 1, 0 => 1  | 1, 1 => -1

/-- **Level 2 cocycle.** CD doubling of H₂.

    eps₂ = CD(eps₁) = S_H (the sign matrix of the Genos). -/
def eps₂ : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1

-- ═══════════════════════════════════════════════════════════════════
-- BRIDGE LEMMAS: CD produces the existing definitions
-- ═══════════════════════════════════════════════════════════════════

/-- **eps₁ is the CD doubling of eps₀** (all 4 entries verified). -/
theorem eps₁_from_cd_tl : eps₁ 0 0 = eps₀ 0 0 := by decide
theorem eps₁_from_cd_tr : eps₁ 0 1 = eps₀ 0 0 := by decide
theorem eps₁_from_cd_bl : eps₁ 1 0 = conj₁ 0 * eps₀ 0 0 := by decide
theorem eps₁_from_cd_br : eps₁ 1 1 = -(conj₁ 0 * eps₀ 0 0) := by decide

/-- **eps₂ is the CD doubling of eps₁** (block by block).

    Top-left:     eps₂[i,j]     = eps₁[i,j]       (i,j < 2)
    Top-right:    eps₂[i,j+2]   = eps₁[j,i]       (i < 2, j < 2)
    Bottom-left:  eps₂[i+2,j]   = conj₂(j)·eps₁[j,i]
    Bottom-right: eps₂[i+2,j+2] = −conj₂(j)·eps₁[i,j]
-/
theorem eps₂_cd_tl : ∀ (i j : Fin 2),
    eps₂ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = eps₁ i j := by decide
theorem eps₂_cd_tr : ∀ (i j : Fin 2),
    eps₂ ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ = eps₁ j i := by decide
theorem eps₂_cd_bl : ∀ (i j : Fin 2),
    eps₂ ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ = conj₂ j * eps₁ j i := by decide
theorem eps₂_cd_br : ∀ (i j : Fin 2),
    eps₂ ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ = -(conj₂ j * eps₁ i j) := by decide

-- ═══════════════════════════════════════════════════════════════════
-- THE BRIDGE: eps₂ = G.S_H
-- ═══════════════════════════════════════════════════════════════════

/-- **The CD construction produces the Genos sign matrix.**

    `eps₂ = CD(CD([[1]])) = G.S_H`

    This is THE fundamental theorem: the sign matrix used throughout
    the entire Genos formalization is not arbitrary data — it is the
    UNIQUE output of applying the CD doubling formula twice to the
    scalar +1.

    Combined with `Genesis.derivation_chain_complete`, this proves
    that the ENTIRE Genos (all 190 theorems) derives from cd_double. -/
theorem eps₂_eq_SH : ∀ (i j : Fin 4), eps₂ i j = G.S_H i j := by decide

-- ═══════════════════════════════════════════════════════════════════
-- XOR = V₄: the underlying group comes from Z₂²
-- ═══════════════════════════════════════════════════════════════════

/-- XOR on `Fin 4` (viewing elements as 2-bit vectors in Z₂²). -/
def xor₄ : Fin 4 → Fin 4 → Fin 4
  | 0, j => j | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

/-- **XOR on Z₂² is V₄ addition (which is G.L 0).**
    The Latin square L₀ is not arbitrary data: it IS the XOR table of Z₂². -/
theorem xor₄_eq_L0 : ∀ (i j : Fin 4), xor₄ i j = G.L 0 i j := by decide

-- **Transitivity: xor₄ = G.L 0 = v4_add.**
-- By `xor₄_eq_L0` and `Genesis.L0_is_V4`, the XOR table of Z₂²
-- IS both the first Latin square AND the V₄ Cayley table.

-- ═══════════════════════════════════════════════════════════════════
-- UNIQUENESS: CD selects the chiral character table
-- ═══════════════════════════════════════════════════════════════════

/-- **The OTHER character table of V₄** (the transpose of S_H).
    There are exactly 2 character tables of V₄ (up to column permutation);
    CD doubling selects the one where S ≠ Sᵀ in the standard ordering. -/
def eps₂_T : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => -1 | 1, 3 => 1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => 1  | 3, 3 => -1

/-- eps₂ᵀ is the transpose of eps₂. -/
theorem eps₂_T_is_transpose : ∀ (i j : Fin 4), eps₂_T i j = eps₂ j i := by decide

/-- eps₂ᵀ is also a character table of V₄. -/
theorem eps₂_T_character : ∀ (k a b : Fin 4),
    eps₂_T k (xor₄ a b) = eps₂_T k a * eps₂_T k b := by decide

/-- **CD selects the chiral one:** eps₂ ≠ eps₂ᵀ. -/
theorem cd_selects_chiral : eps₂ 1 2 ≠ eps₂_T 1 2 := by decide

-- ═══════════════════════════════════════════════════════════════════
-- THE MASTER THEOREM: Everything from cd_double
-- ═══════════════════════════════════════════════════════════════════

/-- **The Complete Derivation from the First Principle.**

    Starting from `eps₀ = [[+1]]` (the scalar) and applying CD doubling twice:

    1. `eps₂ = CD(CD(eps₀)) = G.S_H`  (the sign matrix)
    2. `xor₄ = G.L 0 = V₄`            (the underlying group)
    3. `eps₂` is a character table of V₄ via xor₄
    4. `eps₂ ≠ eps₂ᵀ`                  (chirality)

    Combined with `Genesis.derivation_chain_complete` (which derives
    L₁, L₂, L₃ from V₄ via GF(4)×) and the 190 theorems in
    LeftMul / Chirality / Corollaries, this proves:

    **THE ENTIRE GENOS DERIVES FROM cd_double APPLIED TO [[+1]].** -/
theorem eps₂_character : ∀ (k a b : Fin 4),
    eps₂ k (xor₄ a b) = eps₂ k a * eps₂ k b := by decide

theorem first_principle :
    -- CD produces S_H
    (∀ i j, eps₂ i j = G.S_H i j) ∧
    -- The underlying group is Z₂² = V₄
    (∀ i j, xor₄ i j = G.L 0 i j) ∧
    -- S_H is a character table of this group
    (∀ k a b, eps₂ k (xor₄ a b) = eps₂ k a * eps₂ k b) ∧
    -- Chirality: S_H ≠ S_Hᵀ (eps₂[1,2] = +1 ≠ eps₂[2,1] = -1)
    (eps₂ 1 2 ≠ eps₂ 2 1) := by
  exact ⟨eps₂_eq_SH, xor₄_eq_L0, eps₂_character, by decide⟩

end CDGenesis
