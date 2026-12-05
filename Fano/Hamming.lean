module

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
public meta import Mathlib.Data.Fintype.Pi
public meta import Mathlib.Data.Fintype.Defs
public meta import Mathlib.Data.Finset.Card

/-!
# Composition orientations of the Fano plane = Hamming [7,4,3] code

The 7 lines of PG(2, F₂) can each be oriented ±1 (128 total).
Each orientation defines a twisted group algebra of Z₂³.

**Main theorem**: σ is composition ⟺ H · σ = 0 (mod 2)
where H is the 3×7 parity check matrix of the Hamming code.
-/

namespace Fano

-- ═══════════════════════════════════════════════════
-- XOR on Fin 8
-- ═══════════════════════════════════════════════════

def xor8 (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by norm_num)⟩

-- ═══════════════════════════════════════════════════
-- The 7 Fano lines (a, b, a⊕b) with a < b < a⊕b
-- ═══════════════════════════════════════════════════

def fanoLine : Fin 7 → Fin 8 × Fin 8 × Fin 8
  | 0 => (1, 2, 3)
  | 1 => (1, 4, 5)
  | 2 => (1, 6, 7)
  | 3 => (2, 4, 6)
  | 4 => (2, 5, 7)
  | 5 => (3, 4, 7)
  | 6 => (3, 5, 6)

-- ═══════════════════════════════════════════════════
-- Standard octonion cocycle (from CD doubling)
-- ═══════════════════════════════════════════════════

def ε₀ : Fin 8 → Fin 8 → Int
  | 0, 0 =>  1 | 0, 1 =>  1 | 0, 2 =>  1 | 0, 3 =>  1
  | 0, 4 =>  1 | 0, 5 =>  1 | 0, 6 =>  1 | 0, 7 =>  1
  | 1, 0 =>  1 | 1, 1 => -1 | 1, 2 =>  1 | 1, 3 => -1
  | 1, 4 =>  1 | 1, 5 => -1 | 1, 6 => -1 | 1, 7 =>  1
  | 2, 0 =>  1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 =>  1
  | 2, 4 =>  1 | 2, 5 =>  1 | 2, 6 => -1 | 2, 7 => -1
  | 3, 0 =>  1 | 3, 1 =>  1 | 3, 2 => -1 | 3, 3 => -1
  | 3, 4 =>  1 | 3, 5 => -1 | 3, 6 =>  1 | 3, 7 => -1
  | 4, 0 =>  1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1
  | 4, 4 => -1 | 4, 5 =>  1 | 4, 6 =>  1 | 4, 7 =>  1
  | 5, 0 =>  1 | 5, 1 =>  1 | 5, 2 => -1 | 5, 3 =>  1
  | 5, 4 => -1 | 5, 5 => -1 | 5, 6 => -1 | 5, 7 =>  1
  | 6, 0 =>  1 | 6, 1 =>  1 | 6, 2 =>  1 | 6, 3 => -1
  | 6, 4 => -1 | 6, 5 =>  1 | 6, 6 => -1 | 6, 7 => -1
  | 7, 0 =>  1 | 7, 1 => -1 | 7, 2 =>  1 | 7, 3 =>  1
  | 7, 4 => -1 | 7, 5 => -1 | 7, 6 =>  1 | 7, 7 => -1

-- ═══════════════════════════════════════════════════
-- Check if pair lies on a Fano line
-- ═══════════════════════════════════════════════════

def onLine (ℓ : Fin 7) (a b : Fin 8) : Bool :=
  let (p, q, r) := fanoLine ℓ
  decide ((a = p ∧ b = q) ∨ (a = q ∧ b = r) ∨ (a = r ∧ b = p) ∨
          (a = q ∧ b = p) ∨ (a = r ∧ b = q) ∨ (a = p ∧ b = r))

/-- Number of flipped lines containing pair (a,b). -/
def flipCount (σ : Fin 7 → Bool) (a b : Fin 8) : Nat :=
  ((Finset.univ : Finset (Fin 7)).filter fun ℓ => σ ℓ && onLine ℓ a b).card

/-- The cocycle for orientation σ. -/
def ε (σ : Fin 7 → Bool) (a b : Fin 8) : Int :=
  if flipCount σ a b % 2 = 1 then -ε₀ a b else ε₀ a b

-- ═══════════════════════════════════════════════════
-- Composition predicate (cross-matrices vanish)
-- ═══════════════════════════════════════════════════

/-- σ is composition iff all cross-matrices vanish. -/
def isComp (σ : Fin 7 → Bool) : Bool :=
  decide (∀ a b i : Fin 8, a ≠ b →
    ε σ a i * ε σ b (xor8 i (xor8 a b)) +
    ε σ b i * ε σ a (xor8 i (xor8 a b)) = 0)

-- ═══════════════════════════════════════════════════
-- Hamming parity check
-- ═══════════════════════════════════════════════════

/-- Parity check matrix H of the [7,4,3] Hamming code.
    Columns = all 7 nonzero vectors of F₂³. -/
def parityH : Fin 3 → Fin 7 → Bool
  | 0, 0 => false | 0, 1 => true  | 0, 2 => true  | 0, 3 => true
  | 0, 4 => true  | 0, 5 => false | 0, 6 => false
  | 1, 0 => true  | 1, 1 => false | 1, 2 => true  | 1, 3 => true
  | 1, 4 => false | 1, 5 => true  | 1, 6 => false
  | 2, 0 => true  | 2, 1 => true  | 2, 2 => false | 2, 3 => true
  | 2, 4 => false | 2, 5 => false | 2, 6 => true

/-- Syndrome bit: (H · σ)_r mod 2. -/
def syndromeBit (σ : Fin 7 → Bool) (r : Fin 3) : Bool :=
  ((Finset.univ : Finset (Fin 7)).filter fun c => parityH r c && σ c).card % 2 == 1

/-- σ is a Hamming codeword iff syndrome = 0. -/
def isHamming (σ : Fin 7 → Bool) : Bool :=
  decide (∀ r : Fin 3, syndromeBit σ r = false)

-- ═══════════════════════════════════════════════════
-- MAIN THEOREMS
-- ═══════════════════════════════════════════════════

/-- **Composition = Hamming**: An orientation of PG(2, F₂) gives a
    composition algebra iff it is in the [7,4,3] Hamming code. -/
theorem comp_iff_hamming :
    ∀ σ : Fin 7 → Bool, isComp σ = isHamming σ := by native_decide

/-- There are exactly 16 composition orientations. -/
theorem comp_count_16 :
    ((Finset.univ : Finset (Fin 7 → Bool)).filter (isComp · = true)).card = 16 := by
  native_decide

/-- Every nonzero codeword has Hamming weight ≥ 3. -/
theorem hamming_min_dist_3 :
    ∀ σ : Fin 7 → Bool, isHamming σ = true → σ ≠ (fun _ => false) →
      3 ≤ ((Finset.univ : Finset (Fin 7)).filter fun i => σ i = true).card := by
  native_decide

end Fano
