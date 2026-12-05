module

public import Mathlib.Algebra.Ring.Defs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# G — The Genos

The single combinatorial datum from which everything flows.
All definitions live in namespace `G` so the usage reads naturally:
`G.L`, `G.S`, `G.lm`, `G.h`, `G.cp`.
-/

@[expose] public section

namespace G

-- ═══════════════════════════════════════════════════════════════════
-- RAW DATA
-- ═══════════════════════════════════════════════════════════════════

/-- The four reduced Latin squares of order 4.
    L₀ = Cayley table of V₄ = Z₂×Z₂ (quaternions).
    L₁, L₂, L₃ = three reduced Cayley tables of Z₄ (split algebras). -/
def L : Fin 4 → Fin 4 → Fin 4 → Fin 4
  | 0, 0, 0 => 0 | 0, 0, 1 => 1 | 0, 0, 2 => 2 | 0, 0, 3 => 3
  | 0, 1, 0 => 1 | 0, 1, 1 => 0 | 0, 1, 2 => 3 | 0, 1, 3 => 2
  | 0, 2, 0 => 2 | 0, 2, 1 => 3 | 0, 2, 2 => 0 | 0, 2, 3 => 1
  | 0, 3, 0 => 3 | 0, 3, 1 => 2 | 0, 3, 2 => 1 | 0, 3, 3 => 0
  | 1, 0, 0 => 0 | 1, 0, 1 => 1 | 1, 0, 2 => 2 | 1, 0, 3 => 3
  | 1, 1, 0 => 1 | 1, 1, 1 => 2 | 1, 1, 2 => 3 | 1, 1, 3 => 0
  | 1, 2, 0 => 2 | 1, 2, 1 => 3 | 1, 2, 2 => 0 | 1, 2, 3 => 1
  | 1, 3, 0 => 3 | 1, 3, 1 => 0 | 1, 3, 2 => 1 | 1, 3, 3 => 2
  | 2, 0, 0 => 0 | 2, 0, 1 => 1 | 2, 0, 2 => 2 | 2, 0, 3 => 3
  | 2, 1, 0 => 1 | 2, 1, 1 => 3 | 2, 1, 2 => 0 | 2, 1, 3 => 2
  | 2, 2, 0 => 2 | 2, 2, 1 => 0 | 2, 2, 2 => 3 | 2, 2, 3 => 1
  | 2, 3, 0 => 3 | 2, 3, 1 => 2 | 2, 3, 2 => 1 | 2, 3, 3 => 0
  | 3, 0, 0 => 0 | 3, 0, 1 => 1 | 3, 0, 2 => 2 | 3, 0, 3 => 3
  | 3, 1, 0 => 1 | 3, 1, 1 => 0 | 3, 1, 2 => 3 | 3, 1, 3 => 2
  | 3, 2, 0 => 2 | 3, 2, 1 => 3 | 3, 2, 2 => 1 | 3, 2, 3 => 0
  | 3, 3, 0 => 3 | 3, 3, 1 => 2 | 3, 3, 2 => 0 | 3, 3, 3 => 1

/-- Hadamard sign matrix S_H over ℤ (for `decide` proofs). -/
def S_H : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1

/-- Sign matrix over any CommRing R (native ±1, avoids Int.cast). -/
def S {R : Type*} [CommRing R] : Fin 4 → Fin 4 → R
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1

-- ═══════════════════════════════════════════════════════════════════
-- DERIVED: left-multiplication matrix
-- ═══════════════════════════════════════════════════════════════════

variable {R : Type*} [CommRing R]

/-- **Left-multiplication matrix in algebra A_k.**
    Entry `(c,b) = S[a,b] · v_a` where `a` is the unique index with `L_k[a,b] = c`.
    Pre-computed by flat pattern matching for instant kernel reduction. -/
def lm (k : Fin 4) (v₀ v₁ v₂ v₃ : R) (c b : Fin 4) : R :=
  match k, c, b with
  | 0, 0, 0 => v₀  | 0, 0, 1 => -v₁ | 0, 0, 2 => -v₂ | 0, 0, 3 => -v₃
  | 0, 1, 0 => v₁  | 0, 1, 1 => v₀  | 0, 1, 2 => -v₃ | 0, 1, 3 => v₂
  | 0, 2, 0 => v₂  | 0, 2, 1 => v₃  | 0, 2, 2 => v₀  | 0, 2, 3 => -v₁
  | 0, 3, 0 => v₃  | 0, 3, 1 => -v₂ | 0, 3, 2 => v₁  | 0, 3, 3 => v₀
  | 1, 0, 0 => v₀  | 1, 0, 1 => v₃  | 1, 0, 2 => -v₂ | 1, 0, 3 => -v₁
  | 1, 1, 0 => v₁  | 1, 1, 1 => v₀  | 1, 1, 2 => -v₃ | 1, 1, 3 => v₂
  | 1, 2, 0 => v₂  | 1, 2, 1 => -v₁ | 1, 2, 2 => v₀  | 1, 2, 3 => -v₃
  | 1, 3, 0 => v₃  | 1, 3, 1 => -v₂ | 1, 3, 2 => v₁  | 1, 3, 3 => v₀
  | 2, 0, 0 => v₀  | 2, 0, 1 => -v₂ | 2, 0, 2 => v₁  | 2, 0, 3 => -v₃
  | 2, 1, 0 => v₁  | 2, 1, 1 => v₀  | 2, 1, 2 => -v₃ | 2, 1, 3 => v₂
  | 2, 2, 0 => v₂  | 2, 2, 1 => v₃  | 2, 2, 2 => v₀  | 2, 2, 3 => -v₁
  | 2, 3, 0 => v₃  | 2, 3, 1 => -v₁ | 2, 3, 2 => -v₂ | 2, 3, 3 => v₀
  | 3, 0, 0 => v₀  | 3, 0, 1 => -v₁ | 3, 0, 2 => -v₃ | 3, 0, 3 => v₂
  | 3, 1, 0 => v₁  | 3, 1, 1 => v₀  | 3, 1, 2 => -v₂ | 3, 1, 3 => -v₃
  | 3, 2, 0 => v₂  | 3, 2, 1 => v₃  | 3, 2, 2 => v₀  | 3, 2, 3 => -v₁
  | 3, 3, 0 => v₃  | 3, 3, 1 => -v₂ | 3, 3, 2 => v₁  | 3, 3, 3 => v₀

/-- **Spectral form ĥ_k(v) = Σ_j S[k,j] · v_j²**, parameterized by k. -/
def h (k : Fin 4) (v₀ v₁ v₂ v₃ : R) : R :=
  match k with
  | 0 => v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2
  | 1 => v₀ ^ 2 - v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2
  | 2 => v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 + v₃ ^ 2
  | 3 => v₀ ^ 2 + v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2

/-- 3×3 determinant (cofactor expansion). -/
def det3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
  a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
  a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)

/-- 4×4 determinant (cofactor expansion along row 0). -/
def det4 (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) : R :=
  a₀₀ * det3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ -
  a₀₁ * det3 a₁₀ a₁₂ a₁₃ a₂₀ a₂₂ a₂₃ a₃₀ a₃₂ a₃₃ +
  a₀₂ * det3 a₁₀ a₁₁ a₁₃ a₂₀ a₂₁ a₂₃ a₃₀ a₃₁ a₃₃ -
  a₀₃ * det3 a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ a₃₀ a₃₁ a₃₂

/-- **Characteristic polynomial** `cp k v μ = det(μI − lm k v)`. -/
def cp (k : Fin 4) (v₀ v₁ v₂ v₃ μ : R) : R :=
  let m := lm k v₀ v₁ v₂ v₃
  det4 (μ - m 0 0) (0 - m 0 1) (0 - m 0 2) (0 - m 0 3)
       (0 - m 1 0) (μ - m 1 1) (0 - m 1 2) (0 - m 1 3)
       (0 - m 2 0) (0 - m 2 1) (μ - m 2 2) (0 - m 2 3)
       (0 - m 3 0) (0 - m 3 1) (0 - m 3 2) (μ - m 3 3)

/-- **Complex axis.** m(k) is the generation index along which algebra k
    is a "complex" subalgebra (i.e., the axis that gets negated in S_H).
    For k=0 (quaternions), all three axes are equivalent; we set m(0) = 0.
    For k=1,2,3: m(1)=2, m(2)=3, m(3)=1 — a cyclic Frobenius permutation. -/
def complex_axis : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1

end G

end -- @[expose] public section
