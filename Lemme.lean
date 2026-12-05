module

import Lemme.Core
import Lemme.CDGenesis
import Lemme.Genesis
import Lemme.LeftMul
import Lemme.Chirality
import Lemme.Corollaries
import Lemme.Structural
import Lemme.QuaternionBridge

/-!
# Lemme — Deep-dives for each theorem of the Genos

One file per topic, expanding on the theorems stated in Challenge.lean.

- **Core** — Definitions (L, S_H, lm, h, cp, complex_axis)
- **CDGenesis** — T0: First principle (CD doubling → S_H)
- **Genesis** — T1–T3: Latin squares, V₄/Z₄, characters, exhaustivity
- **LeftMul** — T4: Spectral factorization, inverse Walsh, cross products
- **Chirality** — T3-deep: Lightlike, self-dual vanishing, nilpotent δ²=0
- **Corollaries** — L4–L12: 43 extended corollaries with proofs
- **Structural** — Hadamard via Mathlib, Fourier over Z₂², MOLS(4)
- **QuaternionBridge** — T6-deep: Bridge to Mathlib.Quaternion
-/
