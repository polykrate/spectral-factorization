module

import Genos.Core
import Genos.Genesis
import Genos.LeftMul
import Genos.Chirality

/-!
# Genos — The Complete Mathematical Object

The Genos is a combinatorial datum (4 Latin squares + 1 sign matrix)
arising necessarily from GF(4). This module proves its algebraic
properties from first principles.

## Structure

- **Core**: Definitions (L, S_H, lm, h, cp, det)
- **Genesis**: Construction from GF(4), exhaustivity, V₄/Z₄ groups
- **LeftMul**: Spectral factorization, inverse Walsh, cross products
- **Chirality**: Self-dual vanishing, Pfaffian, nilpotent decomposition
-/
