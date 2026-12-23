import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from New.Shimura.CMTorsion.Gluing and New.Shimura.CMTorsion.Main
by Alpöge et al. with Claude, as simplified by Luke Sernau with Claude,
lsernau/abc-lean at revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The two integral splittings retain a prescribed sublattice in the Zarhin model.
-/

noncomputable section
namespace Large
open Matrix ProfiniteInt SiegelSpace AbelianVariety Cyc

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

structure BlockPair (j : Matrix κ κ ℝ) (J : Matrix I I ℝ) (D : AddSubgroup (κ → ℤ))
    extends Cyc.LatticeTest j J 1 0 where
  j' : Matrix κ κ ℝ
  c : Matrix I κ ℤ
  d : Matrix κ I ℤ
  δ : Matrix κ κ ℤ
  hc : IsComplexTorusHom j' J c
  hd : IsComplexTorusHom J j' d
  hδ : IsComplexTorusHom j' j δ
  det : δ.det ≠ 0
  span : δ.mulVecLin.range = D.toIntSubmodule
  dc : d * c = 1
  p_eq : p = a * δ * d

end Large
end
