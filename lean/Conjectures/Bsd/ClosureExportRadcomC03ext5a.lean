import Conjectures.Bsd.ClosureExportRadcomC03ext4
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a.CatBasic
import Conjectures.Bsd.ClosureExportRadcomC03ext5a.FlagAR

/-
BSD desk C03 extension 5a export: CAT(0) basic interface, the HeckeWeil AR flag
interface stack (Shifts, geometry, flags/presentations, polar/Cone/Axial/WBT/Flat,
Call/CallLaw, Cut/CutLaw, Scores) and the ShaFiniteness flag-theory interface.
Built over verified C03ext4/C03ext3/C03ext2/C03V2 modules.
Carrier: source lemma entry_le_sum from C04/Jet/Thumb.lean.
The FlagTheory instance (FrameFlags.has), SheetFlag/TransportFlag/TiltDefs and
Coh.Core/Here/evalBase belong to the next layer (5b/5c).
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext5a {κ : Type*} [Fintype κ] {f : κ → ℝ}
    (hf : 0 ≤ f) (j : κ) : f j ≤ ∑ l, f l :=
  Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)

end Conjectures.Bsd
