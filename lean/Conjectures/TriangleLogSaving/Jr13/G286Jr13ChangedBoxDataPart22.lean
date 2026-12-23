import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart21

namespace JR13
open Finset

theorem certifiedBoxSound (old : LegacyBoxSound) : BoxSound :=
  boxSound_of_changed old fun p => changedRowChecks p.val (Nat.zero_le _) p.isLt

end JR13
