import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Cells00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Cells07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Cells14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Cells21
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Cells28

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17

theorem rows8 : Checked Chunk17Internal.cs_8 :=
  extend cell32 (extend cell33 (extend cell34 (empty_ok)))

theorem rows7 : Checked Chunk17Internal.cs_7 :=
  extend cell28 (extend cell29 (extend cell30 (extend cell31 (rows8))))

theorem rows6 : Checked Chunk17Internal.cs_6 :=
  extend cell24 (extend cell25 (extend cell26 (extend cell27 (rows7))))

theorem rows5 : Checked Chunk17Internal.cs_5 :=
  extend cell20 (extend cell21 (extend cell22 (extend cell23 (rows6))))

theorem rows4 : Checked Chunk17Internal.cs_4 :=
  extend cell16 (extend cell17 (extend cell18 (extend cell19 (rows5))))

theorem rows3 : Checked Chunk17Internal.cs_3 :=
  extend cell12 (extend cell13 (extend cell14 (extend cell15 (rows4))))

theorem rows2 : Checked Chunk17Internal.cs_2 :=
  extend cell8 (extend cell9 (extend cell10 (extend cell11 (rows3))))

theorem rows1 : Checked Chunk17Internal.cs_1 :=
  extend cell4 (extend cell5 (extend cell6 (extend cell7 (rows2))))

theorem rows0 : Checked Chunk17Internal.cs_0 :=
  extend cell0 (extend cell1 (extend cell2 (extend cell3 (rows1))))

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17 : (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk17.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk17.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.Ordinary17.rows0
