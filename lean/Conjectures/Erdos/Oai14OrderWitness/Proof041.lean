import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis4
import Conjectures.Erdos.Oai14OrderWitness.Basis1
import Conjectures.Erdos.Oai14OrderWitness.Search58
import Conjectures.Erdos.Oai14OrderWitness.Search59
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the sum case with tags 0 and 4.
-/

namespace OrderTriple.Witness
open Packed

theorem z356Clear : Excluded ⟨0,4,true⟩ ⟨0,148,0,875,0,228⟩ :=
  from_scan z356P z356Passed marketProof1 shelfProof0 shelfProof4
    z356Tag.eq z356T.eq z356U.eq z356V.eq

theorem z357Clear : Excluded ⟨0,4,true⟩ ⟨0,148,875,8192,0,228⟩ :=
  excluded_tail z357Tail

theorem z358Clear : Excluded ⟨0,4,true⟩ ⟨148,160,0,240,0,228⟩ :=
  from_scan z358P z358Passed marketProof1 shelfProof0 shelfProof4
    z358Tag.eq z358T.eq z358U.eq z358V.eq

theorem z359Clear : Excluded ⟨0,4,true⟩ ⟨148,160,240,8192,0,228⟩ :=
  excluded_tail z359Tail

theorem z360Clear : Excluded ⟨0,4,true⟩ ⟨160,176,0,189,0,228⟩ :=
  from_scan z360P z360Passed marketProof1 shelfProof0 shelfProof4
    z360Tag.eq z360T.eq z360U.eq z360V.eq

theorem z361Clear : Excluded ⟨0,4,true⟩ ⟨160,176,189,8192,0,228⟩ :=
  excluded_tail z361Tail

theorem z362Clear : Excluded ⟨0,4,true⟩ ⟨176,184,0,120,0,228⟩ :=
  from_scan z362P z362Passed marketProof1 shelfProof0 shelfProof4
    z362Tag.eq z362T.eq z362U.eq z362V.eq

theorem z363Clear : Excluded ⟨0,4,true⟩ ⟨176,184,120,8192,0,228⟩ :=
  excluded_tail z363Tail

theorem z364Clear : Excluded ⟨0,4,true⟩ ⟨184,190,0,86,0,228⟩ :=
  from_scan z364P z364Passed marketProof1 shelfProof0 shelfProof4
    z364Tag.eq z364T.eq z364U.eq z364V.eq

theorem z365Clear : Excluded ⟨0,4,true⟩ ⟨184,190,86,8192,0,228⟩ :=
  excluded_tail z365Tail

theorem z366Clear : Excluded ⟨0,4,true⟩ ⟨190,198,0,60,0,228⟩ :=
  from_scan z366P z366Passed marketProof1 shelfProof0 shelfProof4
    z366Tag.eq z366T.eq z366U.eq z366V.eq

theorem z367Clear : Excluded ⟨0,4,true⟩ ⟨190,198,60,8192,0,228⟩ :=
  excluded_tail z367Tail

theorem z368Clear : Excluded ⟨0,4,true⟩ ⟨198,204,0,26,0,228⟩ :=
  from_scan z368P z368Passed marketProof1 shelfProof0 shelfProof4
    z368Tag.eq z368T.eq z368U.eq z368V.eq

theorem z369Clear : Excluded ⟨0,4,true⟩ ⟨198,204,26,8192,0,228⟩ :=
  excluded_tail z369Tail

theorem z370Clear : Excluded ⟨0,4,true⟩ ⟨204,228,0,8192,0,228⟩ :=
  excluded_tail z370Tail

theorem case041Band0 : Excluded ⟨0,4,true⟩ ⟨0,148,0,8192,0,228⟩ :=
  (joinP z356Clear z357Clear)

theorem case041Band1 : Excluded ⟨0,4,true⟩ ⟨148,160,0,8192,0,228⟩ :=
  (joinP z358Clear z359Clear)

theorem case041Band2 : Excluded ⟨0,4,true⟩ ⟨160,176,0,8192,0,228⟩ :=
  (joinP z360Clear z361Clear)

theorem case041Band3 : Excluded ⟨0,4,true⟩ ⟨176,184,0,8192,0,228⟩ :=
  (joinP z362Clear z363Clear)

theorem case041Band4 : Excluded ⟨0,4,true⟩ ⟨184,190,0,8192,0,228⟩ :=
  (joinP z364Clear z365Clear)

theorem case041Band5 : Excluded ⟨0,4,true⟩ ⟨190,198,0,8192,0,228⟩ :=
  (joinP z366Clear z367Clear)

theorem case041Band6 : Excluded ⟨0,4,true⟩ ⟨198,204,0,8192,0,228⟩ :=
  (joinP z368Clear z369Clear)

theorem case041Band7 : Excluded ⟨0,4,true⟩ ⟨204,228,0,8192,0,228⟩ :=
  z370Clear

theorem safe041 : Safe ⟨0,4,true⟩ :=
  clear_whole (joinE (joinE (joinE case041Band0 case041Band1) (joinE case041Band2 case041Band3)) (joinE (joinE case041Band4 case041Band5) (joinE case041Band6 case041Band7)))

end OrderTriple.Witness
