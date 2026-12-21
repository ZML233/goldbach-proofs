import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis4
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis1
import Conjectures.Erdos.Oai14OrderWitness.Search53
import Conjectures.Erdos.Oai14OrderWitness.Search54
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the sum case with tags 4 and 0.
-/

namespace OrderTriple.Witness
open Packed

theorem z302Clear : Excluded ⟨4,0,true⟩ ⟨0,148,0,875,0,228⟩ :=
  from_scan z302P z302Passed marketProof1 shelfProof4 shelfProof0
    z302Tag.eq z302T.eq z302U.eq z302V.eq

theorem z303Clear : Excluded ⟨4,0,true⟩ ⟨0,148,875,8192,0,228⟩ :=
  excluded_tail z303Tail

theorem z304Clear : Excluded ⟨4,0,true⟩ ⟨148,172,0,240,0,228⟩ :=
  from_scan z304P z304Passed marketProof1 shelfProof4 shelfProof0
    z304Tag.eq z304T.eq z304U.eq z304V.eq

theorem z305Clear : Excluded ⟨4,0,true⟩ ⟨148,172,240,8192,0,228⟩ :=
  excluded_tail z305Tail

theorem z306Clear : Excluded ⟨4,0,true⟩ ⟨172,184,0,137,0,228⟩ :=
  from_scan z306P z306Passed marketProof1 shelfProof4 shelfProof0
    z306Tag.eq z306T.eq z306U.eq z306V.eq

theorem z307Clear : Excluded ⟨4,0,true⟩ ⟨172,184,137,8192,0,228⟩ :=
  excluded_tail z307Tail

theorem z308Clear : Excluded ⟨4,0,true⟩ ⟨184,190,0,86,0,228⟩ :=
  from_scan z308P z308Passed marketProof1 shelfProof4 shelfProof0
    z308Tag.eq z308T.eq z308U.eq z308V.eq

theorem z309Clear : Excluded ⟨4,0,true⟩ ⟨184,190,86,8192,0,228⟩ :=
  excluded_tail z309Tail

theorem z310Clear : Excluded ⟨4,0,true⟩ ⟨190,200,0,60,0,228⟩ :=
  from_scan z310P z310Passed marketProof1 shelfProof4 shelfProof0
    z310Tag.eq z310T.eq z310U.eq z310V.eq

theorem z311Clear : Excluded ⟨4,0,true⟩ ⟨190,200,60,8192,0,228⟩ :=
  excluded_tail z311Tail

theorem z312Clear : Excluded ⟨4,0,true⟩ ⟨200,204,0,17,0,228⟩ :=
  from_scan z312P z312Passed marketProof1 shelfProof4 shelfProof0
    z312Tag.eq z312T.eq z312U.eq z312V.eq

theorem z313Clear : Excluded ⟨4,0,true⟩ ⟨200,204,17,8192,0,228⟩ :=
  excluded_tail z313Tail

theorem z314Clear : Excluded ⟨4,0,true⟩ ⟨204,228,0,8192,0,228⟩ :=
  excluded_tail z314Tail

theorem case401Band0 : Excluded ⟨4,0,true⟩ ⟨0,148,0,8192,0,228⟩ :=
  (joinP z302Clear z303Clear)

theorem case401Band1 : Excluded ⟨4,0,true⟩ ⟨148,172,0,8192,0,228⟩ :=
  (joinP z304Clear z305Clear)

theorem case401Band2 : Excluded ⟨4,0,true⟩ ⟨172,184,0,8192,0,228⟩ :=
  (joinP z306Clear z307Clear)

theorem case401Band3 : Excluded ⟨4,0,true⟩ ⟨184,190,0,8192,0,228⟩ :=
  (joinP z308Clear z309Clear)

theorem case401Band4 : Excluded ⟨4,0,true⟩ ⟨190,200,0,8192,0,228⟩ :=
  (joinP z310Clear z311Clear)

theorem case401Band5 : Excluded ⟨4,0,true⟩ ⟨200,204,0,8192,0,228⟩ :=
  (joinP z312Clear z313Clear)

theorem case401Band6 : Excluded ⟨4,0,true⟩ ⟨204,228,0,8192,0,228⟩ :=
  z314Clear

theorem safe401 : Safe ⟨4,0,true⟩ :=
  clear_whole (joinE (joinE case401Band0 (joinE case401Band1 case401Band2)) (joinE (joinE case401Band3 case401Band4) (joinE case401Band5 case401Band6)))

end OrderTriple.Witness
