import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis4
import Conjectures.Erdos.Oai14OrderWitness.Basis1
import Conjectures.Erdos.Oai14OrderWitness.Search55
import Conjectures.Erdos.Oai14OrderWitness.Search56
import Conjectures.Erdos.Oai14OrderWitness.Search57
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the addend case with tags 0 and 4.
-/

namespace OrderTriple.Witness
open Packed

theorem z315Clear : Excluded ⟨0,4,false⟩ ⟨0,132,0,5735,0,228⟩ :=
  from_scan z315P z315Passed marketProof1 shelfProof0 shelfProof4
    z315Tag.eq z315T.eq z315U.eq z315V.eq

theorem z316Clear : Excluded ⟨0,4,false⟩ ⟨0,132,5735,8192,0,228⟩ :=
  excluded_tail z316Tail

theorem z317Clear : Excluded ⟨0,4,false⟩ ⟨132,164,0,2353,0,228⟩ :=
  from_scan z317P z317Passed marketProof1 shelfProof0 shelfProof4
    z317Tag.eq z317T.eq z317U.eq z317V.eq

theorem z318Clear : Excluded ⟨0,4,false⟩ ⟨132,164,2353,8192,0,228⟩ :=
  excluded_tail z318Tail

theorem z319Clear : Excluded ⟨0,4,false⟩ ⟨164,176,0,381,0,228⟩ :=
  from_scan z319P z319Passed marketProof1 shelfProof0 shelfProof4
    z319Tag.eq z319T.eq z319U.eq z319V.eq

theorem z320Clear : Excluded ⟨0,4,false⟩ ⟨164,176,381,8192,0,228⟩ :=
  zero_profile z320None

theorem z321Clear : Excluded ⟨0,4,false⟩ ⟨176,184,0,244,0,228⟩ :=
  from_scan z321P z321Passed marketProof1 shelfProof0 shelfProof4
    z321Tag.eq z321T.eq z321U.eq z321V.eq

theorem z322Clear : Excluded ⟨0,4,false⟩ ⟨176,184,244,308,0,228⟩ :=
  from_scan z322P z322Passed marketProof1 shelfProof0 shelfProof4
    z322Tag.eq z322T.eq z322U.eq z322V.eq

theorem z323Clear : Excluded ⟨0,4,false⟩ ⟨176,184,308,8192,0,228⟩ :=
  zero_profile z323None

theorem z324Clear : Excluded ⟨0,4,false⟩ ⟨184,190,0,124,0,228⟩ :=
  from_scan z324P z324Passed marketProof1 shelfProof0 shelfProof4
    z324Tag.eq z324T.eq z324U.eq z324V.eq

theorem z325Clear : Excluded ⟨0,4,false⟩ ⟨184,190,124,252,0,228⟩ :=
  from_scan z325P z325Passed marketProof1 shelfProof0 shelfProof4
    z325Tag.eq z325T.eq z325U.eq z325V.eq

theorem z326Clear : Excluded ⟨0,4,false⟩ ⟨184,190,252,8192,0,228⟩ :=
  zero_profile z326None

theorem z327Clear : Excluded ⟨0,4,false⟩ ⟨190,194,0,120,0,228⟩ :=
  from_scan z327P z327Passed marketProof1 shelfProof0 shelfProof4
    z327Tag.eq z327T.eq z327U.eq z327V.eq

theorem z328Clear : Excluded ⟨0,4,false⟩ ⟨190,194,120,205,0,228⟩ :=
  from_scan z328P z328Passed marketProof1 shelfProof0 shelfProof4
    z328Tag.eq z328T.eq z328U.eq z328V.eq

theorem z329Clear : Excluded ⟨0,4,false⟩ ⟨190,194,205,8192,0,228⟩ :=
  zero_profile z329None

theorem z330Clear : Excluded ⟨0,4,false⟩ ⟨194,200,0,60,0,228⟩ :=
  from_scan z330P z330Passed marketProof1 shelfProof0 shelfProof4
    z330Tag.eq z330T.eq z330U.eq z330V.eq

theorem z331Clear : Excluded ⟨0,4,false⟩ ⟨194,200,60,188,0,228⟩ :=
  from_scan z331P z331Passed marketProof1 shelfProof0 shelfProof4
    z331Tag.eq z331T.eq z331U.eq z331V.eq

theorem z332Clear : Excluded ⟨0,4,false⟩ ⟨194,200,188,8192,0,228⟩ :=
  zero_profile z332None

theorem z333Clear : Excluded ⟨0,4,false⟩ ⟨200,205,0,56,0,228⟩ :=
  from_scan z333P z333Passed marketProof1 shelfProof0 shelfProof4
    z333Tag.eq z333T.eq z333U.eq z333V.eq

theorem z334Clear : Excluded ⟨0,4,false⟩ ⟨200,205,56,141,0,228⟩ :=
  from_scan z334P z334Passed marketProof1 shelfProof0 shelfProof4
    z334Tag.eq z334T.eq z334U.eq z334V.eq

theorem z335Clear : Excluded ⟨0,4,false⟩ ⟨200,205,141,8192,0,228⟩ :=
  zero_profile z335None

theorem z336Clear : Excluded ⟨0,4,false⟩ ⟨205,208,0,56,0,228⟩ :=
  from_scan z336P z336Passed marketProof1 shelfProof0 shelfProof4
    z336Tag.eq z336T.eq z336U.eq z336V.eq

theorem z337Clear : Excluded ⟨0,4,false⟩ ⟨205,208,56,120,0,228⟩ :=
  from_scan z337P z337Passed marketProof1 shelfProof0 shelfProof4
    z337Tag.eq z337T.eq z337U.eq z337V.eq

theorem z338Clear : Excluded ⟨0,4,false⟩ ⟨205,208,120,8192,0,228⟩ :=
  zero_profile z338None

theorem z339Clear : Excluded ⟨0,4,false⟩ ⟨208,210,0,107,0,228⟩ :=
  from_scan z339P z339Passed marketProof1 shelfProof0 shelfProof4
    z339Tag.eq z339T.eq z339U.eq z339V.eq

theorem z340Clear : Excluded ⟨0,4,false⟩ ⟨208,210,107,8192,0,228⟩ :=
  zero_profile z340None

theorem z341Clear : Excluded ⟨0,4,false⟩ ⟨210,213,0,55,0,228⟩ :=
  from_scan z341P z341Passed marketProof1 shelfProof0 shelfProof4
    z341Tag.eq z341T.eq z341U.eq z341V.eq

theorem z342Clear : Excluded ⟨0,4,false⟩ ⟨210,213,55,77,0,228⟩ :=
  from_scan z342P z342Passed marketProof1 shelfProof0 shelfProof4
    z342Tag.eq z342T.eq z342U.eq z342V.eq

theorem z343Clear : Excluded ⟨0,4,false⟩ ⟨210,213,77,8192,0,228⟩ :=
  zero_profile z343None

theorem z344Clear : Excluded ⟨0,4,false⟩ ⟨213,214,0,64,0,228⟩ :=
  from_scan z344P z344Passed marketProof1 shelfProof0 shelfProof4
    z344Tag.eq z344T.eq z344U.eq z344V.eq

theorem z345Clear : Excluded ⟨0,4,false⟩ ⟨213,214,64,8192,0,228⟩ :=
  zero_profile z345None

theorem z346Clear : Excluded ⟨0,4,false⟩ ⟨214,216,0,60,0,228⟩ :=
  from_scan z346P z346Passed marketProof1 shelfProof0 shelfProof4
    z346Tag.eq z346T.eq z346U.eq z346V.eq

theorem z347Clear : Excluded ⟨0,4,false⟩ ⟨214,216,60,8192,0,228⟩ :=
  zero_profile z347None

theorem z348Clear : Excluded ⟨0,4,false⟩ ⟨216,218,0,51,0,228⟩ :=
  from_scan z348P z348Passed marketProof1 shelfProof0 shelfProof4
    z348Tag.eq z348T.eq z348U.eq z348V.eq

theorem z349Clear : Excluded ⟨0,4,false⟩ ⟨216,218,51,8192,0,228⟩ :=
  zero_profile z349None

theorem z350Clear : Excluded ⟨0,4,false⟩ ⟨218,220,0,42,0,228⟩ :=
  from_scan z350P z350Passed marketProof1 shelfProof0 shelfProof4
    z350Tag.eq z350T.eq z350U.eq z350V.eq

theorem z351Clear : Excluded ⟨0,4,false⟩ ⟨218,220,42,8192,0,228⟩ :=
  zero_profile z351None

theorem z352Clear : Excluded ⟨0,4,false⟩ ⟨220,223,0,34,0,228⟩ :=
  from_scan z352P z352Passed marketProof1 shelfProof0 shelfProof4
    z352Tag.eq z352T.eq z352U.eq z352V.eq

theorem z353Clear : Excluded ⟨0,4,false⟩ ⟨220,223,34,8192,0,228⟩ :=
  zero_profile z353None

theorem z354Clear : Excluded ⟨0,4,false⟩ ⟨223,224,0,8192,0,228⟩ :=
  zero_profile z354None

theorem z355Clear : Excluded ⟨0,4,false⟩ ⟨224,228,0,8192,0,228⟩ :=
  excluded_tail z355Tail

theorem case040Band0 : Excluded ⟨0,4,false⟩ ⟨0,132,0,8192,0,228⟩ :=
  (joinP z315Clear z316Clear)

theorem case040Band1 : Excluded ⟨0,4,false⟩ ⟨132,164,0,8192,0,228⟩ :=
  (joinP z317Clear z318Clear)

theorem case040Band2 : Excluded ⟨0,4,false⟩ ⟨164,176,0,8192,0,228⟩ :=
  (joinP z319Clear z320Clear)

theorem case040Band3 : Excluded ⟨0,4,false⟩ ⟨176,184,0,8192,0,228⟩ :=
  (joinP z321Clear (joinP z322Clear z323Clear))

theorem case040Band4 : Excluded ⟨0,4,false⟩ ⟨184,190,0,8192,0,228⟩ :=
  (joinP z324Clear (joinP z325Clear z326Clear))

theorem case040Band5 : Excluded ⟨0,4,false⟩ ⟨190,194,0,8192,0,228⟩ :=
  (joinP z327Clear (joinP z328Clear z329Clear))

theorem case040Band6 : Excluded ⟨0,4,false⟩ ⟨194,200,0,8192,0,228⟩ :=
  (joinP z330Clear (joinP z331Clear z332Clear))

theorem case040Band7 : Excluded ⟨0,4,false⟩ ⟨200,205,0,8192,0,228⟩ :=
  (joinP z333Clear (joinP z334Clear z335Clear))

theorem case040Band8 : Excluded ⟨0,4,false⟩ ⟨205,208,0,8192,0,228⟩ :=
  (joinP z336Clear (joinP z337Clear z338Clear))

theorem case040Band9 : Excluded ⟨0,4,false⟩ ⟨208,210,0,8192,0,228⟩ :=
  (joinP z339Clear z340Clear)

theorem case040Band10 : Excluded ⟨0,4,false⟩ ⟨210,213,0,8192,0,228⟩ :=
  (joinP z341Clear (joinP z342Clear z343Clear))

theorem case040Band11 : Excluded ⟨0,4,false⟩ ⟨213,214,0,8192,0,228⟩ :=
  (joinP z344Clear z345Clear)

theorem case040Band12 : Excluded ⟨0,4,false⟩ ⟨214,216,0,8192,0,228⟩ :=
  (joinP z346Clear z347Clear)

theorem case040Band13 : Excluded ⟨0,4,false⟩ ⟨216,218,0,8192,0,228⟩ :=
  (joinP z348Clear z349Clear)

theorem case040Band14 : Excluded ⟨0,4,false⟩ ⟨218,220,0,8192,0,228⟩ :=
  (joinP z350Clear z351Clear)

theorem case040Band15 : Excluded ⟨0,4,false⟩ ⟨220,223,0,8192,0,228⟩ :=
  (joinP z352Clear z353Clear)

theorem case040Band16 : Excluded ⟨0,4,false⟩ ⟨223,224,0,8192,0,228⟩ :=
  z354Clear

theorem case040Band17 : Excluded ⟨0,4,false⟩ ⟨224,228,0,8192,0,228⟩ :=
  z355Clear

theorem safe040 : Safe ⟨0,4,false⟩ :=
  clear_whole (joinE (joinE (joinE (joinE case040Band0 case040Band1) (joinE case040Band2 case040Band3)) (joinE (joinE case040Band4 case040Band5) (joinE case040Band6 (joinE case040Band7 case040Band8)))) (joinE (joinE (joinE case040Band9 case040Band10) (joinE case040Band11 case040Band12)) (joinE (joinE case040Band13 case040Band14) (joinE case040Band15 (joinE case040Band16 case040Band17)))))

end OrderTriple.Witness
