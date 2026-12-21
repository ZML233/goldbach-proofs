import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis2
import Conjectures.Erdos.Oai14OrderWitness.Search00
import Conjectures.Erdos.Oai14OrderWitness.Search01
import Conjectures.Erdos.Oai14OrderWitness.Search02
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the addend case with tags 0 and 0.
-/

namespace OrderTriple.Witness
open Packed

theorem z0Clear : Excluded ⟨0,0,false⟩ ⟨0,148,0,5735,0,228⟩ :=
  from_scan z0P z0Passed marketProof2 shelfProof0 shelfProof0
    z0Tag.eq z0T.eq z0U.eq z0V.eq

theorem z1Clear : Excluded ⟨0,0,false⟩ ⟨0,148,5735,8192,0,228⟩ :=
  excluded_tail z1Tail

theorem z2Clear : Excluded ⟨0,0,false⟩ ⟨148,160,0,513,0,228⟩ :=
  from_scan z2P z2Passed marketProof2 shelfProof0 shelfProof0
    z2Tag.eq z2T.eq z2U.eq z2V.eq

theorem z3Clear : Excluded ⟨0,0,false⟩ ⟨148,160,513,8192,0,228⟩ :=
  zero_profile z3None

theorem z4Clear : Excluded ⟨0,0,false⟩ ⟨160,172,0,419,0,228⟩ :=
  from_scan z4P z4Passed marketProof2 shelfProof0 shelfProof0
    z4Tag.eq z4T.eq z4U.eq z4V.eq

theorem z5Clear : Excluded ⟨0,0,false⟩ ⟨160,172,419,8192,0,228⟩ :=
  zero_profile z5None

theorem z6Clear : Excluded ⟨0,0,false⟩ ⟨172,180,0,325,0,228⟩ :=
  from_scan z6P z6Passed marketProof2 shelfProof0 shelfProof0
    z6Tag.eq z6T.eq z6U.eq z6V.eq

theorem z7Clear : Excluded ⟨0,0,false⟩ ⟨172,180,325,8192,0,228⟩ :=
  zero_profile z7None

theorem z8Clear : Excluded ⟨0,0,false⟩ ⟨180,186,0,141,0,228⟩ :=
  from_scan z8P z8Passed marketProof2 shelfProof0 shelfProof0
    z8Tag.eq z8T.eq z8U.eq z8V.eq

theorem z9Clear : Excluded ⟨0,0,false⟩ ⟨180,186,141,269,0,228⟩ :=
  from_scan z9P z9Passed marketProof2 shelfProof0 shelfProof0
    z9Tag.eq z9T.eq z9U.eq z9V.eq

theorem z10Clear : Excluded ⟨0,0,false⟩ ⟨180,186,269,8192,0,228⟩ :=
  zero_profile z10None

theorem z11Clear : Excluded ⟨0,0,false⟩ ⟨186,192,0,137,0,228⟩ :=
  from_scan z11P z11Passed marketProof2 shelfProof0 shelfProof0
    z11Tag.eq z11T.eq z11U.eq z11V.eq

theorem z12Clear : Excluded ⟨0,0,false⟩ ⟨186,192,137,222,0,228⟩ :=
  from_scan z12P z12Passed marketProof2 shelfProof0 shelfProof0
    z12Tag.eq z12T.eq z12U.eq z12V.eq

theorem z13Clear : Excluded ⟨0,0,false⟩ ⟨186,192,222,8192,0,228⟩ :=
  zero_profile z13None

theorem z14Clear : Excluded ⟨0,0,false⟩ ⟨192,198,0,69,0,228⟩ :=
  from_scan z14P z14Passed marketProof2 shelfProof0 shelfProof0
    z14Tag.eq z14T.eq z14U.eq z14V.eq

theorem z15Clear : Excluded ⟨0,0,false⟩ ⟨192,198,69,197,0,228⟩ :=
  from_scan z15P z15Passed marketProof2 shelfProof0 shelfProof0
    z15Tag.eq z15T.eq z15U.eq z15V.eq

theorem z16Clear : Excluded ⟨0,0,false⟩ ⟨192,198,197,8192,0,228⟩ :=
  zero_profile z16None

theorem z17Clear : Excluded ⟨0,0,false⟩ ⟨198,203,0,64,0,228⟩ :=
  from_scan z17P z17Passed marketProof2 shelfProof0 shelfProof0
    z17Tag.eq z17T.eq z17U.eq z17V.eq

theorem z18Clear : Excluded ⟨0,0,false⟩ ⟨198,203,64,150,0,228⟩ :=
  from_scan z18P z18Passed marketProof2 shelfProof0 shelfProof0
    z18Tag.eq z18T.eq z18U.eq z18V.eq

theorem z19Clear : Excluded ⟨0,0,false⟩ ⟨198,203,150,8192,0,228⟩ :=
  zero_profile z19None

theorem z20Clear : Excluded ⟨0,0,false⟩ ⟨203,209,0,21,0,228⟩ :=
  vacantT marketProof2 z20Tag.eq z20Empty

theorem z21Clear : Excluded ⟨0,0,false⟩ ⟨203,209,21,64,0,228⟩ :=
  from_scan z21P z21Passed marketProof2 shelfProof0 shelfProof0
    z21Tag.eq z21T.eq z21U.eq z21V.eq

theorem z22Clear : Excluded ⟨0,0,false⟩ ⟨203,209,64,128,0,228⟩ :=
  from_scan z22P z22Passed marketProof2 shelfProof0 shelfProof0
    z22Tag.eq z22T.eq z22U.eq z22V.eq

theorem z23Clear : Excluded ⟨0,0,false⟩ ⟨203,209,128,8192,0,228⟩ :=
  zero_profile z23None

theorem z24Clear : Excluded ⟨0,0,false⟩ ⟨209,213,0,17,0,228⟩ :=
  vacantT marketProof2 z24Tag.eq z24Empty

theorem z25Clear : Excluded ⟨0,0,false⟩ ⟨209,213,17,81,0,228⟩ :=
  from_scan z25P z25Passed marketProof2 shelfProof0 shelfProof0
    z25Tag.eq z25T.eq z25U.eq z25V.eq

theorem z26Clear : Excluded ⟨0,0,false⟩ ⟨209,213,81,8192,0,228⟩ :=
  zero_profile z26None

theorem z27Clear : Excluded ⟨0,0,false⟩ ⟨213,215,0,21,0,228⟩ :=
  vacantT marketProof2 z27Tag.eq z27Empty

theorem z28Clear : Excluded ⟨0,0,false⟩ ⟨213,215,21,64,0,228⟩ :=
  from_scan z28P z28Passed marketProof2 shelfProof0 shelfProof0
    z28Tag.eq z28T.eq z28U.eq z28V.eq

theorem z29Clear : Excluded ⟨0,0,false⟩ ⟨213,215,64,8192,0,228⟩ :=
  zero_profile z29None

theorem z30Clear : Excluded ⟨0,0,false⟩ ⟨215,218,0,13,0,228⟩ :=
  vacantT marketProof2 z30Tag.eq z30Empty

theorem z31Clear : Excluded ⟨0,0,false⟩ ⟨215,218,13,55,0,228⟩ :=
  from_scan z31P z31Passed marketProof2 shelfProof0 shelfProof0
    z31Tag.eq z31T.eq z31U.eq z31V.eq

theorem z32Clear : Excluded ⟨0,0,false⟩ ⟨215,218,55,8192,0,228⟩ :=
  zero_profile z32None

theorem z33Clear : Excluded ⟨0,0,false⟩ ⟨218,219,0,21,0,228⟩ :=
  vacantT marketProof2 z33Tag.eq z33Empty

theorem z34Clear : Excluded ⟨0,0,false⟩ ⟨218,219,21,42,0,228⟩ :=
  from_scan z34P z34Passed marketProof2 shelfProof0 shelfProof0
    z34Tag.eq z34T.eq z34U.eq z34V.eq

theorem z35Clear : Excluded ⟨0,0,false⟩ ⟨218,219,42,8192,0,228⟩ :=
  zero_profile z35None

theorem z36Clear : Excluded ⟨0,0,false⟩ ⟨219,223,0,17,0,228⟩ :=
  vacantT marketProof2 z36Tag.eq z36Empty

theorem z37Clear : Excluded ⟨0,0,false⟩ ⟨219,223,17,38,0,228⟩ :=
  from_scan z37P z37Passed marketProof2 shelfProof0 shelfProof0
    z37Tag.eq z37T.eq z37U.eq z37V.eq

theorem z38Clear : Excluded ⟨0,0,false⟩ ⟨219,223,38,8192,0,228⟩ :=
  zero_profile z38None

theorem z39Clear : Excluded ⟨0,0,false⟩ ⟨223,224,0,21,0,228⟩ :=
  vacantT marketProof2 z39Tag.eq z39Empty

theorem z40Clear : Excluded ⟨0,0,false⟩ ⟨223,224,21,8192,0,228⟩ :=
  excluded_tail z40Tail

theorem z41Clear : Excluded ⟨0,0,false⟩ ⟨224,228,0,8192,0,228⟩ :=
  excluded_tail z41Tail

theorem case000Band0 : Excluded ⟨0,0,false⟩ ⟨0,148,0,8192,0,228⟩ :=
  (joinP z0Clear z1Clear)

theorem case000Band1 : Excluded ⟨0,0,false⟩ ⟨148,160,0,8192,0,228⟩ :=
  (joinP z2Clear z3Clear)

theorem case000Band2 : Excluded ⟨0,0,false⟩ ⟨160,172,0,8192,0,228⟩ :=
  (joinP z4Clear z5Clear)

theorem case000Band3 : Excluded ⟨0,0,false⟩ ⟨172,180,0,8192,0,228⟩ :=
  (joinP z6Clear z7Clear)

theorem case000Band4 : Excluded ⟨0,0,false⟩ ⟨180,186,0,8192,0,228⟩ :=
  (joinP z8Clear (joinP z9Clear z10Clear))

theorem case000Band5 : Excluded ⟨0,0,false⟩ ⟨186,192,0,8192,0,228⟩ :=
  (joinP z11Clear (joinP z12Clear z13Clear))

theorem case000Band6 : Excluded ⟨0,0,false⟩ ⟨192,198,0,8192,0,228⟩ :=
  (joinP z14Clear (joinP z15Clear z16Clear))

theorem case000Band7 : Excluded ⟨0,0,false⟩ ⟨198,203,0,8192,0,228⟩ :=
  (joinP z17Clear (joinP z18Clear z19Clear))

theorem case000Band8 : Excluded ⟨0,0,false⟩ ⟨203,209,0,8192,0,228⟩ :=
  (joinP (joinP z20Clear z21Clear) (joinP z22Clear z23Clear))

theorem case000Band9 : Excluded ⟨0,0,false⟩ ⟨209,213,0,8192,0,228⟩ :=
  (joinP z24Clear (joinP z25Clear z26Clear))

theorem case000Band10 : Excluded ⟨0,0,false⟩ ⟨213,215,0,8192,0,228⟩ :=
  (joinP z27Clear (joinP z28Clear z29Clear))

theorem case000Band11 : Excluded ⟨0,0,false⟩ ⟨215,218,0,8192,0,228⟩ :=
  (joinP z30Clear (joinP z31Clear z32Clear))

theorem case000Band12 : Excluded ⟨0,0,false⟩ ⟨218,219,0,8192,0,228⟩ :=
  (joinP z33Clear (joinP z34Clear z35Clear))

theorem case000Band13 : Excluded ⟨0,0,false⟩ ⟨219,223,0,8192,0,228⟩ :=
  (joinP z36Clear (joinP z37Clear z38Clear))

theorem case000Band14 : Excluded ⟨0,0,false⟩ ⟨223,224,0,8192,0,228⟩ :=
  (joinP z39Clear z40Clear)

theorem case000Band15 : Excluded ⟨0,0,false⟩ ⟨224,228,0,8192,0,228⟩ :=
  z41Clear

theorem safe000 : Safe ⟨0,0,false⟩ :=
  clear_whole (joinE (joinE (joinE (joinE case000Band0 case000Band1) (joinE case000Band2 case000Band3)) (joinE (joinE case000Band4 case000Band5) (joinE case000Band6 case000Band7))) (joinE (joinE (joinE case000Band8 case000Band9) (joinE case000Band10 case000Band11)) (joinE (joinE case000Band12 case000Band13) (joinE case000Band14 case000Band15))))

end OrderTriple.Witness
