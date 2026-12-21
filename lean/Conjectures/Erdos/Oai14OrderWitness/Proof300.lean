import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis3
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis1
import Conjectures.Erdos.Oai14OrderWitness.Search04
import Conjectures.Erdos.Oai14OrderWitness.Search05
import Conjectures.Erdos.Oai14OrderWitness.Search06
import Conjectures.Erdos.Oai14OrderWitness.Search07
import Conjectures.Erdos.Oai14OrderWitness.Search08
import Conjectures.Erdos.Oai14OrderWitness.Search09
import Conjectures.Erdos.Oai14OrderWitness.Search10
import Conjectures.Erdos.Oai14OrderWitness.Search11
import Conjectures.Erdos.Oai14OrderWitness.Search12
import Conjectures.Erdos.Oai14OrderWitness.Search13
import Conjectures.Erdos.Oai14OrderWitness.Search14
import Conjectures.Erdos.Oai14OrderWitness.Search15
import Conjectures.Erdos.Oai14OrderWitness.Search16
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the addend case with tags 3 and 0.
-/

namespace OrderTriple.Witness
open Packed

theorem z61Clear : Excluded ⟨3,0,false⟩ ⟨0,132,0,6545,0,260⟩ :=
  from_scan z61P z61Passed marketProof1 shelfProof3 shelfProof0
    z61Tag.eq z61T.eq z61U.eq z61V.eq

theorem z62Clear : Excluded ⟨3,0,false⟩ ⟨0,132,6545,8192,0,260⟩ :=
  excluded_tail z62Tail

theorem z63Clear : Excluded ⟨3,0,false⟩ ⟨132,156,0,3163,0,260⟩ :=
  from_scan z63P z63Passed marketProof1 shelfProof3 shelfProof0
    z63Tag.eq z63T.eq z63U.eq z63V.eq

theorem z64Clear : Excluded ⟨3,0,false⟩ ⟨132,156,3163,8192,0,260⟩ :=
  excluded_tail z64Tail

theorem z65Clear : Excluded ⟨3,0,false⟩ ⟨156,180,0,564,0,260⟩ :=
  from_scan z65P z65Passed marketProof1 shelfProof3 shelfProof0
    z65Tag.eq z65T.eq z65U.eq z65V.eq

theorem z66Clear : Excluded ⟨3,0,false⟩ ⟨156,180,564,8192,0,260⟩ :=
  zero_profile z66None

theorem z67Clear : Excluded ⟨3,0,false⟩ ⟨180,190,0,397,0,260⟩ :=
  from_scan z67P z67Passed marketProof1 shelfProof3 shelfProof0
    z67Tag.eq z67T.eq z67U.eq z67V.eq

theorem z68Clear : Excluded ⟨3,0,false⟩ ⟨180,190,397,8192,0,260⟩ :=
  zero_profile z68None

theorem z69Clear : Excluded ⟨3,0,false⟩ ⟨190,196,0,333,0,260⟩ :=
  from_scan z69P z69Passed marketProof1 shelfProof3 shelfProof0
    z69Tag.eq z69T.eq z69U.eq z69V.eq

theorem z70Clear : Excluded ⟨3,0,false⟩ ⟨190,196,333,8192,0,260⟩ :=
  zero_profile z70None

theorem z71Clear : Excluded ⟨3,0,false⟩ ⟨196,201,0,286,0,260⟩ :=
  from_scan z71P z71Passed marketProof1 shelfProof3 shelfProof0
    z71Tag.eq z71T.eq z71U.eq z71V.eq

theorem z72Clear : Excluded ⟨3,0,false⟩ ⟨196,201,286,8192,0,260⟩ :=
  zero_profile z72None

theorem z73Clear : Excluded ⟨3,0,false⟩ ⟨201,205,0,264,0,260⟩ :=
  from_scan z73P z73Passed marketProof1 shelfProof3 shelfProof0
    z73Tag.eq z73T.eq z73U.eq z73V.eq

theorem z74Clear : Excluded ⟨3,0,false⟩ ⟨201,205,264,8192,0,260⟩ :=
  zero_profile z74None

theorem z75Clear : Excluded ⟨3,0,false⟩ ⟨205,209,0,162,0,260⟩ :=
  from_scan z75P z75Passed marketProof1 shelfProof3 shelfProof0
    z75Tag.eq z75T.eq z75U.eq z75V.eq

theorem z76Clear : Excluded ⟨3,0,false⟩ ⟨205,209,162,247,0,260⟩ :=
  from_scan z76P z76Passed marketProof1 shelfProof3 shelfProof0
    z76Tag.eq z76T.eq z76U.eq z76V.eq

theorem z77Clear : Excluded ⟨3,0,false⟩ ⟨205,209,247,8192,0,260⟩ :=
  zero_profile z77None

theorem z78Clear : Excluded ⟨3,0,false⟩ ⟨209,212,0,209,0,260⟩ :=
  from_scan z78P z78Passed marketProof1 shelfProof3 shelfProof0
    z78Tag.eq z78T.eq z78U.eq z78V.eq

theorem z79Clear : Excluded ⟨3,0,false⟩ ⟨209,212,209,8192,0,260⟩ :=
  zero_profile z79None

theorem z80Clear : Excluded ⟨3,0,false⟩ ⟨212,215,0,132,0,260⟩ :=
  from_scan z80P z80Passed marketProof1 shelfProof3 shelfProof0
    z80Tag.eq z80T.eq z80U.eq z80V.eq

theorem z81Clear : Excluded ⟨3,0,false⟩ ⟨212,215,132,196,0,260⟩ :=
  from_scan z81P z81Passed marketProof1 shelfProof3 shelfProof0
    z81Tag.eq z81T.eq z81U.eq z81V.eq

theorem z82Clear : Excluded ⟨3,0,false⟩ ⟨212,215,196,8192,0,260⟩ :=
  zero_profile z82None

theorem z83Clear : Excluded ⟨3,0,false⟩ ⟨215,219,0,119,0,260⟩ :=
  from_scan z83P z83Passed marketProof1 shelfProof3 shelfProof0
    z83Tag.eq z83T.eq z83U.eq z83V.eq

theorem z84Clear : Excluded ⟨3,0,false⟩ ⟨215,219,119,183,0,260⟩ :=
  from_scan z84P z84Passed marketProof1 shelfProof3 shelfProof0
    z84Tag.eq z84T.eq z84U.eq z84V.eq

theorem z85Clear : Excluded ⟨3,0,false⟩ ⟨215,219,183,8192,0,260⟩ :=
  zero_profile z85None

theorem z86Clear : Excluded ⟨3,0,false⟩ ⟨219,224,0,81,0,260⟩ :=
  from_scan z86P z86Passed marketProof1 shelfProof3 shelfProof0
    z86Tag.eq z86T.eq z86U.eq z86V.eq

theorem z87Clear : Excluded ⟨3,0,false⟩ ⟨219,224,81,166,0,260⟩ :=
  from_scan z87P z87Passed marketProof1 shelfProof3 shelfProof0
    z87Tag.eq z87T.eq z87U.eq z87V.eq

theorem z88Clear : Excluded ⟨3,0,false⟩ ⟨219,224,166,8192,0,260⟩ :=
  zero_profile z88None

theorem z89Clear : Excluded ⟨3,0,false⟩ ⟨224,226,0,59,0,260⟩ :=
  from_scan z89P z89Passed marketProof1 shelfProof3 shelfProof0
    z89Tag.eq z89T.eq z89U.eq z89V.eq

theorem z90Clear : Excluded ⟨3,0,false⟩ ⟨224,226,59,123,0,260⟩ :=
  from_scan z90P z90Passed marketProof1 shelfProof3 shelfProof0
    z90Tag.eq z90T.eq z90U.eq z90V.eq

theorem z91Clear : Excluded ⟨3,0,false⟩ ⟨224,226,123,8192,0,260⟩ :=
  zero_profile z91None

theorem z92Clear : Excluded ⟨3,0,false⟩ ⟨226,229,0,51,0,260⟩ :=
  from_scan z92P z92Passed marketProof1 shelfProof3 shelfProof0
    z92Tag.eq z92T.eq z92U.eq z92V.eq

theorem z93Clear : Excluded ⟨3,0,false⟩ ⟨226,229,51,115,0,260⟩ :=
  from_scan z93P z93Passed marketProof1 shelfProof3 shelfProof0
    z93Tag.eq z93T.eq z93U.eq z93V.eq

theorem z94Clear : Excluded ⟨3,0,false⟩ ⟨226,229,115,8192,0,260⟩ :=
  zero_profile z94None

theorem z95Clear : Excluded ⟨3,0,false⟩ ⟨229,232,0,59,0,260⟩ :=
  from_scan z95P z95Passed marketProof1 shelfProof3 shelfProof0
    z95Tag.eq z95T.eq z95U.eq z95V.eq

theorem z96Clear : Excluded ⟨3,0,false⟩ ⟨229,232,59,102,0,260⟩ :=
  from_scan z96P z96Passed marketProof1 shelfProof3 shelfProof0
    z96Tag.eq z96T.eq z96U.eq z96V.eq

theorem z97Clear : Excluded ⟨3,0,false⟩ ⟨229,232,102,8192,0,260⟩ :=
  zero_profile z97None

theorem z98Clear : Excluded ⟨3,0,false⟩ ⟨232,234,0,46,0,260⟩ :=
  from_scan z98P z98Passed marketProof1 shelfProof3 shelfProof0
    z98Tag.eq z98T.eq z98U.eq z98V.eq

theorem z99Clear : Excluded ⟨3,0,false⟩ ⟨232,234,46,89,0,260⟩ :=
  from_scan z99P z99Passed marketProof1 shelfProof3 shelfProof0
    z99Tag.eq z99T.eq z99U.eq z99V.eq

theorem z100Clear : Excluded ⟨3,0,false⟩ ⟨232,234,89,8192,0,260⟩ :=
  zero_profile z100None

theorem z101Clear : Excluded ⟨3,0,false⟩ ⟨234,236,0,59,0,260⟩ :=
  from_scan z101P z101Passed marketProof1 shelfProof3 shelfProof0
    z101Tag.eq z101T.eq z101U.eq z101V.eq

theorem z102Clear : Excluded ⟨3,0,false⟩ ⟨234,236,59,80,0,260⟩ :=
  from_scan z102P z102Passed marketProof1 shelfProof3 shelfProof0
    z102Tag.eq z102T.eq z102U.eq z102V.eq

theorem z103Clear : Excluded ⟨3,0,false⟩ ⟨234,236,80,8192,0,260⟩ :=
  zero_profile z103None

theorem z104Clear : Excluded ⟨3,0,false⟩ ⟨236,238,0,50,0,260⟩ :=
  from_scan z104P z104Passed marketProof1 shelfProof3 shelfProof0
    z104Tag.eq z104T.eq z104U.eq z104V.eq

theorem z105Clear : Excluded ⟨3,0,false⟩ ⟨236,238,50,72,0,260⟩ :=
  from_scan z105P z105Passed marketProof1 shelfProof3 shelfProof0
    z105Tag.eq z105T.eq z105U.eq z105V.eq

theorem z106Clear : Excluded ⟨3,0,false⟩ ⟨236,238,72,8192,0,260⟩ :=
  zero_profile z106None

theorem z107Clear : Excluded ⟨3,0,false⟩ ⟨238,241,0,20,0,260⟩ :=
  from_scan z107P z107Passed marketProof1 shelfProof3 shelfProof0
    z107Tag.eq z107T.eq z107U.eq z107V.eq

theorem z108Clear : Excluded ⟨3,0,false⟩ ⟨238,241,20,42,0,260⟩ :=
  from_scan z108P z108Passed marketProof1 shelfProof3 shelfProof0
    z108Tag.eq z108T.eq z108U.eq z108V.eq

theorem z109Clear : Excluded ⟨3,0,false⟩ ⟨238,241,42,63,0,260⟩ :=
  from_scan z109P z109Passed marketProof1 shelfProof3 shelfProof0
    z109Tag.eq z109T.eq z109U.eq z109V.eq

theorem z110Clear : Excluded ⟨3,0,false⟩ ⟨238,241,63,8192,0,260⟩ :=
  zero_profile z110None

theorem z111Clear : Excluded ⟨3,0,false⟩ ⟨241,243,0,29,0,260⟩ :=
  from_scan z111P z111Passed marketProof1 shelfProof3 shelfProof0
    z111Tag.eq z111T.eq z111U.eq z111V.eq

theorem z112Clear : Excluded ⟨3,0,false⟩ ⟨241,243,29,8192,0,260⟩ :=
  zero_profile z112None

theorem z113Clear : Excluded ⟨3,0,false⟩ ⟨243,244,0,20,0,260⟩ :=
  from_scan z113P z113Passed marketProof1 shelfProof3 shelfProof0
    z113Tag.eq z113T.eq z113U.eq z113V.eq

theorem z114Clear : Excluded ⟨3,0,false⟩ ⟨243,244,20,8192,0,260⟩ :=
  zero_profile z114None

theorem z115Clear : Excluded ⟨3,0,false⟩ ⟨244,246,0,16,0,260⟩ :=
  from_scan z115P z115Passed marketProof1 shelfProof3 shelfProof0
    z115Tag.eq z115T.eq z115U.eq z115V.eq

theorem z116Clear : Excluded ⟨3,0,false⟩ ⟨244,246,16,8192,0,260⟩ :=
  zero_profile z116None

theorem z117Clear : Excluded ⟨3,0,false⟩ ⟨246,247,0,29,0,260⟩ :=
  from_scan z117P z117Passed marketProof1 shelfProof3 shelfProof0
    z117Tag.eq z117T.eq z117U.eq z117V.eq

theorem z118Clear : Excluded ⟨3,0,false⟩ ⟨246,247,29,8192,0,260⟩ :=
  zero_profile z118None

theorem z119Clear : Excluded ⟨3,0,false⟩ ⟨247,248,0,25,0,260⟩ :=
  from_scan z119P z119Passed marketProof1 shelfProof3 shelfProof0
    z119Tag.eq z119T.eq z119U.eq z119V.eq

theorem z120Clear : Excluded ⟨3,0,false⟩ ⟨247,248,25,8192,0,260⟩ :=
  zero_profile z120None

theorem z121Clear : Excluded ⟨3,0,false⟩ ⟨248,250,0,8192,0,260⟩ :=
  zero_profile z121None

theorem z122Clear : Excluded ⟨3,0,false⟩ ⟨250,256,0,8192,0,260⟩ :=
  zero_profile z122None

theorem z123Clear : Excluded ⟨3,0,false⟩ ⟨256,260,0,8192,0,260⟩ :=
  excluded_tail z123Tail

theorem case300Band0 : Excluded ⟨3,0,false⟩ ⟨0,132,0,8192,0,260⟩ :=
  (joinP z61Clear z62Clear)

theorem case300Band1 : Excluded ⟨3,0,false⟩ ⟨132,156,0,8192,0,260⟩ :=
  (joinP z63Clear z64Clear)

theorem case300Band2 : Excluded ⟨3,0,false⟩ ⟨156,180,0,8192,0,260⟩ :=
  (joinP z65Clear z66Clear)

theorem case300Band3 : Excluded ⟨3,0,false⟩ ⟨180,190,0,8192,0,260⟩ :=
  (joinP z67Clear z68Clear)

theorem case300Band4 : Excluded ⟨3,0,false⟩ ⟨190,196,0,8192,0,260⟩ :=
  (joinP z69Clear z70Clear)

theorem case300Band5 : Excluded ⟨3,0,false⟩ ⟨196,201,0,8192,0,260⟩ :=
  (joinP z71Clear z72Clear)

theorem case300Band6 : Excluded ⟨3,0,false⟩ ⟨201,205,0,8192,0,260⟩ :=
  (joinP z73Clear z74Clear)

theorem case300Band7 : Excluded ⟨3,0,false⟩ ⟨205,209,0,8192,0,260⟩ :=
  (joinP z75Clear (joinP z76Clear z77Clear))

theorem case300Band8 : Excluded ⟨3,0,false⟩ ⟨209,212,0,8192,0,260⟩ :=
  (joinP z78Clear z79Clear)

theorem case300Band9 : Excluded ⟨3,0,false⟩ ⟨212,215,0,8192,0,260⟩ :=
  (joinP z80Clear (joinP z81Clear z82Clear))

theorem case300Band10 : Excluded ⟨3,0,false⟩ ⟨215,219,0,8192,0,260⟩ :=
  (joinP z83Clear (joinP z84Clear z85Clear))

theorem case300Band11 : Excluded ⟨3,0,false⟩ ⟨219,224,0,8192,0,260⟩ :=
  (joinP z86Clear (joinP z87Clear z88Clear))

theorem case300Band12 : Excluded ⟨3,0,false⟩ ⟨224,226,0,8192,0,260⟩ :=
  (joinP z89Clear (joinP z90Clear z91Clear))

theorem case300Band13 : Excluded ⟨3,0,false⟩ ⟨226,229,0,8192,0,260⟩ :=
  (joinP z92Clear (joinP z93Clear z94Clear))

theorem case300Band14 : Excluded ⟨3,0,false⟩ ⟨229,232,0,8192,0,260⟩ :=
  (joinP z95Clear (joinP z96Clear z97Clear))

theorem case300Band15 : Excluded ⟨3,0,false⟩ ⟨232,234,0,8192,0,260⟩ :=
  (joinP z98Clear (joinP z99Clear z100Clear))

theorem case300Band16 : Excluded ⟨3,0,false⟩ ⟨234,236,0,8192,0,260⟩ :=
  (joinP z101Clear (joinP z102Clear z103Clear))

theorem case300Band17 : Excluded ⟨3,0,false⟩ ⟨236,238,0,8192,0,260⟩ :=
  (joinP z104Clear (joinP z105Clear z106Clear))

theorem case300Band18 : Excluded ⟨3,0,false⟩ ⟨238,241,0,8192,0,260⟩ :=
  (joinP (joinP z107Clear z108Clear) (joinP z109Clear z110Clear))

theorem case300Band19 : Excluded ⟨3,0,false⟩ ⟨241,243,0,8192,0,260⟩ :=
  (joinP z111Clear z112Clear)

theorem case300Band20 : Excluded ⟨3,0,false⟩ ⟨243,244,0,8192,0,260⟩ :=
  (joinP z113Clear z114Clear)

theorem case300Band21 : Excluded ⟨3,0,false⟩ ⟨244,246,0,8192,0,260⟩ :=
  (joinP z115Clear z116Clear)

theorem case300Band22 : Excluded ⟨3,0,false⟩ ⟨246,247,0,8192,0,260⟩ :=
  (joinP z117Clear z118Clear)

theorem case300Band23 : Excluded ⟨3,0,false⟩ ⟨247,248,0,8192,0,260⟩ :=
  (joinP z119Clear z120Clear)

theorem case300Band24 : Excluded ⟨3,0,false⟩ ⟨248,250,0,8192,0,260⟩ :=
  z121Clear

theorem case300Band25 : Excluded ⟨3,0,false⟩ ⟨250,256,0,8192,0,260⟩ :=
  z122Clear

theorem case300Band26 : Excluded ⟨3,0,false⟩ ⟨256,260,0,8192,0,260⟩ :=
  z123Clear

theorem safe300 : Safe ⟨3,0,false⟩ :=
  clear_whole (joinE (joinE (joinE (joinE case300Band0 (joinE case300Band1 case300Band2)) (joinE case300Band3 (joinE case300Band4 case300Band5))) (joinE (joinE case300Band6 (joinE case300Band7 case300Band8)) (joinE (joinE case300Band9 case300Band10) (joinE case300Band11 case300Band12)))) (joinE (joinE (joinE case300Band13 (joinE case300Band14 case300Band15)) (joinE (joinE case300Band16 case300Band17) (joinE case300Band18 case300Band19))) (joinE (joinE case300Band20 (joinE case300Band21 case300Band22)) (joinE (joinE case300Band23 case300Band24) (joinE case300Band25 case300Band26)))))

end OrderTriple.Witness
