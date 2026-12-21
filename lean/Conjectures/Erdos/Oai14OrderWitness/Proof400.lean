import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis4
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis1
import Conjectures.Erdos.Oai14OrderWitness.Search50
import Conjectures.Erdos.Oai14OrderWitness.Search51
import Conjectures.Erdos.Oai14OrderWitness.Search52
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the addend case with tags 4 and 0.
-/

namespace OrderTriple.Witness
open Packed

theorem z268Clear : Excluded ⟨4,0,false⟩ ⟨0,148,0,5735,0,228⟩ :=
  from_scan z268P z268Passed marketProof1 shelfProof4 shelfProof0
    z268Tag.eq z268T.eq z268U.eq z268V.eq

theorem z269Clear : Excluded ⟨4,0,false⟩ ⟨0,148,5735,8192,0,228⟩ :=
  excluded_tail z269Tail

theorem z270Clear : Excluded ⟨4,0,false⟩ ⟨148,172,0,513,0,228⟩ :=
  from_scan z270P z270Passed marketProof1 shelfProof4 shelfProof0
    z270Tag.eq z270T.eq z270U.eq z270V.eq

theorem z271Clear : Excluded ⟨4,0,false⟩ ⟨148,172,513,8192,0,228⟩ :=
  zero_profile z271None

theorem z272Clear : Excluded ⟨4,0,false⟩ ⟨172,182,0,218,0,228⟩ :=
  from_scan z272P z272Passed marketProof1 shelfProof4 shelfProof0
    z272Tag.eq z272T.eq z272U.eq z272V.eq

theorem z273Clear : Excluded ⟨4,0,false⟩ ⟨172,182,218,325,0,228⟩ :=
  from_scan z273P z273Passed marketProof1 shelfProof4 shelfProof0
    z273Tag.eq z273T.eq z273U.eq z273V.eq

theorem z274Clear : Excluded ⟨4,0,false⟩ ⟨172,182,325,8192,0,228⟩ :=
  zero_profile z274None

theorem z275Clear : Excluded ⟨4,0,false⟩ ⟨182,188,0,197,0,228⟩ :=
  from_scan z275P z275Passed marketProof1 shelfProof4 shelfProof0
    z275Tag.eq z275T.eq z275U.eq z275V.eq

theorem z276Clear : Excluded ⟨4,0,false⟩ ⟨182,188,197,261,0,228⟩ :=
  from_scan z276P z276Passed marketProof1 shelfProof4 shelfProof0
    z276Tag.eq z276T.eq z276U.eq z276V.eq

theorem z277Clear : Excluded ⟨4,0,false⟩ ⟨182,188,261,8192,0,228⟩ :=
  zero_profile z277None

theorem z278Clear : Excluded ⟨4,0,false⟩ ⟨188,196,0,128,0,228⟩ :=
  from_scan z278P z278Passed marketProof1 shelfProof4 shelfProof0
    z278Tag.eq z278T.eq z278U.eq z278V.eq

theorem z279Clear : Excluded ⟨4,0,false⟩ ⟨188,196,128,214,0,228⟩ :=
  from_scan z279P z279Passed marketProof1 shelfProof4 shelfProof0
    z279Tag.eq z279T.eq z279U.eq z279V.eq

theorem z280Clear : Excluded ⟨4,0,false⟩ ⟨188,196,214,8192,0,228⟩ :=
  zero_profile z280None

theorem z281Clear : Excluded ⟨4,0,false⟩ ⟨196,202,0,51,0,228⟩ :=
  from_scan z281P z281Passed marketProof1 shelfProof4 shelfProof0
    z281Tag.eq z281T.eq z281U.eq z281V.eq

theorem z282Clear : Excluded ⟨4,0,false⟩ ⟨196,202,51,158,0,228⟩ :=
  from_scan z282P z282Passed marketProof1 shelfProof4 shelfProof0
    z282Tag.eq z282T.eq z282U.eq z282V.eq

theorem z283Clear : Excluded ⟨4,0,false⟩ ⟨196,202,158,8192,0,228⟩ :=
  zero_profile z283None

theorem z284Clear : Excluded ⟨4,0,false⟩ ⟨202,208,0,47,0,228⟩ :=
  from_scan z284P z284Passed marketProof1 shelfProof4 shelfProof0
    z284Tag.eq z284T.eq z284U.eq z284V.eq

theorem z285Clear : Excluded ⟨4,0,false⟩ ⟨202,208,47,132,0,228⟩ :=
  from_scan z285P z285Passed marketProof1 shelfProof4 shelfProof0
    z285Tag.eq z285T.eq z285U.eq z285V.eq

theorem z286Clear : Excluded ⟨4,0,false⟩ ⟨202,208,132,8192,0,228⟩ :=
  zero_profile z286None

theorem z287Clear : Excluded ⟨4,0,false⟩ ⟨208,213,0,43,0,228⟩ :=
  from_scan z287P z287Passed marketProof1 shelfProof4 shelfProof0
    z287Tag.eq z287T.eq z287U.eq z287V.eq

theorem z288Clear : Excluded ⟨4,0,false⟩ ⟨208,213,43,85,0,228⟩ :=
  from_scan z288P z288Passed marketProof1 shelfProof4 shelfProof0
    z288Tag.eq z288T.eq z288U.eq z288V.eq

theorem z289Clear : Excluded ⟨4,0,false⟩ ⟨208,213,85,8192,0,228⟩ :=
  zero_profile z289None

theorem z290Clear : Excluded ⟨4,0,false⟩ ⟨213,214,0,64,0,228⟩ :=
  from_scan z290P z290Passed marketProof1 shelfProof4 shelfProof0
    z290Tag.eq z290T.eq z290U.eq z290V.eq

theorem z291Clear : Excluded ⟨4,0,false⟩ ⟨213,214,64,8192,0,228⟩ :=
  zero_profile z291None

theorem z292Clear : Excluded ⟨4,0,false⟩ ⟨214,218,0,60,0,228⟩ :=
  from_scan z292P z292Passed marketProof1 shelfProof4 shelfProof0
    z292Tag.eq z292T.eq z292U.eq z292V.eq

theorem z293Clear : Excluded ⟨4,0,false⟩ ⟨214,218,60,8192,0,228⟩ :=
  zero_profile z293None

theorem z294Clear : Excluded ⟨4,0,false⟩ ⟨218,220,0,42,0,228⟩ :=
  from_scan z294P z294Passed marketProof1 shelfProof4 shelfProof0
    z294Tag.eq z294T.eq z294U.eq z294V.eq

theorem z295Clear : Excluded ⟨4,0,false⟩ ⟨218,220,42,8192,0,228⟩ :=
  zero_profile z295None

theorem z296Clear : Excluded ⟨4,0,false⟩ ⟨220,222,0,34,0,228⟩ :=
  from_scan z296P z296Passed marketProof1 shelfProof4 shelfProof0
    z296Tag.eq z296T.eq z296U.eq z296V.eq

theorem z297Clear : Excluded ⟨4,0,false⟩ ⟨220,222,34,8192,0,228⟩ :=
  zero_profile z297None

theorem z298Clear : Excluded ⟨4,0,false⟩ ⟨222,223,0,25,0,228⟩ :=
  from_scan z298P z298Passed marketProof1 shelfProof4 shelfProof0
    z298Tag.eq z298T.eq z298U.eq z298V.eq

theorem z299Clear : Excluded ⟨4,0,false⟩ ⟨222,223,25,8192,0,228⟩ :=
  zero_profile z299None

theorem z300Clear : Excluded ⟨4,0,false⟩ ⟨223,224,0,8192,0,228⟩ :=
  zero_profile z300None

theorem z301Clear : Excluded ⟨4,0,false⟩ ⟨224,228,0,8192,0,228⟩ :=
  excluded_tail z301Tail

theorem case400Band0 : Excluded ⟨4,0,false⟩ ⟨0,148,0,8192,0,228⟩ :=
  (joinP z268Clear z269Clear)

theorem case400Band1 : Excluded ⟨4,0,false⟩ ⟨148,172,0,8192,0,228⟩ :=
  (joinP z270Clear z271Clear)

theorem case400Band2 : Excluded ⟨4,0,false⟩ ⟨172,182,0,8192,0,228⟩ :=
  (joinP z272Clear (joinP z273Clear z274Clear))

theorem case400Band3 : Excluded ⟨4,0,false⟩ ⟨182,188,0,8192,0,228⟩ :=
  (joinP z275Clear (joinP z276Clear z277Clear))

theorem case400Band4 : Excluded ⟨4,0,false⟩ ⟨188,196,0,8192,0,228⟩ :=
  (joinP z278Clear (joinP z279Clear z280Clear))

theorem case400Band5 : Excluded ⟨4,0,false⟩ ⟨196,202,0,8192,0,228⟩ :=
  (joinP z281Clear (joinP z282Clear z283Clear))

theorem case400Band6 : Excluded ⟨4,0,false⟩ ⟨202,208,0,8192,0,228⟩ :=
  (joinP z284Clear (joinP z285Clear z286Clear))

theorem case400Band7 : Excluded ⟨4,0,false⟩ ⟨208,213,0,8192,0,228⟩ :=
  (joinP z287Clear (joinP z288Clear z289Clear))

theorem case400Band8 : Excluded ⟨4,0,false⟩ ⟨213,214,0,8192,0,228⟩ :=
  (joinP z290Clear z291Clear)

theorem case400Band9 : Excluded ⟨4,0,false⟩ ⟨214,218,0,8192,0,228⟩ :=
  (joinP z292Clear z293Clear)

theorem case400Band10 : Excluded ⟨4,0,false⟩ ⟨218,220,0,8192,0,228⟩ :=
  (joinP z294Clear z295Clear)

theorem case400Band11 : Excluded ⟨4,0,false⟩ ⟨220,222,0,8192,0,228⟩ :=
  (joinP z296Clear z297Clear)

theorem case400Band12 : Excluded ⟨4,0,false⟩ ⟨222,223,0,8192,0,228⟩ :=
  (joinP z298Clear z299Clear)

theorem case400Band13 : Excluded ⟨4,0,false⟩ ⟨223,224,0,8192,0,228⟩ :=
  z300Clear

theorem case400Band14 : Excluded ⟨4,0,false⟩ ⟨224,228,0,8192,0,228⟩ :=
  z301Clear

theorem safe400 : Safe ⟨4,0,false⟩ :=
  clear_whole (joinE (joinE (joinE case400Band0 (joinE case400Band1 case400Band2)) (joinE (joinE case400Band3 case400Band4) (joinE case400Band5 case400Band6))) (joinE (joinE (joinE case400Band7 case400Band8) (joinE case400Band9 case400Band10)) (joinE (joinE case400Band11 case400Band12) (joinE case400Band13 case400Band14))))

end OrderTriple.Witness
