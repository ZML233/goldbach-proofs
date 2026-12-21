import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis3
import Conjectures.Erdos.Oai14OrderWitness.Basis1
import Conjectures.Erdos.Oai14OrderWitness.Search25
import Conjectures.Erdos.Oai14OrderWitness.Search26
import Conjectures.Erdos.Oai14OrderWitness.Search27
import Conjectures.Erdos.Oai14OrderWitness.Search28
import Conjectures.Erdos.Oai14OrderWitness.Search29
import Conjectures.Erdos.Oai14OrderWitness.Search30
import Conjectures.Erdos.Oai14OrderWitness.Search31
import Conjectures.Erdos.Oai14OrderWitness.Search32
import Conjectures.Erdos.Oai14OrderWitness.Search33
import Conjectures.Erdos.Oai14OrderWitness.Search34
import Conjectures.Erdos.Oai14OrderWitness.Search35
import Conjectures.Erdos.Oai14OrderWitness.Search36
import Conjectures.Erdos.Oai14OrderWitness.Search37
import Conjectures.Erdos.Oai14OrderWitness.Search38
import Conjectures.Erdos.Oai14OrderWitness.Search39
import Conjectures.Erdos.Oai14OrderWitness.Search40
import Conjectures.Erdos.Oai14OrderWitness.Search41
import Conjectures.Erdos.Oai14OrderWitness.Search42
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the addend case with tags 0 and 3.
-/

namespace OrderTriple.Witness
open Packed

theorem z155Clear : Excluded ⟨0,3,false⟩ ⟨0,132,0,6545,0,260⟩ :=
  from_scan z155P z155Passed marketProof1 shelfProof0 shelfProof3
    z155Tag.eq z155T.eq z155U.eq z155V.eq

theorem z156Clear : Excluded ⟨0,3,false⟩ ⟨0,132,6545,8192,0,260⟩ :=
  excluded_tail z156Tail

theorem z157Clear : Excluded ⟨0,3,false⟩ ⟨132,156,0,3163,0,260⟩ :=
  from_scan z157P z157Passed marketProof1 shelfProof0 shelfProof3
    z157Tag.eq z157T.eq z157U.eq z157V.eq

theorem z158Clear : Excluded ⟨0,3,false⟩ ⟨132,156,3163,8192,0,260⟩ :=
  excluded_tail z158Tail

theorem z159Clear : Excluded ⟨0,3,false⟩ ⟨156,172,0,607,0,260⟩ :=
  from_scan z159P z159Passed marketProof1 shelfProof0 shelfProof3
    z159Tag.eq z159T.eq z159U.eq z159V.eq

theorem z160Clear : Excluded ⟨0,3,false⟩ ⟨156,172,607,8192,0,260⟩ :=
  zero_profile z160None

theorem z161Clear : Excluded ⟨0,3,false⟩ ⟨172,184,0,496,0,260⟩ :=
  from_scan z161P z161Passed marketProof1 shelfProof0 shelfProof3
    z161Tag.eq z161T.eq z161U.eq z161V.eq

theorem z162Clear : Excluded ⟨0,3,false⟩ ⟨172,184,496,8192,0,260⟩ :=
  zero_profile z162None

theorem z163Clear : Excluded ⟨0,3,false⟩ ⟨184,192,0,401,0,260⟩ :=
  from_scan z163P z163Passed marketProof1 shelfProof0 shelfProof3
    z163Tag.eq z163T.eq z163U.eq z163V.eq

theorem z164Clear : Excluded ⟨0,3,false⟩ ⟨184,192,401,8192,0,260⟩ :=
  zero_profile z164None

theorem z165Clear : Excluded ⟨0,3,false⟩ ⟨192,198,0,282,0,260⟩ :=
  from_scan z165P z165Passed marketProof1 shelfProof0 shelfProof3
    z165Tag.eq z165T.eq z165U.eq z165V.eq

theorem z166Clear : Excluded ⟨0,3,false⟩ ⟨192,198,282,367,0,260⟩ :=
  from_scan z166P z166Passed marketProof1 shelfProof0 shelfProof3
    z166Tag.eq z166T.eq z166U.eq z166V.eq

theorem z167Clear : Excluded ⟨0,3,false⟩ ⟨192,198,367,8192,0,260⟩ :=
  zero_profile z167None

theorem z168Clear : Excluded ⟨0,3,false⟩ ⟨198,204,0,320,0,260⟩ :=
  from_scan z168P z168Passed marketProof1 shelfProof0 shelfProof3
    z168Tag.eq z168T.eq z168U.eq z168V.eq

theorem z169Clear : Excluded ⟨0,3,false⟩ ⟨198,204,320,8192,0,260⟩ :=
  zero_profile z169None

theorem z170Clear : Excluded ⟨0,3,false⟩ ⟨204,208,0,188,0,260⟩ :=
  from_scan z170P z170Passed marketProof1 shelfProof0 shelfProof3
    z170Tag.eq z170T.eq z170U.eq z170V.eq

theorem z171Clear : Excluded ⟨0,3,false⟩ ⟨204,208,188,294,0,260⟩ :=
  from_scan z171P z171Passed marketProof1 shelfProof0 shelfProof3
    z171Tag.eq z171T.eq z171U.eq z171V.eq

theorem z172Clear : Excluded ⟨0,3,false⟩ ⟨204,208,294,8192,0,260⟩ :=
  zero_profile z172None

theorem z173Clear : Excluded ⟨0,3,false⟩ ⟨208,213,0,192,0,260⟩ :=
  from_scan z173P z173Passed marketProof1 shelfProof0 shelfProof3
    z173Tag.eq z173T.eq z173U.eq z173V.eq

theorem z174Clear : Excluded ⟨0,3,false⟩ ⟨208,213,192,256,0,260⟩ :=
  from_scan z174P z174Passed marketProof1 shelfProof0 shelfProof3
    z174Tag.eq z174T.eq z174U.eq z174V.eq

theorem z175Clear : Excluded ⟨0,3,false⟩ ⟨208,213,256,277,0,260⟩ :=
  from_scan z175P z175Passed marketProof1 shelfProof0 shelfProof3
    z175Tag.eq z175T.eq z175U.eq z175V.eq

theorem z176Clear : Excluded ⟨0,3,false⟩ ⟨208,213,277,8192,0,260⟩ :=
  zero_profile z176None

theorem z177Clear : Excluded ⟨0,3,false⟩ ⟨213,216,0,128,0,260⟩ :=
  from_scan z177P z177Passed marketProof1 shelfProof0 shelfProof3
    z177Tag.eq z177T.eq z177U.eq z177V.eq

theorem z178Clear : Excluded ⟨0,3,false⟩ ⟨213,216,128,234,0,260⟩ :=
  from_scan z178P z178Passed marketProof1 shelfProof0 shelfProof3
    z178Tag.eq z178T.eq z178U.eq z178V.eq

theorem z179Clear : Excluded ⟨0,3,false⟩ ⟨213,216,234,8192,0,260⟩ :=
  zero_profile z179None

theorem z180Clear : Excluded ⟨0,3,false⟩ ⟨216,220,0,115,0,260⟩ :=
  from_scan z180P z180Passed marketProof1 shelfProof0 shelfProof3
    z180Tag.eq z180T.eq z180U.eq z180V.eq

theorem z181Clear : Excluded ⟨0,3,false⟩ ⟨216,220,115,221,0,260⟩ :=
  from_scan z181P z181Passed marketProof1 shelfProof0 shelfProof3
    z181Tag.eq z181T.eq z181U.eq z181V.eq

theorem z182Clear : Excluded ⟨0,3,false⟩ ⟨216,220,221,8192,0,260⟩ :=
  zero_profile z182None

theorem z183Clear : Excluded ⟨0,3,false⟩ ⟨220,224,0,76,0,260⟩ :=
  from_scan z183P z183Passed marketProof1 shelfProof0 shelfProof3
    z183Tag.eq z183T.eq z183U.eq z183V.eq

theorem z184Clear : Excluded ⟨0,3,false⟩ ⟨220,224,76,98,0,260⟩ :=
  from_scan z184P z184Passed marketProof1 shelfProof0 shelfProof3
    z184Tag.eq z184T.eq z184U.eq z184V.eq

theorem z185Clear : Excluded ⟨0,3,false⟩ ⟨220,224,98,204,0,260⟩ :=
  from_scan z185P z185Passed marketProof1 shelfProof0 shelfProof3
    z185Tag.eq z185T.eq z185U.eq z185V.eq

theorem z186Clear : Excluded ⟨0,3,false⟩ ⟨220,224,204,8192,0,260⟩ :=
  zero_profile z186None

theorem z187Clear : Excluded ⟨0,3,false⟩ ⟨224,228,0,59,0,260⟩ :=
  from_scan z187P z187Passed marketProof1 shelfProof0 shelfProof3
    z187Tag.eq z187T.eq z187U.eq z187V.eq

theorem z188Clear : Excluded ⟨0,3,false⟩ ⟨224,228,59,123,0,260⟩ :=
  from_scan z188P z188Passed marketProof1 shelfProof0 shelfProof3
    z188Tag.eq z188T.eq z188U.eq z188V.eq

theorem z189Clear : Excluded ⟨0,3,false⟩ ⟨224,228,123,166,0,260⟩ :=
  from_scan z189P z189Passed marketProof1 shelfProof0 shelfProof3
    z189Tag.eq z189T.eq z189U.eq z189V.eq

theorem z190Clear : Excluded ⟨0,3,false⟩ ⟨224,228,166,8192,0,260⟩ :=
  zero_profile z190None

theorem z191Clear : Excluded ⟨0,3,false⟩ ⟨228,231,0,42,0,260⟩ :=
  from_scan z191P z191Passed marketProof1 shelfProof0 shelfProof3
    z191Tag.eq z191T.eq z191U.eq z191V.eq

theorem z192Clear : Excluded ⟨0,3,false⟩ ⟨228,231,42,85,0,260⟩ :=
  from_scan z192P z192Passed marketProof1 shelfProof0 shelfProof3
    z192Tag.eq z192T.eq z192U.eq z192V.eq

theorem z193Clear : Excluded ⟨0,3,false⟩ ⟨228,231,85,149,0,260⟩ :=
  from_scan z193P z193Passed marketProof1 shelfProof0 shelfProof3
    z193Tag.eq z193T.eq z193U.eq z193V.eq

theorem z194Clear : Excluded ⟨0,3,false⟩ ⟨228,231,149,8192,0,260⟩ :=
  zero_profile z194None

theorem z195Clear : Excluded ⟨0,3,false⟩ ⟨231,234,0,50,0,260⟩ :=
  from_scan z195P z195Passed marketProof1 shelfProof0 shelfProof3
    z195Tag.eq z195T.eq z195U.eq z195V.eq

theorem z196Clear : Excluded ⟨0,3,false⟩ ⟨231,234,50,93,0,260⟩ :=
  from_scan z196P z196Passed marketProof1 shelfProof0 shelfProof3
    z196Tag.eq z196T.eq z196U.eq z196V.eq

theorem z197Clear : Excluded ⟨0,3,false⟩ ⟨231,234,93,136,0,260⟩ :=
  from_scan z197P z197Passed marketProof1 shelfProof0 shelfProof3
    z197Tag.eq z197T.eq z197U.eq z197V.eq

theorem z198Clear : Excluded ⟨0,3,false⟩ ⟨231,234,136,8192,0,260⟩ :=
  zero_profile z198None

theorem z199Clear : Excluded ⟨0,3,false⟩ ⟨234,236,0,59,0,260⟩ :=
  from_scan z199P z199Passed marketProof1 shelfProof0 shelfProof3
    z199Tag.eq z199T.eq z199U.eq z199V.eq

theorem z200Clear : Excluded ⟨0,3,false⟩ ⟨234,236,59,80,0,260⟩ :=
  from_scan z200P z200Passed marketProof1 shelfProof0 shelfProof3
    z200Tag.eq z200T.eq z200U.eq z200V.eq

theorem z201Clear : Excluded ⟨0,3,false⟩ ⟨234,236,80,123,0,260⟩ :=
  from_scan z201P z201Passed marketProof1 shelfProof0 shelfProof3
    z201Tag.eq z201T.eq z201U.eq z201V.eq

theorem z202Clear : Excluded ⟨0,3,false⟩ ⟨234,236,123,8192,0,260⟩ :=
  zero_profile z202None

theorem z203Clear : Excluded ⟨0,3,false⟩ ⟨236,238,0,50,0,260⟩ :=
  from_scan z203P z203Passed marketProof1 shelfProof0 shelfProof3
    z203Tag.eq z203T.eq z203U.eq z203V.eq

theorem z204Clear : Excluded ⟨0,3,false⟩ ⟨236,238,50,114,0,260⟩ :=
  from_scan z204P z204Passed marketProof1 shelfProof0 shelfProof3
    z204Tag.eq z204T.eq z204U.eq z204V.eq

theorem z205Clear : Excluded ⟨0,3,false⟩ ⟨236,238,114,8192,0,260⟩ :=
  zero_profile z205None

theorem z206Clear : Excluded ⟨0,3,false⟩ ⟨238,240,0,42,0,260⟩ :=
  from_scan z206P z206Passed marketProof1 shelfProof0 shelfProof3
    z206Tag.eq z206T.eq z206U.eq z206V.eq

theorem z207Clear : Excluded ⟨0,3,false⟩ ⟨238,240,42,106,0,260⟩ :=
  from_scan z207P z207Passed marketProof1 shelfProof0 shelfProof3
    z207Tag.eq z207T.eq z207U.eq z207V.eq

theorem z208Clear : Excluded ⟨0,3,false⟩ ⟨238,240,106,8192,0,260⟩ :=
  zero_profile z208None

theorem z209Clear : Excluded ⟨0,3,false⟩ ⟨240,242,0,55,0,260⟩ :=
  from_scan z209P z209Passed marketProof1 shelfProof0 shelfProof3
    z209Tag.eq z209T.eq z209U.eq z209V.eq

theorem z210Clear : Excluded ⟨0,3,false⟩ ⟨240,242,55,97,0,260⟩ :=
  from_scan z210P z210Passed marketProof1 shelfProof0 shelfProof3
    z210Tag.eq z210T.eq z210U.eq z210V.eq

theorem z211Clear : Excluded ⟨0,3,false⟩ ⟨240,242,97,8192,0,260⟩ :=
  zero_profile z211None

theorem z212Clear : Excluded ⟨0,3,false⟩ ⟨242,243,0,46,0,260⟩ :=
  from_scan z212P z212Passed marketProof1 shelfProof0 shelfProof3
    z212Tag.eq z212T.eq z212U.eq z212V.eq

theorem z213Clear : Excluded ⟨0,3,false⟩ ⟨242,243,46,89,0,260⟩ :=
  from_scan z213P z213Passed marketProof1 shelfProof0 shelfProof3
    z213Tag.eq z213T.eq z213U.eq z213V.eq

theorem z214Clear : Excluded ⟨0,3,false⟩ ⟨242,243,89,8192,0,260⟩ :=
  zero_profile z214None

theorem z215Clear : Excluded ⟨0,3,false⟩ ⟨243,244,0,42,0,260⟩ :=
  from_scan z215P z215Passed marketProof1 shelfProof0 shelfProof3
    z215Tag.eq z215T.eq z215U.eq z215V.eq

theorem z216Clear : Excluded ⟨0,3,false⟩ ⟨243,244,42,63,0,260⟩ :=
  from_scan z216P z216Passed marketProof1 shelfProof0 shelfProof3
    z216Tag.eq z216T.eq z216U.eq z216V.eq

theorem z217Clear : Excluded ⟨0,3,false⟩ ⟨243,244,63,8192,0,260⟩ :=
  zero_profile z217None

theorem z218Clear : Excluded ⟨0,3,false⟩ ⟨244,246,0,16,0,260⟩ :=
  from_scan z218P z218Passed marketProof1 shelfProof0 shelfProof3
    z218Tag.eq z218T.eq z218U.eq z218V.eq

theorem z219Clear : Excluded ⟨0,3,false⟩ ⟨244,246,16,59,0,260⟩ :=
  from_scan z219P z219Passed marketProof1 shelfProof0 shelfProof3
    z219Tag.eq z219T.eq z219U.eq z219V.eq

theorem z220Clear : Excluded ⟨0,3,false⟩ ⟨244,246,59,8192,0,260⟩ :=
  zero_profile z220None

theorem z221Clear : Excluded ⟨0,3,false⟩ ⟨246,248,0,29,0,260⟩ :=
  from_scan z221P z221Passed marketProof1 shelfProof0 shelfProof3
    z221Tag.eq z221T.eq z221U.eq z221V.eq

theorem z222Clear : Excluded ⟨0,3,false⟩ ⟨246,248,29,50,0,260⟩ :=
  from_scan z222P z222Passed marketProof1 shelfProof0 shelfProof3
    z222Tag.eq z222T.eq z222U.eq z222V.eq

theorem z223Clear : Excluded ⟨0,3,false⟩ ⟨246,248,50,8192,0,260⟩ :=
  zero_profile z223None

theorem z224Clear : Excluded ⟨0,3,false⟩ ⟨248,249,0,42,0,260⟩ :=
  from_scan z224P z224Passed marketProof1 shelfProof0 shelfProof3
    z224Tag.eq z224T.eq z224U.eq z224V.eq

theorem z225Clear : Excluded ⟨0,3,false⟩ ⟨248,249,42,8192,0,260⟩ :=
  zero_profile z225None

theorem z226Clear : Excluded ⟨0,3,false⟩ ⟨249,250,0,59,0,260⟩ :=
  from_scan z226P z226Passed marketProof1 shelfProof0 shelfProof3
    z226Tag.eq z226T.eq z226U.eq z226V.eq

theorem z227Clear : Excluded ⟨0,3,false⟩ ⟨249,250,59,8192,0,260⟩ :=
  zero_profile z227None

theorem z228Clear : Excluded ⟨0,3,false⟩ ⟨250,251,0,33,0,260⟩ :=
  from_scan z228P z228Passed marketProof1 shelfProof0 shelfProof3
    z228Tag.eq z228T.eq z228U.eq z228V.eq

theorem z229Clear : Excluded ⟨0,3,false⟩ ⟨250,251,33,8192,0,260⟩ :=
  zero_profile z229None

theorem z230Clear : Excluded ⟨0,3,false⟩ ⟨251,252,0,29,0,260⟩ :=
  from_scan z230P z230Passed marketProof1 shelfProof0 shelfProof3
    z230Tag.eq z230T.eq z230U.eq z230V.eq

theorem z231Clear : Excluded ⟨0,3,false⟩ ⟨251,252,29,8192,0,260⟩ :=
  zero_profile z231None

theorem z232Clear : Excluded ⟨0,3,false⟩ ⟨252,253,0,24,0,260⟩ :=
  from_scan z232P z232Passed marketProof1 shelfProof0 shelfProof3
    z232Tag.eq z232T.eq z232U.eq z232V.eq

theorem z233Clear : Excluded ⟨0,3,false⟩ ⟨252,253,24,8192,0,260⟩ :=
  zero_profile z233None

theorem z234Clear : Excluded ⟨0,3,false⟩ ⟨253,254,0,20,0,260⟩ :=
  from_scan z234P z234Passed marketProof1 shelfProof0 shelfProof3
    z234Tag.eq z234T.eq z234U.eq z234V.eq

theorem z235Clear : Excluded ⟨0,3,false⟩ ⟨253,254,20,8192,0,260⟩ :=
  zero_profile z235None

theorem z236Clear : Excluded ⟨0,3,false⟩ ⟨254,255,0,16,0,260⟩ :=
  from_scan z236P z236Passed marketProof1 shelfProof0 shelfProof3
    z236Tag.eq z236T.eq z236U.eq z236V.eq

theorem z237Clear : Excluded ⟨0,3,false⟩ ⟨254,255,16,8192,0,260⟩ :=
  zero_profile z237None

theorem z238Clear : Excluded ⟨0,3,false⟩ ⟨255,256,0,12,0,260⟩ :=
  from_scan z238P z238Passed marketProof1 shelfProof0 shelfProof3
    z238Tag.eq z238T.eq z238U.eq z238V.eq

theorem z239Clear : Excluded ⟨0,3,false⟩ ⟨255,256,12,8192,0,260⟩ :=
  excluded_tail z239Tail

theorem z240Clear : Excluded ⟨0,3,false⟩ ⟨256,260,0,8192,0,260⟩ :=
  excluded_tail z240Tail

theorem case030Band0 : Excluded ⟨0,3,false⟩ ⟨0,132,0,8192,0,260⟩ :=
  (joinP z155Clear z156Clear)

theorem case030Band1 : Excluded ⟨0,3,false⟩ ⟨132,156,0,8192,0,260⟩ :=
  (joinP z157Clear z158Clear)

theorem case030Band2 : Excluded ⟨0,3,false⟩ ⟨156,172,0,8192,0,260⟩ :=
  (joinP z159Clear z160Clear)

theorem case030Band3 : Excluded ⟨0,3,false⟩ ⟨172,184,0,8192,0,260⟩ :=
  (joinP z161Clear z162Clear)

theorem case030Band4 : Excluded ⟨0,3,false⟩ ⟨184,192,0,8192,0,260⟩ :=
  (joinP z163Clear z164Clear)

theorem case030Band5 : Excluded ⟨0,3,false⟩ ⟨192,198,0,8192,0,260⟩ :=
  (joinP z165Clear (joinP z166Clear z167Clear))

theorem case030Band6 : Excluded ⟨0,3,false⟩ ⟨198,204,0,8192,0,260⟩ :=
  (joinP z168Clear z169Clear)

theorem case030Band7 : Excluded ⟨0,3,false⟩ ⟨204,208,0,8192,0,260⟩ :=
  (joinP z170Clear (joinP z171Clear z172Clear))

theorem case030Band8 : Excluded ⟨0,3,false⟩ ⟨208,213,0,8192,0,260⟩ :=
  (joinP (joinP z173Clear z174Clear) (joinP z175Clear z176Clear))

theorem case030Band9 : Excluded ⟨0,3,false⟩ ⟨213,216,0,8192,0,260⟩ :=
  (joinP z177Clear (joinP z178Clear z179Clear))

theorem case030Band10 : Excluded ⟨0,3,false⟩ ⟨216,220,0,8192,0,260⟩ :=
  (joinP z180Clear (joinP z181Clear z182Clear))

theorem case030Band11 : Excluded ⟨0,3,false⟩ ⟨220,224,0,8192,0,260⟩ :=
  (joinP (joinP z183Clear z184Clear) (joinP z185Clear z186Clear))

theorem case030Band12 : Excluded ⟨0,3,false⟩ ⟨224,228,0,8192,0,260⟩ :=
  (joinP (joinP z187Clear z188Clear) (joinP z189Clear z190Clear))

theorem case030Band13 : Excluded ⟨0,3,false⟩ ⟨228,231,0,8192,0,260⟩ :=
  (joinP (joinP z191Clear z192Clear) (joinP z193Clear z194Clear))

theorem case030Band14 : Excluded ⟨0,3,false⟩ ⟨231,234,0,8192,0,260⟩ :=
  (joinP (joinP z195Clear z196Clear) (joinP z197Clear z198Clear))

theorem case030Band15 : Excluded ⟨0,3,false⟩ ⟨234,236,0,8192,0,260⟩ :=
  (joinP (joinP z199Clear z200Clear) (joinP z201Clear z202Clear))

theorem case030Band16 : Excluded ⟨0,3,false⟩ ⟨236,238,0,8192,0,260⟩ :=
  (joinP z203Clear (joinP z204Clear z205Clear))

theorem case030Band17 : Excluded ⟨0,3,false⟩ ⟨238,240,0,8192,0,260⟩ :=
  (joinP z206Clear (joinP z207Clear z208Clear))

theorem case030Band18 : Excluded ⟨0,3,false⟩ ⟨240,242,0,8192,0,260⟩ :=
  (joinP z209Clear (joinP z210Clear z211Clear))

theorem case030Band19 : Excluded ⟨0,3,false⟩ ⟨242,243,0,8192,0,260⟩ :=
  (joinP z212Clear (joinP z213Clear z214Clear))

theorem case030Band20 : Excluded ⟨0,3,false⟩ ⟨243,244,0,8192,0,260⟩ :=
  (joinP z215Clear (joinP z216Clear z217Clear))

theorem case030Band21 : Excluded ⟨0,3,false⟩ ⟨244,246,0,8192,0,260⟩ :=
  (joinP z218Clear (joinP z219Clear z220Clear))

theorem case030Band22 : Excluded ⟨0,3,false⟩ ⟨246,248,0,8192,0,260⟩ :=
  (joinP z221Clear (joinP z222Clear z223Clear))

theorem case030Band23 : Excluded ⟨0,3,false⟩ ⟨248,249,0,8192,0,260⟩ :=
  (joinP z224Clear z225Clear)

theorem case030Band24 : Excluded ⟨0,3,false⟩ ⟨249,250,0,8192,0,260⟩ :=
  (joinP z226Clear z227Clear)

theorem case030Band25 : Excluded ⟨0,3,false⟩ ⟨250,251,0,8192,0,260⟩ :=
  (joinP z228Clear z229Clear)

theorem case030Band26 : Excluded ⟨0,3,false⟩ ⟨251,252,0,8192,0,260⟩ :=
  (joinP z230Clear z231Clear)

theorem case030Band27 : Excluded ⟨0,3,false⟩ ⟨252,253,0,8192,0,260⟩ :=
  (joinP z232Clear z233Clear)

theorem case030Band28 : Excluded ⟨0,3,false⟩ ⟨253,254,0,8192,0,260⟩ :=
  (joinP z234Clear z235Clear)

theorem case030Band29 : Excluded ⟨0,3,false⟩ ⟨254,255,0,8192,0,260⟩ :=
  (joinP z236Clear z237Clear)

theorem case030Band30 : Excluded ⟨0,3,false⟩ ⟨255,256,0,8192,0,260⟩ :=
  (joinP z238Clear z239Clear)

theorem case030Band31 : Excluded ⟨0,3,false⟩ ⟨256,260,0,8192,0,260⟩ :=
  z240Clear

theorem safe030 : Safe ⟨0,3,false⟩ :=
  clear_whole (joinE (joinE (joinE (joinE (joinE case030Band0 case030Band1) (joinE case030Band2 case030Band3)) (joinE (joinE case030Band4 case030Band5) (joinE case030Band6 case030Band7))) (joinE (joinE (joinE case030Band8 case030Band9) (joinE case030Band10 case030Band11)) (joinE (joinE case030Band12 case030Band13) (joinE case030Band14 case030Band15)))) (joinE (joinE (joinE (joinE case030Band16 case030Band17) (joinE case030Band18 case030Band19)) (joinE (joinE case030Band20 case030Band21) (joinE case030Band22 case030Band23))) (joinE (joinE (joinE case030Band24 case030Band25) (joinE case030Band26 case030Band27)) (joinE (joinE case030Band28 case030Band29) (joinE case030Band30 case030Band31)))))

end OrderTriple.Witness
