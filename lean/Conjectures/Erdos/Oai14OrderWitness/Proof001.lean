import Conjectures.Erdos.Oai14OrderWitness.Bridge
import Conjectures.Erdos.Oai14OrderWitness.Basis0
import Conjectures.Erdos.Oai14OrderWitness.Basis2
import Conjectures.Erdos.Oai14OrderWitness.Search03
/-
SPDX-License-Identifier: Apache-2.0

All price intervals for the sum case with tags 0 and 0.
-/

namespace OrderTriple.Witness
open Packed

theorem z42Clear : Excluded ⟨0,0,true⟩ ⟨0,132,0,875,0,228⟩ :=
  from_scan z42P z42Passed marketProof2 shelfProof0 shelfProof0
    z42Tag.eq z42T.eq z42U.eq z42V.eq

theorem z43Clear : Excluded ⟨0,0,true⟩ ⟨0,132,875,8192,0,228⟩ :=
  excluded_tail z43Tail

theorem z44Clear : Excluded ⟨0,0,true⟩ ⟨132,148,0,309,0,228⟩ :=
  from_scan z44P z44Passed marketProof2 shelfProof0 shelfProof0
    z44Tag.eq z44T.eq z44U.eq z44V.eq

theorem z45Clear : Excluded ⟨0,0,true⟩ ⟨132,148,309,8192,0,228⟩ :=
  excluded_tail z45Tail

theorem z46Clear : Excluded ⟨0,0,true⟩ ⟨148,164,0,240,0,228⟩ :=
  from_scan z46P z46Passed marketProof2 shelfProof0 shelfProof0
    z46Tag.eq z46T.eq z46U.eq z46V.eq

theorem z47Clear : Excluded ⟨0,0,true⟩ ⟨148,164,240,8192,0,228⟩ :=
  excluded_tail z47Tail

theorem z48Clear : Excluded ⟨0,0,true⟩ ⟨164,174,0,172,0,228⟩ :=
  from_scan z48P z48Passed marketProof2 shelfProof0 shelfProof0
    z48Tag.eq z48T.eq z48U.eq z48V.eq

theorem z49Clear : Excluded ⟨0,0,true⟩ ⟨164,174,172,8192,0,228⟩ :=
  excluded_tail z49Tail

theorem z50Clear : Excluded ⟨0,0,true⟩ ⟨174,182,0,129,0,228⟩ :=
  from_scan z50P z50Passed marketProof2 shelfProof0 shelfProof0
    z50Tag.eq z50T.eq z50U.eq z50V.eq

theorem z51Clear : Excluded ⟨0,0,true⟩ ⟨174,182,129,8192,0,228⟩ :=
  excluded_tail z51Tail

theorem z52Clear : Excluded ⟨0,0,true⟩ ⟨182,188,0,94,0,228⟩ :=
  from_scan z52P z52Passed marketProof2 shelfProof0 shelfProof0
    z52Tag.eq z52T.eq z52U.eq z52V.eq

theorem z53Clear : Excluded ⟨0,0,true⟩ ⟨182,188,94,8192,0,228⟩ :=
  excluded_tail z53Tail

theorem z54Clear : Excluded ⟨0,0,true⟩ ⟨188,196,0,69,0,228⟩ :=
  from_scan z54P z54Passed marketProof2 shelfProof0 shelfProof0
    z54Tag.eq z54T.eq z54U.eq z54V.eq

theorem z55Clear : Excluded ⟨0,0,true⟩ ⟨188,196,69,8192,0,228⟩ :=
  excluded_tail z55Tail

theorem z56Clear : Excluded ⟨0,0,true⟩ ⟨196,199,0,34,0,228⟩ :=
  from_scan z56P z56Passed marketProof2 shelfProof0 shelfProof0
    z56Tag.eq z56T.eq z56U.eq z56V.eq

theorem z57Clear : Excluded ⟨0,0,true⟩ ⟨196,199,34,8192,0,228⟩ :=
  excluded_tail z57Tail

theorem z58Clear : Excluded ⟨0,0,true⟩ ⟨199,204,0,21,0,228⟩ :=
  vacantT marketProof2 z58Tag.eq z58Empty

theorem z59Clear : Excluded ⟨0,0,true⟩ ⟨199,204,21,8192,0,228⟩ :=
  excluded_tail z59Tail

theorem z60Clear : Excluded ⟨0,0,true⟩ ⟨204,228,0,8192,0,228⟩ :=
  excluded_tail z60Tail

theorem case001Band0 : Excluded ⟨0,0,true⟩ ⟨0,132,0,8192,0,228⟩ :=
  (joinP z42Clear z43Clear)

theorem case001Band1 : Excluded ⟨0,0,true⟩ ⟨132,148,0,8192,0,228⟩ :=
  (joinP z44Clear z45Clear)

theorem case001Band2 : Excluded ⟨0,0,true⟩ ⟨148,164,0,8192,0,228⟩ :=
  (joinP z46Clear z47Clear)

theorem case001Band3 : Excluded ⟨0,0,true⟩ ⟨164,174,0,8192,0,228⟩ :=
  (joinP z48Clear z49Clear)

theorem case001Band4 : Excluded ⟨0,0,true⟩ ⟨174,182,0,8192,0,228⟩ :=
  (joinP z50Clear z51Clear)

theorem case001Band5 : Excluded ⟨0,0,true⟩ ⟨182,188,0,8192,0,228⟩ :=
  (joinP z52Clear z53Clear)

theorem case001Band6 : Excluded ⟨0,0,true⟩ ⟨188,196,0,8192,0,228⟩ :=
  (joinP z54Clear z55Clear)

theorem case001Band7 : Excluded ⟨0,0,true⟩ ⟨196,199,0,8192,0,228⟩ :=
  (joinP z56Clear z57Clear)

theorem case001Band8 : Excluded ⟨0,0,true⟩ ⟨199,204,0,8192,0,228⟩ :=
  (joinP z58Clear z59Clear)

theorem case001Band9 : Excluded ⟨0,0,true⟩ ⟨204,228,0,8192,0,228⟩ :=
  z60Clear

theorem safe001 : Safe ⟨0,0,true⟩ :=
  clear_whole (joinE (joinE (joinE case001Band0 case001Band1) (joinE case001Band2 (joinE case001Band3 case001Band4))) (joinE (joinE case001Band5 case001Band6) (joinE case001Band7 (joinE case001Band8 case001Band9))))

end OrderTriple.Witness
