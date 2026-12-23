import Conjectures.Erdos.P931.Finite08
import Conjectures.Erdos.P931.Finite13
import Conjectures.Erdos.P931.Finite20

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- SmallData143 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def coeff143_0 : List (Jet × List Row) := [
 (sj6_2_2,[⟨0,0,0,0x2064741fde325a8d05dd585ae00000⟩,⟨2,0,0x5dcb7c4536a8732a1f55fe340000,0⟩]),
 (sj6_2_3,[⟨0,1,0,0x89e3aa2df739e0e1a7624deac0000⟩,⟨0,3,0,0xd053ed31a2ec7ec8ff8e364a40000⟩,⟨2,1,0xf78acf61803d4c41ad482f180000,0⟩]),
 (sj6_2_4,[⟨0,0,0,0x894d01a4d13be9ee9147b760ac0000⟩,⟨0,2,0x116d2609f165482f7c9f85c0300000,0⟩,⟨0,4,0x42fbf7d06dc62319601d3bc0000,0⟩,⟨2,0,0x168a237631ece413ab674547682000,0⟩,⟨2,2,0,0x9cb43c3981d8c16988b17a162000⟩,⟨4,0,0,0x11224f5a9a59b5a0e3292488e9800⟩,⟨6,0,0x54310ed576752565ee464032000,0⟩,⟨8,0,0,0x936f5dec354c7668a36b68800⟩]),
 (sj6_2_5,[⟨0,1,0,0x6c9830713911888602363d05d0000⟩,⟨0,3,0x2c6c77273ecdfc338349522e30000,0⟩,⟨0,5,0,0x3e9fbfad372ccd35c1be7f8a0000⟩,⟨2,1,0,0x259278e4625fd80479bd94e1e400⟩,⟨2,3,0xdbcdcd8d12565f99cf79320b400,0⟩,⟨4,1,0,0x356819aa2ceae5a388c5e0d6c00⟩,⟨4,3,0x1c024e1be6d2e98b698a7e400,0⟩,⟨6,1,0x1d2c2a2ac7a49ef9133e5fd400,0⟩,⟨8,1,0,0x33908651b566ecfecb289f00⟩]),
 (sj6_2_6,[⟨0,0,0x903f7d1e9ecaf8b6edb3a5106000,0⟩,⟨0,2,0,0x2b9046d85591d545b7767231c000⟩,⟨0,4,0x2d2f75f516d3268ba0e83eb6000,0⟩,⟨2,0,0,0x43b753b1a53726e90adc62d7ad80⟩,⟨2,2,0xc1b7807fa92fb71a66f6ab62700,0⟩,⟨2,4,0,0x4068918fb67aabdf3cd2c11980⟩,⟨4,0,0x729a1f7fcd267a0e1e2af591080,0⟩,⟨4,2,0,0x175b3538c3c1f299416dd4ddfa0⟩,⟨6,0,0,0x10a762a88e5c8ea79d844b93fc⟩,⟨6,2,0x1252fd3924056110fc7e5078d0,0⟩,⟨8,0,0,0x305a19280caa7931359cba460⟩,⟨8,2,0,0x44efcea7e7a56aac82fc0b68⟩,⟨10,0,0x102e6ad94229ee3876c6e27f,0⟩,⟨12,0,0x111278c08cb151660ab11,0⟩]),
 (sj6_2_9,[⟨0,0,0x64ac5ab1ad8eda7005aa0377400000,0⟩]),
 (sj6_2_10,[⟨0,1,0x10a5a93913d6bbd0ad1f169c800000,0⟩])]

def idc143 : Cert := build 6 2 2 2 3 0 (coeff143_0)
def offset143 : Grid := ⟨211,1,[0,0,0]⟩

end JSP773.Sm
end

/- SmallCheck141 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def ib141 : Bundle := ⟨⟨7,4,8,2,3,2,3,0,2,1,2,1,false,true,-3,2⟩,idc141,offset141,2,0,0,13,[(-23, 12),(-19, 10),(-15, 8),(-11, 6),(-7, 4),(1, 0),(5, -2),(9, -4),(13, -6),(17, -8),(21, -10)]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules141 : basic ib141=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope141 : pointTest ib141=true := by decide +kernel

theorem ready141 : Ready ib141.head ib141.cert := point_ready rules141 slope141

def ib142 : Bundle := ⟨⟨8,4,9,2,3,3,1,0,2,1,2,1,false,true,21,-10⟩,idc142,offset142,2,1,0,17,[(-11, 6),(-3, 2),(1, 0),(9, -4),(13, -6),(17, -8),(25, -12),(29, -14)]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules142 : basic ib142=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope142 : pointTest ib142=true := by decide +kernel

theorem ready142 : Ready ib142.head ib142.cert := point_ready rules142 slope142

def ib143 : Bundle := ⟨⟨9,4,6,2,2,2,3,0,2,1,2,1,false,true,21,-10⟩,idc143,offset143,1,0,0,15,[(5, -2),(13, -6),(17, -8)]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules143 : basic ib143=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope143 : pointTest ib143=true := by decide +kernel

theorem ready143 : Ready ib143.head ib143.cert := point_ready rules143 slope143

end JSP773.Sm
end

/- SmallMT141 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem trialMark141 : sampleMarks offset141 idc141 7 4 2 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem trialMark142 : sampleMarks offset142 idc142 8 4 2 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem trialMark143 : sampleMarks offset143 idc143 9 4 1 = true := by decide +kernel

end JSP773.Sm
end

/- SmallUnit08 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def unit8 : List Segment := [seg ib133,seg ib134,seg ib135,seg ib136,seg ib137,seg ib138,seg ib139,seg ib140,seg ib141,seg ib142,seg ib143]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem complete8 : Good unit8 :=
  good_cons (checked_stops (checked rules133 trialMark133 ready133) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules134 trialMark134 ready134) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules135 trialMark135 ready135) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules136 trialMark136 ready136) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules137 trialMark137 ready137) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules138 trialMark138 ready138) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules139 trialMark139 ready139) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules140 trialMark140 ready140) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules141 trialMark141 ready141) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules142 trialMark142 ready142) (by decide +kernel) (by decide +kernel)) (
  good_cons (checked_stops (checked rules143 trialMark143 ready143) (by decide +kernel) (by decide +kernel)) good_nil))))))))))

end JSP773.Sm
end

/- SmallAll -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def higher : List Segment := unit0 ++ unit1 ++ unit2 ++ unit3 ++ unit4 ++ unit5 ++ unit6 ++ unit7 ++ unit8

theorem higher_good : Good higher := good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (complete0) complete1) complete2) complete3) complete4) complete5) complete6) complete7) complete8

end JSP773.Sm
end
