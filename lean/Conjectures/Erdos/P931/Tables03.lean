import Conjectures.Erdos.P931.Endpoints02
import Conjectures.Erdos.P931.Slopes05
import Conjectures.Erdos.P931.Tables01
import Conjectures.Erdos.P931.Tables02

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

/- Sheets086 -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial


set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def itemsSheets086 : List Sheet := [⟨86,5,[((171,2,1),1,1,true),((172,2,1),0,1,true),((173,2,1),1,1,true),((256,3,1),1,1,false),((257,3,1),0,1,false),((258,3,1),0,0,false),((259,3,1),0,1,false),((341,4,1),1,1,false),((342,4,1),0,1,false),((343,4,1),1,0,false),((344,4,1),0,0,false),((345,4,1),1,0,false),((128,3,2),1,1,false),((129,3,2),0,1,false),((130,3,2),0,1,false),((114,4,3),0,1,false),((115,4,3),1,1,false)],[]⟩,
  ⟨87,5,[((173,2,1),1,0,true),((174,2,1),0,0,true),((175,2,1),1,0,true),((259,3,1),0,0,false),((260,3,1),1,0,false),((261,3,1),0,0,false),((262,3,1),1,0,false),((345,4,1),1,0,false),((346,4,1),0,0,false),((347,4,1),1,0,false),((348,4,1),0,0,false),((349,4,1),1,0,false),((130,3,2),1,0,false),((131,3,2),0,0,false),((115,4,3),1,0,false),((116,4,3),0,0,false),((117,4,3),1,0,false)],[]⟩,
  ⟨88,5,[((175,2,1),1,1,true),((176,2,1),0,1,true),((177,2,1),1,1,true),((262,3,1),1,1,false),((263,3,1),0,1,false),((264,3,1),0,0,false),((265,3,1),0,1,false),((349,4,1),1,1,false),((350,4,1),0,1,false),((351,4,1),1,0,false),((352,4,1),0,0,false),((353,4,1),1,0,false),((131,3,2),0,1,false),((132,3,2),0,1,false),((133,3,2),0,1,false),((117,4,3),1,1,false),((118,4,3),0,1,false)],[]⟩,
  ⟨89,5,[((177,2,1),1,0,true),((178,2,1),0,0,true),((179,2,1),1,0,true),((265,3,1),0,0,false),((266,3,1),1,0,false),((267,3,1),0,0,false),((268,3,1),1,0,false),((353,4,1),1,0,false),((354,4,1),0,0,false),((355,4,1),1,0,false),((356,4,1),0,0,false),((357,4,1),1,0,false),((133,3,2),0,0,false),((134,3,2),1,0,false),((118,4,3),0,0,false),((119,4,3),1,0,false)],[]⟩,
  ⟨90,5,[((179,2,1),1,1,true),((180,2,1),0,1,true),((181,2,1),1,1,true),((268,3,1),1,1,false),((269,3,1),0,1,false),((270,3,1),1,1,false),((271,3,1),0,1,false),((357,4,1),1,1,false),((358,4,1),0,1,false),((359,4,1),1,0,false),((360,4,1),0,1,false),((361,4,1),1,1,false),((134,3,2),0,1,false),((135,3,2),0,1,false),((136,3,2),1,1,false),((119,4,3),1,1,false),((120,4,3),0,1,false),((121,4,3),1,1,false)],[]⟩,
  ⟨91,5,[((181,2,1),1,0,true),((182,2,1),0,0,true),((183,2,1),1,0,true),((271,3,1),0,0,false),((272,3,1),1,0,false),((273,3,1),0,0,false),((274,3,1),1,0,false),((361,4,1),1,0,false),((362,4,1),0,0,false),((363,4,1),1,0,false),((364,4,1),0,0,false),((365,4,1),1,0,false),((136,3,2),1,0,false),((137,3,2),0,0,false),((121,4,3),1,0,false),((122,4,3),0,0,false)],[]⟩,
  ⟨92,5,[((183,2,1),1,1,true),((184,2,1),0,1,true),((185,2,1),1,1,true),((274,3,1),1,1,false),((275,3,1),0,1,false),((276,3,1),0,0,false),((277,3,1),0,1,false),((365,4,1),1,1,false),((366,4,1),0,1,false),((367,4,1),1,0,false),((368,4,1),0,0,false),((369,4,1),1,0,false),((137,3,2),0,1,false),((138,3,2),1,1,false),((139,3,2),0,1,false),((122,4,3),0,1,false),((123,4,3),1,0,false)],[]⟩,
  ⟨93,5,[((185,2,1),1,0,true),((186,2,1),0,0,true),((187,2,1),1,0,true),((277,3,1),0,0,false),((278,3,1),1,0,false),((279,3,1),0,0,false),((280,3,1),1,0,false),((369,4,1),1,0,false),((370,4,1),0,0,false),((371,4,1),1,0,false),((372,4,1),0,0,false),((373,4,1),1,0,false),((139,3,2),0,0,false),((140,3,2),1,0,false),((123,4,3),1,0,false),((124,4,3),0,0,false),((125,4,3),1,0,false)],[]⟩,
  ⟨94,5,[((187,2,1),1,1,true),((188,2,1),0,1,true),((189,2,1),1,1,true),((280,3,1),1,1,false),((281,3,1),0,1,false),((282,3,1),0,0,false),((283,3,1),0,1,false),((373,4,1),1,1,false),((374,4,1),0,1,false),((375,4,1),1,0,false),((376,4,1),0,0,false),((377,4,1),1,0,false),((140,3,2),0,1,false),((141,3,2),0,1,false),((142,3,2),1,1,false),((125,4,3),1,1,false),((126,4,3),0,1,false)],[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem validSheets086 : itemsSheets086.all Sheet.valid = true := by decide +kernel

end JSP773.Sym
end
end

/- Sheets095 -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial


set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def itemsSheets095 : List Sheet := [⟨95,5,[((189,2,1),1,0,true),((190,2,1),0,0,true),((191,2,1),1,0,true),((283,3,1),0,0,false),((284,3,1),1,0,false),((285,3,1),0,0,false),((286,3,1),1,0,false),((377,4,1),1,0,false),((378,4,1),0,0,false),((379,4,1),1,0,false),((380,4,1),0,0,false),((381,4,1),1,0,false),((142,3,2),1,0,false),((143,3,2),0,0,false),((126,4,3),0,0,false),((127,4,3),1,0,false)],[]⟩,
  ⟨96,5,[((191,2,1),1,1,true),((192,2,1),0,1,true),((193,2,1),1,1,true),((286,3,1),1,1,false),((287,3,1),0,1,false),((288,3,1),0,0,false),((289,3,1),0,1,false),((381,4,1),1,1,false),((382,4,1),0,1,false),((383,4,1),1,0,false),((384,4,1),0,1,false),((385,4,1),1,1,false),((143,3,2),0,1,false),((144,3,2),1,1,false),((145,3,2),0,1,false),((127,4,3),1,1,false),((128,4,3),0,0,false),((129,4,3),1,0,false)],[]⟩,
  ⟨97,5,[((193,2,1),1,0,true),((194,2,1),0,0,true),((195,2,1),1,0,true),((289,3,1),0,0,false),((290,3,1),1,0,false),((291,3,1),0,0,false),((292,3,1),1,0,false),((385,4,1),1,0,false),((386,4,1),0,0,false),((387,4,1),1,0,false),((388,4,1),0,0,false),((389,4,1),1,0,false),((145,3,2),0,0,false),((146,3,2),1,0,false),((129,4,3),1,0,false),((130,4,3),0,0,false)],[]⟩,
  ⟨98,5,[((195,2,1),1,1,true),((196,2,1),0,1,true),((197,2,1),1,1,true),((292,3,1),1,1,false),((293,3,1),0,1,false),((294,3,1),0,0,false),((295,3,1),0,1,false),((389,4,1),1,1,false),((390,4,1),0,1,false),((391,4,1),1,0,false),((392,4,1),0,0,false),((393,4,1),1,0,false),((146,3,2),0,1,false),((147,3,2),0,1,false),((148,3,2),0,1,false),((130,4,3),0,1,false),((131,4,3),1,0,false)],[]⟩,
  ⟨99,5,[((197,2,1),1,0,true),((198,2,1),0,0,true),((199,2,1),1,0,true),((295,3,1),0,0,false),((296,3,1),1,0,false),((297,3,1),0,0,false),((298,3,1),1,0,false),((393,4,1),1,0,false),((394,4,1),0,0,false),((395,4,1),1,0,false),((396,4,1),0,0,false),((397,4,1),1,0,false),((148,3,2),1,0,false),((149,3,2),0,0,false),((131,4,3),1,0,false),((132,4,3),0,0,false),((133,4,3),1,0,false)],[]⟩,
  ⟨100,5,[((199,2,1),1,1,true),((200,2,1),0,1,true),((201,2,1),1,1,true),((298,3,1),1,1,false),((299,3,1),0,1,false),((300,3,1),1,1,false),((301,3,1),0,1,false),((397,4,1),1,1,false),((398,4,1),0,1,false),((399,4,1),1,0,false),((400,4,1),0,0,false),((401,4,1),1,0,false),((149,3,2),0,1,false),((150,3,2),0,1,false),((151,3,2),0,1,false),((133,4,3),1,1,false),((134,4,3),0,1,false)],[]⟩,
  ⟨101,5,[((201,2,1),1,0,true),((202,2,1),0,0,true),((203,2,1),1,0,true),((301,3,1),0,0,false),((302,3,1),1,0,false),((303,3,1),0,0,false),((304,3,1),1,0,false),((401,4,1),1,0,false),((402,4,1),0,0,false),((403,4,1),1,0,false),((404,4,1),0,0,false),((405,4,1),1,0,false),((151,3,2),0,0,false),((152,3,2),1,0,false),((134,4,3),0,0,false),((135,4,3),1,0,false)],[]⟩,
  ⟨102,5,[((203,2,1),1,1,true),((204,2,1),0,1,true),((205,2,1),1,1,true),((304,3,1),1,1,false),((305,3,1),0,1,false),((306,3,1),0,0,false),((307,3,1),0,1,false),((405,4,1),1,1,false),((406,4,1),0,1,false),((407,4,1),1,0,false),((408,4,1),0,1,false),((409,4,1),1,1,false),((152,3,2),0,1,false),((153,3,2),0,1,false),((154,3,2),1,1,false),((135,4,3),1,1,false),((136,4,3),0,1,false),((137,4,3),1,0,false)],[]⟩,
  ⟨103,5,[((205,2,1),1,0,true),((206,2,1),0,0,true),((207,2,1),1,0,true),((307,3,1),0,0,false),((308,3,1),1,0,false),((309,3,1),0,0,false),((310,3,1),1,0,false),((409,4,1),1,0,false),((410,4,1),0,0,false),((411,4,1),1,0,false),((412,4,1),0,0,false),((413,4,1),1,0,false),((154,3,2),1,0,false),((155,3,2),0,0,false),((137,4,3),1,0,false),((138,4,3),0,0,false)],[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem validSheets095 : itemsSheets095.all Sheet.valid = true := by decide +kernel

end JSP773.Sym
end
end

/- Sheets104 -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial


set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def itemsSheets104 : List Sheet := [⟨104,5,[((207,2,1),1,1,true),((208,2,1),0,1,true),((209,2,1),1,1,true),((310,3,1),1,1,false),((311,3,1),0,1,false),((312,3,1),0,0,false),((313,3,1),0,1,false),((413,4,1),1,1,false),((414,4,1),0,1,false),((415,4,1),1,0,false),((416,4,1),0,0,false),((417,4,1),1,0,false),((155,3,2),0,1,false),((156,3,2),0,1,false),((157,3,2),0,1,false),((138,4,3),0,1,false),((139,4,3),1,1,false)],[]⟩,
  ⟨105,5,[((209,2,1),1,0,true),((210,2,1),0,0,true),((211,2,1),1,0,true),((313,3,1),0,0,false),((314,3,1),1,0,false),((315,3,1),0,0,false),((316,3,1),1,0,false),((417,4,1),1,0,false),((418,4,1),0,0,false),((419,4,1),1,0,false),((420,4,1),0,0,false),((421,4,1),1,0,false),((157,3,2),0,0,false),((158,3,2),1,0,false),((139,4,3),1,0,false),((140,4,3),0,0,false),((141,4,3),1,0,false)],[]⟩,
  ⟨106,5,[((211,2,1),1,1,true),((212,2,1),0,1,true),((213,2,1),1,1,true),((316,3,1),1,1,false),((317,3,1),0,1,false),((318,3,1),0,0,false),((319,3,1),0,1,false),((421,4,1),1,1,false),((422,4,1),0,1,false),((423,4,1),1,0,false),((424,4,1),0,0,false),((425,4,1),1,0,false),((158,3,2),1,1,false),((159,3,2),0,1,false),((160,3,2),0,1,false),((141,4,3),1,1,false),((142,4,3),0,1,false)],[]⟩,
  ⟨107,5,[((213,2,1),1,0,true),((214,2,1),0,0,true),((215,2,1),1,0,true),((319,3,1),0,0,false),((320,3,1),1,0,false),((321,3,1),0,0,false),((322,3,1),1,0,false),((425,4,1),1,0,false),((426,4,1),0,0,false),((427,4,1),1,0,false),((428,4,1),0,0,false),((429,4,1),1,0,false),((160,3,2),1,0,false),((161,3,2),0,0,false),((142,4,3),0,0,false),((143,4,3),1,0,false)],[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem validSheets104 : itemsSheets104.all Sheet.valid = true := by decide +kernel

end JSP773.Sym
end
end

/- Sheets -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial


set_option maxRecDepth 131072 in
def sheets : List Sheet :=
    itemsSheets005 ++
    itemsSheets014 ++
    itemsSheets023 ++
    itemsSheets032 ++
    itemsSheets041 ++
    itemsSheets050 ++
    itemsSheets059 ++
    itemsSheets068 ++
    itemsSheets077 ++
    itemsSheets086 ++
    itemsSheets095 ++
    itemsSheets104

set_option maxRecDepth 131072 in
set_option maxHeartbeats 10000000 in
theorem sheetsOK : sheets.all Sheet.valid=true := by
  simp only [sheets,List.all_append,
    validSheets005,
    validSheets014,
    validSheets023,
    validSheets032,
    validSheets041,
    validSheets050,
    validSheets059,
    validSheets068,
    validSheets077,
    validSheets086,
    validSheets095,
    validSheets104,Bool.and_self]

end JSP773.Sym
end
end

/- SymHits -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

open JSP773.Kry JSP773.DChain

def hit (a : Test) := (a.recd.l,a.recd.k,a.recd.Ln,a.recd.Ld)

def fromSheet (s : Sheet) : List (ℕ × Slope) := s.ranks.map fun z => (s.l,z)

def atStart (a : Test) := decide (a.recd.op=false ∧ 0<a.recd.Ld ∧
    a.recd.Ln*a.recd.Hd < a.recd.Hn*a.recd.Ld)

set_option maxRecDepth 131072 in
theorem atStarts : points.all atStart=true := by decide +kernel

variable [IsAlgClosed 𝕜] [DecidableEq 𝕜] {k l m n p q : ℕ} {w : Weight 𝕜}

theorem hit_false (hm : 1 ≤ m) (hc : PeilinExcl 𝕜 (k-1) (l-1) m n)
    (he : n*q=m*p) (hh : (l,k,p,q) ∈ points.map hit) : False := by
  obtain ⟨a,ha,hh⟩ := List.mem_map.mp hh
  simp only [hit,Prod.mk.injEq] at hh
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
  have h := List.all_eq_true.mp atStarts a ha
  simp only [atStart,decide_eq_true_eq] at h
  obtain ⟨hop,hd,hi⟩ := h
  apply Kry.exclude (List.all_eq_true.mp pointsOK a ha) hm hc
  have hhi : n*a.recd.Hd < a.recd.Hn*m := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a.recd.Ld)
    calc
      _ = n*a.recd.Ld*a.recd.Hd := by ring
      _ = a.recd.Ln*a.recd.Hd*m := by rw [he];ring
      _ < a.recd.Hn*a.recd.Ld*m := Nat.mul_lt_mul_of_pos_right hi hm
      _ = _ := by ring
  simp only [recLink,hop,Bool.false_eq_true,ite_false,Link.covers]
  constructor
  · exact_mod_cast (show a.recd.Ln*m ≤ n*a.recd.Ld by rw [he,mul_comm])
  · exact_mod_cast hhi

theorem via_sheet {s : Sheet} (hs : s.valid=true)
    (ht : ∀ z∈fromSheet s, z∈points.map hit)
    (hw : Window ⟨k-1,s.l-1,m,n⟩) (h : Works ⟨k-1,s.l-1,m,n⟩ w)
    (hc : PeilinExcl 𝕜 (k-1) (s.l-1) m n)
    (hl : 5 ≤ s.l) (hk : s.l<k) (hb : blocked k s.l=false) : False := by
  obtain ⟨p,q,hcop,hq,_,_,he,_,_⟩ := DUn.exists_pq hw.hm hw.hmn
  have hm := forced_rank hs hw h hl hk hb hq hcop he.symm
  exact hit_false hw.hm hc he.symm (ht _ (List.mem_map_of_mem hm))

end JSP773.Sym
end
end

/- SymSolved -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

open JSP773.Kry

set_option maxRecDepth 131072 in
set_option maxHeartbeats 10000000 in
theorem sheet_hits : sheets.flatMap fromSheet = points.map hit := by decide +kernel

set_option maxRecDepth 131072 in
theorem sheet_lengths : sheets.map Sheet.l = List.range' 5 103 := by decide +kernel

theorem exclude_rest [IsAlgClosed 𝕜] [DecidableEq 𝕜] {k l m n : ℕ} {w : Weight 𝕜}
    (hw : Window ⟨k-1,l-1,m,n⟩) (h : Works ⟨k-1,l-1,m,n⟩ w)
    (hc : PeilinExcl 𝕜 (k-1) (l-1) m n)
    (hl : 5 ≤ l) (hl' : l < 108) (hk : l < k) (hb : blocked k l = false) : False := by
  have hmem : l ∈ sheets.map Sheet.l := by
    rw [sheet_lengths,List.mem_range'_1];omega
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hmem
  exact via_sheet (List.all_eq_true.mp sheetsOK s hs)
    (fun z hz => sheet_hits ▸ List.mem_flatMap.mpr ⟨s,hs,hz⟩) hw h hc hl hk hb

end JSP773.Sym
end
end
