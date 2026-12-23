import Conjectures.Erdos.P931.Equal10
import Conjectures.Erdos.P931.Finite21
import Conjectures.Erdos.P931.Geometry02
import Conjectures.Erdos.P931.Power05
import Conjectures.Erdos.P931.Tables03
import Conjectures.Erdos.P931.Triples01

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

/- SegmentRules -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain JSP773.Kry JSP773.Sym
open scoped Classical

def spanOf (a : Test) : Segment := (a.recd.k,a.recd.l,recLink a.recd)

theorem spans_good {as : List Test} (h : as.all run = true) : Good (as.map spanOf) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have hh := List.all_eq_true.mp h _ ha
  have hok := (Bool.and_eq_true _ _ |>.mp hh).1
  simp only [headerOK,decide_eq_true_eq] at hok
  have hk : 1 ≤ a.recd.k := hok.1
  have hl : 1 ≤ a.recd.l := hok.2.1
  constructor
  · exact fun D hD => Kry.exclude hh D.degF_pos (one_data hk hl D).noSimple hD
  · exact fun D hD => Kry.exclude hh D.m_pos (two_data hk hl D).noSimple hD

def weave : List Bool → List Segment → List Segment → List Segment
  | [], a, b => a++b
  | true::t, a::as, b => a :: weave t as b
  | false::t, a, b::bs => b :: weave t a bs
  | _, _, _ => []

theorem weave_good {as bs : List Segment} (ha : Good as) (hb : Good bs) (z : List Bool) :
    Good (weave z as bs) := by
  induction z generalizing as bs with
  | nil => exact good_append ha hb
  | cons b z ih =>
    cases b
    · cases bs with
      | nil => exact good_nil
      | cons a bs =>
        exact good_cons (hb a List.mem_cons_self) (ih ha (fun _ h => hb _ (List.mem_cons_of_mem _ h)))
    · cases as with
      | nil => exact good_nil
      | cons a as =>
        exact good_cons (ha a List.mem_cons_self) (ih (fun _ h => ha _ (List.mem_cons_of_mem _ h)) hb)

structure Page where
  k : ℕ
  l : ℕ
  first : ℕ
  len : ℕ
  second : ℕ
  size : ℕ
  order : List Bool

def Page.path (x : Page) (a b : List Segment) : List Segment :=
  weave x.order ((a.drop x.first).take x.len) ((b.drop x.second).take x.size)

theorem Page.good {a b : List Segment} (ha : Good a) (hb : Good b) (x : Page) : Good (x.path a b) :=
  weave_good (fun _ h => ha _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    (fun _ h => hb _ (List.mem_of_mem_drop (List.mem_of_mem_take h))) x.order

def pathStart (k l : ℕ) (z : List Link) : Pos :=
  match z with
  | [] => (0,0,false)
  | i::_ => (i.aN,i.aD,decide (k=l+1))

def checks (k l : ℕ) (s : List Segment) : Bool :=
  let z := s.map (fun v => v.2.2)
  let c := pathStart k l z
  let e := finish c z
  s.all (fun v => v.1 == k && v.2.1 == l) && ChainOK c z &&
    decide (0<c.2.1 ∧ c.1*l=((k-1:ℕ):ℤ)*c.2.1 ∧ 0<e.2.1 ∧ e.1*((l-1:ℕ):ℤ) = k*e.2.1)

def Page.ok (a b : List Segment) (x : Page) := checks x.k x.l (x.path a b)

end JSP773.Sm
end

/- SegmentBatch00 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

set_option maxRecDepth 131072 in
def paths0 : List Page :=
  [
    ⟨4,3,0,0,0,13,[]⟩,
    ⟨5,3,0,0,13,6,[]⟩,
    ⟨6,3,0,0,19,6,[]⟩,
    ⟨7,3,0,0,25,18,[]⟩,
    ⟨8,3,975,1,43,17,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩,
    ⟨9,3,976,2,60,10,[true,true,false,false,false,false,false,false,false,false,false,false]⟩,
    ⟨10,3,978,3,70,15,[false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false]⟩,
    ⟨11,3,981,11,85,14,[true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,false,false,false]⟩,
    ⟨12,3,992,5,99,4,[true,false,true,true,false,true,true,false,false]⟩,
    ⟨13,3,997,5,103,7,[true,true,false,true,false,true,false,true,false,false,false,false]⟩,
    ⟨14,3,1002,7,110,4,[true,true,false,true,false,true,false,true,false,true,true]⟩,
    ⟨15,3,1009,6,114,3,[true,false,true,true,false,true,true,false,true]⟩,
    ⟨16,3,1015,6,117,1,[true,true,true,true,true,false,true]⟩,
    ⟨17,3,1021,6,118,1,[true,true,true,false,true,true,true]⟩,
    ⟨18,3,1027,6,119,1,[true,true,true,true,true,false,true]⟩,
    ⟨19,3,1033,6,120,1,[true,true,true,true,false,true,true]⟩,
    ⟨20,3,1039,6,0,0,[]⟩,
    ⟨21,3,1045,5,0,0,[]⟩,
    ⟨22,3,1050,6,0,0,[]⟩,
    ⟨23,3,1056,5,0,0,[]⟩,
    ⟨24,3,1061,6,0,0,[]⟩,
    ⟨25,3,1067,6,0,0,[]⟩,
    ⟨26,3,1073,7,0,0,[]⟩,
    ⟨27,3,1080,7,0,0,[]⟩,
    ⟨28,3,1087,5,0,0,[]⟩,
    ⟨29,3,1092,5,0,0,[]⟩,
    ⟨30,3,1097,5,0,0,[]⟩,
    ⟨31,3,1102,5,0,0,[]⟩,
    ⟨32,3,1107,4,0,0,[]⟩,
    ⟨33,3,1111,5,0,0,[]⟩,
    ⟨34,3,1116,5,0,0,[]⟩,
    ⟨35,3,1121,5,0,0,[]⟩,
    ⟨36,3,1126,5,0,0,[]⟩,
    ⟨37,3,1131,4,0,0,[]⟩,
    ⟨38,3,1135,4,0,0,[]⟩,
    ⟨39,3,1139,4,0,0,[]⟩,
    ⟨40,3,1143,4,0,0,[]⟩,
    ⟨41,3,1147,4,0,0,[]⟩,
    ⟨42,3,1151,4,0,0,[]⟩,
    ⟨43,3,1155,4,0,0,[]⟩,
    ⟨44,3,1159,3,0,0,[]⟩,
    ⟨45,3,1162,4,0,0,[]⟩,
    ⟨46,3,1166,4,0,0,[]⟩,
    ⟨47,3,1170,4,0,0,[]⟩,
    ⟨48,3,1174,4,0,0,[]⟩,
    ⟨49,3,1178,4,0,0,[]⟩,
    ⟨50,3,1182,3,0,0,[]⟩,
    ⟨51,3,1185,4,0,0,[]⟩,
    ⟨52,3,1189,3,0,0,[]⟩,
    ⟨53,3,1192,3,0,0,[]⟩,
    ⟨54,3,1195,3,0,0,[]⟩,
    ⟨55,3,1198,3,0,0,[]⟩,
    ⟨56,3,1201,3,0,0,[]⟩,
    ⟨57,3,1204,3,0,0,[]⟩,
    ⟨58,3,1207,3,0,0,[]⟩,
    ⟨59,3,1210,3,0,0,[]⟩,
    ⟨60,3,1213,3,0,0,[]⟩,
    ⟨61,3,1216,3,0,0,[]⟩,
    ⟨62,3,1219,3,0,0,[]⟩,
    ⟨63,3,1222,3,0,0,[]⟩,
    ⟨64,3,1225,3,0,0,[]⟩,
    ⟨65,3,1228,3,0,0,[]⟩,
    ⟨66,3,1231,3,0,0,[]⟩,
    ⟨67,3,1234,3,0,0,[]⟩,
    ⟨68,3,1237,3,0,0,[]⟩,
    ⟨69,3,1240,3,0,0,[]⟩,
    ⟨70,3,1243,3,0,0,[]⟩,
    ⟨71,3,1246,3,0,0,[]⟩,
    ⟨72,3,1249,3,0,0,[]⟩,
    ⟨73,3,1252,3,0,0,[]⟩,
    ⟨74,3,1255,3,0,0,[]⟩,
    ⟨75,3,1258,3,0,0,[]⟩,
    ⟨76,3,1261,3,0,0,[]⟩,
    ⟨77,3,1264,3,0,0,[]⟩,
    ⟨78,3,1267,3,0,0,[]⟩,
    ⟨79,3,1270,3,0,0,[]⟩,
    ⟨80,3,1273,3,0,0,[]⟩,
    ⟨81,3,1276,3,0,0,[]⟩,
    ⟨82,3,1279,3,0,0,[]⟩,
    ⟨83,3,1282,3,0,0,[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem pass0 : paths0.all (Page.ok (intervals.map spanOf) higher) = true := by decide +kernel

end JSP773.Sm
end

/- SegmentBatch01 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

set_option maxRecDepth 131072 in
def paths80 : List Page :=
  [
    ⟨84,3,1285,3,0,0,[]⟩,
    ⟨85,3,1288,3,0,0,[]⟩,
    ⟨86,3,1291,3,0,0,[]⟩,
    ⟨87,3,1294,3,0,0,[]⟩,
    ⟨88,3,1297,3,0,0,[]⟩,
    ⟨89,3,1300,3,0,0,[]⟩,
    ⟨90,3,1303,3,0,0,[]⟩,
    ⟨91,3,1306,3,0,0,[]⟩,
    ⟨92,3,1309,3,0,0,[]⟩,
    ⟨93,3,1312,3,0,0,[]⟩,
    ⟨94,3,1315,3,0,0,[]⟩,
    ⟨95,3,1318,3,0,0,[]⟩,
    ⟨96,3,1321,3,0,0,[]⟩,
    ⟨97,3,1324,3,0,0,[]⟩,
    ⟨98,3,1327,3,0,0,[]⟩,
    ⟨99,3,1330,3,0,0,[]⟩,
    ⟨100,3,1333,3,0,0,[]⟩,
    ⟨101,3,1336,3,0,0,[]⟩,
    ⟨102,3,1339,3,0,0,[]⟩,
    ⟨103,3,1342,3,0,0,[]⟩,
    ⟨104,3,1345,3,0,0,[]⟩,
    ⟨105,3,1348,3,0,0,[]⟩,
    ⟨106,3,1351,3,0,0,[]⟩,
    ⟨107,3,1354,3,0,0,[]⟩,
    ⟨108,3,1357,3,0,0,[]⟩,
    ⟨109,3,1360,3,0,0,[]⟩,
    ⟨110,3,1363,3,0,0,[]⟩,
    ⟨111,3,1366,3,0,0,[]⟩,
    ⟨112,3,1369,3,0,0,[]⟩,
    ⟨113,3,1372,3,0,0,[]⟩,
    ⟨114,3,1375,3,0,0,[]⟩,
    ⟨115,3,1378,3,0,0,[]⟩,
    ⟨116,3,1381,3,0,0,[]⟩,
    ⟨117,3,1384,3,0,0,[]⟩,
    ⟨118,3,1387,3,0,0,[]⟩,
    ⟨119,3,1390,3,0,0,[]⟩,
    ⟨120,3,1393,3,0,0,[]⟩,
    ⟨121,3,1396,3,0,0,[]⟩,
    ⟨122,3,1399,3,0,0,[]⟩,
    ⟨123,3,1402,3,0,0,[]⟩,
    ⟨124,3,1405,3,0,0,[]⟩,
    ⟨125,3,1408,3,0,0,[]⟩,
    ⟨126,3,1411,3,0,0,[]⟩,
    ⟨127,3,1414,3,0,0,[]⟩,
    ⟨128,3,1417,3,0,0,[]⟩,
    ⟨129,3,1420,3,0,0,[]⟩,
    ⟨130,3,1423,3,0,0,[]⟩,
    ⟨131,3,1426,3,0,0,[]⟩,
    ⟨132,3,1429,3,0,0,[]⟩,
    ⟨133,3,1432,3,0,0,[]⟩,
    ⟨134,3,1435,3,0,0,[]⟩,
    ⟨135,3,1438,3,0,0,[]⟩,
    ⟨136,3,1441,3,0,0,[]⟩,
    ⟨137,3,1444,3,0,0,[]⟩,
    ⟨138,3,1447,3,0,0,[]⟩,
    ⟨139,3,1450,3,0,0,[]⟩,
    ⟨140,3,1453,3,0,0,[]⟩,
    ⟨141,3,1456,3,0,0,[]⟩,
    ⟨142,3,1459,3,0,0,[]⟩,
    ⟨143,3,1462,3,0,0,[]⟩,
    ⟨144,3,1465,3,0,0,[]⟩,
    ⟨145,3,1468,3,0,0,[]⟩,
    ⟨146,3,1471,3,0,0,[]⟩,
    ⟨147,3,1474,3,0,0,[]⟩,
    ⟨148,3,1477,3,0,0,[]⟩,
    ⟨149,3,1480,3,0,0,[]⟩,
    ⟨150,3,1483,3,0,0,[]⟩,
    ⟨151,3,1486,3,0,0,[]⟩,
    ⟨152,3,1489,3,0,0,[]⟩,
    ⟨153,3,1492,3,0,0,[]⟩,
    ⟨154,3,1495,3,0,0,[]⟩,
    ⟨155,3,1498,3,0,0,[]⟩,
    ⟨156,3,1501,3,0,0,[]⟩,
    ⟨157,3,1504,3,0,0,[]⟩,
    ⟨158,3,1507,3,0,0,[]⟩,
    ⟨159,3,1510,3,0,0,[]⟩,
    ⟨160,3,1513,3,0,0,[]⟩,
    ⟨161,3,1516,3,0,0,[]⟩,
    ⟨162,3,1519,3,0,0,[]⟩,
    ⟨163,3,1522,3,0,0,[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem pass80 : paths80.all (Page.ok (intervals.map spanOf) higher) = true := by decide +kernel

end JSP773.Sm
end

/- SegmentBatch02 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

set_option maxRecDepth 131072 in
def paths160 : List Page :=
  [
    ⟨164,3,1525,3,0,0,[]⟩,
    ⟨165,3,1528,3,0,0,[]⟩,
    ⟨166,3,1531,3,0,0,[]⟩,
    ⟨167,3,1534,3,0,0,[]⟩,
    ⟨168,3,1537,3,0,0,[]⟩,
    ⟨169,3,1540,3,0,0,[]⟩,
    ⟨170,3,1543,3,0,0,[]⟩,
    ⟨171,3,1546,3,0,0,[]⟩,
    ⟨172,3,1549,3,0,0,[]⟩,
    ⟨173,3,1552,3,0,0,[]⟩,
    ⟨174,3,1555,3,0,0,[]⟩,
    ⟨175,3,1558,3,0,0,[]⟩,
    ⟨176,3,1561,3,0,0,[]⟩,
    ⟨177,3,1564,3,0,0,[]⟩,
    ⟨178,3,1567,3,0,0,[]⟩,
    ⟨179,3,1570,3,0,0,[]⟩,
    ⟨180,3,1573,3,0,0,[]⟩,
    ⟨181,3,1576,3,0,0,[]⟩,
    ⟨182,3,1579,3,0,0,[]⟩,
    ⟨183,3,1582,3,0,0,[]⟩,
    ⟨184,3,1585,3,0,0,[]⟩,
    ⟨185,3,1588,3,0,0,[]⟩,
    ⟨186,3,1591,3,0,0,[]⟩,
    ⟨187,3,1594,3,0,0,[]⟩,
    ⟨188,3,1597,3,0,0,[]⟩,
    ⟨189,3,1600,3,0,0,[]⟩,
    ⟨190,3,1603,3,0,0,[]⟩,
    ⟨191,3,1606,3,0,0,[]⟩,
    ⟨192,3,1609,3,0,0,[]⟩,
    ⟨193,3,1612,3,0,0,[]⟩,
    ⟨194,3,1615,3,0,0,[]⟩,
    ⟨195,3,1618,3,0,0,[]⟩,
    ⟨196,3,1621,3,0,0,[]⟩,
    ⟨5,4,0,0,121,5,[]⟩,
    ⟨6,4,0,2,126,12,[false,true,false,true,false,false,false,false,false,false,false,false,false,false]⟩,
    ⟨7,4,2,6,138,4,[false,true,false,true,false,true,true,true,false,true]⟩,
    ⟨8,4,8,5,142,1,[true,true,false,true,true,true]⟩,
    ⟨9,4,13,6,143,1,[false,true,true,true,true,true,true]⟩,
    ⟨10,4,19,3,0,0,[]⟩,
    ⟨11,4,22,3,0,0,[]⟩,
    ⟨12,4,25,3,0,0,[]⟩,
    ⟨13,4,28,4,0,0,[]⟩,
    ⟨14,4,32,3,0,0,[]⟩,
    ⟨15,4,35,3,0,0,[]⟩,
    ⟨16,4,38,4,0,0,[]⟩,
    ⟨17,4,42,3,0,0,[]⟩,
    ⟨18,4,45,3,0,0,[]⟩,
    ⟨19,4,48,4,0,0,[]⟩,
    ⟨20,4,52,3,0,0,[]⟩,
    ⟨21,4,55,2,0,0,[]⟩,
    ⟨22,4,57,5,0,0,[]⟩,
    ⟨23,4,62,3,0,0,[]⟩,
    ⟨24,4,65,3,0,0,[]⟩,
    ⟨25,4,68,3,0,0,[]⟩,
    ⟨26,4,71,4,0,0,[]⟩,
    ⟨27,4,75,3,0,0,[]⟩,
    ⟨28,4,78,3,0,0,[]⟩,
    ⟨29,4,81,4,0,0,[]⟩,
    ⟨30,4,85,3,0,0,[]⟩,
    ⟨31,4,88,3,0,0,[]⟩,
    ⟨32,4,91,4,0,0,[]⟩,
    ⟨33,4,95,3,0,0,[]⟩,
    ⟨34,4,98,3,0,0,[]⟩,
    ⟨35,4,101,5,0,0,[]⟩,
    ⟨36,4,106,3,0,0,[]⟩,
    ⟨37,4,109,2,0,0,[]⟩,
    ⟨38,4,111,5,0,0,[]⟩,
    ⟨39,4,116,4,0,0,[]⟩,
    ⟨40,4,120,3,0,0,[]⟩,
    ⟨41,4,123,7,0,0,[]⟩,
    ⟨42,4,130,7,0,0,[]⟩,
    ⟨43,4,137,7,0,0,[]⟩,
    ⟨44,4,144,8,0,0,[]⟩,
    ⟨45,4,152,6,0,0,[]⟩,
    ⟨46,4,158,7,0,0,[]⟩,
    ⟨47,4,165,8,0,0,[]⟩,
    ⟨48,4,173,7,0,0,[]⟩,
    ⟨49,4,180,6,0,0,[]⟩,
    ⟨50,4,186,7,0,0,[]⟩,
    ⟨51,4,193,6,0,0,[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem pass160 : paths160.all (Page.ok (intervals.map spanOf) higher) = true := by decide +kernel

end JSP773.Sm
end

/- SegmentBatch03 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

set_option maxRecDepth 131072 in
def paths240 : List Page :=
  [
    ⟨52,4,199,6,0,0,[]⟩,
    ⟨53,4,205,8,0,0,[]⟩,
    ⟨54,4,213,6,0,0,[]⟩,
    ⟨55,4,219,7,0,0,[]⟩,
    ⟨56,4,226,8,0,0,[]⟩,
    ⟨57,4,234,6,0,0,[]⟩,
    ⟨58,4,240,6,0,0,[]⟩,
    ⟨59,4,246,8,0,0,[]⟩,
    ⟨60,4,254,6,0,0,[]⟩,
    ⟨61,4,260,6,0,0,[]⟩,
    ⟨62,4,266,8,0,0,[]⟩,
    ⟨63,4,274,7,0,0,[]⟩,
    ⟨64,4,281,6,0,0,[]⟩,
    ⟨65,4,287,8,0,0,[]⟩,
    ⟨66,4,295,7,0,0,[]⟩,
    ⟨67,4,302,6,0,0,[]⟩,
    ⟨68,4,308,7,0,0,[]⟩,
    ⟨69,4,315,7,0,0,[]⟩,
    ⟨70,4,322,6,0,0,[]⟩,
    ⟨71,4,328,8,0,0,[]⟩,
    ⟨72,4,336,7,0,0,[]⟩,
    ⟨73,4,343,7,0,0,[]⟩,
    ⟨74,4,350,8,0,0,[]⟩,
    ⟨75,4,358,6,0,0,[]⟩,
    ⟨76,4,364,7,0,0,[]⟩,
    ⟨77,4,371,8,0,0,[]⟩,
    ⟨78,4,379,6,0,0,[]⟩,
    ⟨79,4,385,7,0,0,[]⟩,
    ⟨80,4,392,8,0,0,[]⟩,
    ⟨81,4,400,6,0,0,[]⟩,
    ⟨82,4,406,7,0,0,[]⟩,
    ⟨83,4,413,8,0,0,[]⟩,
    ⟨84,4,421,6,0,0,[]⟩,
    ⟨85,4,427,6,0,0,[]⟩,
    ⟨86,4,433,8,0,0,[]⟩,
    ⟨87,4,441,7,0,0,[]⟩,
    ⟨88,4,448,6,0,0,[]⟩,
    ⟨89,4,454,8,0,0,[]⟩,
    ⟨90,4,462,7,0,0,[]⟩,
    ⟨91,4,469,6,0,0,[]⟩,
    ⟨92,4,475,8,0,0,[]⟩,
    ⟨93,4,483,7,0,0,[]⟩,
    ⟨94,4,490,6,0,0,[]⟩,
    ⟨95,4,496,8,0,0,[]⟩,
    ⟨96,4,504,7,0,0,[]⟩,
    ⟨97,4,511,6,0,0,[]⟩,
    ⟨98,4,517,9,0,0,[]⟩,
    ⟨99,4,526,7,0,0,[]⟩,
    ⟨100,4,533,6,0,0,[]⟩,
    ⟨101,4,539,9,0,0,[]⟩,
    ⟨102,4,548,7,0,0,[]⟩,
    ⟨103,4,555,7,0,0,[]⟩,
    ⟨104,4,562,9,0,0,[]⟩,
    ⟨105,4,571,7,0,0,[]⟩,
    ⟨106,4,578,7,0,0,[]⟩,
    ⟨107,4,585,9,0,0,[]⟩,
    ⟨108,4,594,7,0,0,[]⟩,
    ⟨109,4,601,7,0,0,[]⟩,
    ⟨110,4,608,9,0,0,[]⟩,
    ⟨111,4,617,7,0,0,[]⟩,
    ⟨112,4,624,7,0,0,[]⟩,
    ⟨113,4,631,9,0,0,[]⟩,
    ⟨114,4,640,7,0,0,[]⟩,
    ⟨115,4,647,7,0,0,[]⟩,
    ⟨116,4,654,9,0,0,[]⟩,
    ⟨117,4,663,7,0,0,[]⟩,
    ⟨118,4,670,7,0,0,[]⟩,
    ⟨119,4,677,9,0,0,[]⟩,
    ⟨120,4,686,7,0,0,[]⟩,
    ⟨121,4,693,7,0,0,[]⟩,
    ⟨122,4,700,9,0,0,[]⟩,
    ⟨123,4,709,8,0,0,[]⟩,
    ⟨124,4,717,7,0,0,[]⟩,
    ⟨125,4,724,9,0,0,[]⟩,
    ⟨126,4,733,8,0,0,[]⟩,
    ⟨127,4,741,7,0,0,[]⟩,
    ⟨6,5,748,3,0,0,[]⟩,
    ⟨7,5,751,5,0,0,[]⟩,
    ⟨8,5,756,5,0,0,[]⟩,
    ⟨9,5,761,3,0,0,[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem pass240 : paths240.all (Page.ok (intervals.map spanOf) higher) = true := by decide +kernel

end JSP773.Sm
end

/- SegmentBatch04 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

set_option maxRecDepth 131072 in
def paths320 : List Page :=
  [
    ⟨10,5,764,3,0,0,[]⟩,
    ⟨11,5,767,3,0,0,[]⟩,
    ⟨12,5,770,2,0,0,[]⟩,
    ⟨13,5,772,3,0,0,[]⟩,
    ⟨14,5,775,2,0,0,[]⟩,
    ⟨15,5,777,2,0,0,[]⟩,
    ⟨16,5,779,1,0,0,[]⟩,
    ⟨17,5,780,3,0,0,[]⟩,
    ⟨18,5,783,2,0,0,[]⟩,
    ⟨19,5,785,2,0,0,[]⟩,
    ⟨20,5,787,2,0,0,[]⟩,
    ⟨21,5,789,3,0,0,[]⟩,
    ⟨22,5,792,3,0,0,[]⟩,
    ⟨23,5,795,3,0,0,[]⟩,
    ⟨24,5,798,3,0,0,[]⟩,
    ⟨25,5,801,3,0,0,[]⟩,
    ⟨26,5,804,3,0,0,[]⟩,
    ⟨27,5,807,3,0,0,[]⟩,
    ⟨28,5,810,2,0,0,[]⟩,
    ⟨29,5,812,3,0,0,[]⟩,
    ⟨30,5,815,3,0,0,[]⟩,
    ⟨31,5,818,2,0,0,[]⟩,
    ⟨32,5,820,2,0,0,[]⟩,
    ⟨33,5,822,2,0,0,[]⟩,
    ⟨34,5,824,3,0,0,[]⟩,
    ⟨35,5,827,3,0,0,[]⟩,
    ⟨36,5,830,2,0,0,[]⟩,
    ⟨37,5,832,2,0,0,[]⟩,
    ⟨38,5,834,2,0,0,[]⟩,
    ⟨39,5,836,3,0,0,[]⟩,
    ⟨40,5,839,3,0,0,[]⟩,
    ⟨41,5,842,2,0,0,[]⟩,
    ⟨42,5,844,2,0,0,[]⟩,
    ⟨43,5,846,2,0,0,[]⟩,
    ⟨44,5,848,2,0,0,[]⟩,
    ⟨45,5,850,2,0,0,[]⟩,
    ⟨46,5,852,2,0,0,[]⟩,
    ⟨47,5,854,2,0,0,[]⟩,
    ⟨48,5,856,2,0,0,[]⟩,
    ⟨49,5,858,2,0,0,[]⟩,
    ⟨50,5,860,2,0,0,[]⟩,
    ⟨51,5,862,2,0,0,[]⟩,
    ⟨52,5,864,2,0,0,[]⟩,
    ⟨53,5,866,2,0,0,[]⟩,
    ⟨54,5,868,2,0,0,[]⟩,
    ⟨55,5,870,2,0,0,[]⟩,
    ⟨56,5,872,2,0,0,[]⟩,
    ⟨60,5,874,2,0,0,[]⟩,
    ⟨7,6,876,2,0,0,[]⟩,
    ⟨8,6,878,4,0,0,[]⟩,
    ⟨9,6,882,3,0,0,[]⟩,
    ⟨10,6,885,3,0,0,[]⟩,
    ⟨11,6,888,4,0,0,[]⟩,
    ⟨12,6,892,2,0,0,[]⟩,
    ⟨13,6,894,2,0,0,[]⟩,
    ⟨14,6,896,3,0,0,[]⟩,
    ⟨15,6,899,3,0,0,[]⟩,
    ⟨16,6,902,3,0,0,[]⟩,
    ⟨17,6,905,2,0,0,[]⟩,
    ⟨18,6,907,2,0,0,[]⟩,
    ⟨19,6,909,3,0,0,[]⟩,
    ⟨20,6,912,2,0,0,[]⟩,
    ⟨21,6,914,3,0,0,[]⟩,
    ⟨22,6,917,2,0,0,[]⟩,
    ⟨23,6,919,2,0,0,[]⟩,
    ⟨24,6,921,2,0,0,[]⟩,
    ⟨25,6,923,2,0,0,[]⟩,
    ⟨26,6,925,2,0,0,[]⟩,
    ⟨27,6,927,2,0,0,[]⟩,
    ⟨28,6,929,3,0,0,[]⟩,
    ⟨29,6,932,2,0,0,[]⟩,
    ⟨30,6,934,2,0,0,[]⟩,
    ⟨31,6,936,2,0,0,[]⟩,
    ⟨32,6,938,2,0,0,[]⟩,
    ⟨34,6,940,2,0,0,[]⟩,
    ⟨8,7,942,2,0,0,[]⟩,
    ⟨9,7,944,3,0,0,[]⟩,
    ⟨10,7,947,2,0,0,[]⟩,
    ⟨11,7,949,4,0,0,[]⟩,
    ⟨12,7,953,2,0,0,[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem pass320 : paths320.all (Page.ok (intervals.map spanOf) higher) = true := by decide +kernel

end JSP773.Sm
end

/- SegmentBatch05 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

set_option maxRecDepth 131072 in
def paths400 : List Page :=
  [
    ⟨13,7,955,2,0,0,[]⟩,
    ⟨14,7,957,2,0,0,[]⟩,
    ⟨15,7,959,2,0,0,[]⟩,
    ⟨9,8,961,1,0,0,[]⟩,
    ⟨10,8,962,3,0,0,[]⟩,
    ⟨11,8,965,2,0,0,[]⟩,
    ⟨12,8,967,3,0,0,[]⟩,
    ⟨15,8,970,2,0,0,[]⟩,
    ⟨16,8,972,2,0,0,[]⟩,
    ⟨10,9,974,1,0,0,[]⟩]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem pass400 : paths400.all (Page.ok (intervals.map spanOf) higher) = true := by decide +kernel

end JSP773.Sm
end

/- SegmentList -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Kry

def pages : List Page := paths0 ++ paths80 ++ paths160 ++ paths240 ++ paths320 ++ paths400

theorem pages_pass : pages.all (Page.ok (intervals.map spanOf) higher) = true := by
  simp only [pages,List.all_append,pass0, pass80, pass160, pass240, pass320, pass400,Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem pages_keys : (pages.map (fun x => (x.k,x.l))) =
    ((List.range' 3 7).flatMap fun l => ((List.range' (l+1) (197-(l+1))).filter
       fun k => Sym.blocked k l).map fun k => (k,l)) := by decide +kernel

end JSP773.Sm
end

/- SegmentSound -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain JSP773.Sym

variable {k l m n : ℕ} {e c : Pos}

lemma lower (hw : Window ⟨k-1,l-1,m,n⟩) (hl : 3 ≤ l)
    (hd : 0<c.2.1) (ha : c.1*l = ((k-1:ℕ):ℤ)*c.2.1) (hb : c.2.2 = true → k=l+1) :
    c.below m n := by
  rcases c with ⟨a,d,b⟩
  have hl' : 0<(l:ℤ) := by positivity
  dsimp only at hd ha hb
  have lo := hw.lo
  have hmn := hw.hmn
  dsimp only at lo hmn
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at lo
  have he : a * (m:ℤ) * l = (((k-1:ℕ):ℤ)*m) * d := by linear_combination (m:ℤ)*ha
  cases b
  · rw [below_false]
    apply le_of_mul_le_mul_right _ hl'
    rw [he,show (n:ℤ)*d*l=l*n*d by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast lo) hd.le
  · rw [below_true]
    have hh : (k-1)*m<l*n := by
      rw [hb rfl,Nat.add_sub_cancel]
      exact Nat.mul_lt_mul_of_pos_left hmn (by omega)
    apply lt_of_mul_lt_mul_right _ hl'.le
    rw [he,show (n:ℤ)*d*l=l*n*d by ring]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hh) hd

lemma upper (hw : Window ⟨k-1,l-1,m,n⟩) (hl : 3 ≤ l) (hk : l<k)
    (hd : 0<e.2.1) (ha : e.1*((l-1:ℕ):ℤ)=k*e.2.1) :
    (n:ℤ)*e.2.1 < e.1*m := by
  have hi := hw.hi
  dsimp only at hi
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg (l-1))
  rw [show (n:ℤ)*e.2.1*((l-1:ℕ):ℤ)=((l-1:ℕ):ℤ)*n*e.2.1 by ring,
    show e.1*(m:ℤ)*((l-1:ℕ):ℤ)=k*m*e.2.1 by linear_combination (m:ℤ)*ha]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hd

theorem checks_sound {s : List Segment} (hs : Good s) (h : checks k l s=true)
    (hw : Window ⟨k-1,l-1,m,n⟩) (hl : 3 ≤ l) (hk : l<k) :
    ∃ a : Link, Stops (k,l,a) ∧ a.covers m n := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,hc⟩,hd,ha,he,hf⟩ := h
  have hb : (pathStart k l (s.map fun v => v.2.2)).2.2=true → k=l+1 := by
    cases s <;> simp [pathStart]
  have hlow := lower hw hl hd ha hb
  have hhigh := upper hw hl hk he hf
  obtain ⟨a,hm,hcov⟩ := chain_covers _ _ hc hlow hhigh
  obtain ⟨⟨k',l',v⟩,hi,rfl⟩ := List.mem_map.mp hm
  obtain ⟨h1,h2⟩ := hp _ hi
  dsimp only at h1 h2
  subst k' l'
  exact ⟨_,hs _ hi,hcov⟩

theorem path_sound {a b : List Segment} (ha : Good a) (hb : Good b) (x : Page)
    (h : Page.ok a b x=true) (hw : Window ⟨x.k-1,x.l-1,m,n⟩) (hl : 3 ≤ x.l) (hk : x.l<x.k) :
    ∃ i : Link, Stops (x.k,x.l,i) ∧ i.covers m n :=
  checks_sound (x.good ha hb) h hw hl hk

end JSP773.Sm
end

/- SegmentCases -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain JSP773.Sym JSP773.Kry
open scoped Classical

variable {k l m n : ℕ}

lemma listed (hl : 3 ≤ l) (hk : l < k) (hb : blocked k l=true) : ∃ x∈pages, x.k=k ∧ x.l=l := by
  have hr : l≤9 ∧ k<197 := by
    simp [blocked] at hb
    unfold leastK at hb
    split_ifs at hb <;> omega
  have ht : (k,l)∈pages.map (fun v => (v.k,v.l)) := by
    rw [pages_keys]
    refine List.mem_flatMap.mpr ⟨l,List.mem_range'_1.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),hb⟩,rfl⟩
  obtain ⟨x,hx,he⟩ := List.mem_map.mp ht
  exact ⟨x,hx,(Prod.mk.inj he).1,(Prod.mk.inj he).2⟩

theorem forced_segment (hl : 3 ≤ l) (hk : l < k) (hu : l < 108)
    (h3 : l = 3 → k < 197) (h4 : l = 4 → k < 128)
    (hw : Window ⟨k-1,l-1,m,n⟩) (hf : Feasible k l m n) :
    ∃ i : Link, Stops (k,l,i) ∧ i.covers m n := by
  cases hb : blocked k l with
  | true =>
    obtain ⟨x,hx,rfl,rfl⟩ := listed hl hk hb
    exact path_sound (spans_good intervalsOK) higher_good x (List.all_eq_true.mp pages_pass x hx) hw hl hk
  | false =>
    have h5 : 5 ≤ l := by
      by_contra! hlt
      have hlt' : k < leastK l := by
        interval_cases l <;> simp [leastK] <;> omega
      simp [blocked,hlt'] at hb
    obtain ⟨w,h⟩ := hf.weight
    exact False.elim (exclude_rest hw h hf.noSimple h5 hu hk hb)

end JSP773.Sm
end

/- UnequalDone -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.Sym
open scoped Classical

theorem unequal_done (k l : ℕ) (hl : 3 ≤ l) (hk : l < k) :
    IsEmpty (OnePoleData k l) ∧ IsEmpty (TwoPoleData k l) := by
  by_cases hl' : 108 ≤ l
  · exact halves_of_108_of (fun _ _ _ hk => twoPole_ne_of_three (by omega) hk)
      (fun _ _ _ hk => TwoPoleData.strict_bound_of_three (by omega) hk) k l hl' hk
  by_cases h3 : l=3 ∧ 197≤k
  · obtain ⟨rfl,h⟩ := h3
    exact halves_of_32_three h
  by_cases h4 : l=4 ∧ 128≤k
  · obtain ⟨rfl,h⟩ := h4
    exact halves_of_32_four h
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ l := by omega
  constructor
  · refine ⟨fun D => ?_⟩
    have hw : Window ⟨k-1,l-1,D.F.natDegree,D.G.natDegree⟩ := by
      refine ⟨D.degF_pos,D.degF_lt_degG hl hk.le,?_,?_⟩
      · dsimp only;rw [Nat.sub_add_cancel hl1]; exact D.lower_degree_bound
      · dsimp only;rw [Nat.sub_add_cancel hk1]; exact D.strict_degree_bound hl hk
    obtain ⟨i,hi,hcov⟩ := forced_segment hl hk (by omega) (by omega) (by omega)
      hw (one_data hk1 hl1 D)
    exact hi.1 D hcov
  · refine ⟨fun D => ?_⟩
    have hw : Window ⟨k-1,l-1,D.m,D.n⟩ := by
      refine ⟨D.m_pos,lt_of_le_of_ne D.m_le (twoPole_ne_of_three hl hk D),?_,?_⟩
      · dsimp only;rw [Nat.sub_add_cancel hl1]
        exact LCount.lower_bound_of_matching D.m_pos (D.m_pos.trans D.m_le) D.degF D.degG D.F0 D.G0 D.matching
      · dsimp only;rw [Nat.sub_add_cancel hk1];exact D.strict_bound_of_three hl hk
    obtain ⟨i,hi,hcov⟩ := forced_segment hl hk (by omega) (by omega) (by omega)
      hw (two_data hk1 hl1 D)
    exact hi.2 D hcov

end JSP773.Sm
end

/- Finished -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

theorem all_pairs : Erdos931Statement := by
  refine erdos931_from_cases ?_ unequal_done
  intro k hk
  rcases hk.eq_or_lt with rfl|h
  · exact ⟨triples_onePole_isEmpty,triples_twoPole_isEmpty⟩
  · exact ⟨equalLengths_onePole_isEmpty h,equalLengths_twoPole_isEmpty h⟩

end JSP773.Sm
end
