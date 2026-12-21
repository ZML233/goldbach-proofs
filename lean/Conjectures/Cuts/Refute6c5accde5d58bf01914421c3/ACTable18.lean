import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma card18 : covered 18 := ⟨16,0,16,572,by decide +kernel⟩
lemma card19 : covered 19 := ⟨16,0,29,640,by decide +kernel⟩
lemma card20 : covered 20 := ⟨17,0,13,675,by decide +kernel⟩
lemma card21 : covered 21 := ⟨17,0,25,710,by decide +kernel⟩
lemma card22 : covered 22 := ⟨18,0,8,746,by decide +kernel⟩
lemma card23 : covered 23 := ⟨18,0,20,818,by decide +kernel⟩
lemma card24 : covered 24 := ⟨19,0,2,855,by decide +kernel⟩
lemma card25 : covered 25 := ⟨19,0,14,892,by decide +kernel⟩
lemma card26 : covered 26 := ⟨19,0,26,929,by decide +kernel⟩
lemma card27 : covered 27 := ⟨20,0,5,967,by decide +kernel⟩
lemma card28 : covered 28 := ⟨20,0,17,1006,by decide +kernel⟩
lemma card29 : covered 29 := ⟨21,4,0,1084,by decide +kernel⟩
lemma card30 : covered 30 := ⟨21,0,8,1123,by decide +kernel⟩
lemma card31 : covered 31 := ⟨22,15,0,1202,by decide +kernel⟩
lemma card32 : covered 32 := ⟨22,4,0,1242,by decide +kernel⟩
lemma card33 : covered 33 := ⟨22,0,8,1283,by decide +kernel⟩
lemma card34 : covered 34 := ⟨23,16,0,1323,by decide +kernel⟩

lemma cards18_35 (m : ℕ) (hl : 18 ≤ m) (hu : m < 35) : covered m := by
  interval_cases m
  · exact card18
  · exact card19
  · exact card20
  · exact card21
  · exact card22
  · exact card23
  · exact card24
  · exact card25
  · exact card26
  · exact card27
  · exact card28
  · exact card29
  · exact card30
  · exact card31
  · exact card32
  · exact card33
  · exact card34

lemma card35 : covered 35 := ⟨23,5,0,1364,by decide +kernel⟩
lemma card36 : covered 36 := ⟨23,0,7,1406,by decide +kernel⟩
lemma card37 : covered 37 := ⟨24,18,0,1489,by decide +kernel⟩
lemma card38 : covered 38 := ⟨24,7,0,1531,by decide +kernel⟩
lemma card39 : covered 39 := ⟨24,0,4,1573,by decide +kernel⟩
lemma card40 : covered 40 := ⟨24,0,16,1616,by decide +kernel⟩
lemma card41 : covered 41 := ⟨25,11,0,1702,by decide +kernel⟩
lemma card42 : covered 42 := ⟨25,0,0,1745,by decide +kernel⟩
lemma card43 : covered 43 := ⟨26,28,0,1831,by decide +kernel⟩
lemma card44 : covered 44 := ⟨26,17,0,1875,by decide +kernel⟩
lemma card45 : covered 45 := ⟨26,6,0,1919,by decide +kernel⟩
lemma card46 : covered 46 := ⟨27,35,0,1963,by decide +kernel⟩
lemma card47 : covered 47 := ⟨27,24,0,2052,by decide +kernel⟩
lemma card48 : covered 48 := ⟨27,13,0,2097,by decide +kernel⟩
lemma card49 : covered 49 := ⟨28,44,0,2142,by decide +kernel⟩
lemma card50 : covered 50 := ⟨28,33,0,2187,by decide +kernel⟩
lemma card51 : covered 51 := ⟨28,22,0,2232,by decide +kernel⟩

lemma cards35_52 (m : ℕ) (hl : 35 ≤ m) (hu : m < 52) : covered m := by
  interval_cases m
  · exact card35
  · exact card36
  · exact card37
  · exact card38
  · exact card39
  · exact card40
  · exact card41
  · exact card42
  · exact card43
  · exact card44
  · exact card45
  · exact card46
  · exact card47
  · exact card48
  · exact card49
  · exact card50
  · exact card51

lemma card52 : covered 52 := ⟨29,53,0,2278,by decide +kernel⟩
lemma card53 : covered 53 := ⟨29,43,0,2370,by decide +kernel⟩
lemma card54 : covered 54 := ⟨29,32,0,2416,by decide +kernel⟩
lemma card55 : covered 55 := ⟨30,65,0,2462,by decide +kernel⟩
lemma card56 : covered 56 := ⟨30,54,0,2508,by decide +kernel⟩
lemma card57 : covered 57 := ⟨30,43,0,2555,by decide +kernel⟩
lemma card58 : covered 58 := ⟨30,32,0,2602,by decide +kernel⟩
lemma card59 : covered 59 := ⟨31,67,0,2696,by decide +kernel⟩
lemma card60 : covered 60 := ⟨31,56,0,2743,by decide +kernel⟩
lemma card61 : covered 61 := ⟨31,46,0,2838,by decide +kernel⟩
lemma card62 : covered 62 := ⟨31,35,0,2886,by decide +kernel⟩
lemma card63 : covered 63 := ⟨31,24,0,2934,by decide +kernel⟩
lemma card64 : covered 64 := ⟨32,60,0,2982,by decide +kernel⟩
lemma card65 : covered 65 := ⟨32,49,0,3030,by decide +kernel⟩
lemma card66 : covered 66 := ⟨33,86,0,3078,by decide +kernel⟩
lemma card67 : covered 67 := ⟨33,75,0,3175,by decide +kernel⟩
lemma card68 : covered 68 := ⟨33,65,0,3224,by decide +kernel⟩

lemma cards52_69 (m : ℕ) (hl : 52 ≤ m) (hu : m < 69) : covered m := by
  interval_cases m
  · exact card52
  · exact card53
  · exact card54
  · exact card55
  · exact card56
  · exact card57
  · exact card58
  · exact card59
  · exact card60
  · exact card61
  · exact card62
  · exact card63
  · exact card64
  · exact card65
  · exact card66
  · exact card67
  · exact card68

lemma cards18_69 (m : ℕ) (hl : 18 ≤ m) (hu : m < 69) : covered m := by
  by_cases h18 : m < 35
  · exact cards18_35 m (by omega) h18
  by_cases h35 : m < 52
  · exact cards35_52 m (by omega) h35
  exact cards52_69 m (by omega) hu

end Neighbours.Sieve
