import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma card69 : covered 69 := ⟨34,103,0,3273,by decide +kernel⟩
lemma card70 : covered 70 := ⟨34,92,0,3322,by decide +kernel⟩
lemma card71 : covered 71 := ⟨34,82,0,3420,by decide +kernel⟩
lemma card72 : covered 72 := ⟨34,72,0,3469,by decide +kernel⟩
lemma card73 : covered 73 := ⟨34,61,0,3569,by decide +kernel⟩
lemma card74 : covered 74 := ⟨35,100,0,3618,by decide +kernel⟩
lemma card75 : covered 75 := ⟨35,90,0,3668,by decide +kernel⟩
lemma card76 : covered 76 := ⟨35,80,0,3718,by decide +kernel⟩
lemma card77 : covered 77 := ⟨36,120,0,3768,by decide +kernel⟩
lemma card78 : covered 78 := ⟨36,110,0,3818,by decide +kernel⟩
lemma card79 : covered 79 := ⟨36,99,0,3919,by decide +kernel⟩
lemma card80 : covered 80 := ⟨36,89,0,3970,by decide +kernel⟩
lemma card81 : covered 81 := ⟨36,78,0,4021,by decide +kernel⟩
lemma card82 : covered 82 := ⟨36,68,0,4071,by decide +kernel⟩
lemma card83 : covered 83 := ⟨37,110,0,4173,by decide +kernel⟩
lemma card84 : covered 84 := ⟨37,100,0,4225,by decide +kernel⟩
lemma card85 : covered 85 := ⟨37,89,0,4276,by decide +kernel⟩

lemma cards69_86 (m : ℕ) (hl : 69 ≤ m) (hu : m < 86) : covered m := by
  interval_cases m
  · exact card69
  · exact card70
  · exact card71
  · exact card72
  · exact card73
  · exact card74
  · exact card75
  · exact card76
  · exact card77
  · exact card78
  · exact card79
  · exact card80
  · exact card81
  · exact card82
  · exact card83
  · exact card84
  · exact card85

lemma card86 : covered 86 := ⟨37,79,0,4327,by decide +kernel⟩
lemma card87 : covered 87 := ⟨38,122,0,4379,by decide +kernel⟩
lemma card88 : covered 88 := ⟨38,112,0,4430,by decide +kernel⟩
lemma card89 : covered 89 := ⟨38,102,0,4534,by decide +kernel⟩
lemma card90 : covered 90 := ⟨39,146,0,4586,by decide +kernel⟩
lemma card91 : covered 91 := ⟨39,136,0,4638,by decide +kernel⟩
lemma card92 : covered 92 := ⟨39,126,0,4690,by decide +kernel⟩
lemma card93 : covered 93 := ⟨39,115,0,4743,by decide +kernel⟩
lemma card94 : covered 94 := ⟨39,105,0,4795,by decide +kernel⟩
lemma card95 : covered 95 := ⟨40,150,0,4848,by decide +kernel⟩
lemma card96 : covered 96 := ⟨40,140,0,4900,by decide +kernel⟩
lemma card97 : covered 97 := ⟨40,130,0,5006,by decide +kernel⟩
lemma card98 : covered 98 := ⟨40,120,0,5059,by decide +kernel⟩
lemma card99 : covered 99 := ⟨41,167,0,5112,by decide +kernel⟩
lemma card100 : covered 100 := ⟨41,157,0,5165,by decide +kernel⟩
lemma card101 : covered 101 := ⟨41,147,0,5272,by decide +kernel⟩
lemma card102 : covered 102 := ⟨41,136,0,5325,by decide +kernel⟩

lemma cards86_103 (m : ℕ) (hl : 86 ≤ m) (hu : m < 103) : covered m := by
  interval_cases m
  · exact card86
  · exact card87
  · exact card88
  · exact card89
  · exact card90
  · exact card91
  · exact card92
  · exact card93
  · exact card94
  · exact card95
  · exact card96
  · exact card97
  · exact card98
  · exact card99
  · exact card100
  · exact card101
  · exact card102

lemma card103 : covered 103 := ⟨42,184,0,5432,by decide +kernel⟩
lemma card104 : covered 104 := ⟨41,116,0,5485,by decide +kernel⟩
lemma card105 : covered 105 := ⟨42,164,0,5539,by decide +kernel⟩
lemma card106 : covered 106 := ⟨42,154,0,5593,by decide +kernel⟩
lemma card107 : covered 107 := ⟨42,144,0,5701,by decide +kernel⟩
lemma card108 : covered 108 := ⟨42,134,0,5755,by decide +kernel⟩
lemma card109 : covered 109 := ⟨43,183,0,5863,by decide +kernel⟩
lemma card110 : covered 110 := ⟨43,173,0,5917,by decide +kernel⟩
lemma card111 : covered 111 := ⟨43,163,0,5972,by decide +kernel⟩
lemma card112 : covered 112 := ⟨43,153,0,6026,by decide +kernel⟩
lemma card113 : covered 113 := ⟨43,143,0,6135,by decide +kernel⟩
lemma card114 : covered 114 := ⟨44,193,0,6190,by decide +kernel⟩
lemma card115 : covered 115 := ⟨44,184,0,6245,by decide +kernel⟩
lemma card116 : covered 116 := ⟨44,174,0,6300,by decide +kernel⟩
lemma card117 : covered 117 := ⟨45,225,0,6355,by decide +kernel⟩
lemma card118 : covered 118 := ⟨45,215,0,6410,by decide +kernel⟩
lemma card119 : covered 119 := ⟨45,205,0,6465,by decide +kernel⟩

lemma cards103_120 (m : ℕ) (hl : 103 ≤ m) (hu : m < 120) : covered m := by
  interval_cases m
  · exact card103
  · exact card104
  · exact card105
  · exact card106
  · exact card107
  · exact card108
  · exact card109
  · exact card110
  · exact card111
  · exact card112
  · exact card113
  · exact card114
  · exact card115
  · exact card116
  · exact card117
  · exact card118
  · exact card119

lemma cards69_120 (m : ℕ) (hl : 69 ≤ m) (hu : m < 120) : covered m := by
  by_cases h69 : m < 86
  · exact cards69_86 m (by omega) h69
  by_cases h86 : m < 103
  · exact cards86_103 m (by omega) h86
  exact cards103_120 m (by omega) hu

end Neighbours.Sieve
