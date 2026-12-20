import Conjectures.Oeis.A240088.DataA
import Conjectures.Oeis.A240088.DataB
import Conjectures.Oeis.A240088.DataC
import Conjectures.Oeis.A240088.Planes
import Conjectures.Oeis.A240088.Bits15

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

def Conditions (n : ℕ) : Prop :=
  Excluded 5 true n ∧
  Excluded 7 true n ∧
  Excluded 11 true n ∧
  Excluded 13 true n ∧
  Excluded 17 true n ∧
  Excluded 19 true n ∧
  Excluded 23 true n ∧
  Excluded 29 true n ∧
  Excluded 31 true n ∧
  Excluded 37 true n ∧
  Excluded 41 true n ∧
  Excluded 43 true n ∧
  Excluded 47 true n ∧
  Excluded 53 true n ∧
  Excluded 59 true n ∧
  Excluded 61 true n ∧
  Excluded 67 false n ∧
  Excluded 71 true n ∧
  Excluded 73 false n ∧
  Excluded 79 true n ∧
  Excluded 83 true n ∧
  Excluded 89 true n ∧
  Excluded 97 true n ∧
  Excluded 101 true n ∧
  Excluded 103 true n ∧
  Excluded 107 true n ∧
  Excluded 109 true n ∧
  Excluded 113 true n ∧
  Excluded 191 false n ∧
  Excluded 157 true n ∧
  Excluded 131 true n ∧
  Excluded 163 true n ∧
  Excluded 127 false n

theorem conditions (n : ℕ) (hn : ¬ Rep n) : Conditions n :=
  ⟨exclude5 n hn,
    exclude7 n hn,
    exclude11 n hn,
    exclude13 n hn,
    exclude17 n hn,
    exclude19 n hn,
    exclude23 n hn,
    exclude29 n hn,
    exclude31 n hn,
    exclude37 n hn,
    exclude41 n hn,
    exclude43 n hn,
    exclude47 n hn,
    exclude53 n hn,
    exclude59 n hn,
    exclude61 n hn,
    exclude67 n hn,
    exclude71 n hn,
    exclude73 n hn,
    exclude79 n hn,
    exclude83 n hn,
    exclude89 n hn,
    exclude97 n hn,
    exclude101 n hn,
    exclude103 n hn,
    exclude107 n hn,
    exclude109 n hn,
    exclude113 n hn,
    exclude191 n hn,
    exclude157 n hn,
    exclude131 n hn,
    exclude163 n hn,
    exclude127 n hn⟩

end Polygonal345.Plane

namespace Polygonal345.Plane

private lemma period5 : ∀ a : ZMod 5, test 5 true 9 1 a = true := by
  decide +kernel
private lemma period7 : ∀ a : ZMod 7, test 7 true 81 1 a = true := by
  decide +kernel
private lemma period11 : ∀ a : ZMod 11, test 11 true 1166 1 a = true := by
  decide +kernel
private lemma period13 : ∀ a : ZMod 13, test 13 true 1937 1 a = true := by
  decide +kernel
private lemma period17 : ∀ a : ZMod 17, test 17 true 95136 5 a = true := by
  decide +kernel
private lemma period19 : ∀ a : ZMod 19, test 19 true 311996 12 a = true := by
  decide +kernel
private lemma period23 : ∀ a : ZMod 23, test 23 true 5661959 5 a = true := by
  decide +kernel
private lemma period29 : ∀ a : ZMod 29, test 29 true 51099459 12 a = true := by
  decide +kernel
private lemma period31 : ∀ a : ZMod 31, test 31 true 1901864045 20 a = true := by
  decide +kernel
private lemma period37 : ∀ a : ZMod 37, test 37 true 8034280525 26 a = true := by
  decide +kernel
private lemma period41 : ∀ a : ZMod 41, test 41 true 2137019678026 14 a = true := by
  decide +kernel
private lemma period43 : ∀ a : ZMod 43, test 43 true 8230702001300 38 a = true := by
  decide +kernel
private lemma period47 : ∀ a : ZMod 47, test 47 true 110881763555221 45 a = true := by
  decide +kernel
private lemma period53 : ∀ a : ZMod 53, test 53 true 3493236461527689 30 a = true := by
  decide +kernel
private lemma period59 : ∀ a : ZMod 59, test 59 true 312652936682874228 53 a = true := by
  decide +kernel
private lemma period61 : ∀ a : ZMod 61, test 61 true 61999768686426835 41 a = true := by
  decide +kernel
private lemma period67 : ∀ a : ZMod 67, test 67 false 11659094471584138712 10 a = true := by
  decide +kernel
private lemma period71 : ∀ a : ZMod 71, test 71 true 1596694075927428977521 69 a = true := by
  decide +kernel
private lemma period73 : ∀ a : ZMod 73, test 73 false 9079807298818576446690 57 a = true := by
  decide +kernel
private lemma period79 : ∀ a : ZMod 79, test 79 true 127855193997040545103151 48 a = true := by
  decide +kernel
private lemma period83 : ∀ a : ZMod 83, test 83 true 209219222754731280841172 10 a = true := by
  decide +kernel
private lemma period89 : ∀ a : ZMod 89, test 89 true 72007426629349411334090142 17 a = true := by
  decide +kernel
private lemma period97 : ∀ a : ZMod 97, test 97 true 86209410713034211098474965858 92 a = true := by
  decide +kernel
private lemma period101 : ∀ a : ZMod 101, test 101 true 832877655034520473313475134121 92 a = true := by
  decide +kernel
private lemma period103 : ∀ a : ZMod 103, test 103 true 4885077547286506223617587840211 76 a = true := by
  decide +kernel
private lemma period107 : ∀ a : ZMod 107, test 107 true 102916208776372296574742944935834 49 a = true := by
  decide +kernel
private lemma period109 : ∀ a : ZMod 109, test 109 true 44003536375176760130913320541009 12 a = true := by
  decide +kernel
private lemma period113 : ∀ a : ZMod 113, test 113 true 5304649633378124835956860219269446 24 a = true := by
  decide +kernel
private lemma period191 : ∀ a : ZMod 191, test 191 false 1830546415072243119969041697996807753297586118831512248169 49 a = true := by
  decide +kernel
private lemma period157 : ∀ a : ZMod 157, test 157 true 113082718449501257739471718727422493464909872539 33 a = true := by
  decide +kernel
private lemma period131 : ∀ a : ZMod 131, test 131 true 857076885764836421935192443003814400962 34 a = true := by
  decide +kernel
private lemma period163 : ∀ a : ZMod 163, test 163 true 2827675928265393407245331504408561625776883090288 146 a = true := by
  decide +kernel
private lemma period127 : ∀ a : ZMod 127, test 127 false 110349027902546598534113852293817974693 22 a = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma necessaryBits {n r q : ℕ} (hn : ¬ Rep n) (he : n = r + 5005 * q)
    (ht : q < 20000000) : low r = true ∧ (high r).testBit q = true := by
  obtain ⟨h5,h7,h11,h13,h17,h19,h23,h29,h31,h37,h41,h43,h47,h53,h59,h61,h67,h71,h73,h79,h83,h89,h97,h101,h103,h107,h109,h113,h191,h157,h131,h163,h127⟩ := conditions n hn
  simp only [low, high, Nat.testBit_and, Bool.and_eq_true]
  repeat' apply And.intro
  · exact coarse (test_bit (by decide) (by decide) h5 period5) he (by decide)
  · exact coarse (test_bit (by decide) (by decide) h7 period7) he (by decide)
  · exact coarse (test_bit (by decide) (by decide) h11 period11) he (by decide)
  · exact coarse (test_bit (by decide) (by decide) h13 period13) he (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h17 period17) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h19 period19) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h23 period23) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h29 period29) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h31 period31) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h37 period37) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h41 period41) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h43 period43) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h47 period47) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h53 period53) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h59 period59) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h61 period61) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h67 period67) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h71 period71) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h73 period73) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h79 period79) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h83 period83) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h89 period89) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h97 period97) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h101 period101) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h103 period103) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h107 period107) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h109 period109) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h113 period113) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h191 period191) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h157 period157) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h131 period131) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h163 period163) he (by decide) ht (by decide)
  · exact fine (by decide) (test_bit (by decide) (by decide) h127 period127) he (by decide) ht (by decide)


end Polygonal345.Plane

namespace Polygonal345.Plane

set_option maxHeartbeats 2000000 in
private theorem exhaustive {r q : ℕ} (hr : r < 5005) (ht : q < 20000000)
    (h₀ : low r = true) (h₁ : (high r).testBit q = true) : False := by
  by_cases h2560 : r < 2560
  · by_cases h1280 : r < 1280
    · by_cases h640 : r < 640
      · by_cases h320 : r < 320
        · by_cases h160 : r < 160
          · exact slab slab0 (by omega) (by omega) ht h₀ h₁
          · exact slab slab160 (by omega) (by omega) ht h₀ h₁
        · by_cases h480 : r < 480
          · exact slab slab320 (by omega) (by omega) ht h₀ h₁
          · exact slab slab480 (by omega) (by omega) ht h₀ h₁
      · by_cases h960 : r < 960
        · by_cases h800 : r < 800
          · exact slab slab640 (by omega) (by omega) ht h₀ h₁
          · exact slab slab800 (by omega) (by omega) ht h₀ h₁
        · by_cases h1120 : r < 1120
          · exact slab slab960 (by omega) (by omega) ht h₀ h₁
          · exact slab slab1120 (by omega) (by omega) ht h₀ h₁
    · by_cases h1920 : r < 1920
      · by_cases h1600 : r < 1600
        · by_cases h1440 : r < 1440
          · exact slab slab1280 (by omega) (by omega) ht h₀ h₁
          · exact slab slab1440 (by omega) (by omega) ht h₀ h₁
        · by_cases h1760 : r < 1760
          · exact slab slab1600 (by omega) (by omega) ht h₀ h₁
          · exact slab slab1760 (by omega) (by omega) ht h₀ h₁
      · by_cases h2240 : r < 2240
        · by_cases h2080 : r < 2080
          · exact slab slab1920 (by omega) (by omega) ht h₀ h₁
          · exact slab slab2080 (by omega) (by omega) ht h₀ h₁
        · by_cases h2400 : r < 2400
          · exact slab slab2240 (by omega) (by omega) ht h₀ h₁
          · exact slab slab2400 (by omega) (by omega) ht h₀ h₁
  · by_cases h3840 : r < 3840
    · by_cases h3200 : r < 3200
      · by_cases h2880 : r < 2880
        · by_cases h2720 : r < 2720
          · exact slab slab2560 (by omega) (by omega) ht h₀ h₁
          · exact slab slab2720 (by omega) (by omega) ht h₀ h₁
        · by_cases h3040 : r < 3040
          · exact slab slab2880 (by omega) (by omega) ht h₀ h₁
          · exact slab slab3040 (by omega) (by omega) ht h₀ h₁
      · by_cases h3520 : r < 3520
        · by_cases h3360 : r < 3360
          · exact slab slab3200 (by omega) (by omega) ht h₀ h₁
          · exact slab slab3360 (by omega) (by omega) ht h₀ h₁
        · by_cases h3680 : r < 3680
          · exact slab slab3520 (by omega) (by omega) ht h₀ h₁
          · exact slab slab3680 (by omega) (by omega) ht h₀ h₁
    · by_cases h4480 : r < 4480
      · by_cases h4160 : r < 4160
        · by_cases h4000 : r < 4000
          · exact slab slab3840 (by omega) (by omega) ht h₀ h₁
          · exact slab slab4000 (by omega) (by omega) ht h₀ h₁
        · by_cases h4320 : r < 4320
          · exact slab slab4160 (by omega) (by omega) ht h₀ h₁
          · exact slab slab4320 (by omega) (by omega) ht h₀ h₁
      · by_cases h4800 : r < 4800
        · by_cases h4640 : r < 4640
          · exact slab slab4480 (by omega) (by omega) ht h₀ h₁
          · exact slab slab4640 (by omega) (by omega) ht h₀ h₁
        · by_cases h4960 : r < 4960
          · exact slab slab4800 (by omega) (by omega) ht h₀ h₁
          · exact slab slab4960 (by omega) (by omega) ht h₀ h₁

theorem checkedRange (n : ℕ) (hl : n < 100100000000) : 0 < count n := by
  apply (count_pos_iff n).2
  by_contra hn
  have ht : n / 5005 < 20000000 := by omega
  have hb := necessaryBits hn (Nat.mod_add_div n 5005).symm ht
  exact exhaustive (Nat.mod_lt _ (by decide)) ht hb.1 hb.2

end Polygonal345.Plane
