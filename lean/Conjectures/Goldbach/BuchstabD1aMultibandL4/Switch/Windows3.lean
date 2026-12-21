import Conjectures.Goldbach.BuchstabD1aMultibandL4.Switch.Sum3x00
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Switch.Sum3x01

/- SPDX-License-Identifier: Apache-2.0
The narrower price intervals reuse the accepted L2c cover verifier.
-/
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace EXBrick.SW613.Cones.L4

private theorem band3x69880 : Cover 3 69880 70887 (firstRows 3 69880 70887) 33651504662749201 :=
  (bill_sound Leaf3x000.paid)

private theorem band3x70887 : Cover 3 70887 71895 (firstRows 3 70887 71895) 34426005266740854 :=
  (Cover.split (bill_sound Leaf3x001.paid) (Cover.split (bill_sound Leaf3x002.paid) (bill_sound Leaf3x003.paid)))

private theorem band3x71895 : Cover 3 71895 72398 (firstRows 3 71895 72398) 34231686784087924 :=
  (Cover.split (bill_sound Leaf3x004.paid) (Cover.split (bill_sound Leaf3x005.paid) (Cover.split (bill_sound Leaf3x006.paid) (bill_sound Leaf3x007.paid))))

private theorem band3x72398 : Cover 3 72398 72902 (firstRows 3 72398 72902) 33771999654390188 :=
  (Cover.split (bill_sound Leaf3x008.paid) (Cover.split (bill_sound Leaf3x009.paid) (Cover.split (bill_sound Leaf3x010.paid) (bill_sound Leaf3x011.paid))))

private theorem band3x72902 : Cover 3 72902 73406 (firstRows 3 72902 73406) 34064700009459494 :=
  (Cover.split (bill_sound Leaf3x012.paid) (Cover.split (bill_sound Leaf3x013.paid) (Cover.split (bill_sound Leaf3x014.paid) (bill_sound Leaf3x015.paid))))

private theorem band3x73406 : Cover 3 73406 73910 (firstRows 3 73406 73910) 34247531552107457 :=
  (Cover.split (bill_sound Leaf3x016.paid) (Cover.split (bill_sound Leaf3x017.paid) (Cover.split (bill_sound Leaf3x018.paid) (bill_sound Leaf3x019.paid))))

private theorem band3x73910 : Cover 3 73910 74413 (firstRows 3 73910 74413) 34310930928777639 :=
  (Cover.split (bill_sound Leaf3x020.paid) (Cover.split (bill_sound Leaf3x021.paid) (Cover.split (bill_sound Leaf3x022.paid) (bill_sound Leaf3x023.paid))))

private theorem band3x74413 : Cover 3 74413 74917 (firstRows 3 74413 74917) 34254534694395135 :=
  (Cover.split (bill_sound Leaf3x024.paid) (Cover.split (bill_sound Leaf3x025.paid) (Cover.split (bill_sound Leaf3x026.paid) (bill_sound Leaf3x027.paid))))

private theorem band3x74917 : Cover 3 74917 75421 (firstRows 3 74917 75421) 34105823587895713 :=
  (Cover.split (bill_sound Leaf3x028.paid) (Cover.split (bill_sound Leaf3x029.paid) (Cover.split (bill_sound Leaf3x030.paid) (bill_sound Leaf3x031.paid))))

private theorem band3x75421 : Cover 3 75421 75925 (firstRows 3 75421 75925) 33814018505236718 :=
  (Cover.split (bill_sound Leaf3x032.paid) (Cover.split (bill_sound Leaf3x033.paid) (Cover.split (bill_sound Leaf3x034.paid) (bill_sound Leaf3x035.paid))))

private theorem band3x75925 : Cover 3 75925 76932 (firstRows 3 75925 76932) 34399040461058782 :=
  (Cover.split (bill_sound Leaf3x036.paid) (Cover.split (bill_sound Leaf3x037.paid) (Cover.split (bill_sound Leaf3x038.paid) (bill_sound Leaf3x039.paid))))

private theorem band3x76932 : Cover 3 76932 77940 (firstRows 3 76932 77940) 34070733889193078 :=
  (Cover.split (bill_sound Leaf3x040.paid) (Cover.split (bill_sound Leaf3x041.paid) (Cover.split (bill_sound Leaf3x042.paid) (bill_sound Leaf3x043.paid))))

private theorem band3x77940 : Cover 3 77940 79955 (firstRows 3 77940 79955) 33009542375703750 :=
  (Cover.split (bill_sound Leaf3x044.paid) (Cover.split (bill_sound Leaf3x045.paid) (Cover.split (bill_sound Leaf3x046.paid) (bill_sound Leaf3x047.paid))))

private theorem band3x79955 : Cover 3 79955 81970 (firstRows 3 79955 81970) 28973941605315125 :=
  (Cover.split (bill_sound Leaf3x048.paid) (Cover.split (bill_sound Leaf3x049.paid) (Cover.split (bill_sound Leaf3x050.paid) (bill_sound Leaf3x051.paid))))

private theorem band3x81970 : Cover 3 81970 86000 (firstRows 3 81970 86000) 30076450355530450 :=
  (Cover.split (bill_sound Leaf3x052.paid) (Cover.split (bill_sound Leaf3x053.paid) (Cover.split (bill_sound Leaf3x054.paid) (Cover.split (bill_sound Leaf3x055.paid) (bill_sound Leaf3x056.paid)))))

private theorem band3x86000 : Cover 3 86000 92250 (firstRows 3 86000 92250) 32720092514872475 :=
  (Cover.split (bill_sound Leaf3x057.paid) (Cover.split (bill_sound Leaf3x058.paid) (Cover.split (bill_sound Leaf3x059.paid) (Cover.split (bill_sound Leaf3x060.paid) (bill_sound Leaf3x061.paid)))))

private theorem band3x92250 : Cover 3 92250 98500 (firstRows 3 92250 98500) 26088513267837188 :=
  (Cover.split (bill_sound Leaf3x062.paid) (Cover.split (bill_sound Leaf3x063.paid) (Cover.split (bill_sound Leaf3x064.paid) (Cover.split (Cover.split (bill_sound Leaf3x065.paid) (Cover.split (bill_sound Leaf3x066.paid) (bill_sound Leaf3x067.paid))) (bill_sound Leaf3x068.paid)))))

private theorem band3x98500 : Cover 3 98500 111000 (firstRows 3 98500 111000) 31271076132099197 :=
  (bill_sound Leaf3x069.paid)

private theorem band3x111000 : Cover 3 111000 136000 (firstRows 3 111000 136000) 20768401556711105 :=
  (bill_sound Leaf3x070.paid)

private theorem band3x136000 : Cover 3 136000 142000 (firstRows 3 136000 142000) 20759980218458176 :=
  (bill_sound Leaf3x071.paid)

private theorem band3x142000 : Cover 3 142000 148000 (firstRows 3 142000 148000) 32426988639304754 :=
  (bill_sound Leaf3x072.paid)

private theorem band3x148000 : Cover 3 148000 151000 (firstRows 3 148000 151000) 31257808472169355 :=
  (bill_sound Leaf3x073.paid)

private theorem band3x151000 : Cover 3 151000 154000 (firstRows 3 151000 154000) 29517390570466118 :=
  (bill_sound Leaf3x074.paid)

private theorem band3x154000 : Cover 3 154000 160000 (firstRows 3 154000 160000) 21619532721020660 :=
  (bill_sound Leaf3x075.paid)

private theorem band3x160000 : Cover 3 160000 185800 (firstRows 3 160000 185800) 7171130178094598 :=
  (bill_sound Leaf3x076.paid)

private theorem band3x185800 : Cover 3 185800 189600 (firstRows 3 185800 189600) 1326465173856649 :=
  (Cover.split (bill_sound Leaf3x077.paid) (bill_sound Leaf3x078.paid))

private theorem band3x189600 : Cover 3 189600 193400 (firstRows 3 189600 193400) 1748329948040119 :=
  (Cover.split (bill_sound Leaf3x079.paid) (bill_sound Leaf3x080.paid))

private theorem band3x193400 : Cover 3 193400 197200 (firstRows 3 193400 197200) 1894917487005386 :=
  (Cover.split (bill_sound Leaf3x081.paid) (Cover.split (bill_sound Leaf3x082.paid) (bill_sound Leaf3x083.paid)))

private theorem band3x197200 : Cover 3 197200 201000 (firstRows 3 197200 201000) 1725089274616929 :=
  (Cover.split (bill_sound Leaf3x084.paid) (Cover.split (bill_sound Leaf3x085.paid) (bill_sound Leaf3x086.paid)))

private theorem band3x201000 : Cover 3 201000 223000 (firstRows 3 201000 223000) 9385439441481174 :=
  (Cover.split (bill_sound Leaf3x087.paid) (Cover.split (bill_sound Leaf3x088.paid) (bill_sound Leaf3x089.paid)))

private theorem band3x223000 : Cover 3 223000 228500 (firstRows 3 223000 228500) 11682673789253264 :=
  (bill_sound Leaf3x090.paid)

private theorem band3x228500 : Cover 3 228500 234000 (firstRows 3 228500 234000) 28076783479086556 :=
  (bill_sound Leaf3x091.paid)

private theorem band3x234000 : Cover 3 234000 236750 (firstRows 3 234000 236750) 30164263101588199 :=
  (bill_sound Leaf3x092.paid)

private theorem band3x236750 : Cover 3 236750 239500 (firstRows 3 236750 239500) 30175147623823338 :=
  (bill_sound Leaf3x093.paid)

private theorem band3x239500 : Cover 3 239500 245000 (firstRows 3 239500 245000) 34271663733651231 :=
  (bill_sound Leaf3x094.paid)

private theorem band3x245000 : Cover 3 245000 258750 (firstRows 3 245000 258750) 25334607694714813 :=
  (bill_sound Leaf3x095.paid)

private theorem band3x258750 : Cover 3 258750 272500 (firstRows 3 258750 272500) 2965899562605176 :=
  (bill_sound Leaf3x096.paid)

private theorem band3x272500 : Cover 3 272500 286250 (firstRows 3 272500 286250) 11263293775640695 :=
  (bill_sound Leaf3x097.paid)

private theorem band3x286250 : Cover 3 286250 300000 (firstRows 3 286250 300000) 28100993029783866 :=
  (bill_sound Leaf3x098.paid)

private theorem band3x300000 : Cover 3 300000 304165 (firstRows 3 300000 304165) 24536461659827677 :=
  (bill_sound Leaf3x099.paid)

private theorem band3x304165 : Cover 3 304165 308330 (firstRows 3 304165 308330) 33925804460180719 :=
  (bill_sound Leaf3x100.paid)

private theorem band3x308330 : Cover 3 308330 310412 (firstRows 3 308330 310412) 34172539315854798 :=
  (Cover.split (bill_sound Leaf3x101.paid) (bill_sound Leaf3x102.paid))

private theorem band3x310412 : Cover 3 310412 310932 (firstRows 3 310412 310932) 34498658439157564 :=
  (bill_sound Leaf3x103.paid)

private theorem band3x310932 : Cover 3 310932 311453 (firstRows 3 310932 311453) 33719628210255055 :=
  (Cover.split (bill_sound Leaf3x104.paid) (bill_sound Leaf3x105.paid))

private theorem band3x311453 : Cover 3 311453 311974 (firstRows 3 311453 311974) 33984144652762501 :=
  (Cover.split (bill_sound Leaf3x106.paid) (bill_sound Leaf3x107.paid))

private theorem band3x311974 : Cover 3 311974 312495 (firstRows 3 311974 312495) 34104135778212659 :=
  (Cover.split (bill_sound Leaf3x108.paid) (bill_sound Leaf3x109.paid))

private theorem band3x312495 : Cover 3 312495 313536 (firstRows 3 312495 313536) 34373081537318135 :=
  (Cover.split (bill_sound Leaf3x110.paid) (bill_sound Leaf3x111.paid))

private theorem band3x313536 : Cover 3 313536 314577 (firstRows 3 313536 314577) 34196398198143720 :=
  (Cover.split (bill_sound Leaf3x112.paid) (bill_sound Leaf3x113.paid))

private theorem band3x314577 : Cover 3 314577 315618 (firstRows 3 314577 315618) 34386934111897847 :=
  (bill_sound Leaf3x114.paid)

private theorem band3x315618 : Cover 3 315618 316660 (firstRows 3 315618 316660) 34123924563151432 :=
  (bill_sound Leaf3x115.paid)

private theorem band3x316660 : Cover 3 316660 324990 (firstRows 3 316660 324990) 34330333128433703 :=
  (Cover.split (bill_sound Leaf3x116.paid) (Cover.split (bill_sound Leaf3x117.paid) (Cover.split (bill_sound Leaf3x118.paid) (bill_sound Leaf3x119.paid))))

private theorem band3x324990 : Cover 3 324990 333320 (firstRows 3 324990 333320) 26325159720496113 :=
  (bill_sound Leaf3x120.paid)

theorem windows3 {ν : ℝ} (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334) :
    ((3+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 3) ≤ ENNReal.ofReal (if Star.middle ν then 0.0019 else 0.0345) := by
  let q := (ν-0.00002)*1000000
  have low : ((69880:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hν]
  have high : q ≤ ((333320:ℕ):ℝ) := by unfold q;norm_num;linarith only [hν']
  by_cases hm : Star.middle ν
  · rw [ite_eq_left hm,show (0.0019:ℝ) = ((1900000000000000:ℕ):ℝ)/10^18 by norm_num]
    unfold Star.middle at hm
    have l : ((185800:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hm.1]
    have r : q ≤ ((201000:ℕ):ℝ) := by unfold q;norm_num;linarith only [hm.2]
    rcases le_total q ((193400:ℕ):ℝ) with h1|h1
    · rcases le_total q ((189600:ℕ):ℝ) with h2|h2
      · exact window_price (n:=3) (w:=1900000000000000) (by decide) hν hν' l h2 (band3x185800.increase (by decide))
      · exact window_price (n:=3) (w:=1900000000000000) (by decide) hν hν' h2 h1 (band3x189600.increase (by decide))
    · rcases le_total q ((197200:ℕ):ℝ) with h2|h2
      · exact window_price (n:=3) (w:=1900000000000000) (by decide) hν hν' h1 h2 (band3x193400.increase (by decide))
      · exact window_price (n:=3) (w:=1900000000000000) (by decide) hν hν' h2 r (band3x197200.increase (by decide))
  · rw [ite_eq_right hm,show (0.0345:ℝ) = ((34500000000000000:ℕ):ℝ)/10^18 by norm_num]
    by_cases small : q ≤ ((185800:ℕ):ℝ)
    · rcases le_total q ((77940:ℕ):ℝ) with h1|h1
      · rcases le_total q ((73910:ℕ):ℝ) with h2|h2
        · rcases le_total q ((72398:ℕ):ℝ) with h3|h3
          · rcases le_total q ((70887:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' low h4 (band3x69880.increase (by decide))
            · rcases le_total q ((71895:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x70887.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x71895.increase (by decide))
          · rcases le_total q ((72902:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x72398.increase (by decide))
            · rcases le_total q ((73406:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x72902.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h2 (band3x73406.increase (by decide))
        · rcases le_total q ((75421:ℕ):ℝ) with h3|h3
          · rcases le_total q ((74413:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h2 h4 (band3x73910.increase (by decide))
            · rcases le_total q ((74917:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x74413.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x74917.increase (by decide))
          · rcases le_total q ((75925:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x75421.increase (by decide))
            · rcases le_total q ((76932:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x75925.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h1 (band3x76932.increase (by decide))
      · rcases le_total q ((111000:ℕ):ℝ) with h2|h2
        · rcases le_total q ((86000:ℕ):ℝ) with h3|h3
          · rcases le_total q ((79955:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h1 h4 (band3x77940.increase (by decide))
            · rcases le_total q ((81970:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x79955.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x81970.increase (by decide))
          · rcases le_total q ((92250:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x86000.increase (by decide))
            · rcases le_total q ((98500:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x92250.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h2 (band3x98500.increase (by decide))
        · rcases le_total q ((148000:ℕ):ℝ) with h3|h3
          · rcases le_total q ((136000:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h2 h4 (band3x111000.increase (by decide))
            · rcases le_total q ((142000:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x136000.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x142000.increase (by decide))
          · rcases le_total q ((154000:ℕ):ℝ) with h4|h4
            · rcases le_total q ((151000:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h5 (band3x148000.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h4 (band3x151000.increase (by decide))
            · rcases le_total q ((160000:ℕ):ℝ) with h5|h5
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x154000.increase (by decide))
              · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 small (band3x160000.increase (by decide))
    have big : ((201000:ℕ):ℝ) ≤ q := by
      unfold q at small ⊢
      norm_num at small ⊢
      by_contra hb
      exact hm ⟨by linarith only [small],by linarith only [hb]⟩
    rcases le_total q ((304165:ℕ):ℝ) with h1|h1
    · rcases le_total q ((239500:ℕ):ℝ) with h2|h2
      · rcases le_total q ((228500:ℕ):ℝ) with h3|h3
        · rcases le_total q ((223000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' big h4 (band3x201000.increase (by decide))
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h3 (band3x223000.increase (by decide))
        · rcases le_total q ((234000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x228500.increase (by decide))
          · rcases le_total q ((236750:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x234000.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h2 (band3x236750.increase (by decide))
      · rcases le_total q ((272500:ℕ):ℝ) with h3|h3
        · rcases le_total q ((245000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h2 h4 (band3x239500.increase (by decide))
          · rcases le_total q ((258750:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x245000.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x258750.increase (by decide))
        · rcases le_total q ((286250:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x272500.increase (by decide))
          · rcases le_total q ((300000:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x286250.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h1 (band3x300000.increase (by decide))
    · rcases le_total q ((312495:ℕ):ℝ) with h2|h2
      · rcases le_total q ((310932:ℕ):ℝ) with h3|h3
        · rcases le_total q ((308330:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h1 h4 (band3x304165.increase (by decide))
          · rcases le_total q ((310412:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x308330.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x310412.increase (by decide))
        · rcases le_total q ((311453:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x310932.increase (by decide))
          · rcases le_total q ((311974:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x311453.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h2 (band3x311974.increase (by decide))
      · rcases le_total q ((315618:ℕ):ℝ) with h3|h3
        · rcases le_total q ((313536:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h2 h4 (band3x312495.increase (by decide))
          · rcases le_total q ((314577:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x313536.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 h3 (band3x314577.increase (by decide))
        · rcases le_total q ((316660:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h3 h4 (band3x315618.increase (by decide))
          · rcases le_total q ((324990:ℕ):ℝ) with h5|h5
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h4 h5 (band3x316660.increase (by decide))
            · exact window_price (n:=3) (w:=34500000000000000) (by decide) hν hν' h5 high (band3x324990.increase (by decide))

end EXBrick.SW613.Cones.L4
end
