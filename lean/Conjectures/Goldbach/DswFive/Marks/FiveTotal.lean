import Conjectures.Goldbach.DswFive.Marks.Calc
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound

private theorem five2400 : acc (lineSum 5 3800000 1440000) 2400 100 = 0 := by decide +kernel

private theorem five2500 : acc (lineSum 5 3800000 1440000) 2500 100 = 0 := by decide +kernel

private theorem five2600 : acc (lineSum 5 3800000 1440000) 2600 100 = 0 := by decide +kernel

private theorem five2700 : acc (lineSum 5 3800000 1440000) 2700 100 = 0 := by decide +kernel

private theorem five2800 : acc (lineSum 5 3800000 1440000) 2800 10 = 0 := by decide +kernel

private theorem five2810 : acc (lineSum 5 3800000 1440000) 2810 10 = 0 := by decide +kernel

private theorem five2820 : acc (lineSum 5 3800000 1440000) 2820 10 = 0 := by decide +kernel

private theorem five2830 : acc (lineSum 5 3800000 1440000) 2830 10 = 0 := by decide +kernel

private theorem five2840 : acc (lineSum 5 3800000 1440000) 2840 10 = 0 := by decide +kernel

private theorem five2850 : acc (lineSum 5 3800000 1440000) 2850 10 = 0 := by decide +kernel

private theorem five2860 : acc (lineSum 5 3800000 1440000) 2860 10 = 0 := by decide +kernel

private theorem five2870 : acc (lineSum 5 3800000 1440000) 2870 10 = 0 := by decide +kernel

private theorem five2880 : acc (lineSum 5 3800000 1440000) 2880 10 = 0 := by decide +kernel

private theorem five2890 : acc (lineSum 5 3800000 1440000) 2890 10 = 0 := by decide +kernel

private theorem five2900 : acc (lineSum 5 3800000 1440000) 2900 10 = 0 := by decide +kernel

private theorem five2910 : acc (lineSum 5 3800000 1440000) 2910 10 = 0 := by decide +kernel

private theorem five2920 : acc (lineSum 5 3800000 1440000) 2920 10 = 0 := by decide +kernel

private theorem five2930 : acc (lineSum 5 3800000 1440000) 2930 10 = 0 := by decide +kernel

private theorem five2940 : acc (lineSum 5 3800000 1440000) 2940 10 = 0 := by decide +kernel

private theorem five2950 : acc (lineSum 5 3800000 1440000) 2950 10 = 0 := by decide +kernel

private theorem five2960 : acc (lineSum 5 3800000 1440000) 2960 10 = 549446340772294 := by decide +kernel

private theorem five2970 : acc (lineSum 5 3800000 1440000) 2970 10 = 6930310153085614 := by decide +kernel

private theorem five2980 : acc (lineSum 5 3800000 1440000) 2980 10 = 20222515886957715 := by decide +kernel

private theorem five2990 : acc (lineSum 5 3800000 1440000) 2990 10 = 37082134423590005 := by decide +kernel

private theorem five3000 : acc (lineSum 5 3800000 1440000) 3000 10 = 54327606183503090 := by decide +kernel

private theorem five3010 : acc (lineSum 5 3800000 1440000) 3010 10 = 68790243817814009 := by decide +kernel

private theorem five3020 : acc (lineSum 5 3800000 1440000) 3020 10 = 75712127406654314 := by decide +kernel

private theorem five3030 : acc (lineSum 5 3800000 1440000) 3030 10 = 75079231863641651 := by decide +kernel

private theorem five3040 : acc (lineSum 5 3800000 1440000) 3040 10 = 68849048535062455 := by decide +kernel

private theorem five3050 : acc (lineSum 5 3800000 1440000) 3050 10 = 67535007267166509 := by decide +kernel

private theorem five3060 : acc (lineSum 5 3800000 1440000) 3060 10 = 229858572851156177 := by decide +kernel

private theorem five3070 : acc (lineSum 5 3800000 1440000) 3070 10 = 458478850955716226 := by decide +kernel

private theorem five3080 : acc (lineSum 5 3800000 1440000) 3080 10 = 644534650392778708 := by decide +kernel

private theorem five3090 : acc (lineSum 5 3800000 1440000) 3090 10 = 780305149356104801 := by decide +kernel

private theorem five3100 : acc (lineSum 5 3800000 1440000) 3100 10 = 859800471025508271 := by decide +kernel

private theorem five3110 : acc (lineSum 5 3800000 1440000) 3110 10 = 880105042450467948 := by decide +kernel

private theorem five3120 : acc (lineSum 5 3800000 1440000) 3120 10 = 920516698508180280 := by decide +kernel

private theorem five3130 : acc (lineSum 5 3800000 1440000) 3130 10 = 1055742428478751703 := by decide +kernel

private theorem five3140 : acc (lineSum 5 3800000 1440000) 3140 10 = 1307117121941015427 := by decide +kernel

private theorem five3150 : acc (lineSum 5 3800000 1440000) 3150 10 = 1686224547684060566 := by decide +kernel

private theorem five3160 : acc (lineSum 5 3800000 1440000) 3160 10 = 2214157389307061311 := by decide +kernel

private theorem five3170 : acc (lineSum 5 3800000 1440000) 3170 10 = 1912504877039569927 := by decide +kernel

private theorem five3180 : acc (lineSum 5 3800000 1440000) 3180 10 = 1350493263069383621 := by decide +kernel

private theorem five3190 : acc (lineSum 5 3800000 1440000) 3190 10 = 1006275809291108043 := by decide +kernel

private theorem five3200 : acc (lineSum 5 3800000 1440000) 3200 10 = 852827772570502248 := by decide +kernel

private theorem five3210 : acc (lineSum 5 3800000 1440000) 3210 10 = 796464649160175120 := by decide +kernel

private theorem five3220 : acc (lineSum 5 3800000 1440000) 3220 10 = 625054352655247256 := by decide +kernel

private theorem five3230 : acc (lineSum 5 3800000 1440000) 3230 10 = 308397107950497634 := by decide +kernel

private theorem five3240 : acc (lineSum 5 3800000 1440000) 3240 10 = 47907413268362200 := by decide +kernel

private theorem five3250 : acc (lineSum 5 3800000 1440000) 3250 10 = 39182538545653140 := by decide +kernel

private theorem five3260 : acc (lineSum 5 3800000 1440000) 3260 10 = 25459821948128355 := by decide +kernel

private theorem five3270 : acc (lineSum 5 3800000 1440000) 3270 10 = 2485969720586319 := by decide +kernel

private theorem five3280 : acc (lineSum 5 3800000 1440000) 3280 10 = 0 := by decide +kernel

private theorem five3290 : acc (lineSum 5 3800000 1440000) 3290 10 = 0 := by decide +kernel

private theorem five3300 : acc (lineSum 5 3800000 1440000) 3300 60 = 0 := by decide +kernel

private theorem five3360 : acc (lineSum 5 3800000 1440000) 3360 60 = 0 := by decide +kernel

theorem five : acc (lineSum 5 3800000 1440000) 2400 1020 = 18478972170048262937 :=
  (combine (m:=380) (combine (m:=140) (combine (m:=70) (combine (m:=130) (combine (m:=200) five2400
    (combine (m:=100) five2500
    five2600))
    (combine (m:=20) (combine (m:=10) five2700
    five2800)
    (combine (m:=10) five2810
    five2820)))
    (combine (m:=40) (combine (m:=20) five2830
    (combine (m:=10) five2840
    five2850))
    (combine (m:=20) (combine (m:=10) five2860
    five2870)
    (combine (m:=10) five2880
    five2890))))
    (combine (m:=70) (combine (m:=40) (combine (m:=20) five2900
    (combine (m:=10) five2910
    five2920))
    (combine (m:=20) (combine (m:=10) five2930
    five2940)
    (combine (m:=10) five2950
    five2960)))
    (combine (m:=40) (combine (m:=20) five2970
    (combine (m:=10) five2980
    five2990))
    (combine (m:=20) (combine (m:=10) five3000
    five3010)
    (combine (m:=10) five3020
    five3030)))))
    (combine (m:=240) (combine (m:=70) (combine (m:=40) (combine (m:=20) five3040
    (combine (m:=10) five3050
    five3060))
    (combine (m:=20) (combine (m:=10) five3070
    five3080)
    (combine (m:=10) five3090
    five3100)))
    (combine (m:=40) (combine (m:=20) five3110
    (combine (m:=10) five3120
    five3130))
    (combine (m:=20) (combine (m:=10) five3140
    five3150)
    (combine (m:=10) five3160
    five3170))))
    (combine (m:=170) (combine (m:=40) (combine (m:=20) five3180
    (combine (m:=10) five3190
    five3200))
    (combine (m:=20) (combine (m:=10) five3210
    five3220)
    (combine (m:=10) five3230
    five3240)))
    (combine (m:=140) (combine (m:=20) five3250
    (combine (m:=10) five3260
    five3270))
    (combine (m:=120) (combine (m:=10) five3280
    five3290)
    (combine (m:=60) five3300
    five3360))))))

end LatticeBound
