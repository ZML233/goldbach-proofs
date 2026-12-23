import Conjectures.Goldbach.DswFive.Marks.Calc
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound

private theorem seven2400 : acc (lineSum 7 3800000 1440000) 2400 100 = 0 := by decide +kernel

private theorem seven2500 : acc (lineSum 7 3800000 1440000) 2500 100 = 0 := by decide +kernel

private theorem seven2600 : acc (lineSum 7 3800000 1440000) 2600 100 = 0 := by decide +kernel

private theorem seven2700 : acc (lineSum 7 3800000 1440000) 2700 100 = 0 := by decide +kernel

private theorem seven2800 : acc (lineSum 7 3800000 1440000) 2800 10 = 0 := by decide +kernel

private theorem seven2810 : acc (lineSum 7 3800000 1440000) 2810 10 = 156055872230243 := by decide +kernel

private theorem seven2820 : acc (lineSum 7 3800000 1440000) 2820 10 = 5189005953098913 := by decide +kernel

private theorem seven2830 : acc (lineSum 7 3800000 1440000) 2830 10 = 19222809695550081 := by decide +kernel

private theorem seven2840 : acc (lineSum 7 3800000 1440000) 2840 10 = 39595380133181691 := by decide +kernel

private theorem seven2850 : acc (lineSum 7 3800000 1440000) 2850 10 = 63690260739438260 := by decide +kernel

private theorem seven2860 : acc (lineSum 7 3800000 1440000) 2860 10 = 89299138439398642 := by decide +kernel

private theorem seven2870 : acc (lineSum 7 3800000 1440000) 2870 10 = 114519776641037036 := by decide +kernel

private theorem seven2880 : acc (lineSum 7 3800000 1440000) 2880 10 = 137680549184645329 := by decide +kernel

private theorem seven2890 : acc (lineSum 7 3800000 1440000) 2890 10 = 157275586481828921 := by decide +kernel

private theorem seven2900 : acc (lineSum 7 3800000 1440000) 2900 10 = 170937793078950036 := by decide +kernel

private theorem seven2910 : acc (lineSum 7 3800000 1440000) 2910 10 = 176192122032816786 := by decide +kernel

private theorem seven2920 : acc (lineSum 7 3800000 1440000) 2920 10 = 173480822374720473 := by decide +kernel

private theorem seven2930 : acc (lineSum 7 3800000 1440000) 2930 10 = 163660797592877169 := by decide +kernel

private theorem seven2940 : acc (lineSum 7 3800000 1440000) 2940 10 = 151847484089009719 := by decide +kernel

private theorem seven2950 : acc (lineSum 7 3800000 1440000) 2950 10 = 166687847993980861 := by decide +kernel

private theorem seven2960 : acc (lineSum 7 3800000 1440000) 2960 10 = 329724039065479803 := by decide +kernel

private theorem seven2970 : acc (lineSum 7 3800000 1440000) 2970 10 = 507822442187188907 := by decide +kernel

private theorem seven2980 : acc (lineSum 7 3800000 1440000) 2980 10 = 666298025516778606 := by decide +kernel

private theorem seven2990 : acc (lineSum 7 3800000 1440000) 2990 10 = 800792826955391620 := by decide +kernel

private theorem seven3000 : acc (lineSum 7 3800000 1440000) 3000 10 = 906680149296945778 := by decide +kernel

private theorem seven3010 : acc (lineSum 7 3800000 1440000) 3010 10 = 979018615613636967 := by decide +kernel

private theorem seven3020 : acc (lineSum 7 3800000 1440000) 3020 10 = 1012539195927020791 := by decide +kernel

private theorem seven3030 : acc (lineSum 7 3800000 1440000) 3030 10 = 1010634584849114695 := by decide +kernel

private theorem seven3040 : acc (lineSum 7 3800000 1440000) 3040 10 = 1035338805491145156 := by decide +kernel

private theorem seven3050 : acc (lineSum 7 3800000 1440000) 3050 10 = 1122521445670035946 := by decide +kernel

private theorem seven3060 : acc (lineSum 7 3800000 1440000) 3060 10 = 1289037003162439899 := by decide +kernel

private theorem seven3070 : acc (lineSum 7 3800000 1440000) 3070 10 = 1542775633448687633 := by decide +kernel

private theorem seven3080 : acc (lineSum 7 3800000 1440000) 3080 10 = 1899363811626302452 := by decide +kernel

private theorem seven3090 : acc (lineSum 7 3800000 1440000) 3090 10 = 2391979660781269405 := by decide +kernel

private theorem seven3100 : acc (lineSum 7 3800000 1440000) 3100 10 = 3028818955181895032 := by decide +kernel

private theorem seven3110 : acc (lineSum 7 3800000 1440000) 3110 10 = 3823242050158485894 := by decide +kernel

private theorem seven3120 : acc (lineSum 7 3800000 1440000) 3120 10 = 4796675849516677344 := by decide +kernel

private theorem seven3130 : acc (lineSum 7 3800000 1440000) 3130 10 = 5960746001982723311 := by decide +kernel

private theorem seven3140 : acc (lineSum 7 3800000 1440000) 3140 10 = 5359964914235846229 := by decide +kernel

private theorem seven3150 : acc (lineSum 7 3800000 1440000) 3150 10 = 3916652653630000234 := by decide +kernel

private theorem seven3160 : acc (lineSum 7 3800000 1440000) 3160 10 = 2794311586240468529 := by decide +kernel

private theorem seven3170 : acc (lineSum 7 3800000 1440000) 3170 10 = 1957393788077215290 := by decide +kernel

private theorem seven3180 : acc (lineSum 7 3800000 1440000) 3180 10 = 1393371072815824395 := by decide +kernel

private theorem seven3190 : acc (lineSum 7 3800000 1440000) 3190 10 = 1047033382187888180 := by decide +kernel

private theorem seven3200 : acc (lineSum 7 3800000 1440000) 3200 10 = 891460363192115365 := by decide +kernel

private theorem seven3210 : acc (lineSum 7 3800000 1440000) 3210 10 = 833003624498249813 := by decide +kernel

private theorem seven3220 : acc (lineSum 7 3800000 1440000) 3220 10 = 659554028825244815 := by decide +kernel

private theorem seven3230 : acc (lineSum 7 3800000 1440000) 3230 10 = 340918858056194209 := by decide +kernel

private theorem seven3240 : acc (lineSum 7 3800000 1440000) 3240 10 = 76265551759271090 := by decide +kernel

private theorem seven3250 : acc (lineSum 7 3800000 1440000) 3250 10 = 63064211217037786 := by decide +kernel

private theorem seven3260 : acc (lineSum 7 3800000 1440000) 3260 10 = 40068892642560366 := by decide +kernel

private theorem seven3270 : acc (lineSum 7 3800000 1440000) 3270 10 = 3851624069578134 := by decide +kernel

private theorem seven3280 : acc (lineSum 7 3800000 1440000) 3280 10 = 0 := by decide +kernel

private theorem seven3290 : acc (lineSum 7 3800000 1440000) 3290 10 = 0 := by decide +kernel

private theorem seven3300 : acc (lineSum 7 3800000 1440000) 3300 60 = 0 := by decide +kernel

private theorem seven3360 : acc (lineSum 7 3800000 1440000) 3360 60 = 0 := by decide +kernel

theorem seven : acc (lineSum 7 3800000 1440000) 2400 1020 = 54110359078181477834 :=
  (combine (m:=380) (combine (m:=140) (combine (m:=70) (combine (m:=130) (combine (m:=200) seven2400
    (combine (m:=100) seven2500
    seven2600))
    (combine (m:=20) (combine (m:=10) seven2700
    seven2800)
    (combine (m:=10) seven2810
    seven2820)))
    (combine (m:=40) (combine (m:=20) seven2830
    (combine (m:=10) seven2840
    seven2850))
    (combine (m:=20) (combine (m:=10) seven2860
    seven2870)
    (combine (m:=10) seven2880
    seven2890))))
    (combine (m:=70) (combine (m:=40) (combine (m:=20) seven2900
    (combine (m:=10) seven2910
    seven2920))
    (combine (m:=20) (combine (m:=10) seven2930
    seven2940)
    (combine (m:=10) seven2950
    seven2960)))
    (combine (m:=40) (combine (m:=20) seven2970
    (combine (m:=10) seven2980
    seven2990))
    (combine (m:=20) (combine (m:=10) seven3000
    seven3010)
    (combine (m:=10) seven3020
    seven3030)))))
    (combine (m:=240) (combine (m:=70) (combine (m:=40) (combine (m:=20) seven3040
    (combine (m:=10) seven3050
    seven3060))
    (combine (m:=20) (combine (m:=10) seven3070
    seven3080)
    (combine (m:=10) seven3090
    seven3100)))
    (combine (m:=40) (combine (m:=20) seven3110
    (combine (m:=10) seven3120
    seven3130))
    (combine (m:=20) (combine (m:=10) seven3140
    seven3150)
    (combine (m:=10) seven3160
    seven3170))))
    (combine (m:=170) (combine (m:=40) (combine (m:=20) seven3180
    (combine (m:=10) seven3190
    seven3200))
    (combine (m:=20) (combine (m:=10) seven3210
    seven3220)
    (combine (m:=10) seven3230
    seven3240)))
    (combine (m:=140) (combine (m:=20) seven3250
    (combine (m:=10) seven3260
    seven3270))
    (combine (m:=120) (combine (m:=10) seven3280
    seven3290)
    (combine (m:=60) seven3300
    seven3360))))))

end LatticeBound
