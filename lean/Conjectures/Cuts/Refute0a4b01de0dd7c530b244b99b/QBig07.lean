import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests

/-
SPDX-License-Identifier: Apache-2.0
Long cubic progressions, part 8.
-/
namespace Neighbours.Check

lemma big11_1 : RangeOK 1874161 12288 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big11_2 : RangeOK 1874161 24576 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big11_3 : RangeOK 1874161 36864 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big11_4 : RangeOK 1874161 49152 4352 :=
  wide_ok (n:=34) (by decide +kernel)

lemma big12_0 : RangeOK 2825761 0 24576 :=
  wide_ok (n:=192) (by decide +kernel)

lemma big12_1 : RangeOK 2825761 24576 19328 :=
  wide_ok (n:=151) (by decide +kernel)

lemma big13_0 : RangeOK 3418801 0 24576 :=
  wide_ok (n:=192) (by decide +kernel)

lemma big13_1 : RangeOK 3418801 24576 15488 :=
  wide_ok (n:=121) (by decide +kernel)

lemma big14_0 : RangeOK 4879681 0 24576 :=
  wide_ok (n:=192) (by decide +kernel)

lemma big14_1 : RangeOK 4879681 24576 9216 :=
  wide_ok (n:=72) (by decide +kernel)

lemma big15_0 : RangeOK 5764801 0 24576 :=
  wide_ok (n:=192) (by decide +kernel)

lemma big15_1 : RangeOK 5764801 24576 6656 :=
  wide_ok (n:=52) (by decide +kernel)

lemma big16_0 : RangeOK 7890481 0 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big16_1 : RangeOK 7890481 12288 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big16_2 : RangeOK 7890481 24576 2304 :=
  wide_ok (n:=18) (by decide +kernel)

lemma big17_0 : RangeOK 9150625 0 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big17_1 : RangeOK 9150625 12288 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big17_2 : RangeOK 9150625 24576 384 :=
  wide_ok (n:=3) (by decide +kernel)

lemma big18_0 : RangeOK 12117361 0 21888 :=
  wide_ok (n:=171) (by decide +kernel)

lemma big19_0 : RangeOK 13845841 0 20480 :=
  wide_ok (n:=160) (by decide +kernel)

lemma big20_0 : RangeOK 17850625 0 18176 :=
  wide_ok (n:=142) (by decide +kernel)

lemma big21_0 : RangeOK 20151121 0 17152 :=
  wide_ok (n:=134) (by decide +kernel)

lemma big22_0 : RangeOK 25411681 0 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big22_1 : RangeOK 25411681 12288 3072 :=
  wide_ok (n:=24) (by decide +kernel)

lemma big23_0 : RangeOK 28398241 0 12288 :=
  wide_ok (n:=96) (by decide +kernel)

lemma big23_1 : RangeOK 28398241 12288 2176 :=
  wide_ok (n:=17) (by decide +kernel)

lemma big24_0 : RangeOK 35153041 0 13056 :=
  wide_ok (n:=102) (by decide +kernel)

lemma big25_0 : RangeOK 38950081 0 12544 :=
  wide_ok (n:=98) (by decide +kernel)

lemma big26_0 : RangeOK 47458321 0 11392 :=
  wide_ok (n:=89) (by decide +kernel)

lemma big27_0 : RangeOK 52200625 0 10880 :=
  wide_ok (n:=85) (by decide +kernel)

lemma big28_0 : RangeOK 62742241 0 9984 :=
  wide_ok (n:=78) (by decide +kernel)

lemma big29_0 : RangeOK 68574961 0 9472 :=
  wide_ok (n:=74) (by decide +kernel)

lemma big30_0 : RangeOK 81450625 0 8832 :=
  wide_ok (n:=69) (by decide +kernel)

lemma big31_0 : RangeOK 88529281 0 8448 :=
  wide_ok (n:=66) (by decide +kernel)

lemma big32_0 : RangeOK 104060401 0 7808 :=
  wide_ok (n:=61) (by decide +kernel)

lemma big33_0 : RangeOK 112550881 0 7552 :=
  wide_ok (n:=59) (by decide +kernel)

lemma big34_0 : RangeOK 131079601 0 7040 :=
  wide_ok (n:=55) (by decide +kernel)

lemma big35_0 : RangeOK 141158161 0 6784 :=
  wide_ok (n:=53) (by decide +kernel)

lemma big36_0 : RangeOK 163047361 0 6272 :=
  wide_ok (n:=49) (by decide +kernel)

lemma big37_0 : RangeOK 174900625 0 6144 :=
  wide_ok (n:=48) (by decide +kernel)

lemma big38_0 : RangeOK 200533921 0 5760 :=
  wide_ok (n:=45) (by decide +kernel)

lemma big39_0 : RangeOK 214358881 0 5504 :=
  wide_ok (n:=43) (by decide +kernel)

lemma big40_0 : RangeOK 244140625 0 5248 :=
  wide_ok (n:=41) (by decide +kernel)

lemma big41_0 : RangeOK 260144641 0 4992 :=
  wide_ok (n:=39) (by decide +kernel)

lemma big42_0 : RangeOK 294499921 0 4736 :=
  wide_ok (n:=37) (by decide +kernel)

lemma big43_0 : RangeOK 312900721 0 4608 :=
  wide_ok (n:=36) (by decide +kernel)

lemma big44_0 : RangeOK 352275361 0 4352 :=
  wide_ok (n:=34) (by decide +kernel)

lemma big45_0 : RangeOK 373301041 0 4224 :=
  wide_ok (n:=33) (by decide +kernel)

lemma big46_0 : RangeOK 418161601 0 3968 :=
  wide_ok (n:=31) (by decide +kernel)

lemma big47_0 : RangeOK 442050625 0 3968 :=
  wide_ok (n:=31) (by decide +kernel)

lemma big48_0 : RangeOK 492884401 0 3712 :=
  wide_ok (n:=29) (by decide +kernel)

lemma big49_0 : RangeOK 519885601 0 3584 :=
  wide_ok (n:=28) (by decide +kernel)

lemma big50_0 : RangeOK 577200625 0 3456 :=
  wide_ok (n:=27) (by decide +kernel)

lemma big51_0 : RangeOK 607573201 0 3328 :=
  wide_ok (n:=26) (by decide +kernel)

lemma big52_0 : RangeOK 671898241 0 3200 :=
  wide_ok (n:=25) (by decide +kernel)

lemma big53_0 : RangeOK 705911761 0 3200 :=
  wide_ok (n:=25) (by decide +kernel)

lemma big54_0 : RangeOK 777796321 0 2944 :=
  wide_ok (n:=23) (by decide +kernel)

lemma big55_0 : RangeOK 815730721 0 2944 :=
  wide_ok (n:=23) (by decide +kernel)

lemma big56_0 : RangeOK 895745041 0 2816 :=
  wide_ok (n:=22) (by decide +kernel)

lemma big57_0 : RangeOK 937890625 0 2816 :=
  wide_ok (n:=22) (by decide +kernel)

lemma big58_0 : RangeOK 1026625681 0 2688 :=
  wide_ok (n:=21) (by decide +kernel)

lemma big59_0 : RangeOK 1073283121 0 2560 :=
  wide_ok (n:=20) (by decide +kernel)

lemma big60_0 : RangeOK 1171350625 0 2432 :=
  wide_ok (n:=19) (by decide +kernel)

lemma big61_0 : RangeOK 1222830961 0 2432 :=
  wide_ok (n:=19) (by decide +kernel)

lemma big62_0 : RangeOK 1330863361 0 2304 :=
  wide_ok (n:=18) (by decide +kernel)

lemma big63_0 : RangeOK 1387488001 0 2304 :=
  wide_ok (n:=18) (by decide +kernel)

lemma big64_0 : RangeOK 1506138481 0 2176 :=
  wide_ok (n:=17) (by decide +kernel)

lemma big65_0 : RangeOK 1568239201 0 2176 :=
  wide_ok (n:=17) (by decide +kernel)

lemma big66_0 : RangeOK 1698181681 0 2048 :=
  wide_ok (n:=16) (by decide +kernel)

lemma big67_0 : RangeOK 1766100625 0 2048 :=
  wide_ok (n:=16) (by decide +kernel)

lemma big68_0 : RangeOK 1908029761 0 1920 :=
  wide_ok (n:=15) (by decide +kernel)

lemma big69_0 : RangeOK 1982119441 0 1920 :=
  wide_ok (n:=15) (by decide +kernel)

lemma big70_0 : RangeOK 2136750625 0 1920 :=
  wide_ok (n:=15) (by decide +kernel)

lemma big71_0 : RangeOK 2217373921 0 1792 :=
  wide_ok (n:=14) (by decide +kernel)

lemma big72_0 : RangeOK 2385443281 0 1792 :=
  wide_ok (n:=14) (by decide +kernel)

lemma big73_0 : RangeOK 2472973441 0 1792 :=
  wide_ok (n:=14) (by decide +kernel)

lemma big74_0 : RangeOK 2655237841 0 1664 :=
  wide_ok (n:=13) (by decide +kernel)

lemma big75_0 : RangeOK 2750058481 0 1664 :=
  wide_ok (n:=13) (by decide +kernel)

lemma big76_0 : RangeOK 2947295521 0 1664 :=
  wide_ok (n:=13) (by decide +kernel)

lemma big77_0 : RangeOK 3049800625 0 1536 :=
  wide_ok (n:=12) (by decide +kernel)

lemma big78_0 : RangeOK 3262808641 0 1536 :=
  wide_ok (n:=12) (by decide +kernel)

lemma big79_0 : RangeOK 3373402561 0 1536 :=
  wide_ok (n:=12) (by decide +kernel)

lemma big80_0 : RangeOK 3603000625 0 1536 :=
  wide_ok (n:=12) (by decide +kernel)

lemma big81_0 : RangeOK 3722098081 0 1408 :=
  wide_ok (n:=11) (by decide +kernel)

lemma big82_0 : RangeOK 3969126001 0 1408 :=
  wide_ok (n:=11) (by decide +kernel)

lemma big83_0 : RangeOK 4097152081 0 1408 :=
  wide_ok (n:=11) (by decide +kernel)

lemma big84_0 : RangeOK 4362470401 0 1408 :=
  wide_ok (n:=11) (by decide +kernel)

lemma big85_0 : RangeOK 4499860561 0 1280 :=
  wide_ok (n:=10) (by decide +kernel)

lemma big86_0 : RangeOK 4784350561 0 1280 :=
  wide_ok (n:=10) (by decide +kernel)

lemma big87_0 : RangeOK 4931550625 0 1280 :=
  wide_ok (n:=10) (by decide +kernel)

lemma big88_0 : RangeOK 5236114321 0 1280 :=
  wide_ok (n:=10) (by decide +kernel)

lemma big89_0 : RangeOK 5393580481 0 1280 :=
  wide_ok (n:=10) (by decide +kernel)

lemma big90_0 : RangeOK 5719140625 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big91_0 : RangeOK 5887339441 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big92_0 : RangeOK 6234839521 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big93_0 : RangeOK 6414247921 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big94_0 : RangeOK 6784652161 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big95_0 : RangeOK 6975757441 0 1152 :=
  wide_ok (n:=9) (by decide +kernel)

lemma big96_0 : RangeOK 3125 0 24576 :=
  wide_ok (n:=192) (by decide +kernel)

lemma big96_1 : RangeOK 3125 24576 24576 :=
  wide_ok (n:=192) (by decide +kernel)

end Neighbours.Check
