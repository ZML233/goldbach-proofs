import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMTest01.
-/
namespace Neighbours.Sieve

lemma MidD5P7 : Span midTest 320 1 1 0 1856 :=
  passage64_ok (n:=29) (by decide) (by decide +kernel)

lemma MidD5P9 : Span midTest 625 1 1 0 1344 :=
  passage64_ok (n:=21) (by decide) (by decide +kernel)

lemma MidD5P11 : Span midTest 1080 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD5P13 : Span midTest 1715 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD5P15 : Span midTest 2560 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD5P17 : Span midTest 3645 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD5P19 : Rows midTest 5 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=463) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P20 : Rows midTest 5 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=401) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P21 : Rows midTest 5 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=352) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P22 : Rows midTest 5 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=312) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P23 : Rows midTest 5 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=279) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P24 : Rows midTest 5 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=252) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P25 : Rows midTest 5 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=228) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P26 : Rows midTest 5 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=191) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P27 : Rows midTest 5 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=163) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P28 : Rows midTest 5 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=142) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P29 : Rows midTest 5 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=124) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P30 : Rows midTest 5 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=110) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P31 : Rows midTest 5 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=98) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P32 : Rows midTest 5 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P33 : Rows midTest 5 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=80) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P34 : Rows midTest 5 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=70) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P35 : Rows midTest 5 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=62) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P36 : Rows midTest 5 1073741824 1 1 41 45 :=
  filtered_ok (nt:=4) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P37 : Rows midTest 5 1073741824 1 1 45 49 :=
  filtered_ok (nt:=4) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P38 : Rows midTest 5 1073741824 1 1 49 53 :=
  filtered_ok (nt:=4) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P39 : Rows midTest 5 1073741824 1 1 53 58 :=
  filtered_ok (nt:=5) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P40 : Rows midTest 5 1073741824 1 1 58 63 :=
  filtered_ok (nt:=5) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P41 : Rows midTest 5 1073741824 1 1 63 67 :=
  filtered_ok (nt:=4) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P42 : Rows midTest 5 1073741824 1 1 67 72 :=
  filtered_ok (nt:=5) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P43 : Rows midTest 5 1073741824 1 1 72 79 :=
  filtered_ok (nt:=7) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P44 : Rows midTest 5 1073741824 1 1 79 85 :=
  filtered_ok (nt:=6) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P45 : Rows midTest 5 1073741824 1 1 85 91 :=
  filtered_ok (nt:=6) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P46 : Rows midTest 5 1073741824 1 1 91 99 :=
  filtered_ok (nt:=8) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P47 : Rows midTest 5 1073741824 1 1 99 109 :=
  filtered_ok (nt:=10) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P48 : Rows midTest 5 1073741824 1 1 109 122 :=
  filtered_ok (nt:=13) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P49 : Rows midTest 5 1073741824 1 1 122 130 :=
  filtered_ok (nt:=8) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P50 : Rows midTest 5 1073741824 1 1 130 139 :=
  filtered_ok (nt:=9) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P51 : Rows midTest 5 1073741824 1 1 139 150 :=
  filtered_ok (nt:=11) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P52 : Rows midTest 5 1073741824 1 1 150 164 :=
  filtered_ok (nt:=14) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P53 : Rows midTest 5 1073741824 1 1 164 182 :=
  filtered_ok (nt:=18) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD5P54 : Rows midTest 5 1073741824 1 1 182 205 :=
  plain_ok (nt:=23) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD5P55 : Rows midTest 5 1073741824 1 1 205 238 :=
  plain_ok (nt:=33) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD5P56 : Rows midTest 5 1073741824 1 1 238 288 :=
  plain_ok (nt:=50) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD5P57 : Rows midTest 5 1073741824 1 1 288 378 :=
  plain_ok (nt:=90) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD5P58 : Rows midTest 5 1073741824 1 1 378 599 :=
  plain_ok (nt:=221) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD6P1 : Span midTest 6 1 1 0 13440 :=
  passage64_ok (n:=210) (by decide) (by decide +kernel)

lemma MidD6P3 : Span midTest 48 1 1 0 4736 :=
  passage64_ok (n:=74) (by decide) (by decide +kernel)

lemma MidD6P5 : Span midTest 162 1 1 0 2624 :=
  passage64_ok (n:=41) (by decide) (by decide +kernel)

lemma MidD6P7 : Span midTest 384 1 1 0 1728 :=
  passage64_ok (n:=27) (by decide) (by decide +kernel)

lemma MidD6P9 : Span midTest 750 1 1 0 1216 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma MidD6P11 : Span midTest 1296 1 1 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma MidD6P13 : Span midTest 2058 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD6P15 : Span midTest 3072 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD6P17 : Rows midTest 6 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=495) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P18 : Rows midTest 6 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=423) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P19 : Rows midTest 6 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=366) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P20 : Rows midTest 6 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=321) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P21 : Rows midTest 6 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=285) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P22 : Rows midTest 6 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=255) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P23 : Rows midTest 6 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=230) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P24 : Rows midTest 6 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=209) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P25 : Rows midTest 6 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=175) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P26 : Rows midTest 6 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=149) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P27 : Rows midTest 6 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=129) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P28 : Rows midTest 6 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=113) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P29 : Rows midTest 6 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=100) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P30 : Rows midTest 6 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=90) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P31 : Rows midTest 6 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=81) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P32 : Rows midTest 6 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=73) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P33 : Rows midTest 6 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=64) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P34 : Rows midTest 6 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P35 : Rows midTest 6 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=50) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P36 : Rows midTest 6 1073741824 1 1 44 48 :=
  filtered_ok (nt:=4) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P37 : Rows midTest 6 1073741824 1 1 48 51 :=
  filtered_ok (nt:=3) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P38 : Rows midTest 6 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P39 : Rows midTest 6 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P40 : Rows midTest 6 1073741824 1 1 59 63 :=
  filtered_ok (nt:=4) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P41 : Rows midTest 6 1073741824 1 1 63 68 :=
  filtered_ok (nt:=5) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P42 : Rows midTest 6 1073741824 1 1 68 75 :=
  filtered_ok (nt:=7) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P43 : Rows midTest 6 1073741824 1 1 75 80 :=
  filtered_ok (nt:=5) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P44 : Rows midTest 6 1073741824 1 1 80 86 :=
  filtered_ok (nt:=6) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P45 : Rows midTest 6 1073741824 1 1 86 93 :=
  filtered_ok (nt:=7) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P46 : Rows midTest 6 1073741824 1 1 93 102 :=
  filtered_ok (nt:=9) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P47 : Rows midTest 6 1073741824 1 1 102 114 :=
  filtered_ok (nt:=12) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P48 : Rows midTest 6 1073741824 1 1 114 122 :=
  filtered_ok (nt:=8) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P49 : Rows midTest 6 1073741824 1 1 122 131 :=
  filtered_ok (nt:=9) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P50 : Rows midTest 6 1073741824 1 1 131 141 :=
  filtered_ok (nt:=10) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P51 : Rows midTest 6 1073741824 1 1 141 154 :=
  filtered_ok (nt:=13) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P52 : Rows midTest 6 1073741824 1 1 154 171 :=
  filtered_ok (nt:=17) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD6P53 : Rows midTest 6 1073741824 1 1 171 193 :=
  plain_ok (nt:=22) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD6P54 : Rows midTest 6 1073741824 1 1 193 224 :=
  plain_ok (nt:=31) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD6P55 : Rows midTest 6 1073741824 1 1 224 271 :=
  plain_ok (nt:=47) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD6P56 : Rows midTest 6 1073741824 1 1 271 356 :=
  plain_ok (nt:=85) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD6P57 : Rows midTest 6 1073741824 1 1 356 564 :=
  plain_ok (nt:=208) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD7P1 : Span midTest 7 1 1 0 12416 :=
  passage64_ok (n:=194) (by decide) (by decide +kernel)

lemma MidD7P3 : Span midTest 56 1 1 0 4416 :=
  passage64_ok (n:=69) (by decide) (by decide +kernel)

lemma MidD7P5 : Span midTest 189 1 1 0 2432 :=
  passage64_ok (n:=38) (by decide) (by decide +kernel)

lemma MidD7P7 : Span midTest 448 1 1 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma MidD7P9 : Span midTest 875 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD7P11 : Span midTest 1512 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD7P13 : Span midTest 2401 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD7P15 : Span midTest 3584 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD7P17 : Rows midTest 7 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=458) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P18 : Rows midTest 7 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=391) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P19 : Rows midTest 7 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=339) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P20 : Rows midTest 7 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=297) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P21 : Rows midTest 7 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=264) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P22 : Rows midTest 7 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=236) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P23 : Rows midTest 7 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=213) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P24 : Rows midTest 7 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=193) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P25 : Rows midTest 7 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=162) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P26 : Rows midTest 7 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=138) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P27 : Rows midTest 7 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=120) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P28 : Rows midTest 7 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=105) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P29 : Rows midTest 7 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=93) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P30 : Rows midTest 7 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=83) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P31 : Rows midTest 7 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=75) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P32 : Rows midTest 7 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=68) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P33 : Rows midTest 7 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=59) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P34 : Rows midTest 7 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P35 : Rows midTest 7 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P36 : Rows midTest 7 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P37 : Rows midTest 7 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P38 : Rows midTest 7 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P39 : Rows midTest 7 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P40 : Rows midTest 7 1073741824 1 1 59 63 :=
  filtered_ok (nt:=4) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P41 : Rows midTest 7 1073741824 1 1 63 69 :=
  filtered_ok (nt:=6) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P42 : Rows midTest 7 1073741824 1 1 69 73 :=
  filtered_ok (nt:=4) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P43 : Rows midTest 7 1073741824 1 1 73 78 :=
  filtered_ok (nt:=5) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P44 : Rows midTest 7 1073741824 1 1 78 85 :=
  filtered_ok (nt:=7) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P45 : Rows midTest 7 1073741824 1 1 85 93 :=
  filtered_ok (nt:=8) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P46 : Rows midTest 7 1073741824 1 1 93 103 :=
  filtered_ok (nt:=10) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P47 : Rows midTest 7 1073741824 1 1 103 116 :=
  filtered_ok (nt:=13) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P48 : Rows midTest 7 1073741824 1 1 116 124 :=
  filtered_ok (nt:=8) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P49 : Rows midTest 7 1073741824 1 1 124 134 :=
  filtered_ok (nt:=10) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P50 : Rows midTest 7 1073741824 1 1 134 147 :=
  filtered_ok (nt:=13) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P51 : Rows midTest 7 1073741824 1 1 147 163 :=
  filtered_ok (nt:=16) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD7P52 : Rows midTest 7 1073741824 1 1 163 184 :=
  plain_ok (nt:=21) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD7P53 : Rows midTest 7 1073741824 1 1 184 213 :=
  plain_ok (nt:=29) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD7P54 : Rows midTest 7 1073741824 1 1 213 258 :=
  plain_ok (nt:=45) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD7P55 : Rows midTest 7 1073741824 1 1 258 338 :=
  plain_ok (nt:=80) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD7P56 : Rows midTest 7 1073741824 1 1 338 536 :=
  plain_ok (nt:=198) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD10P1 : Span midTest 10 1 1 0 10368 :=
  passage64_ok (n:=162) (by decide) (by decide +kernel)

lemma MidD10P3 : Span midTest 80 1 1 0 3712 :=
  passage64_ok (n:=58) (by decide) (by decide +kernel)

lemma MidD10P5 : Span midTest 270 1 1 0 2048 :=
  passage64_ok (n:=32) (by decide) (by decide +kernel)

lemma MidD10P7 : Span midTest 640 1 1 0 1344 :=
  passage64_ok (n:=21) (by decide) (by decide +kernel)

lemma MidD10P9 : Span midTest 1250 1 1 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma MidD10P11 : Span midTest 2160 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD10P13 : Span midTest 3430 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD10P15 : Rows midTest 10 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=457) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P16 : Rows midTest 10 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=383) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P17 : Rows midTest 10 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=327) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P18 : Rows midTest 10 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=284) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P19 : Rows midTest 10 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=249) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P20 : Rows midTest 10 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=221) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P21 : Rows midTest 10 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=197) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P22 : Rows midTest 10 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=178) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P23 : Rows midTest 10 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=161) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P24 : Rows midTest 10 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=135) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P25 : Rows midTest 10 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=115) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P26 : Rows midTest 10 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=100) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P27 : Rows midTest 10 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=88) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P28 : Rows midTest 10 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=78) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P29 : Rows midTest 10 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P30 : Rows midTest 10 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P31 : Rows midTest 10 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P32 : Rows midTest 10 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P33 : Rows midTest 10 1073741824 1 1 39 42 :=
  filtered_ok (nt:=3) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P34 : Rows midTest 10 1073741824 1 1 42 45 :=
  filtered_ok (nt:=3) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P35 : Rows midTest 10 1073741824 1 1 45 49 :=
  filtered_ok (nt:=4) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P36 : Rows midTest 10 1073741824 1 1 49 52 :=
  filtered_ok (nt:=3) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P37 : Rows midTest 10 1073741824 1 1 52 56 :=
  filtered_ok (nt:=4) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P38 : Rows midTest 10 1073741824 1 1 56 61 :=
  filtered_ok (nt:=5) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P39 : Rows midTest 10 1073741824 1 1 61 65 :=
  filtered_ok (nt:=4) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P40 : Rows midTest 10 1073741824 1 1 65 70 :=
  filtered_ok (nt:=5) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P41 : Rows midTest 10 1073741824 1 1 70 75 :=
  filtered_ok (nt:=5) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P42 : Rows midTest 10 1073741824 1 1 75 82 :=
  filtered_ok (nt:=7) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P43 : Rows midTest 10 1073741824 1 1 82 91 :=
  filtered_ok (nt:=9) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P44 : Rows midTest 10 1073741824 1 1 91 103 :=
  filtered_ok (nt:=12) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P45 : Rows midTest 10 1073741824 1 1 103 110 :=
  filtered_ok (nt:=7) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P46 : Rows midTest 10 1073741824 1 1 110 119 :=
  filtered_ok (nt:=9) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P47 : Rows midTest 10 1073741824 1 1 119 130 :=
  filtered_ok (nt:=11) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P48 : Rows midTest 10 1073741824 1 1 130 144 :=
  filtered_ok (nt:=14) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD10P49 : Rows midTest 10 1073741824 1 1 144 163 :=
  plain_ok (nt:=19) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD10P50 : Rows midTest 10 1073741824 1 1 163 189 :=
  plain_ok (nt:=26) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD10P51 : Rows midTest 10 1073741824 1 1 189 229 :=
  plain_ok (nt:=40) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD10P52 : Rows midTest 10 1073741824 1 1 229 300 :=
  plain_ok (nt:=71) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD10P53 : Rows midTest 10 1073741824 1 1 300 476 :=
  plain_ok (nt:=176) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD11P1 : Span midTest 11 1 1 0 9920 :=
  passage64_ok (n:=155) (by decide) (by decide +kernel)

lemma MidD11P3 : Span midTest 88 1 1 0 3520 :=
  passage64_ok (n:=55) (by decide) (by decide +kernel)

lemma MidD11P5 : Span midTest 297 1 1 0 1920 :=
  passage64_ok (n:=30) (by decide) (by decide +kernel)

lemma MidD11P7 : Span midTest 704 1 1 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma MidD11P9 : Span midTest 1375 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD11P11 : Span midTest 2376 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD11P13 : Span midTest 3773 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD11P15 : Rows midTest 11 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=436) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P16 : Rows midTest 11 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=365) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P17 : Rows midTest 11 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=312) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P18 : Rows midTest 11 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=270) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P19 : Rows midTest 11 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=237) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P20 : Rows midTest 11 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=210) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P21 : Rows midTest 11 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=188) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P22 : Rows midTest 11 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=170) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P23 : Rows midTest 11 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=154) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P24 : Rows midTest 11 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=129) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P25 : Rows midTest 11 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=110) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P26 : Rows midTest 11 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=95) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P27 : Rows midTest 11 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=84) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P28 : Rows midTest 11 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P29 : Rows midTest 11 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P30 : Rows midTest 11 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P31 : Rows midTest 11 1073741824 1 1 34 37 :=
  filtered_ok (nt:=3) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P32 : Rows midTest 11 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P33 : Rows midTest 11 1073741824 1 1 40 43 :=
  filtered_ok (nt:=3) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P34 : Rows midTest 11 1073741824 1 1 43 46 :=
  filtered_ok (nt:=3) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P35 : Rows midTest 11 1073741824 1 1 46 49 :=
  filtered_ok (nt:=3) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P36 : Rows midTest 11 1073741824 1 1 49 53 :=
  filtered_ok (nt:=4) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P37 : Rows midTest 11 1073741824 1 1 53 57 :=
  filtered_ok (nt:=4) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P38 : Rows midTest 11 1073741824 1 1 57 63 :=
  filtered_ok (nt:=6) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P39 : Rows midTest 11 1073741824 1 1 63 68 :=
  filtered_ok (nt:=5) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P40 : Rows midTest 11 1073741824 1 1 68 73 :=
  filtered_ok (nt:=5) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P41 : Rows midTest 11 1073741824 1 1 73 80 :=
  filtered_ok (nt:=7) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P42 : Rows midTest 11 1073741824 1 1 80 88 :=
  filtered_ok (nt:=8) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P43 : Rows midTest 11 1073741824 1 1 88 100 :=
  filtered_ok (nt:=12) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P44 : Rows midTest 11 1073741824 1 1 100 107 :=
  filtered_ok (nt:=7) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P45 : Rows midTest 11 1073741824 1 1 107 116 :=
  filtered_ok (nt:=9) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P46 : Rows midTest 11 1073741824 1 1 116 126 :=
  filtered_ok (nt:=10) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P47 : Rows midTest 11 1073741824 1 1 126 140 :=
  filtered_ok (nt:=14) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD11P48 : Rows midTest 11 1073741824 1 1 140 158 :=
  plain_ok (nt:=18) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD11P49 : Rows midTest 11 1073741824 1 1 158 183 :=
  plain_ok (nt:=25) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD11P50 : Rows midTest 11 1073741824 1 1 183 222 :=
  plain_ok (nt:=39) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD11P51 : Rows midTest 11 1073741824 1 1 222 291 :=
  plain_ok (nt:=69) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD11P52 : Rows midTest 11 1073741824 1 1 291 461 :=
  plain_ok (nt:=170) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD13P1 : Span midTest 13 1 1 0 9088 :=
  passage64_ok (n:=142) (by decide) (by decide +kernel)

lemma MidD13P3 : Span midTest 104 1 1 0 3264 :=
  passage64_ok (n:=51) (by decide) (by decide +kernel)

lemma MidD13P5 : Span midTest 351 1 1 0 1792 :=
  passage64_ok (n:=28) (by decide) (by decide +kernel)

lemma MidD13P7 : Span midTest 832 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD13P9 : Span midTest 1625 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD13P11 : Span midTest 2808 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD13P13 : Rows midTest 13 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=490) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P14 : Rows midTest 13 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=401) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P15 : Rows midTest 13 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=336) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P16 : Rows midTest 13 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=287) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P17 : Rows midTest 13 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=249) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P18 : Rows midTest 13 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=218) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P19 : Rows midTest 13 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=193) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P20 : Rows midTest 13 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=173) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P21 : Rows midTest 13 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=156) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P22 : Rows midTest 13 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=129) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P23 : Rows midTest 13 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=109) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P24 : Rows midTest 13 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=94) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P25 : Rows midTest 13 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=82) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P26 : Rows midTest 13 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P27 : Rows midTest 13 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=64) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P28 : Rows midTest 13 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P29 : Rows midTest 13 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P30 : Rows midTest 13 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P31 : Rows midTest 13 1073741824 1 1 36 38 :=
  filtered_ok (nt:=2) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P32 : Rows midTest 13 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P33 : Rows midTest 13 1073741824 1 1 41 45 :=
  filtered_ok (nt:=4) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P34 : Rows midTest 13 1073741824 1 1 45 48 :=
  filtered_ok (nt:=3) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P35 : Rows midTest 13 1073741824 1 1 48 51 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P36 : Rows midTest 13 1073741824 1 1 51 56 :=
  filtered_ok (nt:=5) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P37 : Rows midTest 13 1073741824 1 1 56 60 :=
  filtered_ok (nt:=4) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P38 : Rows midTest 13 1073741824 1 1 60 64 :=
  filtered_ok (nt:=4) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P39 : Rows midTest 13 1073741824 1 1 64 69 :=
  filtered_ok (nt:=5) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P40 : Rows midTest 13 1073741824 1 1 69 75 :=
  filtered_ok (nt:=6) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P41 : Rows midTest 13 1073741824 1 1 75 84 :=
  filtered_ok (nt:=9) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P42 : Rows midTest 13 1073741824 1 1 84 94 :=
  filtered_ok (nt:=10) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P43 : Rows midTest 13 1073741824 1 1 94 101 :=
  filtered_ok (nt:=7) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P44 : Rows midTest 13 1073741824 1 1 101 109 :=
  filtered_ok (nt:=8) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P45 : Rows midTest 13 1073741824 1 1 109 120 :=
  filtered_ok (nt:=11) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P46 : Rows midTest 13 1073741824 1 1 120 132 :=
  filtered_ok (nt:=12) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD13P47 : Rows midTest 13 1073741824 1 1 132 149 :=
  plain_ok (nt:=17) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD13P48 : Rows midTest 13 1073741824 1 1 149 173 :=
  plain_ok (nt:=24) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD13P49 : Rows midTest 13 1073741824 1 1 173 210 :=
  plain_ok (nt:=37) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD13P50 : Rows midTest 13 1073741824 1 1 210 275 :=
  plain_ok (nt:=65) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD13P51 : Rows midTest 13 1073741824 1 1 275 436 :=
  plain_ok (nt:=161) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD14P1 : Span midTest 14 1 1 0 8768 :=
  passage64_ok (n:=137) (by decide) (by decide +kernel)

lemma MidD14P3 : Span midTest 112 1 1 0 3136 :=
  passage64_ok (n:=49) (by decide) (by decide +kernel)

lemma MidD14P5 : Span midTest 378 1 1 0 1728 :=
  passage64_ok (n:=27) (by decide) (by decide +kernel)

lemma MidD14P7 : Span midTest 896 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD14P9 : Span midTest 1750 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD14P11 : Span midTest 3024 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD14P13 : Rows midTest 14 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=472) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P14 : Rows midTest 14 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=387) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P15 : Rows midTest 14 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=324) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P16 : Rows midTest 14 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=276) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P17 : Rows midTest 14 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=240) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P18 : Rows midTest 14 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=210) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P19 : Rows midTest 14 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=186) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P20 : Rows midTest 14 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=167) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P21 : Rows midTest 14 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=150) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P22 : Rows midTest 14 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=136) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P23 : Rows midTest 14 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=114) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P24 : Rows midTest 14 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P25 : Rows midTest 14 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=84) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P26 : Rows midTest 14 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P27 : Rows midTest 14 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P28 : Rows midTest 14 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=59) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P29 : Rows midTest 14 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P30 : Rows midTest 14 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P31 : Rows midTest 14 1073741824 1 1 35 37 :=
  filtered_ok (nt:=2) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P32 : Rows midTest 14 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P33 : Rows midTest 14 1073741824 1 1 40 44 :=
  filtered_ok (nt:=4) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P34 : Rows midTest 14 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P35 : Rows midTest 14 1073741824 1 1 47 50 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P36 : Rows midTest 14 1073741824 1 1 50 55 :=
  filtered_ok (nt:=5) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P37 : Rows midTest 14 1073741824 1 1 55 58 :=
  filtered_ok (nt:=3) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P38 : Rows midTest 14 1073741824 1 1 58 62 :=
  filtered_ok (nt:=4) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P39 : Rows midTest 14 1073741824 1 1 62 67 :=
  filtered_ok (nt:=5) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P40 : Rows midTest 14 1073741824 1 1 67 74 :=
  filtered_ok (nt:=7) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P41 : Rows midTest 14 1073741824 1 1 74 82 :=
  filtered_ok (nt:=8) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P42 : Rows midTest 14 1073741824 1 1 82 92 :=
  filtered_ok (nt:=10) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P43 : Rows midTest 14 1073741824 1 1 92 99 :=
  filtered_ok (nt:=7) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P44 : Rows midTest 14 1073741824 1 1 99 107 :=
  filtered_ok (nt:=8) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P45 : Rows midTest 14 1073741824 1 1 107 117 :=
  filtered_ok (nt:=10) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P46 : Rows midTest 14 1073741824 1 1 117 129 :=
  filtered_ok (nt:=12) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD14P47 : Rows midTest 14 1073741824 1 1 129 146 :=
  plain_ok (nt:=17) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD14P48 : Rows midTest 14 1073741824 1 1 146 169 :=
  plain_ok (nt:=23) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD14P49 : Rows midTest 14 1073741824 1 1 169 205 :=
  plain_ok (nt:=36) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD14P50 : Rows midTest 14 1073741824 1 1 205 268 :=
  plain_ok (nt:=63) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD14P51 : Rows midTest 14 1073741824 1 1 268 425 :=
  plain_ok (nt:=157) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD15P1 : Span midTest 15 1 1 0 8512 :=
  passage64_ok (n:=133) (by decide) (by decide +kernel)

lemma MidD15P3 : Span midTest 120 1 1 0 3008 :=
  passage64_ok (n:=47) (by decide) (by decide +kernel)

lemma MidD15P5 : Span midTest 405 1 1 0 1664 :=
  passage64_ok (n:=26) (by decide) (by decide +kernel)

lemma MidD15P7 : Span midTest 960 1 1 0 1088 :=
  passage64_ok (n:=17) (by decide) (by decide +kernel)

lemma MidD15P9 : Span midTest 1875 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD15P11 : Span midTest 3240 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD15P13 : Rows midTest 15 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=456) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P14 : Rows midTest 15 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=373) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P15 : Rows midTest 15 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=313) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P16 : Rows midTest 15 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=267) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P17 : Rows midTest 15 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=231) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P18 : Rows midTest 15 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=203) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P19 : Rows midTest 15 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=180) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P20 : Rows midTest 15 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=161) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P21 : Rows midTest 15 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=145) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P22 : Rows midTest 15 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=120) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P23 : Rows midTest 15 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=102) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P24 : Rows midTest 15 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=87) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P25 : Rows midTest 15 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P26 : Rows midTest 15 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=67) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P27 : Rows midTest 15 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P28 : Rows midTest 15 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P29 : Rows midTest 15 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P30 : Rows midTest 15 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P31 : Rows midTest 15 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P32 : Rows midTest 15 1073741824 1 1 39 43 :=
  filtered_ok (nt:=4) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P33 : Rows midTest 15 1073741824 1 1 43 46 :=
  filtered_ok (nt:=3) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P34 : Rows midTest 15 1073741824 1 1 46 49 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P35 : Rows midTest 15 1073741824 1 1 49 53 :=
  filtered_ok (nt:=4) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P36 : Rows midTest 15 1073741824 1 1 53 57 :=
  filtered_ok (nt:=4) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P37 : Rows midTest 15 1073741824 1 1 57 61 :=
  filtered_ok (nt:=4) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P38 : Rows midTest 15 1073741824 1 1 61 66 :=
  filtered_ok (nt:=5) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P39 : Rows midTest 15 1073741824 1 1 66 72 :=
  filtered_ok (nt:=6) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P40 : Rows midTest 15 1073741824 1 1 72 80 :=
  filtered_ok (nt:=8) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P41 : Rows midTest 15 1073741824 1 1 80 90 :=
  filtered_ok (nt:=10) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P42 : Rows midTest 15 1073741824 1 1 90 96 :=
  filtered_ok (nt:=6) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P43 : Rows midTest 15 1073741824 1 1 96 104 :=
  filtered_ok (nt:=8) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P44 : Rows midTest 15 1073741824 1 1 104 114 :=
  filtered_ok (nt:=10) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P45 : Rows midTest 15 1073741824 1 1 114 126 :=
  filtered_ok (nt:=12) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD15P46 : Rows midTest 15 1073741824 1 1 126 143 :=
  plain_ok (nt:=17) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD15P47 : Rows midTest 15 1073741824 1 1 143 165 :=
  plain_ok (nt:=22) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD15P48 : Rows midTest 15 1073741824 1 1 165 200 :=
  plain_ok (nt:=35) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD15P49 : Rows midTest 15 1073741824 1 1 200 262 :=
  plain_ok (nt:=62) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD15P50 : Rows midTest 15 1073741824 1 1 262 416 :=
  plain_ok (nt:=154) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD21P1 : Span midTest 21 1 1 0 7168 :=
  passage64_ok (n:=112) (by decide) (by decide +kernel)

end Neighbours.Sieve
