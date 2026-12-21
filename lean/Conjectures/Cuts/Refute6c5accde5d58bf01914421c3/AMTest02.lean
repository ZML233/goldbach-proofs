import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMTest02.
-/
namespace Neighbours.Sieve

lemma MidD21P3 : Span midTest 168 1 1 0 2560 :=
  passage64_ok (n:=40) (by decide) (by decide +kernel)

lemma MidD21P5 : Span midTest 567 1 1 0 1408 :=
  passage64_ok (n:=22) (by decide) (by decide +kernel)

lemma MidD21P7 : Span midTest 1344 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD21P9 : Span midTest 2625 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD21P11 : Rows midTest 21 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=486) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P12 : Rows midTest 21 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=386) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P13 : Rows midTest 21 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=316) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P14 : Rows midTest 21 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=264) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P15 : Rows midTest 21 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=226) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P16 : Rows midTest 21 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=195) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P17 : Rows midTest 21 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=172) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P18 : Rows midTest 21 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=152) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P19 : Rows midTest 21 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=136) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P20 : Rows midTest 21 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=123) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P21 : Rows midTest 21 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=111) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P22 : Rows midTest 21 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=93) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P23 : Rows midTest 21 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P24 : Rows midTest 21 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P25 : Rows midTest 21 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P26 : Rows midTest 21 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P27 : Rows midTest 21 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P28 : Rows midTest 21 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P29 : Rows midTest 21 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P30 : Rows midTest 21 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P31 : Rows midTest 21 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P32 : Rows midTest 21 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P33 : Rows midTest 21 1073741824 1 1 44 48 :=
  filtered_ok (nt:=4) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P34 : Rows midTest 21 1073741824 1 1 48 51 :=
  filtered_ok (nt:=3) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P35 : Rows midTest 21 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P36 : Rows midTest 21 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P37 : Rows midTest 21 1073741824 1 1 59 64 :=
  filtered_ok (nt:=5) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P38 : Rows midTest 21 1073741824 1 1 64 71 :=
  filtered_ok (nt:=7) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P39 : Rows midTest 21 1073741824 1 1 71 80 :=
  filtered_ok (nt:=9) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P40 : Rows midTest 21 1073741824 1 1 80 86 :=
  filtered_ok (nt:=6) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P41 : Rows midTest 21 1073741824 1 1 86 93 :=
  filtered_ok (nt:=7) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P42 : Rows midTest 21 1073741824 1 1 93 102 :=
  filtered_ok (nt:=9) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P43 : Rows midTest 21 1073741824 1 1 102 113 :=
  filtered_ok (nt:=11) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD21P44 : Rows midTest 21 1073741824 1 1 113 127 :=
  plain_ok (nt:=14) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD21P45 : Rows midTest 21 1073741824 1 1 127 148 :=
  plain_ok (nt:=21) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD21P46 : Rows midTest 21 1073741824 1 1 148 179 :=
  plain_ok (nt:=31) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD21P47 : Rows midTest 21 1073741824 1 1 179 234 :=
  plain_ok (nt:=55) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD21P48 : Rows midTest 21 1073741824 1 1 234 372 :=
  plain_ok (nt:=138) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD22P1 : Span midTest 22 1 1 0 7040 :=
  passage64_ok (n:=110) (by decide) (by decide +kernel)

lemma MidD22P3 : Span midTest 176 1 1 0 2496 :=
  passage64_ok (n:=39) (by decide) (by decide +kernel)

lemma MidD22P5 : Span midTest 594 1 1 0 1344 :=
  passage64_ok (n:=21) (by decide) (by decide +kernel)

lemma MidD22P7 : Span midTest 1408 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD22P9 : Span midTest 2750 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD22P11 : Rows midTest 22 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=475) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P12 : Rows midTest 22 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=377) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P13 : Rows midTest 22 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=308) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P14 : Rows midTest 22 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=258) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P15 : Rows midTest 22 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=220) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P16 : Rows midTest 22 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=191) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P17 : Rows midTest 22 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=168) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P18 : Rows midTest 22 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=149) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P19 : Rows midTest 22 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=133) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P20 : Rows midTest 22 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=120) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P21 : Rows midTest 22 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=109) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P22 : Rows midTest 22 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=99) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P23 : Rows midTest 22 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=84) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P24 : Rows midTest 22 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P25 : Rows midTest 22 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P26 : Rows midTest 22 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P27 : Rows midTest 22 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P28 : Rows midTest 22 1073741824 1 1 29 32 :=
  filtered_ok (nt:=3) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P29 : Rows midTest 22 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P30 : Rows midTest 22 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P31 : Rows midTest 22 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P32 : Rows midTest 22 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P33 : Rows midTest 22 1073741824 1 1 44 49 :=
  filtered_ok (nt:=5) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P34 : Rows midTest 22 1073741824 1 1 49 52 :=
  filtered_ok (nt:=3) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P35 : Rows midTest 22 1073741824 1 1 52 56 :=
  filtered_ok (nt:=4) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P36 : Rows midTest 22 1073741824 1 1 56 61 :=
  filtered_ok (nt:=5) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P37 : Rows midTest 22 1073741824 1 1 61 67 :=
  filtered_ok (nt:=6) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P38 : Rows midTest 22 1073741824 1 1 67 74 :=
  filtered_ok (nt:=7) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P39 : Rows midTest 22 1073741824 1 1 74 79 :=
  filtered_ok (nt:=5) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P40 : Rows midTest 22 1073741824 1 1 79 85 :=
  filtered_ok (nt:=6) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P41 : Rows midTest 22 1073741824 1 1 85 92 :=
  filtered_ok (nt:=7) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P42 : Rows midTest 22 1073741824 1 1 92 100 :=
  filtered_ok (nt:=8) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P43 : Rows midTest 22 1073741824 1 1 100 111 :=
  filtered_ok (nt:=11) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD22P44 : Rows midTest 22 1073741824 1 1 111 125 :=
  plain_ok (nt:=14) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD22P45 : Rows midTest 22 1073741824 1 1 125 146 :=
  plain_ok (nt:=21) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD22P46 : Rows midTest 22 1073741824 1 1 146 176 :=
  plain_ok (nt:=30) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD22P47 : Rows midTest 22 1073741824 1 1 176 231 :=
  plain_ok (nt:=55) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD22P48 : Rows midTest 22 1073741824 1 1 231 366 :=
  plain_ok (nt:=135) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD26P1 : Span midTest 26 1 1 0 6464 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma MidD26P3 : Span midTest 208 1 1 0 2304 :=
  passage64_ok (n:=36) (by decide) (by decide +kernel)

lemma MidD26P5 : Span midTest 702 1 1 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma MidD26P7 : Span midTest 1664 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD26P9 : Span midTest 3250 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD26P11 : Rows midTest 26 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=437) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P12 : Rows midTest 26 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=346) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P13 : Rows midTest 26 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=284) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P14 : Rows midTest 26 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=238) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P15 : Rows midTest 26 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=203) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P16 : Rows midTest 26 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=176) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P17 : Rows midTest 26 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=154) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P18 : Rows midTest 26 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=137) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P19 : Rows midTest 26 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=122) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P20 : Rows midTest 26 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=110) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P21 : Rows midTest 26 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=91) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P22 : Rows midTest 26 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=77) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P23 : Rows midTest 26 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P24 : Rows midTest 26 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P25 : Rows midTest 26 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=51) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P26 : Rows midTest 26 1073741824 1 1 27 30 :=
  filtered_ok (nt:=3) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P27 : Rows midTest 26 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P28 : Rows midTest 26 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P29 : Rows midTest 26 1073741824 1 1 35 37 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P30 : Rows midTest 26 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P31 : Rows midTest 26 1073741824 1 1 40 43 :=
  filtered_ok (nt:=3) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P32 : Rows midTest 26 1073741824 1 1 43 47 :=
  filtered_ok (nt:=4) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P33 : Rows midTest 26 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P34 : Rows midTest 26 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P35 : Rows midTest 26 1073741824 1 1 55 60 :=
  filtered_ok (nt:=5) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P36 : Rows midTest 26 1073741824 1 1 60 66 :=
  filtered_ok (nt:=6) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P37 : Rows midTest 26 1073741824 1 1 66 75 :=
  filtered_ok (nt:=9) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P38 : Rows midTest 26 1073741824 1 1 75 80 :=
  filtered_ok (nt:=5) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P39 : Rows midTest 26 1073741824 1 1 80 87 :=
  filtered_ok (nt:=7) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P40 : Rows midTest 26 1073741824 1 1 87 95 :=
  filtered_ok (nt:=8) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P41 : Rows midTest 26 1073741824 1 1 95 105 :=
  filtered_ok (nt:=10) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD26P42 : Rows midTest 26 1073741824 1 1 105 119 :=
  plain_ok (nt:=14) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD26P43 : Rows midTest 26 1073741824 1 1 119 138 :=
  plain_ok (nt:=19) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD26P44 : Rows midTest 26 1073741824 1 1 138 167 :=
  plain_ok (nt:=29) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD26P45 : Rows midTest 26 1073741824 1 1 167 218 :=
  plain_ok (nt:=51) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD26P46 : Rows midTest 26 1073741824 1 1 218 346 :=
  plain_ok (nt:=128) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD30P1 : Span midTest 30 1 1 0 6016 :=
  passage64_ok (n:=94) (by decide) (by decide +kernel)

lemma MidD30P3 : Span midTest 240 1 1 0 2176 :=
  passage64_ok (n:=34) (by decide) (by decide +kernel)

lemma MidD30P5 : Span midTest 810 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD30P7 : Span midTest 1920 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD30P9 : Span midTest 3750 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD30P11 : Rows midTest 30 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=407) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P12 : Rows midTest 30 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=323) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P13 : Rows midTest 30 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=264) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P14 : Rows midTest 30 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=221) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P15 : Rows midTest 30 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=189) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P16 : Rows midTest 30 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=163) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P17 : Rows midTest 30 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=143) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P18 : Rows midTest 30 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=127) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P19 : Rows midTest 30 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=114) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P20 : Rows midTest 30 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=102) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P21 : Rows midTest 30 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=85) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P22 : Rows midTest 30 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P23 : Rows midTest 30 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=62) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P24 : Rows midTest 30 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P25 : Rows midTest 30 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P26 : Rows midTest 30 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P27 : Rows midTest 30 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P28 : Rows midTest 30 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P29 : Rows midTest 30 1073741824 1 1 34 36 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P30 : Rows midTest 30 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P31 : Rows midTest 30 1073741824 1 1 39 42 :=
  filtered_ok (nt:=3) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P32 : Rows midTest 30 1073741824 1 1 42 45 :=
  filtered_ok (nt:=3) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P33 : Rows midTest 30 1073741824 1 1 45 48 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P34 : Rows midTest 30 1073741824 1 1 48 52 :=
  filtered_ok (nt:=4) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P35 : Rows midTest 30 1073741824 1 1 52 57 :=
  filtered_ok (nt:=5) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P36 : Rows midTest 30 1073741824 1 1 57 63 :=
  filtered_ok (nt:=6) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P37 : Rows midTest 30 1073741824 1 1 63 72 :=
  filtered_ok (nt:=9) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P38 : Rows midTest 30 1073741824 1 1 72 77 :=
  filtered_ok (nt:=5) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P39 : Rows midTest 30 1073741824 1 1 77 83 :=
  filtered_ok (nt:=6) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P40 : Rows midTest 30 1073741824 1 1 83 91 :=
  filtered_ok (nt:=8) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P41 : Rows midTest 30 1073741824 1 1 91 100 :=
  filtered_ok (nt:=9) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD30P42 : Rows midTest 30 1073741824 1 1 100 113 :=
  plain_ok (nt:=13) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD30P43 : Rows midTest 30 1073741824 1 1 113 131 :=
  plain_ok (nt:=18) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD30P44 : Rows midTest 30 1073741824 1 1 131 159 :=
  plain_ok (nt:=28) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD30P45 : Rows midTest 30 1073741824 1 1 159 208 :=
  plain_ok (nt:=49) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD30P46 : Rows midTest 30 1073741824 1 1 208 330 :=
  plain_ok (nt:=122) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD33P1 : Span midTest 33 1 1 0 5760 :=
  passage64_ok (n:=90) (by decide) (by decide +kernel)

lemma MidD33P3 : Span midTest 264 1 1 0 2048 :=
  passage64_ok (n:=32) (by decide) (by decide +kernel)

lemma MidD33P5 : Span midTest 891 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD33P7 : Span midTest 2112 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD33P9 : Rows midTest 33 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=510) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P10 : Rows midTest 33 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=388) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P11 : Rows midTest 33 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=307) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P12 : Rows midTest 33 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=252) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P13 : Rows midTest 33 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=211) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P14 : Rows midTest 33 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=180) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P15 : Rows midTest 33 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=156) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P16 : Rows midTest 33 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=137) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P17 : Rows midTest 33 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=121) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P18 : Rows midTest 33 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=108) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P19 : Rows midTest 33 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=98) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P20 : Rows midTest 33 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P21 : Rows midTest 33 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P22 : Rows midTest 33 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P23 : Rows midTest 33 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P24 : Rows midTest 33 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P25 : Rows midTest 33 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P26 : Rows midTest 33 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P27 : Rows midTest 33 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P28 : Rows midTest 33 1073741824 1 1 33 35 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P29 : Rows midTest 33 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P30 : Rows midTest 33 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P31 : Rows midTest 33 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P32 : Rows midTest 33 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P33 : Rows midTest 33 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P34 : Rows midTest 33 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P35 : Rows midTest 33 1073741824 1 1 55 61 :=
  filtered_ok (nt:=6) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P36 : Rows midTest 33 1073741824 1 1 61 69 :=
  filtered_ok (nt:=8) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P37 : Rows midTest 33 1073741824 1 1 69 74 :=
  filtered_ok (nt:=5) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P38 : Rows midTest 33 1073741824 1 1 74 80 :=
  filtered_ok (nt:=6) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P39 : Rows midTest 33 1073741824 1 1 80 88 :=
  filtered_ok (nt:=8) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P40 : Rows midTest 33 1073741824 1 1 88 97 :=
  filtered_ok (nt:=9) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD33P41 : Rows midTest 33 1073741824 1 1 97 110 :=
  plain_ok (nt:=13) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD33P42 : Rows midTest 33 1073741824 1 1 110 127 :=
  plain_ok (nt:=17) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD33P43 : Rows midTest 33 1073741824 1 1 127 154 :=
  plain_ok (nt:=27) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD33P44 : Rows midTest 33 1073741824 1 1 154 202 :=
  plain_ok (nt:=48) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD33P45 : Rows midTest 33 1073741824 1 1 202 320 :=
  plain_ok (nt:=118) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD35P1 : Span midTest 35 1 1 0 5568 :=
  passage64_ok (n:=87) (by decide) (by decide +kernel)

lemma MidD35P3 : Span midTest 280 1 1 0 1984 :=
  passage64_ok (n:=31) (by decide) (by decide +kernel)

lemma MidD35P5 : Span midTest 945 1 1 0 1088 :=
  passage64_ok (n:=17) (by decide) (by decide +kernel)

lemma MidD35P7 : Span midTest 2240 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD35P9 : Rows midTest 35 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=495) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P10 : Rows midTest 35 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=376) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P11 : Rows midTest 35 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=299) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P12 : Rows midTest 35 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=244) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P13 : Rows midTest 35 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=205) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P14 : Rows midTest 35 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=175) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P15 : Rows midTest 35 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=151) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P16 : Rows midTest 35 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=133) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P17 : Rows midTest 35 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=118) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P18 : Rows midTest 35 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=105) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P19 : Rows midTest 35 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=95) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P20 : Rows midTest 35 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=86) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P21 : Rows midTest 35 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P22 : Rows midTest 35 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P23 : Rows midTest 35 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P24 : Rows midTest 35 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P25 : Rows midTest 35 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P26 : Rows midTest 35 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P27 : Rows midTest 35 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P28 : Rows midTest 35 1073741824 1 1 33 35 :=
  filtered_ok (nt:=2) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P29 : Rows midTest 35 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P30 : Rows midTest 35 1073741824 1 1 38 42 :=
  filtered_ok (nt:=4) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P31 : Rows midTest 35 1073741824 1 1 42 44 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P32 : Rows midTest 35 1073741824 1 1 44 48 :=
  filtered_ok (nt:=4) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P33 : Rows midTest 35 1073741824 1 1 48 52 :=
  filtered_ok (nt:=4) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P34 : Rows midTest 35 1073741824 1 1 52 57 :=
  filtered_ok (nt:=5) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P35 : Rows midTest 35 1073741824 1 1 57 64 :=
  filtered_ok (nt:=7) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P36 : Rows midTest 35 1073741824 1 1 64 68 :=
  filtered_ok (nt:=4) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P37 : Rows midTest 35 1073741824 1 1 68 73 :=
  filtered_ok (nt:=5) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P38 : Rows midTest 35 1073741824 1 1 73 79 :=
  filtered_ok (nt:=6) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P39 : Rows midTest 35 1073741824 1 1 79 86 :=
  filtered_ok (nt:=7) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P40 : Rows midTest 35 1073741824 1 1 86 95 :=
  filtered_ok (nt:=9) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD35P41 : Rows midTest 35 1073741824 1 1 95 108 :=
  plain_ok (nt:=13) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD35P42 : Rows midTest 35 1073741824 1 1 108 125 :=
  plain_ok (nt:=17) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD35P43 : Rows midTest 35 1073741824 1 1 125 151 :=
  plain_ok (nt:=26) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD35P44 : Rows midTest 35 1073741824 1 1 151 198 :=
  plain_ok (nt:=47) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD35P45 : Rows midTest 35 1073741824 1 1 198 314 :=
  plain_ok (nt:=116) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD39P1 : Span midTest 39 1 1 0 5248 :=
  passage64_ok (n:=82) (by decide) (by decide +kernel)

lemma MidD39P3 : Span midTest 312 1 1 0 1856 :=
  passage64_ok (n:=29) (by decide) (by decide +kernel)

lemma MidD39P5 : Span midTest 1053 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD39P7 : Span midTest 2496 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD39P9 : Rows midTest 39 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=469) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P10 : Rows midTest 39 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=357) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P11 : Rows midTest 39 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=283) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P12 : Rows midTest 39 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=231) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P13 : Rows midTest 39 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=194) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P14 : Rows midTest 39 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=165) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P15 : Rows midTest 39 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=143) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P16 : Rows midTest 39 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=126) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P17 : Rows midTest 39 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=111) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P18 : Rows midTest 39 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=100) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P19 : Rows midTest 39 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=90) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P20 : Rows midTest 39 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=81) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P21 : Rows midTest 39 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=68) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P22 : Rows midTest 39 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P23 : Rows midTest 39 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=50) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P24 : Rows midTest 39 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P25 : Rows midTest 39 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P26 : Rows midTest 39 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P27 : Rows midTest 39 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P28 : Rows midTest 39 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P29 : Rows midTest 39 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P30 : Rows midTest 39 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P31 : Rows midTest 39 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P32 : Rows midTest 39 1073741824 1 1 44 48 :=
  filtered_ok (nt:=4) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P33 : Rows midTest 39 1073741824 1 1 48 52 :=
  filtered_ok (nt:=4) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P34 : Rows midTest 39 1073741824 1 1 52 58 :=
  filtered_ok (nt:=6) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P35 : Rows midTest 39 1073741824 1 1 58 66 :=
  filtered_ok (nt:=8) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P36 : Rows midTest 39 1073741824 1 1 66 70 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P37 : Rows midTest 39 1073741824 1 1 70 76 :=
  filtered_ok (nt:=6) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P38 : Rows midTest 39 1073741824 1 1 76 83 :=
  filtered_ok (nt:=7) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P39 : Rows midTest 39 1073741824 1 1 83 92 :=
  filtered_ok (nt:=9) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD39P40 : Rows midTest 39 1073741824 1 1 92 104 :=
  plain_ok (nt:=12) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD39P41 : Rows midTest 39 1073741824 1 1 104 120 :=
  plain_ok (nt:=16) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD39P42 : Rows midTest 39 1073741824 1 1 120 146 :=
  plain_ok (nt:=26) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD39P43 : Rows midTest 39 1073741824 1 1 146 191 :=
  plain_ok (nt:=45) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD39P44 : Rows midTest 39 1073741824 1 1 191 302 :=
  plain_ok (nt:=111) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD42P1 : Span midTest 42 1 1 0 5056 :=
  passage64_ok (n:=79) (by decide) (by decide +kernel)

lemma MidD42P3 : Span midTest 336 1 1 0 1792 :=
  passage64_ok (n:=28) (by decide) (by decide +kernel)

lemma MidD42P5 : Span midTest 1134 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD42P7 : Span midTest 2688 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD42P9 : Rows midTest 42 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=452) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P10 : Rows midTest 42 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=344) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P11 : Rows midTest 42 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=273) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P12 : Rows midTest 42 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=223) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P13 : Rows midTest 42 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=187) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P14 : Rows midTest 42 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=159) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P15 : Rows midTest 42 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=138) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P16 : Rows midTest 42 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=121) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P17 : Rows midTest 42 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=107) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P18 : Rows midTest 42 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=96) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P19 : Rows midTest 42 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=87) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P20 : Rows midTest 42 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P21 : Rows midTest 42 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P22 : Rows midTest 42 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P23 : Rows midTest 42 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P24 : Rows midTest 42 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P25 : Rows midTest 42 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P26 : Rows midTest 42 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P27 : Rows midTest 42 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P28 : Rows midTest 42 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P29 : Rows midTest 42 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P30 : Rows midTest 42 1073741824 1 1 38 40 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P31 : Rows midTest 42 1073741824 1 1 40 43 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P32 : Rows midTest 42 1073741824 1 1 43 47 :=
  filtered_ok (nt:=4) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P33 : Rows midTest 42 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P34 : Rows midTest 42 1073741824 1 1 51 57 :=
  filtered_ok (nt:=6) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P35 : Rows midTest 42 1073741824 1 1 57 64 :=
  filtered_ok (nt:=7) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P36 : Rows midTest 42 1073741824 1 1 64 69 :=
  filtered_ok (nt:=5) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P37 : Rows midTest 42 1073741824 1 1 69 74 :=
  filtered_ok (nt:=5) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P38 : Rows midTest 42 1073741824 1 1 74 81 :=
  filtered_ok (nt:=7) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P39 : Rows midTest 42 1073741824 1 1 81 90 :=
  filtered_ok (nt:=9) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD42P40 : Rows midTest 42 1073741824 1 1 90 101 :=
  plain_ok (nt:=11) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD42P41 : Rows midTest 42 1073741824 1 1 101 117 :=
  plain_ok (nt:=16) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD42P42 : Rows midTest 42 1073741824 1 1 117 142 :=
  plain_ok (nt:=25) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD42P43 : Rows midTest 42 1073741824 1 1 142 186 :=
  plain_ok (nt:=44) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD42P44 : Rows midTest 42 1073741824 1 1 186 295 :=
  plain_ok (nt:=109) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD55P1 : Span midTest 55 1 1 0 4480 :=
  passage64_ok (n:=70) (by decide) (by decide +kernel)

lemma MidD55P3 : Span midTest 440 1 1 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma MidD55P5 : Span midTest 1485 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD55P7 : Span midTest 3520 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD55P9 : Rows midTest 55 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=395) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P10 : Rows midTest 55 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=300) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P11 : Rows midTest 55 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=238) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P12 : Rows midTest 55 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=195) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P13 : Rows midTest 55 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=163) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P14 : Rows midTest 55 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=139) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P15 : Rows midTest 55 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=121) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P16 : Rows midTest 55 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=106) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P17 : Rows midTest 55 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=94) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P18 : Rows midTest 55 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=84) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P19 : Rows midTest 55 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P20 : Rows midTest 55 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P21 : Rows midTest 55 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P22 : Rows midTest 55 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P23 : Rows midTest 55 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P24 : Rows midTest 55 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P25 : Rows midTest 55 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P26 : Rows midTest 55 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P27 : Rows midTest 55 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P28 : Rows midTest 55 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P29 : Rows midTest 55 1073741824 1 1 36 38 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P30 : Rows midTest 55 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P31 : Rows midTest 55 1073741824 1 1 41 45 :=
  filtered_ok (nt:=4) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P32 : Rows midTest 55 1073741824 1 1 45 49 :=
  filtered_ok (nt:=4) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P33 : Rows midTest 55 1073741824 1 1 49 55 :=
  filtered_ok (nt:=6) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P34 : Rows midTest 55 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P35 : Rows midTest 55 1073741824 1 1 59 63 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P36 : Rows midTest 55 1073741824 1 1 63 68 :=
  filtered_ok (nt:=5) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P37 : Rows midTest 55 1073741824 1 1 68 74 :=
  filtered_ok (nt:=6) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P38 : Rows midTest 55 1073741824 1 1 74 82 :=
  filtered_ok (nt:=8) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD55P39 : Rows midTest 55 1073741824 1 1 82 93 :=
  plain_ok (nt:=11) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD55P40 : Rows midTest 55 1073741824 1 1 93 107 :=
  plain_ok (nt:=14) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD55P41 : Rows midTest 55 1073741824 1 1 107 130 :=
  plain_ok (nt:=23) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD55P42 : Rows midTest 55 1073741824 1 1 130 170 :=
  plain_ok (nt:=40) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD55P43 : Rows midTest 55 1073741824 1 1 170 270 :=
  plain_ok (nt:=100) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD65P1 : Span midTest 65 1 1 0 4096 :=
  passage64_ok (n:=64) (by decide) (by decide +kernel)

lemma MidD65P3 : Span midTest 520 1 1 0 1472 :=
  passage64_ok (n:=23) (by decide) (by decide +kernel)

lemma MidD65P5 : Span midTest 1755 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD65P7 : Rows midTest 65 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=508) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P8 : Rows midTest 65 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=363) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P9 : Rows midTest 65 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=276) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P10 : Rows midTest 65 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=219) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P11 : Rows midTest 65 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=179) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P12 : Rows midTest 65 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=150) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P13 : Rows midTest 65 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=128) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P14 : Rows midTest 65 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=111) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P15 : Rows midTest 65 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P16 : Rows midTest 65 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=86) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P17 : Rows midTest 65 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=77) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P18 : Rows midTest 65 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P19 : Rows midTest 65 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P20 : Rows midTest 65 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P21 : Rows midTest 65 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P22 : Rows midTest 65 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P23 : Rows midTest 65 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P24 : Rows midTest 65 1073741824 1 1 27 30 :=
  filtered_ok (nt:=3) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P25 : Rows midTest 65 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P26 : Rows midTest 65 1073741824 1 1 33 35 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P27 : Rows midTest 65 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P28 : Rows midTest 65 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P29 : Rows midTest 65 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P30 : Rows midTest 65 1073741824 1 1 44 49 :=
  filtered_ok (nt:=5) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P31 : Rows midTest 65 1073741824 1 1 49 55 :=
  filtered_ok (nt:=6) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P32 : Rows midTest 65 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P33 : Rows midTest 65 1073741824 1 1 59 64 :=
  filtered_ok (nt:=5) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P34 : Rows midTest 65 1073741824 1 1 64 70 :=
  filtered_ok (nt:=6) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P35 : Rows midTest 65 1073741824 1 1 70 78 :=
  filtered_ok (nt:=8) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD65P36 : Rows midTest 65 1073741824 1 1 78 88 :=
  plain_ok (nt:=10) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD65P37 : Rows midTest 65 1073741824 1 1 88 102 :=
  plain_ok (nt:=14) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD65P38 : Rows midTest 65 1073741824 1 1 102 123 :=
  plain_ok (nt:=21) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD65P39 : Rows midTest 65 1073741824 1 1 123 161 :=
  plain_ok (nt:=38) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD65P40 : Rows midTest 65 1073741824 1 1 161 255 :=
  plain_ok (nt:=94) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD66P1 : Span midTest 66 1 1 0 4096 :=
  passage64_ok (n:=64) (by decide) (by decide +kernel)

lemma MidD66P3 : Span midTest 528 1 1 0 1472 :=
  passage64_ok (n:=23) (by decide) (by decide +kernel)

lemma MidD66P5 : Span midTest 1782 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD66P7 : Rows midTest 66 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=504) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P8 : Rows midTest 66 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=360) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P9 : Rows midTest 66 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=274) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P10 : Rows midTest 66 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=217) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P11 : Rows midTest 66 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=178) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P12 : Rows midTest 66 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=149) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P13 : Rows midTest 66 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=127) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P14 : Rows midTest 66 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=110) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P15 : Rows midTest 66 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P16 : Rows midTest 66 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=86) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P17 : Rows midTest 66 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P18 : Rows midTest 66 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P19 : Rows midTest 66 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P20 : Rows midTest 66 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P21 : Rows midTest 66 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P22 : Rows midTest 66 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P23 : Rows midTest 66 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P24 : Rows midTest 66 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P25 : Rows midTest 66 1073741824 1 1 29 32 :=
  filtered_ok (nt:=3) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P26 : Rows midTest 66 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P27 : Rows midTest 66 1073741824 1 1 35 37 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P28 : Rows midTest 66 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P29 : Rows midTest 66 1073741824 1 1 40 44 :=
  filtered_ok (nt:=4) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P30 : Rows midTest 66 1073741824 1 1 44 49 :=
  filtered_ok (nt:=5) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P31 : Rows midTest 66 1073741824 1 1 49 55 :=
  filtered_ok (nt:=6) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P32 : Rows midTest 66 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P33 : Rows midTest 66 1073741824 1 1 59 64 :=
  filtered_ok (nt:=5) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P34 : Rows midTest 66 1073741824 1 1 64 70 :=
  filtered_ok (nt:=6) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P35 : Rows midTest 66 1073741824 1 1 70 77 :=
  filtered_ok (nt:=7) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD66P36 : Rows midTest 66 1073741824 1 1 77 87 :=
  plain_ok (nt:=10) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD66P37 : Rows midTest 66 1073741824 1 1 87 101 :=
  plain_ok (nt:=14) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD66P38 : Rows midTest 66 1073741824 1 1 101 122 :=
  plain_ok (nt:=21) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD66P39 : Rows midTest 66 1073741824 1 1 122 160 :=
  plain_ok (nt:=38) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD66P40 : Rows midTest 66 1073741824 1 1 160 254 :=
  plain_ok (nt:=94) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD70P1 : Span midTest 70 1 1 0 3968 :=
  passage64_ok (n:=62) (by decide) (by decide +kernel)

lemma MidD70P3 : Span midTest 560 1 1 0 1408 :=
  passage64_ok (n:=22) (by decide) (by decide +kernel)

lemma MidD70P5 : Span midTest 1890 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD70P7 : Rows midTest 70 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=489) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P8 : Rows midTest 70 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=350) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P9 : Rows midTest 70 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=266) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P10 : Rows midTest 70 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=211) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P11 : Rows midTest 70 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=173) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P12 : Rows midTest 70 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=145) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P13 : Rows midTest 70 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=123) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P14 : Rows midTest 70 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=107) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P15 : Rows midTest 70 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=94) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P16 : Rows midTest 70 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=83) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P17 : Rows midTest 70 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P18 : Rows midTest 70 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=67) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P19 : Rows midTest 70 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P20 : Rows midTest 70 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P21 : Rows midTest 70 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P22 : Rows midTest 70 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P23 : Rows midTest 70 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P24 : Rows midTest 70 1073741824 1 1 27 30 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P25 : Rows midTest 70 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P26 : Rows midTest 70 1073741824 1 1 33 35 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P27 : Rows midTest 70 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P28 : Rows midTest 70 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P29 : Rows midTest 70 1073741824 1 1 41 45 :=
  filtered_ok (nt:=4) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P30 : Rows midTest 70 1073741824 1 1 45 51 :=
  filtered_ok (nt:=6) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P31 : Rows midTest 70 1073741824 1 1 51 54 :=
  filtered_ok (nt:=3) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P32 : Rows midTest 70 1073741824 1 1 54 58 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P33 : Rows midTest 70 1073741824 1 1 58 63 :=
  filtered_ok (nt:=5) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P34 : Rows midTest 70 1073741824 1 1 63 68 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P35 : Rows midTest 70 1073741824 1 1 68 76 :=
  filtered_ok (nt:=8) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD70P36 : Rows midTest 70 1073741824 1 1 76 85 :=
  plain_ok (nt:=9) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD70P37 : Rows midTest 70 1073741824 1 1 85 99 :=
  plain_ok (nt:=14) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD70P38 : Rows midTest 70 1073741824 1 1 99 120 :=
  plain_ok (nt:=21) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD70P39 : Rows midTest 70 1073741824 1 1 120 157 :=
  plain_ok (nt:=37) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD70P40 : Rows midTest 70 1073741824 1 1 157 249 :=
  plain_ok (nt:=92) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD77P1 : Span midTest 77 1 1 0 3776 :=
  passage64_ok (n:=59) (by decide) (by decide +kernel)

lemma MidD77P3 : Span midTest 616 1 1 0 1344 :=
  passage64_ok (n:=21) (by decide) (by decide +kernel)

lemma MidD77P5 : Span midTest 2079 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD77P7 : Rows midTest 77 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=466) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P8 : Rows midTest 77 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=334) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P9 : Rows midTest 77 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=254) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P10 : Rows midTest 77 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=201) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P11 : Rows midTest 77 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=165) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P12 : Rows midTest 77 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=138) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P13 : Rows midTest 77 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=118) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P14 : Rows midTest 77 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=102) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P15 : Rows midTest 77 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P16 : Rows midTest 77 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P17 : Rows midTest 77 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=71) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P18 : Rows midTest 77 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=64) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P19 : Rows midTest 77 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P20 : Rows midTest 77 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P21 : Rows midTest 77 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P22 : Rows midTest 77 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P23 : Rows midTest 77 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P24 : Rows midTest 77 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P25 : Rows midTest 77 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P26 : Rows midTest 77 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P27 : Rows midTest 77 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P28 : Rows midTest 77 1073741824 1 1 36 38 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P29 : Rows midTest 77 1073741824 1 1 38 42 :=
  filtered_ok (nt:=4) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P30 : Rows midTest 77 1073741824 1 1 42 46 :=
  filtered_ok (nt:=4) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P31 : Rows midTest 77 1073741824 1 1 46 52 :=
  filtered_ok (nt:=6) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P32 : Rows midTest 77 1073741824 1 1 52 56 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P33 : Rows midTest 77 1073741824 1 1 56 61 :=
  filtered_ok (nt:=5) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P34 : Rows midTest 77 1073741824 1 1 61 66 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P35 : Rows midTest 77 1073741824 1 1 66 73 :=
  filtered_ok (nt:=7) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD77P36 : Rows midTest 77 1073741824 1 1 73 83 :=
  plain_ok (nt:=10) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD77P37 : Rows midTest 77 1073741824 1 1 83 96 :=
  plain_ok (nt:=13) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD77P38 : Rows midTest 77 1073741824 1 1 96 116 :=
  plain_ok (nt:=20) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD77P39 : Rows midTest 77 1073741824 1 1 116 152 :=
  plain_ok (nt:=36) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD77P40 : Rows midTest 77 1073741824 1 1 152 241 :=
  plain_ok (nt:=89) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD78P1 : Span midTest 78 1 1 0 3712 :=
  passage64_ok (n:=58) (by decide) (by decide +kernel)

lemma MidD78P3 : Span midTest 624 1 1 0 1344 :=
  passage64_ok (n:=21) (by decide) (by decide +kernel)

lemma MidD78P5 : Span midTest 2106 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD78P7 : Rows midTest 78 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=463) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P8 : Rows midTest 78 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=331) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P9 : Rows midTest 78 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=252) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P10 : Rows midTest 78 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=200) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P11 : Rows midTest 78 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=163) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P12 : Rows midTest 78 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=137) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P13 : Rows midTest 78 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=117) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P14 : Rows midTest 78 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=101) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P15 : Rows midTest 78 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P16 : Rows midTest 78 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P17 : Rows midTest 78 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=70) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P18 : Rows midTest 78 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P19 : Rows midTest 78 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P20 : Rows midTest 78 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P21 : Rows midTest 78 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P22 : Rows midTest 78 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P23 : Rows midTest 78 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P24 : Rows midTest 78 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P25 : Rows midTest 78 1073741824 1 1 29 32 :=
  filtered_ok (nt:=3) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P26 : Rows midTest 78 1073741824 1 1 32 34 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P27 : Rows midTest 78 1073741824 1 1 34 37 :=
  filtered_ok (nt:=3) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P28 : Rows midTest 78 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P29 : Rows midTest 78 1073741824 1 1 40 44 :=
  filtered_ok (nt:=4) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P30 : Rows midTest 78 1073741824 1 1 44 49 :=
  filtered_ok (nt:=5) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P31 : Rows midTest 78 1073741824 1 1 49 52 :=
  filtered_ok (nt:=3) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P32 : Rows midTest 78 1073741824 1 1 52 56 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P33 : Rows midTest 78 1073741824 1 1 56 60 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P34 : Rows midTest 78 1073741824 1 1 60 66 :=
  filtered_ok (nt:=6) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P35 : Rows midTest 78 1073741824 1 1 66 73 :=
  filtered_ok (nt:=7) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD78P36 : Rows midTest 78 1073741824 1 1 73 82 :=
  plain_ok (nt:=9) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD78P37 : Rows midTest 78 1073741824 1 1 82 96 :=
  plain_ok (nt:=14) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD78P38 : Rows midTest 78 1073741824 1 1 96 116 :=
  plain_ok (nt:=20) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD78P39 : Rows midTest 78 1073741824 1 1 116 151 :=
  plain_ok (nt:=35) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD78P40 : Rows midTest 78 1073741824 1 1 151 240 :=
  plain_ok (nt:=89) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD91P1 : Span midTest 91 1 1 0 3456 :=
  passage64_ok (n:=54) (by decide) (by decide +kernel)

lemma MidD91P3 : Span midTest 728 1 1 0 1216 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma MidD91P5 : Span midTest 2457 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD91P7 : Rows midTest 91 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=429) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P8 : Rows midTest 91 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=307) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P9 : Rows midTest 91 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=233) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P10 : Rows midTest 91 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=185) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P11 : Rows midTest 91 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=151) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P12 : Rows midTest 91 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=127) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P13 : Rows midTest 91 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=108) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P14 : Rows midTest 91 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=94) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P15 : Rows midTest 91 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=82) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P16 : Rows midTest 91 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=73) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P17 : Rows midTest 91 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=65) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P18 : Rows midTest 91 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=59) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P19 : Rows midTest 91 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P20 : Rows midTest 91 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P21 : Rows midTest 91 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P22 : Rows midTest 91 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P23 : Rows midTest 91 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P24 : Rows midTest 91 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P25 : Rows midTest 91 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P26 : Rows midTest 91 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P27 : Rows midTest 91 1073741824 1 1 34 36 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P28 : Rows midTest 91 1073741824 1 1 36 40 :=
  filtered_ok (nt:=4) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P29 : Rows midTest 91 1073741824 1 1 40 44 :=
  filtered_ok (nt:=4) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P30 : Rows midTest 91 1073741824 1 1 44 50 :=
  filtered_ok (nt:=6) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P31 : Rows midTest 91 1073741824 1 1 50 53 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P32 : Rows midTest 91 1073741824 1 1 53 57 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P33 : Rows midTest 91 1073741824 1 1 57 63 :=
  filtered_ok (nt:=6) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P34 : Rows midTest 91 1073741824 1 1 63 69 :=
  filtered_ok (nt:=6) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD91P35 : Rows midTest 91 1073741824 1 1 69 78 :=
  plain_ok (nt:=9) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD91P36 : Rows midTest 91 1073741824 1 1 78 91 :=
  plain_ok (nt:=13) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD91P37 : Rows midTest 91 1073741824 1 1 91 110 :=
  plain_ok (nt:=19) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD91P38 : Rows midTest 91 1073741824 1 1 110 144 :=
  plain_ok (nt:=34) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD91P39 : Rows midTest 91 1073741824 1 1 144 228 :=
  plain_ok (nt:=84) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD105P1 : Span midTest 105 1 1 0 3200 :=
  passage64_ok (n:=50) (by decide) (by decide +kernel)

lemma MidD105P3 : Span midTest 840 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD105P5 : Span midTest 2835 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD105P7 : Rows midTest 105 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=399) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P8 : Rows midTest 105 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=286) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P9 : Rows midTest 105 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=217) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P10 : Rows midTest 105 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=172) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P11 : Rows midTest 105 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=141) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P12 : Rows midTest 105 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=118) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P13 : Rows midTest 105 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=101) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P14 : Rows midTest 105 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=87) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P15 : Rows midTest 105 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P16 : Rows midTest 105 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=68) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P17 : Rows midTest 105 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P18 : Rows midTest 105 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P19 : Rows midTest 105 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P20 : Rows midTest 105 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P21 : Rows midTest 105 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P22 : Rows midTest 105 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P23 : Rows midTest 105 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P24 : Rows midTest 105 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P25 : Rows midTest 105 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P26 : Rows midTest 105 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P27 : Rows midTest 105 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P28 : Rows midTest 105 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P29 : Rows midTest 105 1073741824 1 1 38 42 :=
  filtered_ok (nt:=4) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P30 : Rows midTest 105 1073741824 1 1 42 47 :=
  filtered_ok (nt:=5) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P31 : Rows midTest 105 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P32 : Rows midTest 105 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P33 : Rows midTest 105 1073741824 1 1 55 60 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P34 : Rows midTest 105 1073741824 1 1 60 66 :=
  filtered_ok (nt:=6) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD105P35 : Rows midTest 105 1073741824 1 1 66 75 :=
  plain_ok (nt:=9) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD105P36 : Rows midTest 105 1073741824 1 1 75 87 :=
  plain_ok (nt:=12) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD105P37 : Rows midTest 105 1073741824 1 1 87 105 :=
  plain_ok (nt:=18) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD105P38 : Rows midTest 105 1073741824 1 1 105 137 :=
  plain_ok (nt:=32) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD105P39 : Rows midTest 105 1073741824 1 1 137 218 :=
  plain_ok (nt:=81) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD110P1 : Span midTest 110 1 1 0 3136 :=
  passage64_ok (n:=49) (by decide) (by decide +kernel)

lemma MidD110P3 : Span midTest 880 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD110P5 : Span midTest 2970 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD110P7 : Rows midTest 110 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=390) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P8 : Rows midTest 110 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=279) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P9 : Rows midTest 110 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=212) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P10 : Rows midTest 110 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=168) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P11 : Rows midTest 110 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=138) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P12 : Rows midTest 110 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=115) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P13 : Rows midTest 110 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=98) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P14 : Rows midTest 110 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=85) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P15 : Rows midTest 110 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=75) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P16 : Rows midTest 110 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P17 : Rows midTest 110 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=59) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P18 : Rows midTest 110 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P19 : Rows midTest 110 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P20 : Rows midTest 110 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P21 : Rows midTest 110 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P22 : Rows midTest 110 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P23 : Rows midTest 110 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P24 : Rows midTest 110 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P25 : Rows midTest 110 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P26 : Rows midTest 110 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P27 : Rows midTest 110 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P28 : Rows midTest 110 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P29 : Rows midTest 110 1073741824 1 1 39 44 :=
  filtered_ok (nt:=5) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P30 : Rows midTest 110 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P31 : Rows midTest 110 1073741824 1 1 47 50 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P32 : Rows midTest 110 1073741824 1 1 50 54 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P33 : Rows midTest 110 1073741824 1 1 54 59 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P34 : Rows midTest 110 1073741824 1 1 59 65 :=
  filtered_ok (nt:=6) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD110P35 : Rows midTest 110 1073741824 1 1 65 74 :=
  plain_ok (nt:=9) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD110P36 : Rows midTest 110 1073741824 1 1 74 85 :=
  plain_ok (nt:=11) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD110P37 : Rows midTest 110 1073741824 1 1 85 103 :=
  plain_ok (nt:=18) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD110P38 : Rows midTest 110 1073741824 1 1 103 135 :=
  plain_ok (nt:=32) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD110P39 : Rows midTest 110 1073741824 1 1 135 214 :=
  plain_ok (nt:=79) (n:=1) (by decide +kernel) (by decide +kernel)

end Neighbours.Sieve
