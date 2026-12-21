import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMTest03.
-/
namespace Neighbours.Sieve

lemma MidD130P1 : Span midTest 130 1 1 0 2880 :=
  passage64_ok (n:=45) (by decide) (by decide +kernel)

lemma MidD130P3 : Span midTest 1040 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD130P5 : Span midTest 3510 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD130P7 : Rows midTest 130 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=359) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P8 : Rows midTest 130 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=257) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P9 : Rows midTest 130 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=195) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P10 : Rows midTest 130 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=155) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P11 : Rows midTest 130 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=127) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P12 : Rows midTest 130 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=106) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P13 : Rows midTest 130 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=90) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P14 : Rows midTest 130 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=78) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P15 : Rows midTest 130 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P16 : Rows midTest 130 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P17 : Rows midTest 130 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P18 : Rows midTest 130 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P19 : Rows midTest 130 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P20 : Rows midTest 130 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P21 : Rows midTest 130 1073741824 1 1 20 21 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P22 : Rows midTest 130 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P23 : Rows midTest 130 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P24 : Rows midTest 130 1073741824 1 1 25 28 :=
  filtered_ok (nt:=3) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P25 : Rows midTest 130 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P26 : Rows midTest 130 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P27 : Rows midTest 130 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P28 : Rows midTest 130 1073741824 1 1 35 39 :=
  filtered_ok (nt:=4) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P29 : Rows midTest 130 1073741824 1 1 39 44 :=
  filtered_ok (nt:=5) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P30 : Rows midTest 130 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P31 : Rows midTest 130 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P32 : Rows midTest 130 1073741824 1 1 51 56 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P33 : Rows midTest 130 1073741824 1 1 56 62 :=
  filtered_ok (nt:=6) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD130P34 : Rows midTest 130 1073741824 1 1 62 70 :=
  plain_ok (nt:=8) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD130P35 : Rows midTest 130 1073741824 1 1 70 81 :=
  plain_ok (nt:=11) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD130P36 : Rows midTest 130 1073741824 1 1 81 98 :=
  plain_ok (nt:=17) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD130P37 : Rows midTest 130 1073741824 1 1 98 128 :=
  plain_ok (nt:=30) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD130P38 : Rows midTest 130 1073741824 1 1 128 203 :=
  plain_ok (nt:=75) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD143P1 : Span midTest 143 1 1 0 2752 :=
  passage64_ok (n:=43) (by decide) (by decide +kernel)

lemma MidD143P3 : Span midTest 1144 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD143P5 : Span midTest 3861 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD143P7 : Rows midTest 143 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=342) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P8 : Rows midTest 143 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=245) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P9 : Rows midTest 143 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=186) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P10 : Rows midTest 143 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=147) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P11 : Rows midTest 143 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=121) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P12 : Rows midTest 143 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=101) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P13 : Rows midTest 143 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=86) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P14 : Rows midTest 143 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=75) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P15 : Rows midTest 143 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=65) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P16 : Rows midTest 143 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P17 : Rows midTest 143 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P18 : Rows midTest 143 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P19 : Rows midTest 143 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P20 : Rows midTest 143 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P21 : Rows midTest 143 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P22 : Rows midTest 143 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P23 : Rows midTest 143 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P24 : Rows midTest 143 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P25 : Rows midTest 143 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P26 : Rows midTest 143 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P27 : Rows midTest 143 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P28 : Rows midTest 143 1073741824 1 1 36 40 :=
  filtered_ok (nt:=4) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P29 : Rows midTest 143 1073741824 1 1 40 43 :=
  filtered_ok (nt:=3) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P30 : Rows midTest 143 1073741824 1 1 43 46 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P31 : Rows midTest 143 1073741824 1 1 46 49 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P32 : Rows midTest 143 1073741824 1 1 49 54 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P33 : Rows midTest 143 1073741824 1 1 54 60 :=
  filtered_ok (nt:=6) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD143P34 : Rows midTest 143 1073741824 1 1 60 67 :=
  plain_ok (nt:=7) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD143P35 : Rows midTest 143 1073741824 1 1 67 78 :=
  plain_ok (nt:=11) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD143P36 : Rows midTest 143 1073741824 1 1 78 95 :=
  plain_ok (nt:=17) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD143P37 : Rows midTest 143 1073741824 1 1 95 124 :=
  plain_ok (nt:=29) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD143P38 : Rows midTest 143 1073741824 1 1 124 196 :=
  plain_ok (nt:=72) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD154P1 : Span midTest 154 1 1 0 2688 :=
  passage64_ok (n:=42) (by decide) (by decide +kernel)

lemma MidD154P3 : Span midTest 1232 1 1 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma MidD154P5 : Rows midTest 154 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=508) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P6 : Rows midTest 154 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=330) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P7 : Rows midTest 154 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=236) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P8 : Rows midTest 154 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=179) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P9 : Rows midTest 154 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=142) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P10 : Rows midTest 154 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=116) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P11 : Rows midTest 154 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P12 : Rows midTest 154 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=83) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P13 : Rows midTest 154 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P14 : Rows midTest 154 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P15 : Rows midTest 154 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P16 : Rows midTest 154 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=50) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P17 : Rows midTest 154 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P18 : Rows midTest 154 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P19 : Rows midTest 154 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P20 : Rows midTest 154 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P21 : Rows midTest 154 1073741824 1 1 23 26 :=
  filtered_ok (nt:=3) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P22 : Rows midTest 154 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P23 : Rows midTest 154 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P24 : Rows midTest 154 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P25 : Rows midTest 154 1073741824 1 1 33 37 :=
  filtered_ok (nt:=4) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P26 : Rows midTest 154 1073741824 1 1 37 42 :=
  filtered_ok (nt:=5) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P27 : Rows midTest 154 1073741824 1 1 42 45 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P28 : Rows midTest 154 1073741824 1 1 45 48 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P29 : Rows midTest 154 1073741824 1 1 48 53 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P30 : Rows midTest 154 1073741824 1 1 53 58 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD154P31 : Rows midTest 154 1073741824 1 1 58 66 :=
  plain_ok (nt:=8) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD154P32 : Rows midTest 154 1073741824 1 1 66 76 :=
  plain_ok (nt:=10) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD154P33 : Rows midTest 154 1073741824 1 1 76 92 :=
  plain_ok (nt:=16) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD154P34 : Rows midTest 154 1073741824 1 1 92 121 :=
  plain_ok (nt:=29) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD154P35 : Rows midTest 154 1073741824 1 1 121 192 :=
  plain_ok (nt:=71) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD165P1 : Span midTest 165 1 1 0 2560 :=
  passage64_ok (n:=40) (by decide) (by decide +kernel)

lemma MidD165P3 : Span midTest 1320 1 1 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma MidD165P5 : Rows midTest 165 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=490) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P6 : Rows midTest 165 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=318) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P7 : Rows midTest 165 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=228) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P8 : Rows midTest 165 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=173) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P9 : Rows midTest 165 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=137) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P10 : Rows midTest 165 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=112) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P11 : Rows midTest 165 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=94) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P12 : Rows midTest 165 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=80) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P13 : Rows midTest 165 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P14 : Rows midTest 165 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P15 : Rows midTest 165 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P16 : Rows midTest 165 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P17 : Rows midTest 165 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P18 : Rows midTest 165 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P19 : Rows midTest 165 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P20 : Rows midTest 165 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P21 : Rows midTest 165 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P22 : Rows midTest 165 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P23 : Rows midTest 165 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P24 : Rows midTest 165 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P25 : Rows midTest 165 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P26 : Rows midTest 165 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P27 : Rows midTest 165 1073741824 1 1 36 41 :=
  filtered_ok (nt:=5) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P28 : Rows midTest 165 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P29 : Rows midTest 165 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P30 : Rows midTest 165 1073741824 1 1 47 52 :=
  filtered_ok (nt:=5) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P31 : Rows midTest 165 1073741824 1 1 52 57 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD165P32 : Rows midTest 165 1073741824 1 1 57 64 :=
  plain_ok (nt:=7) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD165P33 : Rows midTest 165 1073741824 1 1 64 75 :=
  plain_ok (nt:=11) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD165P34 : Rows midTest 165 1073741824 1 1 75 90 :=
  plain_ok (nt:=15) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD165P35 : Rows midTest 165 1073741824 1 1 90 118 :=
  plain_ok (nt:=28) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD165P36 : Rows midTest 165 1073741824 1 1 118 187 :=
  plain_ok (nt:=69) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD182P1 : Span midTest 182 1 1 0 2432 :=
  passage64_ok (n:=38) (by decide) (by decide +kernel)

lemma MidD182P3 : Span midTest 1456 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD182P5 : Rows midTest 182 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=467) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P6 : Rows midTest 182 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=303) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P7 : Rows midTest 182 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=217) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P8 : Rows midTest 182 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=165) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P9 : Rows midTest 182 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=131) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P10 : Rows midTest 182 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=107) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P11 : Rows midTest 182 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P12 : Rows midTest 182 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P13 : Rows midTest 182 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P14 : Rows midTest 182 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P15 : Rows midTest 182 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=51) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P16 : Rows midTest 182 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=46) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P17 : Rows midTest 182 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P18 : Rows midTest 182 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P19 : Rows midTest 182 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P20 : Rows midTest 182 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P21 : Rows midTest 182 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P22 : Rows midTest 182 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P23 : Rows midTest 182 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P24 : Rows midTest 182 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P25 : Rows midTest 182 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P26 : Rows midTest 182 1073741824 1 1 33 37 :=
  filtered_ok (nt:=4) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P27 : Rows midTest 182 1073741824 1 1 37 39 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P28 : Rows midTest 182 1073741824 1 1 39 42 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P29 : Rows midTest 182 1073741824 1 1 42 46 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P30 : Rows midTest 182 1073741824 1 1 46 50 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P31 : Rows midTest 182 1073741824 1 1 50 55 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD182P32 : Rows midTest 182 1073741824 1 1 55 62 :=
  plain_ok (nt:=7) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD182P33 : Rows midTest 182 1073741824 1 1 62 72 :=
  plain_ok (nt:=10) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD182P34 : Rows midTest 182 1073741824 1 1 72 87 :=
  plain_ok (nt:=15) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD182P35 : Rows midTest 182 1073741824 1 1 87 114 :=
  plain_ok (nt:=27) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD182P36 : Rows midTest 182 1073741824 1 1 114 181 :=
  plain_ok (nt:=67) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD195P1 : Span midTest 195 1 1 0 2368 :=
  passage64_ok (n:=37) (by decide) (by decide +kernel)

lemma MidD195P3 : Span midTest 1560 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD195P5 : Rows midTest 195 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=451) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P6 : Rows midTest 195 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=293) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P7 : Rows midTest 195 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=209) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P8 : Rows midTest 195 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=159) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P9 : Rows midTest 195 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=126) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P10 : Rows midTest 195 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=103) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P11 : Rows midTest 195 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=86) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P12 : Rows midTest 195 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P13 : Rows midTest 195 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=64) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P14 : Rows midTest 195 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P15 : Rows midTest 195 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=50) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P16 : Rows midTest 195 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P17 : Rows midTest 195 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P18 : Rows midTest 195 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P19 : Rows midTest 195 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P20 : Rows midTest 195 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P21 : Rows midTest 195 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P22 : Rows midTest 195 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P23 : Rows midTest 195 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P24 : Rows midTest 195 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P25 : Rows midTest 195 1073741824 1 1 34 39 :=
  filtered_ok (nt:=5) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P26 : Rows midTest 195 1073741824 1 1 39 41 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P27 : Rows midTest 195 1073741824 1 1 41 45 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P28 : Rows midTest 195 1073741824 1 1 45 49 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P29 : Rows midTest 195 1073741824 1 1 49 54 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD195P30 : Rows midTest 195 1073741824 1 1 54 61 :=
  plain_ok (nt:=7) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD195P31 : Rows midTest 195 1073741824 1 1 61 71 :=
  plain_ok (nt:=10) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD195P32 : Rows midTest 195 1073741824 1 1 71 85 :=
  plain_ok (nt:=14) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD195P33 : Rows midTest 195 1073741824 1 1 85 112 :=
  plain_ok (nt:=27) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD195P34 : Rows midTest 195 1073741824 1 1 112 177 :=
  plain_ok (nt:=65) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD210P1 : Span midTest 210 1 1 0 2304 :=
  passage64_ok (n:=36) (by decide) (by decide +kernel)

lemma MidD210P3 : Span midTest 1680 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD210P5 : Rows midTest 210 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=435) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P6 : Rows midTest 210 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=282) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P7 : Rows midTest 210 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=202) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P8 : Rows midTest 210 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=153) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P9 : Rows midTest 210 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=122) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P10 : Rows midTest 210 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=99) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P11 : Rows midTest 210 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=83) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P12 : Rows midTest 210 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=71) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P13 : Rows midTest 210 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P14 : Rows midTest 210 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P15 : Rows midTest 210 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P16 : Rows midTest 210 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P17 : Rows midTest 210 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P18 : Rows midTest 210 1073741824 1 1 17 18 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P19 : Rows midTest 210 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P20 : Rows midTest 210 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P21 : Rows midTest 210 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P22 : Rows midTest 210 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P23 : Rows midTest 210 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P24 : Rows midTest 210 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P25 : Rows midTest 210 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P26 : Rows midTest 210 1073741824 1 1 33 38 :=
  filtered_ok (nt:=5) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P27 : Rows midTest 210 1073741824 1 1 38 40 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P28 : Rows midTest 210 1073741824 1 1 40 44 :=
  filtered_ok (nt:=4) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P29 : Rows midTest 210 1073741824 1 1 44 48 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P30 : Rows midTest 210 1073741824 1 1 48 53 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD210P31 : Rows midTest 210 1073741824 1 1 53 59 :=
  plain_ok (nt:=6) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD210P32 : Rows midTest 210 1073741824 1 1 59 69 :=
  plain_ok (nt:=10) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD210P33 : Rows midTest 210 1073741824 1 1 69 83 :=
  plain_ok (nt:=14) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD210P34 : Rows midTest 210 1073741824 1 1 83 109 :=
  plain_ok (nt:=26) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD210P35 : Rows midTest 210 1073741824 1 1 109 173 :=
  plain_ok (nt:=64) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD231P1 : Span midTest 231 1 1 0 2176 :=
  passage64_ok (n:=34) (by decide) (by decide +kernel)

lemma MidD231P3 : Span midTest 1848 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD231P5 : Rows midTest 231 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=414) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P6 : Rows midTest 231 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=269) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P7 : Rows midTest 231 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=192) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P8 : Rows midTest 231 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=146) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P9 : Rows midTest 231 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=116) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P10 : Rows midTest 231 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=95) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P11 : Rows midTest 231 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P12 : Rows midTest 231 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=68) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P13 : Rows midTest 231 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=59) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P14 : Rows midTest 231 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=51) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P15 : Rows midTest 231 1073741824 1 1 13 15 :=
  filtered_ok (nt:=2) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P16 : Rows midTest 231 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P17 : Rows midTest 231 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P18 : Rows midTest 231 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P19 : Rows midTest 231 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P20 : Rows midTest 231 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P21 : Rows midTest 231 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P22 : Rows midTest 231 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P23 : Rows midTest 231 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P24 : Rows midTest 231 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P25 : Rows midTest 231 1073741824 1 1 34 36 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P26 : Rows midTest 231 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P27 : Rows midTest 231 1073741824 1 1 39 42 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P28 : Rows midTest 231 1073741824 1 1 42 46 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P29 : Rows midTest 231 1073741824 1 1 46 51 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD231P30 : Rows midTest 231 1073741824 1 1 51 58 :=
  plain_ok (nt:=7) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD231P31 : Rows midTest 231 1073741824 1 1 58 67 :=
  plain_ok (nt:=9) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD231P32 : Rows midTest 231 1073741824 1 1 67 81 :=
  plain_ok (nt:=14) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD231P33 : Rows midTest 231 1073741824 1 1 81 106 :=
  plain_ok (nt:=25) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD231P34 : Rows midTest 231 1073741824 1 1 106 167 :=
  plain_ok (nt:=61) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD273P1 : Span midTest 273 1 1 0 1984 :=
  passage64_ok (n:=31) (by decide) (by decide +kernel)

lemma MidD273P3 : Span midTest 2184 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD273P5 : Rows midTest 273 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=381) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P6 : Rows midTest 273 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=247) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P7 : Rows midTest 273 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=177) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P8 : Rows midTest 273 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=134) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P9 : Rows midTest 273 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=107) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P10 : Rows midTest 273 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=87) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P11 : Rows midTest 273 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=73) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P12 : Rows midTest 273 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=62) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P13 : Rows midTest 273 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P14 : Rows midTest 273 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P15 : Rows midTest 273 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P16 : Rows midTest 273 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P17 : Rows midTest 273 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P18 : Rows midTest 273 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P19 : Rows midTest 273 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P20 : Rows midTest 273 1073741824 1 1 22 23 :=
  filtered_ok (nt:=1) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P21 : Rows midTest 273 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P22 : Rows midTest 273 1073741824 1 1 25 28 :=
  filtered_ok (nt:=3) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P23 : Rows midTest 273 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P24 : Rows midTest 273 1073741824 1 1 31 35 :=
  filtered_ok (nt:=4) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P25 : Rows midTest 273 1073741824 1 1 35 37 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P26 : Rows midTest 273 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P27 : Rows midTest 273 1073741824 1 1 40 44 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P28 : Rows midTest 273 1073741824 1 1 44 48 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD273P29 : Rows midTest 273 1073741824 1 1 48 54 :=
  plain_ok (nt:=6) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD273P30 : Rows midTest 273 1073741824 1 1 54 63 :=
  plain_ok (nt:=9) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD273P31 : Rows midTest 273 1073741824 1 1 63 76 :=
  plain_ok (nt:=13) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD273P32 : Rows midTest 273 1073741824 1 1 76 100 :=
  plain_ok (nt:=24) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD273P33 : Rows midTest 273 1073741824 1 1 100 158 :=
  plain_ok (nt:=58) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD286P1 : Span midTest 286 1 1 0 1984 :=
  passage64_ok (n:=31) (by decide) (by decide +kernel)

lemma MidD286P3 : Span midTest 2288 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD286P5 : Rows midTest 286 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=372) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P6 : Rows midTest 286 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=242) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P7 : Rows midTest 286 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=173) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P8 : Rows midTest 286 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=131) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P9 : Rows midTest 286 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=104) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P10 : Rows midTest 286 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=85) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P11 : Rows midTest 286 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=71) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P12 : Rows midTest 286 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P13 : Rows midTest 286 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P14 : Rows midTest 286 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=46) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P15 : Rows midTest 286 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P16 : Rows midTest 286 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P17 : Rows midTest 286 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P18 : Rows midTest 286 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P19 : Rows midTest 286 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P20 : Rows midTest 286 1073741824 1 1 21 22 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P21 : Rows midTest 286 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P22 : Rows midTest 286 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P23 : Rows midTest 286 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P24 : Rows midTest 286 1073741824 1 1 29 32 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P25 : Rows midTest 286 1073741824 1 1 32 34 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P26 : Rows midTest 286 1073741824 1 1 34 36 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P27 : Rows midTest 286 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P28 : Rows midTest 286 1073741824 1 1 39 43 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P29 : Rows midTest 286 1073741824 1 1 43 48 :=
  filtered_ok (nt:=5) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD286P30 : Rows midTest 286 1073741824 1 1 48 54 :=
  plain_ok (nt:=6) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD286P31 : Rows midTest 286 1073741824 1 1 54 62 :=
  plain_ok (nt:=8) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD286P32 : Rows midTest 286 1073741824 1 1 62 75 :=
  plain_ok (nt:=13) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD286P33 : Rows midTest 286 1073741824 1 1 75 98 :=
  plain_ok (nt:=23) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD286P34 : Rows midTest 286 1073741824 1 1 98 156 :=
  plain_ok (nt:=58) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD330P1 : Span midTest 330 1 1 0 1856 :=
  passage64_ok (n:=29) (by decide) (by decide +kernel)

lemma MidD330P3 : Span midTest 2640 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD330P5 : Rows midTest 330 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=347) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P6 : Rows midTest 330 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=225) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P7 : Rows midTest 330 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=161) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P8 : Rows midTest 330 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=122) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P9 : Rows midTest 330 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P10 : Rows midTest 330 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P11 : Rows midTest 330 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P12 : Rows midTest 330 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=57) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P13 : Rows midTest 330 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P14 : Rows midTest 330 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P15 : Rows midTest 330 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P16 : Rows midTest 330 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P17 : Rows midTest 330 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P18 : Rows midTest 330 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P19 : Rows midTest 330 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P20 : Rows midTest 330 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P21 : Rows midTest 330 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P22 : Rows midTest 330 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P23 : Rows midTest 330 1073741824 1 1 27 30 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P24 : Rows midTest 330 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P25 : Rows midTest 330 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P26 : Rows midTest 330 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P27 : Rows midTest 330 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P28 : Rows midTest 330 1073741824 1 1 41 45 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD330P29 : Rows midTest 330 1073741824 1 1 45 51 :=
  plain_ok (nt:=6) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD330P30 : Rows midTest 330 1073741824 1 1 51 59 :=
  plain_ok (nt:=8) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD330P31 : Rows midTest 330 1073741824 1 1 59 72 :=
  plain_ok (nt:=13) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD330P32 : Rows midTest 330 1073741824 1 1 72 94 :=
  plain_ok (nt:=22) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD330P33 : Rows midTest 330 1073741824 1 1 94 149 :=
  plain_ok (nt:=55) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD385P1 : Span midTest 385 1 1 0 1728 :=
  passage64_ok (n:=27) (by decide) (by decide +kernel)

lemma MidD385P3 : Span midTest 3080 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD385P5 : Rows midTest 385 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=321) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P6 : Rows midTest 385 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=208) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P7 : Rows midTest 385 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=149) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P8 : Rows midTest 385 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=113) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P9 : Rows midTest 385 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=90) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P10 : Rows midTest 385 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=73) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P11 : Rows midTest 385 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P12 : Rows midTest 385 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P13 : Rows midTest 385 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P14 : Rows midTest 385 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P15 : Rows midTest 385 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P16 : Rows midTest 385 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P17 : Rows midTest 385 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P18 : Rows midTest 385 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P19 : Rows midTest 385 1073741824 1 1 19 20 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P20 : Rows midTest 385 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P21 : Rows midTest 385 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P22 : Rows midTest 385 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P23 : Rows midTest 385 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P24 : Rows midTest 385 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P25 : Rows midTest 385 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P26 : Rows midTest 385 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P27 : Rows midTest 385 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P28 : Rows midTest 385 1073741824 1 1 39 43 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD385P29 : Rows midTest 385 1073741824 1 1 43 49 :=
  plain_ok (nt:=6) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD385P30 : Rows midTest 385 1073741824 1 1 49 56 :=
  plain_ok (nt:=7) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD385P31 : Rows midTest 385 1073741824 1 1 56 68 :=
  plain_ok (nt:=12) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD385P32 : Rows midTest 385 1073741824 1 1 68 89 :=
  plain_ok (nt:=21) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD385P33 : Rows midTest 385 1073741824 1 1 89 141 :=
  plain_ok (nt:=52) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD390P1 : Span midTest 390 1 1 0 1664 :=
  passage64_ok (n:=26) (by decide) (by decide +kernel)

lemma MidD390P3 : Span midTest 3120 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD390P5 : Rows midTest 390 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=319) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P6 : Rows midTest 390 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=207) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P7 : Rows midTest 390 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=148) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P8 : Rows midTest 390 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=112) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P9 : Rows midTest 390 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P10 : Rows midTest 390 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=73) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P11 : Rows midTest 390 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P12 : Rows midTest 390 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P13 : Rows midTest 390 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P14 : Rows midTest 390 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P15 : Rows midTest 390 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P16 : Rows midTest 390 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P17 : Rows midTest 390 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P18 : Rows midTest 390 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P19 : Rows midTest 390 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P20 : Rows midTest 390 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P21 : Rows midTest 390 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P22 : Rows midTest 390 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P23 : Rows midTest 390 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P24 : Rows midTest 390 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P25 : Rows midTest 390 1073741824 1 1 31 33 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P26 : Rows midTest 390 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P27 : Rows midTest 390 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P28 : Rows midTest 390 1073741824 1 1 39 43 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD390P29 : Rows midTest 390 1073741824 1 1 43 48 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD390P30 : Rows midTest 390 1073741824 1 1 48 56 :=
  plain_ok (nt:=8) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD390P31 : Rows midTest 390 1073741824 1 1 56 68 :=
  plain_ok (nt:=12) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD390P32 : Rows midTest 390 1073741824 1 1 68 89 :=
  plain_ok (nt:=21) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD390P33 : Rows midTest 390 1073741824 1 1 89 141 :=
  plain_ok (nt:=52) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD429P1 : Span midTest 429 1 1 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma MidD429P3 : Span midTest 3432 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD429P5 : Rows midTest 429 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=304) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P6 : Rows midTest 429 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=197) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P7 : Rows midTest 429 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=141) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P8 : Rows midTest 429 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=107) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P9 : Rows midTest 429 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=85) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P10 : Rows midTest 429 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=69) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P11 : Rows midTest 429 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P12 : Rows midTest 429 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=50) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P13 : Rows midTest 429 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P14 : Rows midTest 429 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P15 : Rows midTest 429 1073741824 1 1 13 15 :=
  filtered_ok (nt:=2) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P16 : Rows midTest 429 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P17 : Rows midTest 429 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P18 : Rows midTest 429 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P19 : Rows midTest 429 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P20 : Rows midTest 429 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P21 : Rows midTest 429 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P22 : Rows midTest 429 1073741824 1 1 26 30 :=
  filtered_ok (nt:=4) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P23 : Rows midTest 429 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P24 : Rows midTest 429 1073741824 1 1 32 34 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P25 : Rows midTest 429 1073741824 1 1 34 38 :=
  filtered_ok (nt:=4) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P26 : Rows midTest 429 1073741824 1 1 38 42 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD429P27 : Rows midTest 429 1073741824 1 1 42 47 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD429P28 : Rows midTest 429 1073741824 1 1 47 54 :=
  plain_ok (nt:=7) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD429P29 : Rows midTest 429 1073741824 1 1 54 66 :=
  plain_ok (nt:=12) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD429P30 : Rows midTest 429 1073741824 1 1 66 86 :=
  plain_ok (nt:=20) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD429P31 : Rows midTest 429 1073741824 1 1 86 136 :=
  plain_ok (nt:=50) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD455P1 : Span midTest 455 1 1 0 1536 :=
  passage64_ok (n:=24) (by decide) (by decide +kernel)

lemma MidD455P3 : Span midTest 3640 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD455P5 : Rows midTest 455 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=295) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P6 : Rows midTest 455 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=192) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P7 : Rows midTest 455 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=137) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P8 : Rows midTest 455 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=104) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P9 : Rows midTest 455 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=82) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P10 : Rows midTest 455 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=67) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P11 : Rows midTest 455 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P12 : Rows midTest 455 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P13 : Rows midTest 455 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P14 : Rows midTest 455 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P15 : Rows midTest 455 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P16 : Rows midTest 455 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P17 : Rows midTest 455 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P18 : Rows midTest 455 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P19 : Rows midTest 455 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P20 : Rows midTest 455 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P21 : Rows midTest 455 1073741824 1 1 23 26 :=
  filtered_ok (nt:=3) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P22 : Rows midTest 455 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P23 : Rows midTest 455 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P24 : Rows midTest 455 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P25 : Rows midTest 455 1073741824 1 1 34 37 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P26 : Rows midTest 455 1073741824 1 1 37 41 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD455P27 : Rows midTest 455 1073741824 1 1 41 46 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD455P28 : Rows midTest 455 1073741824 1 1 46 53 :=
  plain_ok (nt:=7) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD455P29 : Rows midTest 455 1073741824 1 1 53 65 :=
  plain_ok (nt:=12) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD455P30 : Rows midTest 455 1073741824 1 1 65 84 :=
  plain_ok (nt:=19) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD455P31 : Rows midTest 455 1073741824 1 1 84 134 :=
  plain_ok (nt:=50) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD462P1 : Span midTest 462 1 1 0 1536 :=
  passage64_ok (n:=24) (by decide) (by decide +kernel)

lemma MidD462P3 : Span midTest 3696 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD462P5 : Rows midTest 462 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=293) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P6 : Rows midTest 462 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=190) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P7 : Rows midTest 462 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=136) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P8 : Rows midTest 462 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=103) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P9 : Rows midTest 462 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=82) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P10 : Rows midTest 462 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=67) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P11 : Rows midTest 462 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P12 : Rows midTest 462 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P13 : Rows midTest 462 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P14 : Rows midTest 462 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P15 : Rows midTest 462 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P16 : Rows midTest 462 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P17 : Rows midTest 462 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P18 : Rows midTest 462 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P19 : Rows midTest 462 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P20 : Rows midTest 462 1073741824 1 1 20 21 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P21 : Rows midTest 462 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P22 : Rows midTest 462 1073741824 1 1 23 26 :=
  filtered_ok (nt:=3) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P23 : Rows midTest 462 1073741824 1 1 26 29 :=
  filtered_ok (nt:=3) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P24 : Rows midTest 462 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P25 : Rows midTest 462 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P26 : Rows midTest 462 1073741824 1 1 34 37 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P27 : Rows midTest 462 1073741824 1 1 37 41 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD462P28 : Rows midTest 462 1073741824 1 1 41 46 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD462P29 : Rows midTest 462 1073741824 1 1 46 53 :=
  plain_ok (nt:=7) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD462P30 : Rows midTest 462 1073741824 1 1 53 64 :=
  plain_ok (nt:=11) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD462P31 : Rows midTest 462 1073741824 1 1 64 84 :=
  plain_ok (nt:=20) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD462P32 : Rows midTest 462 1073741824 1 1 84 133 :=
  plain_ok (nt:=49) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD546P1 : Span midTest 546 1 1 0 1408 :=
  passage64_ok (n:=22) (by decide) (by decide +kernel)

lemma MidD546P3 : Rows midTest 546 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=495) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P4 : Rows midTest 546 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=269) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P5 : Rows midTest 546 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=175) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P6 : Rows midTest 546 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=125) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P7 : Rows midTest 546 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=95) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P8 : Rows midTest 546 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=75) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P9 : Rows midTest 546 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P10 : Rows midTest 546 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=51) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P11 : Rows midTest 546 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P12 : Rows midTest 546 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P13 : Rows midTest 546 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P14 : Rows midTest 546 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P15 : Rows midTest 546 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P16 : Rows midTest 546 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P17 : Rows midTest 546 1073741824 1 1 18 19 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P18 : Rows midTest 546 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P19 : Rows midTest 546 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P20 : Rows midTest 546 1073741824 1 1 23 26 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P21 : Rows midTest 546 1073741824 1 1 26 27 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P22 : Rows midTest 546 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P23 : Rows midTest 546 1073741824 1 1 29 32 :=
  filtered_ok (nt:=3) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P24 : Rows midTest 546 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P25 : Rows midTest 546 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD546P26 : Rows midTest 546 1073741824 1 1 38 43 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD546P27 : Rows midTest 546 1073741824 1 1 43 50 :=
  plain_ok (nt:=7) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD546P28 : Rows midTest 546 1073741824 1 1 50 61 :=
  plain_ok (nt:=11) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD546P29 : Rows midTest 546 1073741824 1 1 61 79 :=
  plain_ok (nt:=18) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD546P30 : Rows midTest 546 1073741824 1 1 79 126 :=
  plain_ok (nt:=47) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD715P1 : Span midTest 715 1 1 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma MidD715P3 : Rows midTest 715 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=433) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P4 : Rows midTest 715 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=235) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P5 : Rows midTest 715 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=153) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P6 : Rows midTest 715 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=109) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P7 : Rows midTest 715 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=83) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P8 : Rows midTest 715 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=66) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P9 : Rows midTest 715 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=54) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P10 : Rows midTest 715 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P11 : Rows midTest 715 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P12 : Rows midTest 715 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P13 : Rows midTest 715 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P14 : Rows midTest 715 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P15 : Rows midTest 715 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P16 : Rows midTest 715 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P17 : Rows midTest 715 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P18 : Rows midTest 715 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P19 : Rows midTest 715 1073741824 1 1 21 24 :=
  filtered_ok (nt:=3) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P20 : Rows midTest 715 1073741824 1 1 24 25 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P21 : Rows midTest 715 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P22 : Rows midTest 715 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P23 : Rows midTest 715 1073741824 1 1 29 32 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P24 : Rows midTest 715 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD715P25 : Rows midTest 715 1073741824 1 1 35 40 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD715P26 : Rows midTest 715 1073741824 1 1 40 46 :=
  plain_ok (nt:=6) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD715P27 : Rows midTest 715 1073741824 1 1 46 56 :=
  plain_ok (nt:=10) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD715P28 : Rows midTest 715 1073741824 1 1 56 73 :=
  plain_ok (nt:=17) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD715P29 : Rows midTest 715 1073741824 1 1 73 115 :=
  plain_ok (nt:=42) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD770P1 : Span midTest 770 1 1 0 1216 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma MidD770P3 : Rows midTest 770 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=417) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P4 : Rows midTest 770 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=227) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P5 : Rows midTest 770 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=147) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P6 : Rows midTest 770 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=105) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P7 : Rows midTest 770 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=80) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P8 : Rows midTest 770 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P9 : Rows midTest 770 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P10 : Rows midTest 770 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P11 : Rows midTest 770 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P12 : Rows midTest 770 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P13 : Rows midTest 770 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P14 : Rows midTest 770 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P15 : Rows midTest 770 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P16 : Rows midTest 770 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P17 : Rows midTest 770 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P18 : Rows midTest 770 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P19 : Rows midTest 770 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P20 : Rows midTest 770 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P21 : Rows midTest 770 1073741824 1 1 25 26 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P22 : Rows midTest 770 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P23 : Rows midTest 770 1073741824 1 1 28 31 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P24 : Rows midTest 770 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD770P25 : Rows midTest 770 1073741824 1 1 34 39 :=
  plain_ok (nt:=5) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD770P26 : Rows midTest 770 1073741824 1 1 39 45 :=
  plain_ok (nt:=6) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD770P27 : Rows midTest 770 1073741824 1 1 45 54 :=
  plain_ok (nt:=9) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD770P28 : Rows midTest 770 1073741824 1 1 54 71 :=
  plain_ok (nt:=17) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD770P29 : Rows midTest 770 1073741824 1 1 71 112 :=
  plain_ok (nt:=41) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD858P1 : Span midTest 858 1 1 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma MidD858P3 : Rows midTest 858 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=395) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P4 : Rows midTest 858 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=215) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P5 : Rows midTest 858 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=139) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P6 : Rows midTest 858 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=100) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P7 : Rows midTest 858 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P8 : Rows midTest 858 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P9 : Rows midTest 858 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P10 : Rows midTest 858 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P11 : Rows midTest 858 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P12 : Rows midTest 858 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P13 : Rows midTest 858 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P14 : Rows midTest 858 1073741824 1 1 13 15 :=
  filtered_ok (nt:=2) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P15 : Rows midTest 858 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P16 : Rows midTest 858 1073741824 1 1 16 17 :=
  filtered_ok (nt:=1) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P17 : Rows midTest 858 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P18 : Rows midTest 858 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P19 : Rows midTest 858 1073741824 1 1 21 24 :=
  filtered_ok (nt:=3) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P20 : Rows midTest 858 1073741824 1 1 24 25 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P21 : Rows midTest 858 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P22 : Rows midTest 858 1073741824 1 1 27 30 :=
  filtered_ok (nt:=3) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P23 : Rows midTest 858 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD858P24 : Rows midTest 858 1073741824 1 1 33 37 :=
  plain_ok (nt:=4) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD858P25 : Rows midTest 858 1073741824 1 1 37 43 :=
  plain_ok (nt:=6) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD858P26 : Rows midTest 858 1073741824 1 1 43 52 :=
  plain_ok (nt:=9) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD858P27 : Rows midTest 858 1073741824 1 1 52 68 :=
  plain_ok (nt:=16) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD858P28 : Rows midTest 858 1073741824 1 1 68 108 :=
  plain_ok (nt:=40) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD910P1 : Span midTest 910 1 1 0 1088 :=
  passage64_ok (n:=17) (by decide) (by decide +kernel)

lemma MidD910P3 : Rows midTest 910 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=384) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P4 : Rows midTest 910 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=209) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P5 : Rows midTest 910 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=135) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P6 : Rows midTest 910 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P7 : Rows midTest 910 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=73) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P8 : Rows midTest 910 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P9 : Rows midTest 910 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P10 : Rows midTest 910 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P11 : Rows midTest 910 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=34) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P12 : Rows midTest 910 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P13 : Rows midTest 910 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P14 : Rows midTest 910 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P15 : Rows midTest 910 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P16 : Rows midTest 910 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P17 : Rows midTest 910 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P18 : Rows midTest 910 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P19 : Rows midTest 910 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P20 : Rows midTest 910 1073741824 1 1 22 23 :=
  filtered_ok (nt:=1) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P21 : Rows midTest 910 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P22 : Rows midTest 910 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P23 : Rows midTest 910 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P24 : Rows midTest 910 1073741824 1 1 29 33 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD910P25 : Rows midTest 910 1073741824 1 1 33 37 :=
  plain_ok (nt:=4) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD910P26 : Rows midTest 910 1073741824 1 1 37 42 :=
  plain_ok (nt:=5) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD910P27 : Rows midTest 910 1073741824 1 1 42 51 :=
  plain_ok (nt:=9) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD910P28 : Rows midTest 910 1073741824 1 1 51 67 :=
  plain_ok (nt:=16) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD910P29 : Rows midTest 910 1073741824 1 1 67 106 :=
  plain_ok (nt:=39) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD1001P1 : Span midTest 1001 1 1 0 1088 :=
  passage64_ok (n:=17) (by decide) (by decide +kernel)

lemma MidD1001P3 : Rows midTest 1001 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=366) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P4 : Rows midTest 1001 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=199) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P5 : Rows midTest 1001 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=129) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P6 : Rows midTest 1001 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=92) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P7 : Rows midTest 1001 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=70) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P8 : Rows midTest 1001 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P9 : Rows midTest 1001 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=45) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P10 : Rows midTest 1001 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P11 : Rows midTest 1001 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P12 : Rows midTest 1001 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P13 : Rows midTest 1001 1073741824 1 1 12 14 :=
  filtered_ok (nt:=2) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P14 : Rows midTest 1001 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P15 : Rows midTest 1001 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P16 : Rows midTest 1001 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P17 : Rows midTest 1001 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P18 : Rows midTest 1001 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P19 : Rows midTest 1001 1073741824 1 1 23 24 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P20 : Rows midTest 1001 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P21 : Rows midTest 1001 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P22 : Rows midTest 1001 1073741824 1 1 28 32 :=
  filtered_ok (nt:=4) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1001P23 : Rows midTest 1001 1073741824 1 1 32 36 :=
  plain_ok (nt:=4) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD1001P24 : Rows midTest 1001 1073741824 1 1 36 41 :=
  plain_ok (nt:=5) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD1001P25 : Rows midTest 1001 1073741824 1 1 41 50 :=
  plain_ok (nt:=9) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD1001P26 : Rows midTest 1001 1073741824 1 1 50 65 :=
  plain_ok (nt:=15) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD1001P27 : Rows midTest 1001 1073741824 1 1 65 103 :=
  plain_ok (nt:=38) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD1155P1 : Span midTest 1155 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD1155P3 : Rows midTest 1155 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=340) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P4 : Rows midTest 1155 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=185) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P5 : Rows midTest 1155 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=120) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P6 : Rows midTest 1155 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=86) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P7 : Rows midTest 1155 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=65) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P8 : Rows midTest 1155 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=52) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P9 : Rows midTest 1155 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=42) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P10 : Rows midTest 1155 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P11 : Rows midTest 1155 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=30) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P12 : Rows midTest 1155 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P13 : Rows midTest 1155 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P14 : Rows midTest 1155 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P15 : Rows midTest 1155 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P16 : Rows midTest 1155 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P17 : Rows midTest 1155 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P18 : Rows midTest 1155 1073741824 1 1 19 22 :=
  filtered_ok (nt:=3) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P19 : Rows midTest 1155 1073741824 1 1 22 23 :=
  filtered_ok (nt:=1) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P20 : Rows midTest 1155 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P21 : Rows midTest 1155 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P22 : Rows midTest 1155 1073741824 1 1 27 30 :=
  filtered_ok (nt:=3) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1155P23 : Rows midTest 1155 1073741824 1 1 30 34 :=
  plain_ok (nt:=4) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD1155P24 : Rows midTest 1155 1073741824 1 1 34 39 :=
  plain_ok (nt:=5) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD1155P25 : Rows midTest 1155 1073741824 1 1 39 47 :=
  plain_ok (nt:=8) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD1155P26 : Rows midTest 1155 1073741824 1 1 47 62 :=
  plain_ok (nt:=15) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD1155P27 : Rows midTest 1155 1073741824 1 1 62 98 :=
  plain_ok (nt:=36) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD1365P1 : Span midTest 1365 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD1365P3 : Rows midTest 1365 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=313) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P4 : Rows midTest 1365 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=170) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P5 : Rows midTest 1365 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=110) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P6 : Rows midTest 1365 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=79) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P7 : Rows midTest 1365 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P8 : Rows midTest 1365 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=47) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P9 : Rows midTest 1365 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P10 : Rows midTest 1365 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P11 : Rows midTest 1365 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P12 : Rows midTest 1365 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P13 : Rows midTest 1365 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P14 : Rows midTest 1365 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P15 : Rows midTest 1365 1073741824 1 1 14 16 :=
  filtered_ok (nt:=2) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P16 : Rows midTest 1365 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P17 : Rows midTest 1365 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P18 : Rows midTest 1365 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P19 : Rows midTest 1365 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P20 : Rows midTest 1365 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P21 : Rows midTest 1365 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1365P22 : Rows midTest 1365 1073741824 1 1 28 32 :=
  plain_ok (nt:=4) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD1365P23 : Rows midTest 1365 1073741824 1 1 32 37 :=
  plain_ok (nt:=5) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD1365P24 : Rows midTest 1365 1073741824 1 1 37 45 :=
  plain_ok (nt:=8) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD1365P25 : Rows midTest 1365 1073741824 1 1 45 59 :=
  plain_ok (nt:=14) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD1365P26 : Rows midTest 1365 1073741824 1 1 59 93 :=
  plain_ok (nt:=34) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD1430P1 : Span midTest 1430 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD1430P3 : Rows midTest 1430 1073741824 1 1 2 3 :=
  filtered_ok (nt:=1) (n:=306) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P4 : Rows midTest 1430 1073741824 1 1 3 4 :=
  filtered_ok (nt:=1) (n:=166) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P5 : Rows midTest 1430 1073741824 1 1 4 5 :=
  filtered_ok (nt:=1) (n:=108) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P6 : Rows midTest 1430 1073741824 1 1 5 6 :=
  filtered_ok (nt:=1) (n:=77) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P7 : Rows midTest 1430 1073741824 1 1 6 7 :=
  filtered_ok (nt:=1) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P8 : Rows midTest 1430 1073741824 1 1 7 8 :=
  filtered_ok (nt:=1) (n:=46) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P9 : Rows midTest 1430 1073741824 1 1 8 9 :=
  filtered_ok (nt:=1) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P10 : Rows midTest 1430 1073741824 1 1 9 10 :=
  filtered_ok (nt:=1) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P11 : Rows midTest 1430 1073741824 1 1 10 11 :=
  filtered_ok (nt:=1) (n:=27) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P12 : Rows midTest 1430 1073741824 1 1 11 12 :=
  filtered_ok (nt:=1) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P13 : Rows midTest 1430 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P14 : Rows midTest 1430 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P15 : Rows midTest 1430 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1430P16 : Rows midTest 1430 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

end Neighbours.Sieve
