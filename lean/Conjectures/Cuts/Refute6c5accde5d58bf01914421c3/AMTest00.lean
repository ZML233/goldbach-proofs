import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, AMTest00.
-/
namespace Neighbours.Sieve

lemma MidD1P1 : Span midTest 1 1 1 0 17280 :=
  passage64_ok (n:=270) (by decide) (by decide +kernel)

lemma MidD1P2 : Span midTest 1 1 1 17280 32768 :=
  passage64_ok (n:=242) (by decide) (by decide +kernel)

lemma MidD1P5 : Span midTest 8 1 1 0 11648 :=
  passage64_ok (n:=182) (by decide) (by decide +kernel)

lemma MidD1P7 : Span midTest 27 1 1 0 6336 :=
  passage64_ok (n:=99) (by decide) (by decide +kernel)

lemma MidD1P9 : Span midTest 64 1 1 0 4096 :=
  passage64_ok (n:=64) (by decide) (by decide +kernel)

lemma MidD1P11 : Span midTest 125 1 1 0 2944 :=
  passage64_ok (n:=46) (by decide) (by decide +kernel)

lemma MidD1P13 : Span midTest 216 1 1 0 2240 :=
  passage64_ok (n:=35) (by decide) (by decide +kernel)

lemma MidD1P15 : Span midTest 343 1 1 0 1792 :=
  passage64_ok (n:=28) (by decide) (by decide +kernel)

lemma MidD1P17 : Span midTest 512 1 1 0 1472 :=
  passage64_ok (n:=23) (by decide) (by decide +kernel)

lemma MidD1P19 : Span midTest 729 1 1 0 1216 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma MidD1P21 : Span midTest 1000 1 1 0 1088 :=
  passage64_ok (n:=17) (by decide) (by decide +kernel)

lemma MidD1P23 : Span midTest 1331 1 1 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma MidD1P25 : Span midTest 1728 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma MidD1P27 : Span midTest 2197 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD1P29 : Span midTest 2744 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD1P31 : Span midTest 3375 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD1P33 : Rows midTest 1 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=511) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P34 : Rows midTest 1 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=429) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P35 : Rows midTest 1 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=366) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P36 : Rows midTest 1 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=317) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P37 : Rows midTest 1 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=278) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P38 : Rows midTest 1 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=247) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P39 : Rows midTest 1 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=221) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P40 : Rows midTest 1 1073741824 1 1 30 33 :=
  filtered_ok (nt:=3) (n:=199) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P41 : Rows midTest 1 1073741824 1 1 33 36 :=
  filtered_ok (nt:=3) (n:=172) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P42 : Rows midTest 1 1073741824 1 1 36 39 :=
  filtered_ok (nt:=3) (n:=151) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P43 : Rows midTest 1 1073741824 1 1 39 42 :=
  filtered_ok (nt:=3) (n:=134) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P44 : Rows midTest 1 1073741824 1 1 42 45 :=
  filtered_ok (nt:=3) (n:=120) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P45 : Rows midTest 1 1073741824 1 1 45 48 :=
  filtered_ok (nt:=3) (n:=108) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P46 : Rows midTest 1 1073741824 1 1 48 51 :=
  filtered_ok (nt:=3) (n:=98) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P47 : Rows midTest 1 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=89) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P48 : Rows midTest 1 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=80) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P49 : Rows midTest 1 1073741824 1 1 59 63 :=
  filtered_ok (nt:=4) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P50 : Rows midTest 1 1073741824 1 1 63 67 :=
  filtered_ok (nt:=4) (n:=65) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P51 : Rows midTest 1 1073741824 1 1 67 72 :=
  filtered_ok (nt:=5) (n:=59) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P52 : Rows midTest 1 1073741824 1 1 72 77 :=
  filtered_ok (nt:=5) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P53 : Rows midTest 1 1073741824 1 1 77 83 :=
  filtered_ok (nt:=6) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P54 : Rows midTest 1 1073741824 1 1 83 88 :=
  filtered_ok (nt:=5) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P55 : Rows midTest 1 1073741824 1 1 88 94 :=
  filtered_ok (nt:=6) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P56 : Rows midTest 1 1073741824 1 1 94 102 :=
  filtered_ok (nt:=8) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P57 : Rows midTest 1 1073741824 1 1 102 109 :=
  filtered_ok (nt:=7) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P58 : Rows midTest 1 1073741824 1 1 109 117 :=
  filtered_ok (nt:=8) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P59 : Rows midTest 1 1073741824 1 1 117 127 :=
  filtered_ok (nt:=10) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P60 : Rows midTest 1 1073741824 1 1 127 139 :=
  filtered_ok (nt:=12) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P61 : Rows midTest 1 1073741824 1 1 139 150 :=
  filtered_ok (nt:=11) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P62 : Rows midTest 1 1073741824 1 1 150 162 :=
  filtered_ok (nt:=12) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P63 : Rows midTest 1 1073741824 1 1 162 177 :=
  filtered_ok (nt:=15) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P64 : Rows midTest 1 1073741824 1 1 177 196 :=
  filtered_ok (nt:=19) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P65 : Rows midTest 1 1073741824 1 1 196 221 :=
  filtered_ok (nt:=25) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P66 : Rows midTest 1 1073741824 1 1 221 237 :=
  filtered_ok (nt:=16) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P67 : Rows midTest 1 1073741824 1 1 237 256 :=
  filtered_ok (nt:=19) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P68 : Rows midTest 1 1073741824 1 1 256 280 :=
  filtered_ok (nt:=24) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P69 : Rows midTest 1 1073741824 1 1 280 311 :=
  filtered_ok (nt:=31) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD1P70 : Rows midTest 1 1073741824 1 1 311 351 :=
  plain_ok (nt:=40) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD1P71 : Rows midTest 1 1073741824 1 1 351 407 :=
  plain_ok (nt:=56) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD1P72 : Rows midTest 1 1073741824 1 1 407 493 :=
  plain_ok (nt:=86) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD1P73 : Rows midTest 1 1073741824 1 1 493 646 :=
  plain_ok (nt:=153) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD1P74 : Rows midTest 1 1073741824 1 1 646 1024 :=
  plain_ok (nt:=378) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD2P1 : Span midTest 2 1 1 0 17280 :=
  passage64_ok (n:=270) (by decide) (by decide +kernel)

lemma MidD2P2 : Span midTest 2 1 1 17280 23232 :=
  passage64_ok (n:=93) (by decide) (by decide +kernel)

lemma MidD2P5 : Span midTest 16 1 1 0 8192 :=
  passage64_ok (n:=128) (by decide) (by decide +kernel)

lemma MidD2P7 : Span midTest 54 1 1 0 4480 :=
  passage64_ok (n:=70) (by decide) (by decide +kernel)

lemma MidD2P9 : Span midTest 128 1 1 0 2944 :=
  passage64_ok (n:=46) (by decide) (by decide +kernel)

lemma MidD2P11 : Span midTest 250 1 1 0 2112 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma MidD2P13 : Span midTest 432 1 1 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma MidD2P15 : Span midTest 686 1 1 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma MidD2P17 : Span midTest 1024 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD2P19 : Span midTest 1458 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD2P21 : Span midTest 2000 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma MidD2P23 : Span midTest 2662 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD2P25 : Span midTest 3456 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD2P27 : Rows midTest 2 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=494) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P28 : Rows midTest 2 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=442) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P29 : Rows midTest 2 1073741824 1 1 15 17 :=
  filtered_ok (nt:=2) (n:=398) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P30 : Rows midTest 2 1073741824 1 1 17 19 :=
  filtered_ok (nt:=2) (n:=330) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P31 : Rows midTest 2 1073741824 1 1 19 21 :=
  filtered_ok (nt:=2) (n:=279) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P32 : Rows midTest 2 1073741824 1 1 21 23 :=
  filtered_ok (nt:=2) (n:=240) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P33 : Rows midTest 2 1073741824 1 1 23 25 :=
  filtered_ok (nt:=2) (n:=210) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P34 : Rows midTest 2 1073741824 1 1 25 27 :=
  filtered_ok (nt:=2) (n:=185) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P35 : Rows midTest 2 1073741824 1 1 27 29 :=
  filtered_ok (nt:=2) (n:=165) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P36 : Rows midTest 2 1073741824 1 1 29 31 :=
  filtered_ok (nt:=2) (n:=148) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P37 : Rows midTest 2 1073741824 1 1 31 34 :=
  filtered_ok (nt:=3) (n:=134) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P38 : Rows midTest 2 1073741824 1 1 34 37 :=
  filtered_ok (nt:=3) (n:=116) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P39 : Rows midTest 2 1073741824 1 1 37 40 :=
  filtered_ok (nt:=3) (n:=102) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P40 : Rows midTest 2 1073741824 1 1 40 43 :=
  filtered_ok (nt:=3) (n:=91) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P41 : Rows midTest 2 1073741824 1 1 43 46 :=
  filtered_ok (nt:=3) (n:=82) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P42 : Rows midTest 2 1073741824 1 1 46 49 :=
  filtered_ok (nt:=3) (n:=74) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P43 : Rows midTest 2 1073741824 1 1 49 53 :=
  filtered_ok (nt:=4) (n:=67) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P44 : Rows midTest 2 1073741824 1 1 53 57 :=
  filtered_ok (nt:=4) (n:=60) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P45 : Rows midTest 2 1073741824 1 1 57 61 :=
  filtered_ok (nt:=4) (n:=53) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P46 : Rows midTest 2 1073741824 1 1 61 66 :=
  filtered_ok (nt:=5) (n:=48) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P47 : Rows midTest 2 1073741824 1 1 66 70 :=
  filtered_ok (nt:=4) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P48 : Rows midTest 2 1073741824 1 1 70 75 :=
  filtered_ok (nt:=5) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P49 : Rows midTest 2 1073741824 1 1 75 81 :=
  filtered_ok (nt:=6) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P50 : Rows midTest 2 1073741824 1 1 81 87 :=
  filtered_ok (nt:=6) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P51 : Rows midTest 2 1073741824 1 1 87 93 :=
  filtered_ok (nt:=6) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P52 : Rows midTest 2 1073741824 1 1 93 101 :=
  filtered_ok (nt:=8) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P53 : Rows midTest 2 1073741824 1 1 101 111 :=
  filtered_ok (nt:=10) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P54 : Rows midTest 2 1073741824 1 1 111 119 :=
  filtered_ok (nt:=8) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P55 : Rows midTest 2 1073741824 1 1 119 128 :=
  filtered_ok (nt:=9) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P56 : Rows midTest 2 1073741824 1 1 128 140 :=
  filtered_ok (nt:=12) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P57 : Rows midTest 2 1073741824 1 1 140 156 :=
  filtered_ok (nt:=16) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P58 : Rows midTest 2 1073741824 1 1 156 176 :=
  filtered_ok (nt:=20) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P59 : Rows midTest 2 1073741824 1 1 176 188 :=
  filtered_ok (nt:=12) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P60 : Rows midTest 2 1073741824 1 1 188 204 :=
  filtered_ok (nt:=16) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P61 : Rows midTest 2 1073741824 1 1 204 223 :=
  filtered_ok (nt:=19) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P62 : Rows midTest 2 1073741824 1 1 223 247 :=
  filtered_ok (nt:=24) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD2P63 : Rows midTest 2 1073741824 1 1 247 278 :=
  plain_ok (nt:=31) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD2P64 : Rows midTest 2 1073741824 1 1 278 323 :=
  plain_ok (nt:=45) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD2P65 : Rows midTest 2 1073741824 1 1 323 391 :=
  plain_ok (nt:=68) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD2P66 : Rows midTest 2 1073741824 1 1 391 512 :=
  plain_ok (nt:=121) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD2P67 : Rows midTest 2 1073741824 1 1 512 813 :=
  plain_ok (nt:=301) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD3P1 : Span midTest 3 1 1 0 17280 :=
  passage64_ok (n:=270) (by decide) (by decide +kernel)

lemma MidD3P2 : Span midTest 3 1 1 17280 18944 :=
  passage64_ok (n:=26) (by decide) (by decide +kernel)

lemma MidD3P5 : Span midTest 24 1 1 0 6720 :=
  passage64_ok (n:=105) (by decide) (by decide +kernel)

lemma MidD3P7 : Span midTest 81 1 1 0 3648 :=
  passage64_ok (n:=57) (by decide) (by decide +kernel)

lemma MidD3P9 : Span midTest 192 1 1 0 2368 :=
  passage64_ok (n:=37) (by decide) (by decide +kernel)

lemma MidD3P11 : Span midTest 375 1 1 0 1728 :=
  passage64_ok (n:=27) (by decide) (by decide +kernel)

lemma MidD3P13 : Span midTest 648 1 1 0 1344 :=
  passage64_ok (n:=21) (by decide) (by decide +kernel)

lemma MidD3P15 : Span midTest 1029 1 1 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma MidD3P17 : Span midTest 1536 1 1 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma MidD3P19 : Span midTest 2187 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma MidD3P21 : Span midTest 3000 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma MidD3P23 : Span midTest 3993 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma MidD3P25 : Rows midTest 3 1073741824 1 1 12 13 :=
  filtered_ok (nt:=1) (n:=455) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P26 : Rows midTest 3 1073741824 1 1 13 14 :=
  filtered_ok (nt:=1) (n:=403) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P27 : Rows midTest 3 1073741824 1 1 14 15 :=
  filtered_ok (nt:=1) (n:=361) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P28 : Rows midTest 3 1073741824 1 1 15 16 :=
  filtered_ok (nt:=1) (n:=325) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P29 : Rows midTest 3 1073741824 1 1 16 18 :=
  filtered_ok (nt:=2) (n:=295) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P30 : Rows midTest 3 1073741824 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=247) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P31 : Rows midTest 3 1073741824 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=211) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P32 : Rows midTest 3 1073741824 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=183) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P33 : Rows midTest 3 1073741824 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=160) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P34 : Rows midTest 3 1073741824 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=142) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P35 : Rows midTest 3 1073741824 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=127) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P36 : Rows midTest 3 1073741824 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=115) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P37 : Rows midTest 3 1073741824 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=104) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P38 : Rows midTest 3 1073741824 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=91) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P39 : Rows midTest 3 1073741824 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=80) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P40 : Rows midTest 3 1073741824 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=72) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P41 : Rows midTest 3 1073741824 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=64) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P42 : Rows midTest 3 1073741824 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=58) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P43 : Rows midTest 3 1073741824 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=51) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P44 : Rows midTest 3 1073741824 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=46) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P45 : Rows midTest 3 1073741824 1 1 59 63 :=
  filtered_ok (nt:=4) (n:=41) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P46 : Rows midTest 3 1073741824 1 1 63 68 :=
  filtered_ok (nt:=5) (n:=37) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P47 : Rows midTest 3 1073741824 1 1 68 74 :=
  filtered_ok (nt:=6) (n:=33) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P48 : Rows midTest 3 1073741824 1 1 74 79 :=
  filtered_ok (nt:=5) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P49 : Rows midTest 3 1073741824 1 1 79 86 :=
  filtered_ok (nt:=7) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P50 : Rows midTest 3 1073741824 1 1 86 94 :=
  filtered_ok (nt:=8) (n:=23) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P51 : Rows midTest 3 1073741824 1 1 94 100 :=
  filtered_ok (nt:=6) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P52 : Rows midTest 3 1073741824 1 1 100 108 :=
  filtered_ok (nt:=8) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P53 : Rows midTest 3 1073741824 1 1 108 117 :=
  filtered_ok (nt:=9) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P54 : Rows midTest 3 1073741824 1 1 117 129 :=
  filtered_ok (nt:=12) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P55 : Rows midTest 3 1073741824 1 1 129 144 :=
  filtered_ok (nt:=15) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P56 : Rows midTest 3 1073741824 1 1 144 153 :=
  filtered_ok (nt:=9) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P57 : Rows midTest 3 1073741824 1 1 153 165 :=
  filtered_ok (nt:=12) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P58 : Rows midTest 3 1073741824 1 1 165 178 :=
  filtered_ok (nt:=13) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P59 : Rows midTest 3 1073741824 1 1 178 195 :=
  filtered_ok (nt:=17) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P60 : Rows midTest 3 1073741824 1 1 195 216 :=
  filtered_ok (nt:=21) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma MidD3P61 : Rows midTest 3 1073741824 1 1 216 243 :=
  plain_ok (nt:=27) (n:=5) (by decide +kernel) (by decide +kernel)

lemma MidD3P62 : Rows midTest 3 1073741824 1 1 243 282 :=
  plain_ok (nt:=39) (n:=4) (by decide +kernel) (by decide +kernel)

lemma MidD3P63 : Rows midTest 3 1073741824 1 1 282 342 :=
  plain_ok (nt:=60) (n:=3) (by decide +kernel) (by decide +kernel)

lemma MidD3P64 : Rows midTest 3 1073741824 1 1 342 448 :=
  plain_ok (nt:=106) (n:=2) (by decide +kernel) (by decide +kernel)

lemma MidD3P65 : Rows midTest 3 1073741824 1 1 448 711 :=
  plain_ok (nt:=263) (n:=1) (by decide +kernel) (by decide +kernel)

lemma MidD5P1 : Span midTest 5 1 1 0 14656 :=
  passage64_ok (n:=229) (by decide) (by decide +kernel)

lemma MidD5P3 : Span midTest 40 1 1 0 5184 :=
  passage64_ok (n:=81) (by decide) (by decide +kernel)

lemma MidD5P5 : Span midTest 135 1 1 0 2880 :=
  passage64_ok (n:=45) (by decide) (by decide +kernel)

end Neighbours.Sieve
