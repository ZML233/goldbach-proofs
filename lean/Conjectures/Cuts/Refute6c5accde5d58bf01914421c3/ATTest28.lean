import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest28.
-/
namespace Neighbours.Sieve

lemma TEvenCP31 : Span rapid 960 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenCP32 : Span rapid 960 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenCP33 : Span rapid 960 154 evenMask 1536 1792 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenCP37 : Span rapid 1875 154 evenMask 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma TEvenCP39 : Span rapid 3240 154 evenMask 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma TEvenCP41 : Rows rapid 15 70368744177664 154 evenMask 7 8 :=
  filtered_ok (nt:=1) (n:=760) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP42 : Span rapid 7680 154 evenMask 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma TEvenCP44 : Span rapid 10935 154 evenMask 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma TEvenCP46 : Span rapid 15000 154 evenMask 0 448 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenCP48 : Rows rapid 15 70368744177664 154 evenMask 11 12 :=
  filtered_ok (nt:=1) (n:=386) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP49 : Span rapid 25920 154 evenMask 0 384 :=
  passage64_ok (n:=6) (by decide) (by decide +kernel)

lemma TEvenCP51 : Rows rapid 15 70368744177664 154 evenMask 13 14 :=
  filtered_ok (nt:=1) (n:=301) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP52 : Rows rapid 15 70368744177664 154 evenMask 14 15 :=
  filtered_ok (nt:=1) (n:=269) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP53 : Rows rapid 15 70368744177664 154 evenMask 15 16 :=
  filtered_ok (nt:=1) (n:=243) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP54 : Span rapid 61440 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenCP56 : Rows rapid 15 70368744177664 154 evenMask 17 19 :=
  filtered_ok (nt:=2) (n:=201) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP57 : Rows rapid 15 70368744177664 154 evenMask 19 21 :=
  filtered_ok (nt:=2) (n:=170) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP58 : Rows rapid 15 70368744177664 154 evenMask 21 23 :=
  filtered_ok (nt:=2) (n:=147) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP59 : Rows rapid 15 70368744177664 154 evenMask 23 25 :=
  filtered_ok (nt:=2) (n:=128) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP60 : Rows rapid 15 70368744177664 154 evenMask 25 27 :=
  filtered_ok (nt:=2) (n:=113) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP61 : Rows rapid 15 70368744177664 154 evenMask 27 29 :=
  filtered_ok (nt:=2) (n:=101) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP62 : Rows rapid 15 70368744177664 154 evenMask 29 31 :=
  filtered_ok (nt:=2) (n:=91) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP63 : Rows rapid 15 70368744177664 154 evenMask 31 34 :=
  filtered_ok (nt:=3) (n:=82) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP64 : Rows rapid 15 70368744177664 154 evenMask 34 37 :=
  filtered_ok (nt:=3) (n:=71) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP65 : Rows rapid 15 70368744177664 154 evenMask 37 40 :=
  filtered_ok (nt:=3) (n:=63) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP66 : Rows rapid 15 70368744177664 154 evenMask 40 43 :=
  filtered_ok (nt:=3) (n:=56) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP67 : Rows rapid 15 70368744177664 154 evenMask 43 46 :=
  filtered_ok (nt:=3) (n:=50) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP68 : Rows rapid 15 70368744177664 154 evenMask 46 50 :=
  filtered_ok (nt:=4) (n:=46) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP69 : Rows rapid 15 70368744177664 154 evenMask 50 54 :=
  filtered_ok (nt:=4) (n:=40) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP70 : Rows rapid 15 70368744177664 154 evenMask 54 58 :=
  filtered_ok (nt:=4) (n:=36) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP71 : Rows rapid 15 70368744177664 154 evenMask 58 62 :=
  filtered_ok (nt:=4) (n:=32) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP72 : Rows rapid 15 70368744177664 154 evenMask 62 67 :=
  filtered_ok (nt:=5) (n:=29) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP73 : Rows rapid 15 70368744177664 154 evenMask 67 72 :=
  filtered_ok (nt:=5) (n:=26) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP74 : Rows rapid 15 70368744177664 154 evenMask 72 77 :=
  filtered_ok (nt:=5) (n:=24) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP75 : Rows rapid 15 70368744177664 154 evenMask 77 83 :=
  filtered_ok (nt:=6) (n:=21) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP76 : Rows rapid 15 70368744177664 154 evenMask 83 89 :=
  filtered_ok (nt:=6) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP77 : Rows rapid 15 70368744177664 154 evenMask 89 95 :=
  filtered_ok (nt:=6) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP78 : Rows rapid 15 70368744177664 154 evenMask 95 102 :=
  filtered_ok (nt:=7) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP79 : Rows rapid 15 70368744177664 154 evenMask 102 109 :=
  filtered_ok (nt:=7) (n:=14) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP80 : Rows rapid 15 70368744177664 154 evenMask 109 117 :=
  filtered_ok (nt:=8) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP81 : Rows rapid 15 70368744177664 154 evenMask 117 125 :=
  filtered_ok (nt:=8) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP82 : Rows rapid 15 70368744177664 154 evenMask 125 134 :=
  filtered_ok (nt:=9) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP83 : Rows rapid 15 70368744177664 154 evenMask 134 143 :=
  filtered_ok (nt:=9) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP84 : Rows rapid 15 70368744177664 154 evenMask 143 153 :=
  filtered_ok (nt:=10) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP85 : Rows rapid 15 70368744177664 154 evenMask 153 164 :=
  filtered_ok (nt:=11) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP86 : Rows rapid 15 70368744177664 154 evenMask 164 175 :=
  filtered_ok (nt:=11) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP87 : Rows rapid 15 70368744177664 154 evenMask 175 187 :=
  filtered_ok (nt:=12) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP88 : Rows rapid 15 70368744177664 154 evenMask 187 200 :=
  filtered_ok (nt:=13) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP89 : Rows rapid 15 70368744177664 154 evenMask 200 214 :=
  filtered_ok (nt:=14) (n:=5) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP90 : Rows rapid 15 70368744177664 154 evenMask 214 229 :=
  filtered_ok (nt:=15) (n:=5) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP91 : Rows rapid 15 70368744177664 154 evenMask 229 244 :=
  filtered_ok (nt:=15) (n:=5) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenCP92 : Rows rapid 15 70368744177664 154 evenMask 244 260 :=
  plain_ok (nt:=16) (n:=568) (by decide +kernel) (by decide +kernel)

lemma TEvenCP93 : Rows rapid 15 70368744177664 154 evenMask 260 277 :=
  plain_ok (nt:=17) (n:=516) (by decide +kernel) (by decide +kernel)

lemma TEvenCP94 : Rows rapid 15 70368744177664 154 evenMask 277 296 :=
  plain_ok (nt:=19) (n:=469) (by decide +kernel) (by decide +kernel)

lemma TEvenCP95 : Rows rapid 15 70368744177664 154 evenMask 296 316 :=
  plain_ok (nt:=20) (n:=425) (by decide +kernel) (by decide +kernel)

lemma TEvenCP96 : Rows rapid 15 70368744177664 154 evenMask 316 338 :=
  plain_ok (nt:=22) (n:=385) (by decide +kernel) (by decide +kernel)

lemma TEvenCP97 : Rows rapid 15 70368744177664 154 evenMask 338 361 :=
  plain_ok (nt:=23) (n:=348) (by decide +kernel) (by decide +kernel)

lemma TEvenCP98 : Rows rapid 15 70368744177664 154 evenMask 361 385 :=
  plain_ok (nt:=24) (n:=315) (by decide +kernel) (by decide +kernel)

lemma TEvenCP99 : Rows rapid 15 70368744177664 154 evenMask 385 411 :=
  plain_ok (nt:=26) (n:=286) (by decide +kernel) (by decide +kernel)

lemma TEvenCP100 : Rows rapid 15 70368744177664 154 evenMask 411 439 :=
  plain_ok (nt:=28) (n:=259) (by decide +kernel) (by decide +kernel)

lemma TEvenCP101 : Rows rapid 15 70368744177664 154 evenMask 439 468 :=
  plain_ok (nt:=29) (n:=235) (by decide +kernel) (by decide +kernel)

lemma TEvenCP102 : Rows rapid 15 70368744177664 154 evenMask 468 500 :=
  plain_ok (nt:=32) (n:=213) (by decide +kernel) (by decide +kernel)

lemma TEvenCP103 : Rows rapid 15 70368744177664 154 evenMask 500 534 :=
  plain_ok (nt:=34) (n:=193) (by decide +kernel) (by decide +kernel)

lemma TEvenCP104 : Rows rapid 15 70368744177664 154 evenMask 534 569 :=
  plain_ok (nt:=35) (n:=175) (by decide +kernel) (by decide +kernel)

lemma TEvenCP105 : Rows rapid 15 70368744177664 154 evenMask 569 607 :=
  plain_ok (nt:=38) (n:=159) (by decide +kernel) (by decide +kernel)

lemma TEvenCP106 : Rows rapid 15 70368744177664 154 evenMask 607 650 :=
  plain_ok (nt:=43) (n:=144) (by decide +kernel) (by decide +kernel)

lemma TEvenCP107 : Rows rapid 15 70368744177664 154 evenMask 650 692 :=
  plain_ok (nt:=42) (n:=130) (by decide +kernel) (by decide +kernel)

lemma TEvenCP108 : Rows rapid 15 70368744177664 154 evenMask 692 739 :=
  plain_ok (nt:=47) (n:=118) (by decide +kernel) (by decide +kernel)

lemma TEvenCP109 : Rows rapid 15 70368744177664 154 evenMask 739 788 :=
  plain_ok (nt:=49) (n:=107) (by decide +kernel) (by decide +kernel)

lemma TEvenCP110 : Rows rapid 15 70368744177664 154 evenMask 788 840 :=
  plain_ok (nt:=52) (n:=97) (by decide +kernel) (by decide +kernel)

lemma TEvenCP111 : Rows rapid 15 70368744177664 154 evenMask 840 902 :=
  plain_ok (nt:=62) (n:=88) (by decide +kernel) (by decide +kernel)

lemma TEvenCP112 : Rows rapid 15 70368744177664 154 evenMask 902 968 :=
  plain_ok (nt:=66) (n:=79) (by decide +kernel) (by decide +kernel)

lemma TEvenCP113 : Rows rapid 15 70368744177664 154 evenMask 968 1036 :=
  plain_ok (nt:=68) (n:=71) (by decide +kernel) (by decide +kernel)

lemma TEvenCP114 : Rows rapid 15 70368744177664 154 evenMask 1036 1105 :=
  plain_ok (nt:=69) (n:=64) (by decide +kernel) (by decide +kernel)

lemma TEvenCP115 : Rows rapid 15 70368744177664 154 evenMask 1105 1187 :=
  plain_ok (nt:=82) (n:=58) (by decide +kernel) (by decide +kernel)

lemma TEvenCP116 : Rows rapid 15 70368744177664 154 evenMask 1187 1268 :=
  plain_ok (nt:=81) (n:=52) (by decide +kernel) (by decide +kernel)

lemma TEvenCP117 : Rows rapid 15 70368744177664 154 evenMask 1268 1364 :=
  plain_ok (nt:=96) (n:=47) (by decide +kernel) (by decide +kernel)

lemma TEvenCP118 : Rows rapid 15 70368744177664 154 evenMask 1364 1456 :=
  plain_ok (nt:=92) (n:=42) (by decide +kernel) (by decide +kernel)

lemma TEvenCP119 : Rows rapid 15 70368744177664 154 evenMask 1456 1565 :=
  plain_ok (nt:=109) (n:=38) (by decide +kernel) (by decide +kernel)

lemma TEvenCP120 : Rows rapid 15 70368744177664 154 evenMask 1565 1697 :=
  plain_ok (nt:=132) (n:=34) (by decide +kernel) (by decide +kernel)

lemma TEvenCP121 : Rows rapid 15 70368744177664 154 evenMask 1697 1816 :=
  plain_ok (nt:=119) (n:=30) (by decide +kernel) (by decide +kernel)

lemma TEvenCP122 : Rows rapid 15 70368744177664 154 evenMask 1816 1958 :=
  plain_ok (nt:=142) (n:=27) (by decide +kernel) (by decide +kernel)

lemma TEvenCP123 : Rows rapid 15 70368744177664 154 evenMask 1958 2133 :=
  plain_ok (nt:=175) (n:=24) (by decide +kernel) (by decide +kernel)

lemma TEvenCP124 : Rows rapid 15 70368744177664 154 evenMask 2133 2273 :=
  plain_ok (nt:=140) (n:=21) (by decide +kernel) (by decide +kernel)

lemma TEvenCP125 : Rows rapid 15 70368744177664 154 evenMask 2273 2438 :=
  plain_ok (nt:=165) (n:=19) (by decide +kernel) (by decide +kernel)

lemma TEvenCP126 : Rows rapid 15 70368744177664 154 evenMask 2438 2637 :=
  plain_ok (nt:=199) (n:=17) (by decide +kernel) (by decide +kernel)

lemma TEvenCP127 : Rows rapid 15 70368744177664 154 evenMask 2637 2882 :=
  plain_ok (nt:=245) (n:=15) (by decide +kernel) (by decide +kernel)

lemma TEvenCP128 : Rows rapid 15 70368744177664 154 evenMask 2882 3194 :=
  plain_ok (nt:=312) (n:=13) (by decide +kernel) (by decide +kernel)

lemma TEvenCP129 : Rows rapid 15 70368744177664 154 evenMask 3194 3578 :=
  plain_ok (nt:=384) (n:=11) (by decide +kernel) (by decide +kernel)

lemma TEvenCP130 : Rows rapid 15 70368744177664 154 evenMask 3578 3607 :=
  plain_ok (nt:=29) (n:=10) (by decide +kernel) (by decide +kernel)

lemma TEvenCP131 : Rows rapid 15 70368744177664 154 evenMask 3607 3870 :=
  plain_ok (nt:=263) (n:=9) (by decide +kernel) (by decide +kernel)

lemma TEvenCP132 : Rows rapid 15 70368744177664 154 evenMask 3870 4186 :=
  plain_ok (nt:=316) (n:=8) (by decide +kernel) (by decide +kernel)

lemma TEvenCP133 : Rows rapid 15 70368744177664 154 evenMask 4186 4570 :=
  plain_ok (nt:=384) (n:=7) (by decide +kernel) (by decide +kernel)

lemma TEvenCP134 : Rows rapid 15 70368744177664 154 evenMask 4570 4575 :=
  plain_ok (nt:=5) (n:=7) (by decide +kernel) (by decide +kernel)

lemma TEvenCP135 : Rows rapid 15 70368744177664 154 evenMask 4575 4959 :=
  plain_ok (nt:=384) (n:=6) (by decide +kernel) (by decide +kernel)

lemma TEvenCP136 : Rows rapid 15 70368744177664 154 evenMask 4959 5070 :=
  plain_ok (nt:=111) (n:=6) (by decide +kernel) (by decide +kernel)

lemma TEvenCP137 : Rows rapid 15 70368744177664 154 evenMask 5070 5454 :=
  plain_ok (nt:=384) (n:=5) (by decide +kernel) (by decide +kernel)

lemma TEvenCP138 : Rows rapid 15 70368744177664 154 evenMask 5454 5726 :=
  plain_ok (nt:=272) (n:=5) (by decide +kernel) (by decide +kernel)

lemma TEvenCP139 : Rows rapid 15 70368744177664 154 evenMask 5726 6110 :=
  plain_ok (nt:=384) (n:=4) (by decide +kernel) (by decide +kernel)

lemma TEvenCP140 : Rows rapid 15 70368744177664 154 evenMask 6110 6494 :=
  plain_ok (nt:=384) (n:=4) (by decide +kernel) (by decide +kernel)

lemma TEvenCP141 : Rows rapid 15 70368744177664 154 evenMask 6494 6644 :=
  plain_ok (nt:=150) (n:=4) (by decide +kernel) (by decide +kernel)

lemma TEvenCP142 : Rows rapid 15 70368744177664 154 evenMask 6644 7028 :=
  plain_ok (nt:=384) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenCP143 : Rows rapid 15 70368744177664 154 evenMask 7028 7412 :=
  plain_ok (nt:=384) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenCP144 : Rows rapid 15 70368744177664 154 evenMask 7412 7796 :=
  plain_ok (nt:=384) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenCP145 : Rows rapid 15 70368744177664 154 evenMask 7796 8048 :=
  plain_ok (nt:=252) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenCP146 : Rows rapid 15 70368744177664 154 evenMask 8048 8432 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP147 : Rows rapid 15 70368744177664 154 evenMask 8432 8816 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP148 : Rows rapid 15 70368744177664 154 evenMask 8816 9200 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP149 : Rows rapid 15 70368744177664 154 evenMask 9200 9584 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP150 : Rows rapid 15 70368744177664 154 evenMask 9584 9968 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP151 : Rows rapid 15 70368744177664 154 evenMask 9968 10352 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP152 : Rows rapid 15 70368744177664 154 evenMask 10352 10546 :=
  plain_ok (nt:=194) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenCP153 : Rows rapid 15 70368744177664 154 evenMask 10546 10930 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP154 : Rows rapid 15 70368744177664 154 evenMask 10930 11314 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP155 : Rows rapid 15 70368744177664 154 evenMask 11314 11698 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP156 : Rows rapid 15 70368744177664 154 evenMask 11698 12082 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP157 : Rows rapid 15 70368744177664 154 evenMask 12082 12466 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP158 : Rows rapid 15 70368744177664 154 evenMask 12466 12850 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP159 : Rows rapid 15 70368744177664 154 evenMask 12850 13234 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP160 : Rows rapid 15 70368744177664 154 evenMask 13234 13618 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP161 : Rows rapid 15 70368744177664 154 evenMask 13618 14002 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP162 : Rows rapid 15 70368744177664 154 evenMask 14002 14386 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP163 : Rows rapid 15 70368744177664 154 evenMask 14386 14770 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP164 : Rows rapid 15 70368744177664 154 evenMask 14770 15154 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP165 : Rows rapid 15 70368744177664 154 evenMask 15154 15538 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP166 : Rows rapid 15 70368744177664 154 evenMask 15538 15922 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP167 : Rows rapid 15 70368744177664 154 evenMask 15922 16306 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP168 : Rows rapid 15 70368744177664 154 evenMask 16306 16690 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenCP169 : Rows rapid 15 70368744177664 154 evenMask 16690 16741 :=
  plain_ok (nt:=51) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP1 : Span rapid 30 154 evenMask 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenDP2 : Span rapid 30 154 evenMask 1600 3200 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenDP3 : Span rapid 30 154 evenMask 3200 4800 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenDP4 : Span rapid 30 154 evenMask 4800 6400 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenDP5 : Span rapid 30 154 evenMask 6400 8000 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenDP6 : Span rapid 30 154 evenMask 8000 9600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenDP7 : Span rapid 30 154 evenMask 9600 9984 :=
  passage64_ok (n:=6) (by decide) (by decide +kernel)

lemma TEvenDP15 : Span rapid 240 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenDP16 : Span rapid 240 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenDP17 : Span rapid 240 154 evenMask 1536 2304 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

end Neighbours.Sieve
