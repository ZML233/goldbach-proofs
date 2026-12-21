import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest29.
-/
namespace Neighbours.Sieve

lemma TEvenDP18 : Span rapid 240 154 evenMask 2304 3072 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenDP19 : Span rapid 240 154 evenMask 3072 3520 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenDP25 : Span rapid 810 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenDP26 : Span rapid 810 154 evenMask 1024 1920 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma TEvenDP29 : Span rapid 1920 154 evenMask 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma TEvenDP31 : Span rapid 3750 154 evenMask 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma TEvenDP33 : Span rapid 6480 154 evenMask 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma TEvenDP35 : Rows rapid 30 70368744177664 154 evenMask 7 8 :=
  filtered_ok (nt:=1) (n:=537) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP36 : Span rapid 15360 154 evenMask 0 448 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenDP38 : Span rapid 21870 154 evenMask 0 384 :=
  passage64_ok (n:=6) (by decide) (by decide +kernel)

lemma TEvenDP40 : Span rapid 30000 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenDP42 : Rows rapid 30 70368744177664 154 evenMask 11 12 :=
  filtered_ok (nt:=1) (n:=273) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP43 : Span rapid 51840 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenDP45 : Span rapid 65910 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenDP47 : Rows rapid 30 70368744177664 154 evenMask 14 15 :=
  filtered_ok (nt:=1) (n:=190) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP48 : Rows rapid 30 70368744177664 154 evenMask 15 16 :=
  filtered_ok (nt:=1) (n:=172) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP49 : Rows rapid 30 70368744177664 154 evenMask 16 18 :=
  filtered_ok (nt:=2) (n:=156) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP50 : Rows rapid 30 70368744177664 154 evenMask 18 20 :=
  filtered_ok (nt:=2) (n:=131) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP51 : Rows rapid 30 70368744177664 154 evenMask 20 22 :=
  filtered_ok (nt:=2) (n:=112) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP52 : Rows rapid 30 70368744177664 154 evenMask 22 24 :=
  filtered_ok (nt:=2) (n:=97) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP53 : Rows rapid 30 70368744177664 154 evenMask 24 26 :=
  filtered_ok (nt:=2) (n:=85) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP54 : Rows rapid 30 70368744177664 154 evenMask 26 28 :=
  filtered_ok (nt:=2) (n:=76) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP55 : Rows rapid 30 70368744177664 154 evenMask 28 30 :=
  filtered_ok (nt:=2) (n:=68) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP56 : Rows rapid 30 70368744177664 154 evenMask 30 32 :=
  filtered_ok (nt:=2) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP57 : Rows rapid 30 70368744177664 154 evenMask 32 35 :=
  filtered_ok (nt:=3) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP58 : Rows rapid 30 70368744177664 154 evenMask 35 38 :=
  filtered_ok (nt:=3) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP59 : Rows rapid 30 70368744177664 154 evenMask 38 41 :=
  filtered_ok (nt:=3) (n:=43) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP60 : Rows rapid 30 70368744177664 154 evenMask 41 44 :=
  filtered_ok (nt:=3) (n:=38) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP61 : Rows rapid 30 70368744177664 154 evenMask 44 47 :=
  filtered_ok (nt:=3) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP62 : Rows rapid 30 70368744177664 154 evenMask 47 51 :=
  filtered_ok (nt:=4) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP63 : Rows rapid 30 70368744177664 154 evenMask 51 55 :=
  filtered_ok (nt:=4) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP64 : Rows rapid 30 70368744177664 154 evenMask 55 59 :=
  filtered_ok (nt:=4) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP65 : Rows rapid 30 70368744177664 154 evenMask 59 63 :=
  filtered_ok (nt:=4) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP66 : Rows rapid 30 70368744177664 154 evenMask 63 68 :=
  filtered_ok (nt:=5) (n:=20) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP67 : Rows rapid 30 70368744177664 154 evenMask 68 73 :=
  filtered_ok (nt:=5) (n:=18) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP68 : Rows rapid 30 70368744177664 154 evenMask 73 78 :=
  filtered_ok (nt:=5) (n:=16) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP69 : Rows rapid 30 70368744177664 154 evenMask 78 84 :=
  filtered_ok (nt:=6) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP70 : Rows rapid 30 70368744177664 154 evenMask 84 90 :=
  filtered_ok (nt:=6) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP71 : Rows rapid 30 70368744177664 154 evenMask 90 96 :=
  filtered_ok (nt:=6) (n:=12) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP72 : Rows rapid 30 70368744177664 154 evenMask 96 103 :=
  filtered_ok (nt:=7) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP73 : Rows rapid 30 70368744177664 154 evenMask 103 110 :=
  filtered_ok (nt:=7) (n:=10) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP74 : Rows rapid 30 70368744177664 154 evenMask 110 118 :=
  filtered_ok (nt:=8) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP75 : Rows rapid 30 70368744177664 154 evenMask 118 126 :=
  filtered_ok (nt:=8) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP76 : Rows rapid 30 70368744177664 154 evenMask 126 135 :=
  filtered_ok (nt:=9) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP77 : Rows rapid 30 70368744177664 154 evenMask 135 144 :=
  filtered_ok (nt:=9) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP78 : Rows rapid 30 70368744177664 154 evenMask 144 154 :=
  filtered_ok (nt:=10) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP79 : Rows rapid 30 70368744177664 154 evenMask 154 165 :=
  filtered_ok (nt:=11) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP80 : Rows rapid 30 70368744177664 154 evenMask 165 176 :=
  filtered_ok (nt:=11) (n:=5) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP81 : Rows rapid 30 70368744177664 154 evenMask 176 188 :=
  filtered_ok (nt:=12) (n:=5) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenDP82 : Rows rapid 30 70368744177664 154 evenMask 188 201 :=
  plain_ok (nt:=13) (n:=594) (by decide +kernel) (by decide +kernel)

lemma TEvenDP83 : Rows rapid 30 70368744177664 154 evenMask 201 215 :=
  plain_ok (nt:=14) (n:=537) (by decide +kernel) (by decide +kernel)

lemma TEvenDP84 : Rows rapid 30 70368744177664 154 evenMask 215 230 :=
  plain_ok (nt:=15) (n:=485) (by decide +kernel) (by decide +kernel)

lemma TEvenDP85 : Rows rapid 30 70368744177664 154 evenMask 230 245 :=
  plain_ok (nt:=15) (n:=439) (by decide +kernel) (by decide +kernel)

lemma TEvenDP86 : Rows rapid 30 70368744177664 154 evenMask 245 262 :=
  plain_ok (nt:=17) (n:=399) (by decide +kernel) (by decide +kernel)

lemma TEvenDP87 : Rows rapid 30 70368744177664 154 evenMask 262 279 :=
  plain_ok (nt:=17) (n:=361) (by decide +kernel) (by decide +kernel)

lemma TEvenDP88 : Rows rapid 30 70368744177664 154 evenMask 279 298 :=
  plain_ok (nt:=19) (n:=328) (by decide +kernel) (by decide +kernel)

lemma TEvenDP89 : Rows rapid 30 70368744177664 154 evenMask 298 319 :=
  plain_ok (nt:=21) (n:=297) (by decide +kernel) (by decide +kernel)

lemma TEvenDP90 : Rows rapid 30 70368744177664 154 evenMask 319 341 :=
  plain_ok (nt:=22) (n:=268) (by decide +kernel) (by decide +kernel)

lemma TEvenDP91 : Rows rapid 30 70368744177664 154 evenMask 341 364 :=
  plain_ok (nt:=23) (n:=243) (by decide +kernel) (by decide +kernel)

lemma TEvenDP92 : Rows rapid 30 70368744177664 154 evenMask 364 389 :=
  plain_ok (nt:=25) (n:=220) (by decide +kernel) (by decide +kernel)

lemma TEvenDP93 : Rows rapid 30 70368744177664 154 evenMask 389 416 :=
  plain_ok (nt:=27) (n:=199) (by decide +kernel) (by decide +kernel)

lemma TEvenDP94 : Rows rapid 30 70368744177664 154 evenMask 416 444 :=
  plain_ok (nt:=28) (n:=180) (by decide +kernel) (by decide +kernel)

lemma TEvenDP95 : Rows rapid 30 70368744177664 154 evenMask 444 473 :=
  plain_ok (nt:=29) (n:=163) (by decide +kernel) (by decide +kernel)

lemma TEvenDP96 : Rows rapid 30 70368744177664 154 evenMask 473 505 :=
  plain_ok (nt:=32) (n:=148) (by decide +kernel) (by decide +kernel)

lemma TEvenDP97 : Rows rapid 30 70368744177664 154 evenMask 505 541 :=
  plain_ok (nt:=36) (n:=134) (by decide +kernel) (by decide +kernel)

lemma TEvenDP98 : Rows rapid 30 70368744177664 154 evenMask 541 579 :=
  plain_ok (nt:=38) (n:=121) (by decide +kernel) (by decide +kernel)

lemma TEvenDP99 : Rows rapid 30 70368744177664 154 evenMask 579 617 :=
  plain_ok (nt:=38) (n:=109) (by decide +kernel) (by decide +kernel)

lemma TEvenDP100 : Rows rapid 30 70368744177664 154 evenMask 617 662 :=
  plain_ok (nt:=45) (n:=99) (by decide +kernel) (by decide +kernel)

lemma TEvenDP101 : Rows rapid 30 70368744177664 154 evenMask 662 710 :=
  plain_ok (nt:=48) (n:=89) (by decide +kernel) (by decide +kernel)

lemma TEvenDP102 : Rows rapid 30 70368744177664 154 evenMask 710 761 :=
  plain_ok (nt:=51) (n:=80) (by decide +kernel) (by decide +kernel)

lemma TEvenDP103 : Rows rapid 30 70368744177664 154 evenMask 761 814 :=
  plain_ok (nt:=53) (n:=72) (by decide +kernel) (by decide +kernel)

lemma TEvenDP104 : Rows rapid 30 70368744177664 154 evenMask 814 867 :=
  plain_ok (nt:=53) (n:=65) (by decide +kernel) (by decide +kernel)

lemma TEvenDP105 : Rows rapid 30 70368744177664 154 evenMask 867 931 :=
  plain_ok (nt:=64) (n:=59) (by decide +kernel) (by decide +kernel)

lemma TEvenDP106 : Rows rapid 30 70368744177664 154 evenMask 931 993 :=
  plain_ok (nt:=62) (n:=53) (by decide +kernel) (by decide +kernel)

lemma TEvenDP107 : Rows rapid 30 70368744177664 154 evenMask 993 1067 :=
  plain_ok (nt:=74) (n:=48) (by decide +kernel) (by decide +kernel)

lemma TEvenDP108 : Rows rapid 30 70368744177664 154 evenMask 1067 1137 :=
  plain_ok (nt:=70) (n:=43) (by decide +kernel) (by decide +kernel)

lemma TEvenDP109 : Rows rapid 30 70368744177664 154 evenMask 1137 1219 :=
  plain_ok (nt:=82) (n:=39) (by decide +kernel) (by decide +kernel)

lemma TEvenDP110 : Rows rapid 30 70368744177664 154 evenMask 1219 1319 :=
  plain_ok (nt:=100) (n:=35) (by decide +kernel) (by decide +kernel)

lemma TEvenDP111 : Rows rapid 30 70368744177664 154 evenMask 1319 1408 :=
  plain_ok (nt:=89) (n:=31) (by decide +kernel) (by decide +kernel)

lemma TEvenDP112 : Rows rapid 30 70368744177664 154 evenMask 1408 1514 :=
  plain_ok (nt:=106) (n:=28) (by decide +kernel) (by decide +kernel)

lemma TEvenDP113 : Rows rapid 30 70368744177664 154 evenMask 1514 1643 :=
  plain_ok (nt:=129) (n:=25) (by decide +kernel) (by decide +kernel)

lemma TEvenDP114 : Rows rapid 30 70368744177664 154 evenMask 1643 1804 :=
  plain_ok (nt:=161) (n:=22) (by decide +kernel) (by decide +kernel)

lemma TEvenDP115 : Rows rapid 30 70368744177664 154 evenMask 1804 1935 :=
  plain_ok (nt:=131) (n:=19) (by decide +kernel) (by decide +kernel)

lemma TEvenDP116 : Rows rapid 30 70368744177664 154 evenMask 1935 2093 :=
  plain_ok (nt:=158) (n:=17) (by decide +kernel) (by decide +kernel)

lemma TEvenDP117 : Rows rapid 30 70368744177664 154 evenMask 2093 2288 :=
  plain_ok (nt:=195) (n:=15) (by decide +kernel) (by decide +kernel)

lemma TEvenDP118 : Rows rapid 30 70368744177664 154 evenMask 2288 2535 :=
  plain_ok (nt:=247) (n:=13) (by decide +kernel) (by decide +kernel)

lemma TEvenDP119 : Rows rapid 30 70368744177664 154 evenMask 2535 2863 :=
  plain_ok (nt:=328) (n:=11) (by decide +kernel) (by decide +kernel)

lemma TEvenDP120 : Rows rapid 30 70368744177664 154 evenMask 2863 3071 :=
  plain_ok (nt:=208) (n:=9) (by decide +kernel) (by decide +kernel)

lemma TEvenDP121 : Rows rapid 30 70368744177664 154 evenMask 3071 3322 :=
  plain_ok (nt:=251) (n:=8) (by decide +kernel) (by decide +kernel)

lemma TEvenDP122 : Rows rapid 30 70368744177664 154 evenMask 3322 3631 :=
  plain_ok (nt:=309) (n:=7) (by decide +kernel) (by decide +kernel)

lemma TEvenDP123 : Rows rapid 30 70368744177664 154 evenMask 3631 4015 :=
  plain_ok (nt:=384) (n:=6) (by decide +kernel) (by decide +kernel)

lemma TEvenDP124 : Rows rapid 30 70368744177664 154 evenMask 4015 4024 :=
  plain_ok (nt:=9) (n:=6) (by decide +kernel) (by decide +kernel)

lemma TEvenDP125 : Rows rapid 30 70368744177664 154 evenMask 4024 4408 :=
  plain_ok (nt:=384) (n:=5) (by decide +kernel) (by decide +kernel)

lemma TEvenDP126 : Rows rapid 30 70368744177664 154 evenMask 4408 4545 :=
  plain_ok (nt:=137) (n:=5) (by decide +kernel) (by decide +kernel)

lemma TEvenDP127 : Rows rapid 30 70368744177664 154 evenMask 4545 4929 :=
  plain_ok (nt:=384) (n:=4) (by decide +kernel) (by decide +kernel)

lemma TEvenDP128 : Rows rapid 30 70368744177664 154 evenMask 4929 5273 :=
  plain_ok (nt:=344) (n:=4) (by decide +kernel) (by decide +kernel)

lemma TEvenDP129 : Rows rapid 30 70368744177664 154 evenMask 5273 5657 :=
  plain_ok (nt:=384) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenDP130 : Rows rapid 30 70368744177664 154 evenMask 5657 6041 :=
  plain_ok (nt:=384) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenDP131 : Rows rapid 30 70368744177664 154 evenMask 6041 6388 :=
  plain_ok (nt:=347) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TEvenDP132 : Rows rapid 30 70368744177664 154 evenMask 6388 6772 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenDP133 : Rows rapid 30 70368744177664 154 evenMask 6772 7156 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenDP134 : Rows rapid 30 70368744177664 154 evenMask 7156 7540 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenDP135 : Rows rapid 30 70368744177664 154 evenMask 7540 7924 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenDP136 : Rows rapid 30 70368744177664 154 evenMask 7924 8308 :=
  plain_ok (nt:=384) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenDP137 : Rows rapid 30 70368744177664 154 evenMask 8308 8371 :=
  plain_ok (nt:=63) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TEvenDP138 : Rows rapid 30 70368744177664 154 evenMask 8371 8755 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP139 : Rows rapid 30 70368744177664 154 evenMask 8755 9139 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP140 : Rows rapid 30 70368744177664 154 evenMask 9139 9523 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP141 : Rows rapid 30 70368744177664 154 evenMask 9523 9907 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP142 : Rows rapid 30 70368744177664 154 evenMask 9907 10291 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP143 : Rows rapid 30 70368744177664 154 evenMask 10291 10675 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP144 : Rows rapid 30 70368744177664 154 evenMask 10675 11059 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP145 : Rows rapid 30 70368744177664 154 evenMask 11059 11443 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP146 : Rows rapid 30 70368744177664 154 evenMask 11443 11827 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP147 : Rows rapid 30 70368744177664 154 evenMask 11827 12211 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP148 : Rows rapid 30 70368744177664 154 evenMask 12211 12595 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP149 : Rows rapid 30 70368744177664 154 evenMask 12595 12979 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenDP150 : Rows rapid 30 70368744177664 154 evenMask 12979 13287 :=
  plain_ok (nt:=308) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TOddAP1 : Rows rapid 5 144115188075855872 154 oddMask 1 2 :=
  filtered_ok (nt:=1) (n:=1102426) (by decide) (by decide +kernel) (by decide +kernel)

lemma TOddAP2 : Rows rapid 5 144115188075855872 154 oddMask 2 3 :=
  filtered_ok (nt:=1) (n:=389767) (by decide) (by decide +kernel) (by decide +kernel)

lemma TOddAP3 : Span rapid 135 154 oddMask 0 6464 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP4 : Span rapid 135 154 oddMask 6464 12928 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP5 : Span rapid 135 154 oddMask 12928 19392 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP6 : Span rapid 135 154 oddMask 19392 25856 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP7 : Span rapid 135 154 oddMask 25856 32320 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP8 : Span rapid 135 154 oddMask 32320 38784 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP9 : Span rapid 135 154 oddMask 38784 45248 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP10 : Span rapid 135 154 oddMask 45248 51712 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

lemma TOddAP11 : Span rapid 135 154 oddMask 51712 58176 :=
  passage64_ok (n:=101) (by decide) (by decide +kernel)

end Neighbours.Sieve
