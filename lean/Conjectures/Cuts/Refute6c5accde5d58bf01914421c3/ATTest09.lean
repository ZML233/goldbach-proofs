import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest09.
-/
namespace Neighbours.Sieve

lemma TSixP2 : Span rapid 6 1 1 25984 37888 :=
  passage64_ok (n:=186) (by decide) (by decide +kernel)

lemma TSixP5 : Span rapid 48 1 1 0 13440 :=
  passage64_ok (n:=210) (by decide) (by decide +kernel)

lemma TSixP7 : Span rapid 162 1 1 0 7296 :=
  passage64_ok (n:=114) (by decide) (by decide +kernel)

lemma TSixP9 : Span rapid 384 1 1 0 4736 :=
  passage64_ok (n:=74) (by decide) (by decide +kernel)

lemma TSixP11 : Span rapid 750 1 1 0 3392 :=
  passage64_ok (n:=53) (by decide) (by decide +kernel)

lemma TSixP13 : Span rapid 1296 1 1 0 2624 :=
  passage64_ok (n:=41) (by decide) (by decide +kernel)

lemma TSixP15 : Span rapid 2058 1 1 0 2048 :=
  passage64_ok (n:=32) (by decide) (by decide +kernel)

lemma TSixP17 : Span rapid 3072 1 1 0 1728 :=
  passage64_ok (n:=27) (by decide) (by decide +kernel)

lemma TSixP19 : Span rapid 4374 1 1 0 1408 :=
  passage64_ok (n:=22) (by decide) (by decide +kernel)

lemma TSixP21 : Span rapid 6000 1 1 0 1216 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma TSixP23 : Span rapid 7986 1 1 0 1088 :=
  passage64_ok (n:=17) (by decide) (by decide +kernel)

lemma TSixP25 : Span rapid 10368 1 1 0 960 :=
  passage64_ok (n:=15) (by decide) (by decide +kernel)

lemma TSixP27 : Span rapid 13182 1 1 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma TSixP29 : Span rapid 16464 1 1 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TSixP31 : Span rapid 20250 1 1 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma TSixP33 : Span rapid 24576 1 1 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma TSixP35 : Span rapid 29478 1 1 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma TSixP37 : Rows rapid 6 8589934592 1 1 18 20 :=
  filtered_ok (nt:=2) (n:=495) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP38 : Rows rapid 6 8589934592 1 1 20 22 :=
  filtered_ok (nt:=2) (n:=423) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP39 : Rows rapid 6 8589934592 1 1 22 24 :=
  filtered_ok (nt:=2) (n:=366) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP40 : Rows rapid 6 8589934592 1 1 24 26 :=
  filtered_ok (nt:=2) (n:=321) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP41 : Rows rapid 6 8589934592 1 1 26 28 :=
  filtered_ok (nt:=2) (n:=285) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP42 : Rows rapid 6 8589934592 1 1 28 30 :=
  filtered_ok (nt:=2) (n:=255) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP43 : Rows rapid 6 8589934592 1 1 30 32 :=
  filtered_ok (nt:=2) (n:=230) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP44 : Rows rapid 6 8589934592 1 1 32 35 :=
  filtered_ok (nt:=3) (n:=209) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP45 : Rows rapid 6 8589934592 1 1 35 38 :=
  filtered_ok (nt:=3) (n:=182) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP46 : Rows rapid 6 8589934592 1 1 38 41 :=
  filtered_ok (nt:=3) (n:=161) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP47 : Rows rapid 6 8589934592 1 1 41 44 :=
  filtered_ok (nt:=3) (n:=144) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP48 : Rows rapid 6 8589934592 1 1 44 47 :=
  filtered_ok (nt:=3) (n:=129) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP49 : Rows rapid 6 8589934592 1 1 47 51 :=
  filtered_ok (nt:=4) (n:=117) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP50 : Rows rapid 6 8589934592 1 1 51 55 :=
  filtered_ok (nt:=4) (n:=103) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP51 : Rows rapid 6 8589934592 1 1 55 59 :=
  filtered_ok (nt:=4) (n:=92) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP52 : Rows rapid 6 8589934592 1 1 59 63 :=
  filtered_ok (nt:=4) (n:=83) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP53 : Rows rapid 6 8589934592 1 1 63 67 :=
  filtered_ok (nt:=4) (n:=75) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP54 : Rows rapid 6 8589934592 1 1 67 72 :=
  filtered_ok (nt:=5) (n:=68) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP55 : Rows rapid 6 8589934592 1 1 72 77 :=
  filtered_ok (nt:=5) (n:=61) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP56 : Rows rapid 6 8589934592 1 1 77 84 :=
  filtered_ok (nt:=7) (n:=55) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP57 : Rows rapid 6 8589934592 1 1 84 90 :=
  filtered_ok (nt:=6) (n:=49) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP58 : Rows rapid 6 8589934592 1 1 90 97 :=
  filtered_ok (nt:=7) (n:=44) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP59 : Rows rapid 6 8589934592 1 1 97 104 :=
  filtered_ok (nt:=7) (n:=39) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP60 : Rows rapid 6 8589934592 1 1 104 112 :=
  filtered_ok (nt:=8) (n:=35) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP61 : Rows rapid 6 8589934592 1 1 112 120 :=
  filtered_ok (nt:=8) (n:=31) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP62 : Rows rapid 6 8589934592 1 1 120 129 :=
  filtered_ok (nt:=9) (n:=28) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP63 : Rows rapid 6 8589934592 1 1 129 140 :=
  filtered_ok (nt:=11) (n:=25) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP64 : Rows rapid 6 8589934592 1 1 140 153 :=
  filtered_ok (nt:=13) (n:=22) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP65 : Rows rapid 6 8589934592 1 1 153 165 :=
  filtered_ok (nt:=12) (n:=19) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP66 : Rows rapid 6 8589934592 1 1 165 178 :=
  filtered_ok (nt:=13) (n:=17) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP67 : Rows rapid 6 8589934592 1 1 178 195 :=
  filtered_ok (nt:=17) (n:=15) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP68 : Rows rapid 6 8589934592 1 1 195 216 :=
  filtered_ok (nt:=21) (n:=13) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP69 : Rows rapid 6 8589934592 1 1 216 243 :=
  filtered_ok (nt:=27) (n:=11) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP70 : Rows rapid 6 8589934592 1 1 243 261 :=
  filtered_ok (nt:=18) (n:=9) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP71 : Rows rapid 6 8589934592 1 1 261 282 :=
  filtered_ok (nt:=21) (n:=8) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP72 : Rows rapid 6 8589934592 1 1 282 308 :=
  filtered_ok (nt:=26) (n:=7) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP73 : Rows rapid 6 8589934592 1 1 308 342 :=
  filtered_ok (nt:=34) (n:=6) (by decide) (by decide +kernel) (by decide +kernel)

lemma TSixP74 : Rows rapid 6 8589934592 1 1 342 386 :=
  plain_ok (nt:=44) (n:=5) (by decide +kernel) (by decide +kernel)

lemma TSixP75 : Rows rapid 6 8589934592 1 1 386 448 :=
  plain_ok (nt:=62) (n:=4) (by decide +kernel) (by decide +kernel)

lemma TSixP76 : Rows rapid 6 8589934592 1 1 448 542 :=
  plain_ok (nt:=94) (n:=3) (by decide +kernel) (by decide +kernel)

lemma TSixP77 : Rows rapid 6 8589934592 1 1 542 711 :=
  plain_ok (nt:=169) (n:=2) (by decide +kernel) (by decide +kernel)

lemma TSixP78 : Rows rapid 6 8589934592 1 1 711 1095 :=
  plain_ok (nt:=384) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TSixP79 : Rows rapid 6 8589934592 1 1 1095 1128 :=
  plain_ok (nt:=33) (n:=1) (by decide +kernel) (by decide +kernel)

lemma TEvenAP1 : Span rapid 5 154 evenMask 0 2112 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP2 : Span rapid 5 154 evenMask 2112 4224 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP3 : Span rapid 5 154 evenMask 4224 6336 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP4 : Span rapid 5 154 evenMask 6336 8448 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP5 : Span rapid 5 154 evenMask 8448 10560 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP6 : Span rapid 5 154 evenMask 10560 12672 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP7 : Span rapid 5 154 evenMask 12672 14784 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP8 : Span rapid 5 154 evenMask 14784 16896 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP9 : Span rapid 5 154 evenMask 16896 19008 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP10 : Span rapid 5 154 evenMask 19008 21120 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP11 : Span rapid 5 154 evenMask 21120 23232 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP12 : Span rapid 5 154 evenMask 23232 25344 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP13 : Span rapid 5 154 evenMask 25344 27456 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP14 : Span rapid 5 154 evenMask 27456 29568 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP15 : Span rapid 5 154 evenMask 29568 31680 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP16 : Span rapid 5 154 evenMask 31680 33792 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP17 : Span rapid 5 154 evenMask 33792 35904 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP18 : Span rapid 5 154 evenMask 35904 38016 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP19 : Span rapid 5 154 evenMask 38016 40128 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP20 : Span rapid 5 154 evenMask 40128 42240 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP21 : Span rapid 5 154 evenMask 42240 44352 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP22 : Span rapid 5 154 evenMask 44352 46464 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP23 : Span rapid 5 154 evenMask 46464 48576 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP24 : Span rapid 5 154 evenMask 48576 50688 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

end Neighbours.Sieve
