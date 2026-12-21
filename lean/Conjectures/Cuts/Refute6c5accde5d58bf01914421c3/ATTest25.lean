import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest25.
-/
namespace Neighbours.Sieve

lemma TEvenBP380 : Span rapid 33750 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP381 : Span rapid 33750 154 evenMask 1024 1728 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma TEvenBP384 : Span rapid 40960 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP385 : Span rapid 40960 154 evenMask 1024 1536 :=
  passage64_ok (n:=8) (by decide) (by decide +kernel)

lemma TEvenBP388 : Span rapid 49130 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP389 : Span rapid 49130 154 evenMask 768 1408 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma TEvenBP392 : Span rapid 58320 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP393 : Span rapid 58320 154 evenMask 1024 1280 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP396 : Span rapid 68590 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP397 : Span rapid 68590 154 evenMask 768 1216 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenBP400 : Span rapid 80000 154 evenMask 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma TEvenBP402 : Rows rapid 10 2251799813685248 154 evenMask 21 23 :=
  filtered_ok (nt:=2) (n:=1013) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP403 : Span rapid 121670 154 evenMask 0 896 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma TEvenBP405 : Span rapid 138240 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP406 : Span rapid 138240 154 evenMask 768 832 :=
  passage64_ok (n:=1) (by decide) (by decide +kernel)

lemma TEvenBP409 : Span rapid 156250 154 evenMask 0 832 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma TEvenBP411 : Span rapid 175760 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP413 : Span rapid 196830 154 evenMask 0 704 :=
  passage64_ok (n:=11) (by decide) (by decide +kernel)

lemma TEvenBP415 : Rows rapid 10 2251799813685248 154 evenMask 28 29 :=
  filtered_ok (nt:=1) (n:=658) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP416 : Span rapid 243890 154 evenMask 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma TEvenBP418 : Span rapid 270000 154 evenMask 0 640 :=
  passage64_ok (n:=10) (by decide) (by decide +kernel)

lemma TEvenBP420 : Span rapid 297910 154 evenMask 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma TEvenBP422 : Span rapid 327680 154 evenMask 0 576 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma TEvenBP424 : Rows rapid 10 2251799813685248 154 evenMask 33 34 :=
  filtered_ok (nt:=1) (n:=515) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP425 : Span rapid 393040 154 evenMask 0 512 :=
  passage64_ok (n:=8) (by decide) (by decide +kernel)

lemma TEvenBP427 : Rows rapid 10 2251799813685248 154 evenMask 35 36 :=
  filtered_ok (nt:=1) (n:=471) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP428 : Span rapid 466560 154 evenMask 0 512 :=
  passage64_ok (n:=8) (by decide) (by decide +kernel)

lemma TEvenBP430 : Span rapid 506530 154 evenMask 0 448 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenBP432 : Span rapid 548720 154 evenMask 0 448 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenBP434 : Span rapid 593190 154 evenMask 0 448 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenBP436 : Span rapid 640000 154 evenMask 0 448 :=
  passage64_ok (n:=7) (by decide) (by decide +kernel)

lemma TEvenBP438 : Span rapid 689210 154 evenMask 0 384 :=
  passage64_ok (n:=6) (by decide) (by decide +kernel)

lemma TEvenBP440 : Rows rapid 10 2251799813685248 154 evenMask 42 43 :=
  filtered_ok (nt:=1) (n:=358) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP441 : Span rapid 795070 154 evenMask 0 384 :=
  passage64_ok (n:=6) (by decide) (by decide +kernel)

lemma TEvenBP443 : Rows rapid 10 2251799813685248 154 evenMask 44 45 :=
  filtered_ok (nt:=1) (n:=334) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP444 : Span rapid 911250 154 evenMask 0 384 :=
  passage64_ok (n:=6) (by decide) (by decide +kernel)

lemma TEvenBP446 : Span rapid 973360 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenBP448 : Span rapid 1038230 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenBP450 : Span rapid 1105920 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenBP452 : Rows rapid 10 2251799813685248 154 evenMask 49 50 :=
  filtered_ok (nt:=1) (n:=285) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP453 : Span rapid 1250000 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenBP455 : Span rapid 1326510 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenBP457 : Span rapid 1406080 154 evenMask 0 320 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenBP459 : Span rapid 1488770 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP461 : Span rapid 1574640 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP463 : Rows rapid 10 2251799813685248 154 evenMask 55 57 :=
  filtered_ok (nt:=2) (n:=239) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP464 : Span rapid 1851930 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP466 : Span rapid 1951120 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP468 : Rows rapid 10 2251799813685248 154 evenMask 59 60 :=
  filtered_ok (nt:=1) (n:=216) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP469 : Span rapid 2160000 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP471 : Span rapid 2269810 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP473 : Span rapid 2383280 154 evenMask 0 256 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP475 : Rows rapid 10 2251799813685248 154 evenMask 63 64 :=
  filtered_ok (nt:=1) (n:=195) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP476 : Span rapid 2621440 154 evenMask 0 192 :=
  passage64_ok (n:=3) (by decide) (by decide +kernel)

lemma TEvenBP478 : Span rapid 2746250 154 evenMask 0 192 :=
  passage64_ok (n:=3) (by decide) (by decide +kernel)

lemma TEvenBP480 : Rows rapid 10 2251799813685248 154 evenMask 66 67 :=
  filtered_ok (nt:=1) (n:=182) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP481 : Span rapid 3007630 154 evenMask 0 192 :=
  passage64_ok (n:=3) (by decide) (by decide +kernel)

lemma TEvenBP483 : Span rapid 3144320 154 evenMask 0 192 :=
  passage64_ok (n:=3) (by decide) (by decide +kernel)

lemma TEvenBP485 : Rows rapid 10 2251799813685248 154 evenMask 69 72 :=
  filtered_ok (nt:=3) (n:=171) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP486 : Rows rapid 10 2251799813685248 154 evenMask 72 73 :=
  filtered_ok (nt:=1) (n:=160) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP487 : Span rapid 3890170 154 evenMask 0 192 :=
  passage64_ok (n:=3) (by decide) (by decide +kernel)

lemma TEvenBP489 : Rows rapid 10 2251799813685248 154 evenMask 74 76 :=
  filtered_ok (nt:=2) (n:=154) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP490 : Span rapid 4389760 154 evenMask 0 192 :=
  passage64_ok (n:=3) (by decide) (by decide +kernel)

lemma TEvenBP492 : Rows rapid 10 2251799813685248 154 evenMask 77 80 :=
  filtered_ok (nt:=3) (n:=145) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP493 : Rows rapid 10 2251799813685248 154 evenMask 80 83 :=
  filtered_ok (nt:=3) (n:=137) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP494 : Rows rapid 10 2251799813685248 154 evenMask 83 86 :=
  filtered_ok (nt:=3) (n:=129) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP495 : Rows rapid 10 2251799813685248 154 evenMask 86 89 :=
  filtered_ok (nt:=3) (n:=123) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP496 : Rows rapid 10 2251799813685248 154 evenMask 89 92 :=
  filtered_ok (nt:=3) (n:=117) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP497 : Rows rapid 10 2251799813685248 154 evenMask 92 94 :=
  filtered_ok (nt:=2) (n:=111) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP498 : Rows rapid 10 2251799813685248 154 evenMask 94 96 :=
  filtered_ok (nt:=2) (n:=107) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP499 : Rows rapid 10 2251799813685248 154 evenMask 96 101 :=
  filtered_ok (nt:=5) (n:=104) (by decide) (by decide +kernel) (by decide +kernel)

end Neighbours.Sieve
