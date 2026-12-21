import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest15.
-/
namespace Neighbours.Sieve

lemma TEvenAP327 : Span rapid 2560 154 evenMask 1024 2048 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP328 : Span rapid 2560 154 evenMask 2048 3072 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP329 : Span rapid 2560 154 evenMask 3072 4096 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP330 : Span rapid 2560 154 evenMask 4096 5120 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP331 : Span rapid 2560 154 evenMask 5120 6144 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP338 : Span rapid 3645 154 evenMask 0 2112 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP339 : Span rapid 3645 154 evenMask 2112 4224 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP340 : Span rapid 3645 154 evenMask 4224 5120 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma TEvenAP344 : Span rapid 5000 154 evenMask 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP345 : Span rapid 5000 154 evenMask 1600 3200 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP346 : Span rapid 5000 154 evenMask 3200 4416 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma TEvenAP350 : Rows rapid 5 2251799813685248 154 evenMask 11 12 :=
  filtered_ok (nt:=1) (n:=3778) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenAP351 : Span rapid 8640 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP352 : Span rapid 8640 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP353 : Span rapid 8640 154 evenMask 1536 2304 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP354 : Span rapid 8640 154 evenMask 2304 3072 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP355 : Span rapid 8640 154 evenMask 3072 3328 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenAP361 : Span rapid 10985 154 evenMask 0 2944 :=
  passage64_ok (n:=46) (by decide) (by decide +kernel)

lemma TEvenAP363 : Rows rapid 5 2251799813685248 154 evenMask 14 15 :=
  filtered_ok (nt:=1) (n:=2631) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenAP364 : Span rapid 16875 154 evenMask 0 2112 :=
  passage64_ok (n:=33) (by decide) (by decide +kernel)

lemma TEvenAP365 : Span rapid 16875 154 evenMask 2112 2432 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenAP368 : Span rapid 20480 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP369 : Span rapid 20480 154 evenMask 1024 2048 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP370 : Span rapid 20480 154 evenMask 2048 2176 :=
  passage64_ok (n:=2) (by decide) (by decide +kernel)

lemma TEvenAP374 : Span rapid 24565 154 evenMask 0 1984 :=
  passage64_ok (n:=31) (by decide) (by decide +kernel)

lemma TEvenAP376 : Span rapid 29160 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP377 : Span rapid 29160 154 evenMask 1024 1856 :=
  passage64_ok (n:=13) (by decide) (by decide +kernel)

lemma TEvenAP380 : Span rapid 34295 154 evenMask 0 1664 :=
  passage64_ok (n:=26) (by decide) (by decide +kernel)

lemma TEvenAP382 : Span rapid 40000 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP383 : Span rapid 40000 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP384 : Span rapid 40000 154 evenMask 1536 1600 :=
  passage64_ok (n:=1) (by decide) (by decide +kernel)

lemma TEvenAP388 : Rows rapid 5 2251799813685248 154 evenMask 21 23 :=
  filtered_ok (nt:=2) (n:=1432) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenAP389 : Span rapid 60835 154 evenMask 0 1280 :=
  passage64_ok (n:=20) (by decide) (by decide +kernel)

lemma TEvenAP391 : Span rapid 69120 154 evenMask 0 1216 :=
  passage64_ok (n:=19) (by decide) (by decide +kernel)

lemma TEvenAP393 : Span rapid 78125 154 evenMask 0 1152 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma TEvenAP395 : Span rapid 87880 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenAP396 : Span rapid 87880 154 evenMask 768 1088 :=
  passage64_ok (n:=5) (by decide) (by decide +kernel)

lemma TEvenAP399 : Span rapid 98415 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP401 : Rows rapid 5 2251799813685248 154 evenMask 28 29 :=
  filtered_ok (nt:=1) (n:=931) (by decide) (by decide +kernel) (by decide +kernel)

end Neighbours.Sieve
