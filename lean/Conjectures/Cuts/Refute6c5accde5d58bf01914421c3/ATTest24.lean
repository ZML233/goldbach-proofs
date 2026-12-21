import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest24.
-/
namespace Neighbours.Sieve

lemma TEvenBP312 : Span rapid 1250 154 evenMask 4800 6400 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenBP313 : Span rapid 1250 154 evenMask 6400 8000 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenBP314 : Span rapid 1250 154 evenMask 8000 8768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP321 : Span rapid 2160 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP322 : Span rapid 2160 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP323 : Span rapid 2160 154 evenMask 1536 2304 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP324 : Span rapid 2160 154 evenMask 2304 3072 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP325 : Span rapid 2160 154 evenMask 3072 3840 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP326 : Span rapid 2160 154 evenMask 3840 4608 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP327 : Span rapid 2160 154 evenMask 4608 5376 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP328 : Span rapid 2160 154 evenMask 5376 6144 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP329 : Span rapid 2160 154 evenMask 6144 6656 :=
  passage64_ok (n:=8) (by decide) (by decide +kernel)

lemma TEvenBP339 : Rows rapid 10 2251799813685248 154 evenMask 7 8 :=
  filtered_ok (nt:=1) (n:=5262) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP340 : Span rapid 5120 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP341 : Span rapid 5120 154 evenMask 1024 2048 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP342 : Span rapid 5120 154 evenMask 2048 3072 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP343 : Span rapid 5120 154 evenMask 3072 4096 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP344 : Span rapid 5120 154 evenMask 4096 4352 :=
  passage64_ok (n:=4) (by decide) (by decide +kernel)

lemma TEvenBP350 : Span rapid 7290 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP351 : Span rapid 7290 154 evenMask 1024 2048 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP352 : Span rapid 7290 154 evenMask 2048 3072 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenBP353 : Span rapid 7290 154 evenMask 3072 3648 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma TEvenBP358 : Span rapid 10000 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP359 : Span rapid 10000 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP360 : Span rapid 10000 154 evenMask 1536 2304 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP361 : Span rapid 10000 154 evenMask 2304 3072 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP362 : Span rapid 10000 154 evenMask 3072 3136 :=
  passage64_ok (n:=1) (by decide) (by decide +kernel)

lemma TEvenBP368 : Rows rapid 10 2251799813685248 154 evenMask 11 12 :=
  filtered_ok (nt:=1) (n:=2671) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenBP369 : Span rapid 17280 154 evenMask 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenBP370 : Span rapid 17280 154 evenMask 1600 2368 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP373 : Span rapid 21970 154 evenMask 0 768 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP374 : Span rapid 21970 154 evenMask 768 1536 :=
  passage64_ok (n:=12) (by decide) (by decide +kernel)

lemma TEvenBP375 : Span rapid 21970 154 evenMask 1536 2112 :=
  passage64_ok (n:=9) (by decide) (by decide +kernel)

lemma TEvenBP379 : Rows rapid 10 2251799813685248 154 evenMask 14 15 :=
  filtered_ok (nt:=1) (n:=1861) (by decide) (by decide +kernel) (by decide +kernel)

end Neighbours.Sieve
