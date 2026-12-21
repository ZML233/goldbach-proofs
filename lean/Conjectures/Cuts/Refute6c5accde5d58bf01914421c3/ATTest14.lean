import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Finite checks for the factored search, ATTest14.
-/
namespace Neighbours.Sieve

lemma TEvenAP267 : Span rapid 320 154 evenMask 4096 5120 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP268 : Span rapid 320 154 evenMask 5120 6144 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP269 : Span rapid 320 154 evenMask 6144 7168 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP270 : Span rapid 320 154 evenMask 7168 8192 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP271 : Span rapid 320 154 evenMask 8192 9216 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP272 : Span rapid 320 154 evenMask 9216 10240 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP273 : Span rapid 320 154 evenMask 10240 11264 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP274 : Span rapid 320 154 evenMask 11264 12288 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP275 : Span rapid 320 154 evenMask 12288 13312 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP276 : Span rapid 320 154 evenMask 13312 14336 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP277 : Span rapid 320 154 evenMask 14336 15360 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP278 : Span rapid 320 154 evenMask 15360 16384 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

lemma TEvenAP279 : Span rapid 320 154 evenMask 16384 17280 :=
  passage64_ok (n:=14) (by decide) (by decide +kernel)

lemma TEvenAP297 : Span rapid 625 154 evenMask 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP298 : Span rapid 625 154 evenMask 1600 3200 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP299 : Span rapid 625 154 evenMask 3200 4800 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP300 : Span rapid 625 154 evenMask 4800 6400 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP301 : Span rapid 625 154 evenMask 6400 8000 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP302 : Span rapid 625 154 evenMask 8000 9600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP303 : Span rapid 625 154 evenMask 9600 11200 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP304 : Span rapid 625 154 evenMask 11200 12352 :=
  passage64_ok (n:=18) (by decide) (by decide +kernel)

lemma TEvenAP313 : Span rapid 1080 154 evenMask 0 1600 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP314 : Span rapid 1080 154 evenMask 1600 3200 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP315 : Span rapid 1080 154 evenMask 3200 4800 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP316 : Span rapid 1080 154 evenMask 4800 6400 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP317 : Span rapid 1080 154 evenMask 6400 8000 :=
  passage64_ok (n:=25) (by decide) (by decide +kernel)

lemma TEvenAP318 : Span rapid 1080 154 evenMask 8000 9408 :=
  passage64_ok (n:=22) (by decide) (by decide +kernel)

lemma TEvenAP325 : Rows rapid 5 2251799813685248 154 evenMask 7 8 :=
  filtered_ok (nt:=1) (n:=7441) (by decide) (by decide +kernel) (by decide +kernel)

lemma TEvenAP326 : Span rapid 2560 154 evenMask 0 1024 :=
  passage64_ok (n:=16) (by decide) (by decide +kernel)

end Neighbours.Sieve
