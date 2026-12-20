import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

open OuterR00AllSigns

theorem sign_eq (s : Fin 3) (u v : Basis) :
    shortSigns N (compactEnd s u 0 N) (compactEnd s v 0 N) = fullSigns s u v := by
  have h : 0+N≤N := by omega
  rw [fullSigns,compactEnd_eq s u h,compactEnd_eq s v h]
  exact (batchSigns_eq (endAt_good (compactFits s u h)) (endAt_good (compactFits s v h))).symm

abbrev SignEntry := Σ k : Fin 3 × Basis × Basis,
  {x : ℕ × ℕ // x = fullSigns k.1 k.2.1 k.2.2}

def signs : List SignEntry → FaceTable
  | [], s, u, v => fullSigns s u v
  | a::as, s, u, v =>
    if a.1.1 = s ∧ a.1.2.1 = u ∧ a.1.2.2 = v then a.2.val else signs as s u v

theorem signs_eq (cs : List SignEntry) (s : Fin 3) (u v : Basis) :
    signs cs s u v = fullSigns s u v := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    rw [signs]
    split
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact a.2.property
    · exact ih

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_0 : {v : ℕ × ℕ // v = compactEnd 1 0 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 0 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_1 : {v : ℕ × ℕ // v = compactEnd 1 1 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 1 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_2 : {v : ℕ × ℕ // v = compactEnd 1 2 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 2 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_3 : {v : ℕ × ℕ // v = compactEnd 1 3 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 3 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_4 : {v : ℕ × ℕ // v = compactEnd 1 4 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 4 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_5 : {v : ℕ × ℕ // v = compactEnd 1 5 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 5 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_6 : {v : ℕ × ℕ // v = compactEnd 1 6 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 6 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_7 : {v : ℕ × ℕ // v = compactEnd 1 7 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 7 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_8 : {v : ℕ × ℕ // v = compactEnd 1 8 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 8 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_9 : {v : ℕ × ℕ // v = compactEnd 1 9 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 9 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge1_10 : {v : ℕ × ℕ // v = compactEnd 1 10 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 1 10 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_0 : {v : ℕ × ℕ // v = compactEnd 2 0 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 0 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_1 : {v : ℕ × ℕ // v = compactEnd 2 1 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 1 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_2 : {v : ℕ × ℕ // v = compactEnd 2 2 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 2 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_3 : {v : ℕ × ℕ // v = compactEnd 2 3 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 3 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_4 : {v : ℕ × ℕ // v = compactEnd 2 4 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 4 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_5 : {v : ℕ × ℕ // v = compactEnd 2 5 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 5 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_6 : {v : ℕ × ℕ // v = compactEnd 2 6 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 6 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_7 : {v : ℕ × ℕ // v = compactEnd 2 7 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 7 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_8 : {v : ℕ × ℕ // v = compactEnd 2 8 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 8 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_9 : {v : ℕ × ℕ // v = compactEnd 2 9 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 9 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def edge2_10 : {v : ℕ × ℕ // v = compactEnd 2 10 0 N} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← narrowWindow_eq 2 10 (by omega : 0+N≤N),← endpointTable_eq]
    reduce

end
end Outer186

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

def pieceProd (x y : ℕ) :=
  if x = 0 ∨ y = 0 then 0 else fastHadamard 200 N 97 x y

theorem vanish (w n b x y k : ℕ) (h : x = 0 ∨ y = 0) :
    directProduct w n b x y k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [directProduct,ih]
    rcases h with rfl | rfl <;> simp [directMask]

theorem pieceProd_eq (x y : ℕ) : pieceProd x y = fastHadamard 200 N 97 x y := by
  rw [pieceProd]
  split
  · next h => exact (vanish _ _ _ _ _ _ h).symm
  · rfl

def edges (x : ℕ × ℕ) := (clipPair 200 N x.1,clipPair 200 N x.2)

def upper (x y : ℕ × ℕ) :=
  let p := pieceProd (edges x).2.1 (edges y).2.1
  let q := pieceProd (edges x).1.2 (edges y).1.2
  p + clipDiff 199 N q p

def lower (x y : ℕ × ℕ) :=
  let p := pieceProd (edges x).1.1 (edges y).2.2
  let q := pieceProd (edges x).2.2 (edges y).1.1
  p + q

theorem bothSigns (x y : ℕ × ℕ) :
    (upper x y,lower x y) = shortSigns N x y := by
  simp only [upper, lower, pieceProd_eq, edges, shortSigns]

def signBundle {s : Fin 3} {u v : Basis}
    (x : {v : ℕ × ℕ // v = compactEnd s u 0 N})
    (y : {z : ℕ × ℕ // z = compactEnd s v 0 N})
    (a : {v : ℕ // v = upper x.val y.val}) (b : {v : ℕ // v = lower x.val y.val}) :
    {z : ℕ × ℕ // z = fullSigns s u v} :=
  ⟨(a.val,b.val), by rw [a.property,b.property,bothSigns,x.property,y.property,sign_eq]⟩


def makePos (p q : ℕ) := p + clipDiff 199 N q p

def joinSigns {s : Fin 3} {u v : Basis}
    (x : {v : ℕ × ℕ // v = compactEnd s u 0 N})
    (y : {z : ℕ × ℕ // z = compactEnd s v 0 N})
    (p : {v : ℕ // v = pieceProd (edges x.val).2.1 (edges y.val).2.1})
    (q : {v : ℕ // v = pieceProd (edges x.val).1.2 (edges y.val).1.2})
    (a : {v : ℕ // v = pieceProd (edges x.val).1.1 (edges y.val).2.2})
    (b : {v : ℕ // v = pieceProd (edges x.val).2.2 (edges y.val).1.1}) :
    {z : ℕ × ℕ // z = fullSigns s u v} :=
  signBundle x y ⟨makePos p.val q.val,by rw [p.property,q.property]; rfl⟩
    ⟨a.val+b.val, by rw [a.property,b.property]; rfl⟩


theorem divideDirect (x y : ℕ) :
    directProduct 200 N 97 x y 48 +
      (directProduct 200 N 97 (x >>> 48) y 49 <<< 48) = pieceProd x y := by
  rw [pieceProd_eq]
  exact (direct_add 200 N 97 x y 48 49).symm

def combineSides {x y : ℕ}
    (a : {z : ℕ // z = directProduct 200 N 97 x y 48})
    (b : {z : ℕ // z = directProduct 200 N 97 (x >>> 48) y 49}) :
    {z : ℕ // z = pieceProd x y} :=
  ⟨a.val + (b.val <<< 48), by rw [a.property,b.property,divideDirect]⟩


end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section


set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_0.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_0.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_0 := combineSides pa1_0_0A pa1_0_0B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_0.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_0.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_0 := combineSides pb1_0_0A pb1_0_0B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_0.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_0.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_0 := combineSides pc1_0_0A pc1_0_0B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_0.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_0.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_0 := combineSides pd1_0_0A pd1_0_0B

def prod1_0_0 := joinSigns edge1_0 edge1_0 pa1_0_0 pb1_0_0 pc1_0_0 pd1_0_0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_8 := combineSides pa1_0_8A pa1_0_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_8 := combineSides pb1_0_8A pb1_0_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_8 := combineSides pc1_0_8A pc1_0_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_8 := combineSides pd1_0_8A pd1_0_8B

def prod1_0_8 := joinSigns edge1_0 edge1_8 pa1_0_8 pb1_0_8 pc1_0_8 pd1_0_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_6 := combineSides pa1_1_6A pa1_1_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_6 := combineSides pb1_1_6A pb1_1_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_6 := combineSides pc1_1_6A pc1_1_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_6 := combineSides pd1_1_6A pd1_1_6B

def prod1_1_6 := joinSigns edge1_1 edge1_6 pa1_1_6 pb1_1_6 pc1_1_6 pd1_1_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_5 := combineSides pa1_2_5A pa1_2_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_5 := combineSides pb1_2_5A pb1_2_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_5 := combineSides pc1_2_5A pc1_2_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_5 := combineSides pd1_2_5A pd1_2_5B

def prod1_2_5 := joinSigns edge1_2 edge1_5 pa1_2_5 pb1_2_5 pc1_2_5 pd1_2_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.1 (edges edge1_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.1 >>> 48) (edges edge1_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_3_5 := combineSides pa1_3_5A pa1_3_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.2 (edges edge1_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.2 >>> 48) (edges edge1_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_3_5 := combineSides pb1_3_5A pb1_3_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.1 (edges edge1_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.1 >>> 48) (edges edge1_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_3_5 := combineSides pc1_3_5A pc1_3_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.2 (edges edge1_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.2 >>> 48) (edges edge1_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_3_5 := combineSides pd1_3_5A pd1_3_5B

def prod1_3_5 := joinSigns edge1_3 edge1_5 pa1_3_5 pb1_3_5 pc1_3_5 pd1_3_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.1 (edges edge1_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.1 >>> 48) (edges edge1_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_4_6 := combineSides pa1_4_6A pa1_4_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.2 (edges edge1_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.2 >>> 48) (edges edge1_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_4_6 := combineSides pb1_4_6A pb1_4_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.1 (edges edge1_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.1 >>> 48) (edges edge1_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_4_6 := combineSides pc1_4_6A pc1_4_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.2 (edges edge1_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.2 >>> 48) (edges edge1_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_4_6 := combineSides pd1_4_6A pd1_4_6B

def prod1_4_6 := joinSigns edge1_4 edge1_6 pa1_4_6 pb1_4_6 pc1_4_6 pd1_4_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_5_8 := combineSides pa1_5_8A pa1_5_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_5_8 := combineSides pb1_5_8A pb1_5_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_5_8 := combineSides pc1_5_8A pc1_5_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_5_8 := combineSides pd1_5_8A pd1_5_8B

def prod1_5_8 := joinSigns edge1_5 edge1_8 pa1_5_8 pb1_5_8 pc1_5_8 pd1_5_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).2.1 (edges edge1_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).2.1 >>> 48) (edges edge1_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_7_7 := combineSides pa1_7_7A pa1_7_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).1.2 (edges edge1_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).1.2 >>> 48) (edges edge1_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_7_7 := combineSides pb1_7_7A pb1_7_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).1.1 (edges edge1_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).1.1 >>> 48) (edges edge1_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_7_7 := combineSides pc1_7_7A pc1_7_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).2.2 (edges edge1_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).2.2 >>> 48) (edges edge1_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_7_7 := combineSides pd1_7_7A pd1_7_7B

def prod1_7_7 := joinSigns edge1_7 edge1_7 pa1_7_7 pb1_7_7 pc1_7_7 pd1_7_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_9.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_9.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_9_10 := combineSides pa1_9_10A pa1_9_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_9.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_9.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_9_10 := combineSides pb1_9_10A pb1_9_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_9.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_9.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_9_10 := combineSides pc1_9_10A pc1_9_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_9.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_9.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_9_10 := combineSides pd1_9_10A pd1_9_10B

def prod1_9_10 := joinSigns edge1_9 edge1_10 pa1_9_10 pb1_9_10 pc1_9_10 pd1_9_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_6 := combineSides pa2_0_6A pa2_0_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_6 := combineSides pb2_0_6A pb2_0_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_6 := combineSides pc2_0_6A pc2_0_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_6 := combineSides pd2_0_6A pd2_0_6B

def prod2_0_6 := joinSigns edge2_0 edge2_6 pa2_0_6 pb2_0_6 pc2_0_6 pd2_0_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_4 := combineSides pa2_1_4A pa2_1_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_4 := combineSides pb2_1_4A pb2_1_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_4 := combineSides pc2_1_4A pc2_1_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_4 := combineSides pd2_1_4A pd2_1_4B

def prod2_1_4 := joinSigns edge2_1 edge2_4 pa2_1_4 pb2_1_4 pc2_1_4 pd2_1_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.1 (edges edge2_3.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.1 >>> 48) (edges edge2_3.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_2_3 := combineSides pa2_2_3A pa2_2_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.2 (edges edge2_3.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.2 >>> 48) (edges edge2_3.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_2_3 := combineSides pb2_2_3A pb2_2_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.1 (edges edge2_3.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.1 >>> 48) (edges edge2_3.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_2_3 := combineSides pc2_2_3A pc2_2_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.2 (edges edge2_3.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.2 >>> 48) (edges edge2_3.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_2_3 := combineSides pd2_2_3A pd2_2_3B

def prod2_2_3 := joinSigns edge2_2 edge2_3 pa2_2_3 pb2_2_3 pc2_2_3 pd2_2_3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.1 (edges edge2_3.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.1 >>> 48) (edges edge2_3.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_3_3 := combineSides pa2_3_3A pa2_3_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.2 (edges edge2_3.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.2 >>> 48) (edges edge2_3.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_3_3 := combineSides pb2_3_3A pb2_3_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.1 (edges edge2_3.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.1 >>> 48) (edges edge2_3.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_3_3 := combineSides pc2_3_3A pc2_3_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.2 (edges edge2_3.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.2 >>> 48) (edges edge2_3.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_3_3 := combineSides pd2_3_3A pd2_3_3B

def prod2_3_3 := joinSigns edge2_3 edge2_3 pa2_3_3 pb2_3_3 pc2_3_3 pd2_3_3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.1 (edges edge2_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.1 >>> 48) (edges edge2_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_4_4 := combineSides pa2_4_4A pa2_4_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.2 (edges edge2_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.2 >>> 48) (edges edge2_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_4_4 := combineSides pb2_4_4A pb2_4_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.1 (edges edge2_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.1 >>> 48) (edges edge2_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_4_4 := combineSides pc2_4_4A pc2_4_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.2 (edges edge2_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.2 >>> 48) (edges edge2_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_4_4 := combineSides pd2_4_4A pd2_4_4B

def prod2_4_4 := joinSigns edge2_4 edge2_4 pa2_4_4 pb2_4_4 pc2_4_4 pd2_4_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.1 (edges edge2_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.1 >>> 48) (edges edge2_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_5_6 := combineSides pa2_5_6A pa2_5_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.2 (edges edge2_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.2 >>> 48) (edges edge2_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_5_6 := combineSides pb2_5_6A pb2_5_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.1 (edges edge2_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.1 >>> 48) (edges edge2_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_5_6 := combineSides pc2_5_6A pc2_5_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.2 (edges edge2_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.2 >>> 48) (edges edge2_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_5_6 := combineSides pd2_5_6A pd2_5_6B

def prod2_5_6 := joinSigns edge2_5 edge2_6 pa2_5_6 pb2_5_6 pc2_5_6 pd2_5_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_6_9 := combineSides pa2_6_9A pa2_6_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_6_9 := combineSides pb2_6_9A pb2_6_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_6_9 := combineSides pc2_6_9A pc2_6_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_6_9 := combineSides pd2_6_9A pd2_6_9B

def prod2_6_9 := joinSigns edge2_6 edge2_9 pa2_6_9 pb2_6_9 pc2_6_9 pd2_6_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_8_10 := combineSides pa2_8_10A pa2_8_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_8_10 := combineSides pb2_8_10A pb2_8_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_8_10 := combineSides pc2_8_10A pc2_8_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_8_10 := combineSides pd2_8_10A pd2_8_10B

def prod2_8_10 := joinSigns edge2_8 edge2_10 pa2_8_10 pb2_8_10 pc2_8_10 pd2_8_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_4 := combineSides pa1_0_4A pa1_0_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_4 := combineSides pb1_0_4A pb1_0_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_4 := combineSides pc1_0_4A pc1_0_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_4 := combineSides pd1_0_4A pd1_0_4B

def prod1_0_4 := joinSigns edge1_0 edge1_4 pa1_0_4 pb1_0_4 pc1_0_4 pd1_0_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_2.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_2.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_2 := combineSides pa1_1_2A pa1_1_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_2.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_2.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_2 := combineSides pb1_1_2A pb1_1_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_2.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_2.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_2 := combineSides pc1_1_2A pc1_1_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_2.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_2.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_2 := combineSides pd1_1_2A pd1_1_2B

def prod1_1_2 := joinSigns edge1_1 edge1_2 pa1_1_2 pb1_1_2 pc1_1_2 pd1_1_2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_10 := combineSides pa1_1_10A pa1_1_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_10 := combineSides pb1_1_10A pb1_1_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_10 := combineSides pc1_1_10A pc1_1_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_10 := combineSides pd1_1_10A pd1_1_10B

def prod1_1_10 := joinSigns edge1_1 edge1_10 pa1_1_10 pb1_1_10 pc1_1_10 pd1_1_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_9 := combineSides pa1_2_9A pa1_2_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_9 := combineSides pb1_2_9A pb1_2_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_9 := combineSides pc1_2_9A pc1_2_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_9 := combineSides pd1_2_9A pd1_2_9B

def prod1_2_9 := joinSigns edge1_2 edge1_9 pa1_2_9 pb1_2_9 pc1_2_9 pd1_2_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_3_9 := combineSides pa1_3_9A pa1_3_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_3_9 := combineSides pb1_3_9A pb1_3_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_3_9 := combineSides pc1_3_9A pc1_3_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_3_9 := combineSides pd1_3_9A pd1_3_9B

def prod1_3_9 := joinSigns edge1_3 edge1_9 pa1_3_9 pb1_3_9 pc1_3_9 pd1_3_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_4_10 := combineSides pa1_4_10A pa1_4_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_4_10 := combineSides pb1_4_10A pb1_4_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_4_10 := combineSides pc1_4_10A pc1_4_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_4_10 := combineSides pd1_4_10A pd1_4_10B

def prod1_4_10 := joinSigns edge1_4 edge1_10 pa1_4_10 pb1_4_10 pc1_4_10 pd1_4_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).2.1 (edges edge1_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).2.1 >>> 48) (edges edge1_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_6_7 := combineSides pa1_6_7A pa1_6_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).1.2 (edges edge1_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).1.2 >>> 48) (edges edge1_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_6_7 := combineSides pb1_6_7A pb1_6_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).1.1 (edges edge1_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).1.1 >>> 48) (edges edge1_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_6_7 := combineSides pc1_6_7A pc1_6_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).2.2 (edges edge1_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).2.2 >>> 48) (edges edge1_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_6_7 := combineSides pd1_6_7A pd1_6_7B

def prod1_6_7 := joinSigns edge1_6 edge1_7 pa1_6_7 pb1_6_7 pc1_6_7 pd1_6_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_8_8 := combineSides pa1_8_8A pa1_8_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_8_8 := combineSides pb1_8_8A pb1_8_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_8_8 := combineSides pc1_8_8A pc1_8_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_8_8 := combineSides pd1_8_8A pd1_8_8B

def prod1_8_8 := joinSigns edge1_8 edge1_8 pa1_8_8 pb1_8_8 pc1_8_8 pd1_8_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_2.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_2.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_2 := combineSides pa2_0_2A pa2_0_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_2.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_2.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_2 := combineSides pb2_0_2A pb2_0_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_2.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_2.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_2 := combineSides pc2_0_2A pc2_0_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_2.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_2.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_2 := combineSides pd2_0_2A pd2_0_2B

def prod2_0_2 := joinSigns edge2_0 edge2_2 pa2_0_2 pb2_0_2 pc2_0_2 pd2_0_2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_10 := combineSides pa2_0_10A pa2_0_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_10 := combineSides pb2_0_10A pb2_0_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_10 := combineSides pc2_0_10A pc2_0_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_10 := combineSides pd2_0_10A pd2_0_10B

def prod2_0_10 := joinSigns edge2_0 edge2_10 pa2_0_10 pb2_0_10 pc2_0_10 pd2_0_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_8 := combineSides pa2_1_8A pa2_1_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_8 := combineSides pb2_1_8A pb2_1_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_8 := combineSides pc2_1_8A pc2_1_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_8 := combineSides pd2_1_8A pd2_1_8B

def prod2_1_8 := joinSigns edge2_1 edge2_8 pa2_1_8 pb2_1_8 pc2_1_8 pd2_1_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.1 (edges edge2_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.1 >>> 48) (edges edge2_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_2_7 := combineSides pa2_2_7A pa2_2_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.2 (edges edge2_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.2 >>> 48) (edges edge2_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_2_7 := combineSides pb2_2_7A pb2_2_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.1 (edges edge2_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.1 >>> 48) (edges edge2_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_2_7 := combineSides pc2_2_7A pc2_2_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.2 (edges edge2_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.2 >>> 48) (edges edge2_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_2_7 := combineSides pd2_2_7A pd2_2_7B

def prod2_2_7 := joinSigns edge2_2 edge2_7 pa2_2_7 pb2_2_7 pc2_2_7 pd2_2_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.1 (edges edge2_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.1 >>> 48) (edges edge2_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_3_7 := combineSides pa2_3_7A pa2_3_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.2 (edges edge2_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.2 >>> 48) (edges edge2_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_3_7 := combineSides pb2_3_7A pb2_3_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.1 (edges edge2_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.1 >>> 48) (edges edge2_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_3_7 := combineSides pc2_3_7A pc2_3_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.2 (edges edge2_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.2 >>> 48) (edges edge2_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_3_7 := combineSides pd2_3_7A pd2_3_7B

def prod2_3_7 := joinSigns edge2_3 edge2_7 pa2_3_7 pb2_3_7 pc2_3_7 pd2_3_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_4_8 := combineSides pa2_4_8A pa2_4_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_4_8 := combineSides pb2_4_8A pb2_4_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_4_8 := combineSides pc2_4_8A pc2_4_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_4_8 := combineSides pd2_4_8A pd2_4_8B

def prod2_4_8 := joinSigns edge2_4 edge2_8 pa2_4_8 pb2_4_8 pc2_4_8 pd2_4_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_5_10 := combineSides pa2_5_10A pa2_5_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_5_10 := combineSides pb2_5_10A pb2_5_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_5_10 := combineSides pc2_5_10A pc2_5_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_5_10 := combineSides pd2_5_10A pd2_5_10B

def prod2_5_10 := joinSigns edge2_5 edge2_10 pa2_5_10 pb2_5_10 pc2_5_10 pd2_5_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_7_9 := combineSides pa2_7_9A pa2_7_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_7_9 := combineSides pb2_7_9A pb2_7_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_7_9 := combineSides pc2_7_9A pc2_7_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_7_9 := combineSides pd2_7_9A pd2_7_9B

def prod2_7_9 := joinSigns edge2_7 edge2_9 pa2_7_9 pb2_7_9 pc2_7_9 pd2_7_9

end
end Outer186
