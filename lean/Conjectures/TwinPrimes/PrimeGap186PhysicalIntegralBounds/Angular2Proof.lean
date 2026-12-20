import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Edges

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

/- Reciprocal and repeated jet evaluations for rows 21, 29. -/
namespace Outer186.R21
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def qq : {v : Eval // v = Low.reciprocal 50 46580} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step5 : {v : Low.State // v = Low.steps qq.val 0 Low.base 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step10 : {v : Low.State // v = Low.steps qq.val 5 step5.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step15 : {v : Low.State // v = Low.steps qq.val 10 step10.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step20 : {v : Low.State // v = Low.steps qq.val 15 step15.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step25 : {v : Low.State // v = Low.steps qq.val 20 step20.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step30 : {v : Low.State // v = Low.steps qq.val 25 step25.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step32 : {v : Low.State // v = Low.steps qq.val 30 step30.val 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tailE : {v : Eval // v = Low.tail qq.val 32 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

end
end Outer186.R21

namespace Outer186.R29
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def qq : {v : Eval // v = Low.reciprocal 3175 46580} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step5 : {v : Low.State // v = Low.steps qq.val 0 Low.base 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step10 : {v : Low.State // v = Low.steps qq.val 5 step5.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step15 : {v : Low.State // v = Low.steps qq.val 10 step10.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step20 : {v : Low.State // v = Low.steps qq.val 15 step15.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step25 : {v : Low.State // v = Low.steps qq.val 20 step20.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step30 : {v : Low.State // v = Low.steps qq.val 25 step25.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tailE : {v : Eval // v = Low.tail qq.val 30 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

end
end Outer186.R29

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section


set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_2.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_2.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_2 := combineSides pa1_0_2A pa1_0_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_2.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_2.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_2 := combineSides pb1_0_2A pb1_0_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_2.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_2.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_2 := combineSides pc1_0_2A pc1_0_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_2.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_2.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_2 := combineSides pd1_0_2A pd1_0_2B

def prod1_0_2 := joinSigns edge1_0 edge1_2 pa1_0_2 pb1_0_2 pc1_0_2 pd1_0_2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_10 := combineSides pa1_0_10A pa1_0_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_10 := combineSides pb1_0_10A pb1_0_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_10 := combineSides pc1_0_10A pc1_0_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_10 := combineSides pd1_0_10A pd1_0_10B

def prod1_0_10 := joinSigns edge1_0 edge1_10 pa1_0_10 pb1_0_10 pc1_0_10 pd1_0_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_8 := combineSides pa1_1_8A pa1_1_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_8 := combineSides pb1_1_8A pb1_1_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_8 := combineSides pc1_1_8A pc1_1_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_8 := combineSides pd1_1_8A pd1_1_8B

def prod1_1_8 := joinSigns edge1_1 edge1_8 pa1_1_8 pb1_1_8 pc1_1_8 pd1_1_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_7 := combineSides pa1_2_7A pa1_2_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_7 := combineSides pb1_2_7A pb1_2_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_7 := combineSides pc1_2_7A pc1_2_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_7 := combineSides pd1_2_7A pd1_2_7B

def prod1_2_7 := joinSigns edge1_2 edge1_7 pa1_2_7 pb1_2_7 pc1_2_7 pd1_2_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.1 (edges edge1_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.1 >>> 48) (edges edge1_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_3_7 := combineSides pa1_3_7A pa1_3_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.2 (edges edge1_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.2 >>> 48) (edges edge1_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_3_7 := combineSides pb1_3_7A pb1_3_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.1 (edges edge1_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.1 >>> 48) (edges edge1_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_3_7 := combineSides pc1_3_7A pc1_3_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.2 (edges edge1_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.2 >>> 48) (edges edge1_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_3_7 := combineSides pd1_3_7A pd1_3_7B

def prod1_3_7 := joinSigns edge1_3 edge1_7 pa1_3_7 pb1_3_7 pc1_3_7 pd1_3_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_4_8 := combineSides pa1_4_8A pa1_4_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_4_8 := combineSides pb1_4_8A pb1_4_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_4_8 := combineSides pc1_4_8A pc1_4_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_4_8 := combineSides pd1_4_8A pd1_4_8B

def prod1_4_8 := joinSigns edge1_4 edge1_8 pa1_4_8 pb1_4_8 pc1_4_8 pd1_4_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_5_10 := combineSides pa1_5_10A pa1_5_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_5_10 := combineSides pb1_5_10A pb1_5_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_5_10 := combineSides pc1_5_10A pc1_5_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_5_10 := combineSides pd1_5_10A pd1_5_10B

def prod1_5_10 := joinSigns edge1_5 edge1_10 pa1_5_10 pb1_5_10 pc1_5_10 pd1_5_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_7_9 := combineSides pa1_7_9A pa1_7_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_7_9 := combineSides pb1_7_9A pb1_7_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_7_9 := combineSides pc1_7_9A pc1_7_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_7_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_7_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_7_9 := combineSides pd1_7_9A pd1_7_9B

def prod1_7_9 := joinSigns edge1_7 edge1_9 pa1_7_9 pb1_7_9 pc1_7_9 pd1_7_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_0.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_0.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_0 := combineSides pa2_0_0A pa2_0_0B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_0.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_0.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_0 := combineSides pb2_0_0A pb2_0_0B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_0.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_0.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_0 := combineSides pc2_0_0A pc2_0_0B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_0A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_0.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_0B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_0.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_0 := combineSides pd2_0_0A pd2_0_0B

def prod2_0_0 := joinSigns edge2_0 edge2_0 pa2_0_0 pb2_0_0 pc2_0_0 pd2_0_0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_8 := combineSides pa2_0_8A pa2_0_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_8 := combineSides pb2_0_8A pb2_0_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_8 := combineSides pc2_0_8A pc2_0_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_8 := combineSides pd2_0_8A pd2_0_8B

def prod2_0_8 := joinSigns edge2_0 edge2_8 pa2_0_8 pb2_0_8 pc2_0_8 pd2_0_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_6 := combineSides pa2_1_6A pa2_1_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_6 := combineSides pb2_1_6A pb2_1_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_6 := combineSides pc2_1_6A pc2_1_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_6 := combineSides pd2_1_6A pd2_1_6B

def prod2_1_6 := joinSigns edge2_1 edge2_6 pa2_1_6 pb2_1_6 pc2_1_6 pd2_1_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.1 (edges edge2_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.1 >>> 48) (edges edge2_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_2_5 := combineSides pa2_2_5A pa2_2_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.2 (edges edge2_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.2 >>> 48) (edges edge2_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_2_5 := combineSides pb2_2_5A pb2_2_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.1 (edges edge2_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.1 >>> 48) (edges edge2_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_2_5 := combineSides pc2_2_5A pc2_2_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.2 (edges edge2_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.2 >>> 48) (edges edge2_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_2_5 := combineSides pd2_2_5A pd2_2_5B

def prod2_2_5 := joinSigns edge2_2 edge2_5 pa2_2_5 pb2_2_5 pc2_2_5 pd2_2_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.1 (edges edge2_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.1 >>> 48) (edges edge2_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_3_5 := combineSides pa2_3_5A pa2_3_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.2 (edges edge2_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.2 >>> 48) (edges edge2_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_3_5 := combineSides pb2_3_5A pb2_3_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.1 (edges edge2_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.1 >>> 48) (edges edge2_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_3_5 := combineSides pc2_3_5A pc2_3_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.2 (edges edge2_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.2 >>> 48) (edges edge2_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_3_5 := combineSides pd2_3_5A pd2_3_5B

def prod2_3_5 := joinSigns edge2_3 edge2_5 pa2_3_5 pb2_3_5 pc2_3_5 pd2_3_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.1 (edges edge2_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.1 >>> 48) (edges edge2_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_4_6 := combineSides pa2_4_6A pa2_4_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.2 (edges edge2_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.2 >>> 48) (edges edge2_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_4_6 := combineSides pb2_4_6A pb2_4_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.1 (edges edge2_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.1 >>> 48) (edges edge2_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_4_6 := combineSides pc2_4_6A pc2_4_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.2 (edges edge2_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.2 >>> 48) (edges edge2_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_4_6 := combineSides pd2_4_6A pd2_4_6B

def prod2_4_6 := joinSigns edge2_4 edge2_6 pa2_4_6 pb2_4_6 pc2_4_6 pd2_4_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_5_8 := combineSides pa2_5_8A pa2_5_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_5_8 := combineSides pb2_5_8A pb2_5_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_5_8 := combineSides pc2_5_8A pc2_5_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_5_8 := combineSides pd2_5_8A pd2_5_8B

def prod2_5_8 := joinSigns edge2_5 edge2_8 pa2_5_8 pb2_5_8 pc2_5_8 pd2_5_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).2.1 (edges edge2_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).2.1 >>> 48) (edges edge2_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_7_7 := combineSides pa2_7_7A pa2_7_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).1.2 (edges edge2_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).1.2 >>> 48) (edges edge2_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_7_7 := combineSides pb2_7_7A pb2_7_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).1.1 (edges edge2_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).1.1 >>> 48) (edges edge2_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_7_7 := combineSides pc2_7_7A pc2_7_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_7_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).2.2 (edges edge2_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_7_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).2.2 >>> 48) (edges edge2_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_7_7 := combineSides pd2_7_7A pd2_7_7B

def prod2_7_7 := joinSigns edge2_7 edge2_7 pa2_7_7 pb2_7_7 pc2_7_7 pd2_7_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_9_10 := combineSides pa2_9_10A pa2_9_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_9_10 := combineSides pb2_9_10A pb2_9_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_9_10 := combineSides pc2_9_10A pc2_9_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_9_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_9_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_9_10 := combineSides pd2_9_10A pd2_9_10B

def prod2_9_10 := joinSigns edge2_9 edge2_10 pa2_9_10 pb2_9_10 pc2_9_10 pd2_9_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_6 := combineSides pa1_0_6A pa1_0_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_6 := combineSides pb1_0_6A pb1_0_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_6 := combineSides pc1_0_6A pc1_0_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_6 := combineSides pd1_0_6A pd1_0_6B

def prod1_0_6 := joinSigns edge1_0 edge1_6 pa1_0_6 pb1_0_6 pc1_0_6 pd1_0_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_4 := combineSides pa1_1_4A pa1_1_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_4 := combineSides pb1_1_4A pb1_1_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_4 := combineSides pc1_1_4A pc1_1_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_4 := combineSides pd1_1_4A pd1_1_4B

def prod1_1_4 := joinSigns edge1_1 edge1_4 pa1_1_4 pb1_1_4 pc1_1_4 pd1_1_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_3.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_3.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_3 := combineSides pa1_2_3A pa1_2_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_3.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_3.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_3 := combineSides pb1_2_3A pb1_2_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_3.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_3.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_3 := combineSides pc1_2_3A pc1_2_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_3.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_3.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_3 := combineSides pd1_2_3A pd1_2_3B

def prod1_2_3 := joinSigns edge1_2 edge1_3 pa1_2_3 pb1_2_3 pc1_2_3 pd1_2_3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.1 (edges edge1_3.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.1 >>> 48) (edges edge1_3.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_3_3 := combineSides pa1_3_3A pa1_3_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.2 (edges edge1_3.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.2 >>> 48) (edges edge1_3.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_3_3 := combineSides pb1_3_3A pb1_3_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.1 (edges edge1_3.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.1 >>> 48) (edges edge1_3.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_3_3 := combineSides pc1_3_3A pc1_3_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.2 (edges edge1_3.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.2 >>> 48) (edges edge1_3.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_3_3 := combineSides pd1_3_3A pd1_3_3B

def prod1_3_3 := joinSigns edge1_3 edge1_3 pa1_3_3 pb1_3_3 pc1_3_3 pd1_3_3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.1 (edges edge1_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.1 >>> 48) (edges edge1_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_4_4 := combineSides pa1_4_4A pa1_4_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.2 (edges edge1_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.2 >>> 48) (edges edge1_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_4_4 := combineSides pb1_4_4A pb1_4_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.1 (edges edge1_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.1 >>> 48) (edges edge1_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_4_4 := combineSides pc1_4_4A pc1_4_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.2 (edges edge1_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.2 >>> 48) (edges edge1_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_4_4 := combineSides pd1_4_4A pd1_4_4B

def prod1_4_4 := joinSigns edge1_4 edge1_4 pa1_4_4 pb1_4_4 pc1_4_4 pd1_4_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.1 (edges edge1_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.1 >>> 48) (edges edge1_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_5_6 := combineSides pa1_5_6A pa1_5_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.2 (edges edge1_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.2 >>> 48) (edges edge1_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_5_6 := combineSides pb1_5_6A pb1_5_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.1 (edges edge1_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.1 >>> 48) (edges edge1_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_5_6 := combineSides pc1_5_6A pc1_5_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.2 (edges edge1_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.2 >>> 48) (edges edge1_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_5_6 := combineSides pd1_5_6A pd1_5_6B

def prod1_5_6 := joinSigns edge1_5 edge1_6 pa1_5_6 pb1_5_6 pc1_5_6 pd1_5_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_6_9 := combineSides pa1_6_9A pa1_6_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_6_9 := combineSides pb1_6_9A pb1_6_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_6_9 := combineSides pc1_6_9A pc1_6_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_6_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_6_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_6_9 := combineSides pd1_6_9A pd1_6_9B

def prod1_6_9 := joinSigns edge1_6 edge1_9 pa1_6_9 pb1_6_9 pc1_6_9 pd1_6_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_8_10 := combineSides pa1_8_10A pa1_8_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_8_10 := combineSides pb1_8_10A pb1_8_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_8_10 := combineSides pc1_8_10A pc1_8_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_8_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_8_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_8_10 := combineSides pd1_8_10A pd1_8_10B

def prod1_8_10 := joinSigns edge1_8 edge1_10 pa1_8_10 pb1_8_10 pc1_8_10 pd1_8_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_4 := combineSides pa2_0_4A pa2_0_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_4 := combineSides pb2_0_4A pb2_0_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_4 := combineSides pc2_0_4A pc2_0_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_4 := combineSides pd2_0_4A pd2_0_4B

def prod2_0_4 := joinSigns edge2_0 edge2_4 pa2_0_4 pb2_0_4 pc2_0_4 pd2_0_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_2.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_2.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_2 := combineSides pa2_1_2A pa2_1_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_2.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_2.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_2 := combineSides pb2_1_2A pb2_1_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_2.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_2.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_2 := combineSides pc2_1_2A pc2_1_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_2.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_2.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_2 := combineSides pd2_1_2A pd2_1_2B

def prod2_1_2 := joinSigns edge2_1 edge2_2 pa2_1_2 pb2_1_2 pc2_1_2 pd2_1_2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_10 := combineSides pa2_1_10A pa2_1_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_10 := combineSides pb2_1_10A pb2_1_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_10 := combineSides pc2_1_10A pc2_1_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_10 := combineSides pd2_1_10A pd2_1_10B

def prod2_1_10 := joinSigns edge2_1 edge2_10 pa2_1_10 pb2_1_10 pc2_1_10 pd2_1_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_2_9 := combineSides pa2_2_9A pa2_2_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_2_9 := combineSides pb2_2_9A pb2_2_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_2_9 := combineSides pc2_2_9A pc2_2_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_2_9 := combineSides pd2_2_9A pd2_2_9B

def prod2_2_9 := joinSigns edge2_2 edge2_9 pa2_2_9 pb2_2_9 pc2_2_9 pd2_2_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_3_9 := combineSides pa2_3_9A pa2_3_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_3_9 := combineSides pb2_3_9A pb2_3_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_3_9 := combineSides pc2_3_9A pc2_3_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_3_9 := combineSides pd2_3_9A pd2_3_9B

def prod2_3_9 := joinSigns edge2_3 edge2_9 pa2_3_9 pb2_3_9 pc2_3_9 pd2_3_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_4_10 := combineSides pa2_4_10A pa2_4_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_4_10 := combineSides pb2_4_10A pb2_4_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_4_10 := combineSides pc2_4_10A pc2_4_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_4_10 := combineSides pd2_4_10A pd2_4_10B

def prod2_4_10 := joinSigns edge2_4 edge2_10 pa2_4_10 pb2_4_10 pc2_4_10 pd2_4_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.1 (edges edge2_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.1 >>> 48) (edges edge2_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_6_7 := combineSides pa2_6_7A pa2_6_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.2 (edges edge2_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.2 >>> 48) (edges edge2_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_6_7 := combineSides pb2_6_7A pb2_6_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.1 (edges edge2_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.1 >>> 48) (edges edge2_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_6_7 := combineSides pc2_6_7A pc2_6_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.2 (edges edge2_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.2 >>> 48) (edges edge2_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_6_7 := combineSides pd2_6_7A pd2_6_7B

def prod2_6_7 := joinSigns edge2_6 edge2_7 pa2_6_7 pb2_6_7 pc2_6_7 pd2_6_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_8_8 := combineSides pa2_8_8A pa2_8_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_8_8 := combineSides pb2_8_8A pb2_8_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_8_8 := combineSides pc2_8_8A pc2_8_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_8_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_8.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_8_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_8.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_8_8 := combineSides pd2_8_8A pd2_8_8B

def prod2_8_8 := joinSigns edge2_8 edge2_8 pa2_8_8 pb2_8_8 pc2_8_8 pd2_8_8

end
end Outer186
