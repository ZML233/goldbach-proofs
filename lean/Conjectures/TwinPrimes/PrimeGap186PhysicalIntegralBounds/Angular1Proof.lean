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

/- Reciprocal and repeated jet evaluations for rows 20, 28. -/
namespace Outer186.R20
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def qq : {v : Eval // v = Low.reciprocal 25 46580} := by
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
def tailE : {v : Eval // v = Low.tail qq.val 32 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

end
end Outer186.R20

namespace Outer186.R28
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def qq : {v : Eval // v = Low.reciprocal 2116 46580} := by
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
def tailE : {v : Eval // v = Low.tail qq.val 32 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

end
end Outer186.R28

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section


set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_1.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_1.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_1 := combineSides pa1_0_1A pa1_0_1B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_1.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_1.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_1 := combineSides pb1_0_1A pb1_0_1B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_1.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_1.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_1 := combineSides pc1_0_1A pc1_0_1B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_1.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_1.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_1 := combineSides pd1_0_1A pd1_0_1B

def prod1_0_1 := joinSigns edge1_0 edge1_1 pa1_0_1 pb1_0_1 pc1_0_1 pd1_0_1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_9 := combineSides pa1_0_9A pa1_0_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_9 := combineSides pb1_0_9A pb1_0_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_9 := combineSides pc1_0_9A pc1_0_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_9 := combineSides pd1_0_9A pd1_0_9B

def prod1_0_9 := joinSigns edge1_0 edge1_9 pa1_0_9 pb1_0_9 pc1_0_9 pd1_0_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_7 := combineSides pa1_1_7A pa1_1_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_7 := combineSides pb1_1_7A pb1_1_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_7 := combineSides pc1_1_7A pc1_1_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_7 := combineSides pd1_1_7A pd1_1_7B

def prod1_1_7 := joinSigns edge1_1 edge1_7 pa1_1_7 pb1_1_7 pc1_1_7 pd1_1_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_6 := combineSides pa1_2_6A pa1_2_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_6 := combineSides pb1_2_6A pb1_2_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_6 := combineSides pc1_2_6A pc1_2_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_6 := combineSides pd1_2_6A pd1_2_6B

def prod1_2_6 := joinSigns edge1_2 edge1_6 pa1_2_6 pb1_2_6 pc1_2_6 pd1_2_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.1 (edges edge1_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.1 >>> 48) (edges edge1_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_3_6 := combineSides pa1_3_6A pa1_3_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.2 (edges edge1_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.2 >>> 48) (edges edge1_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_3_6 := combineSides pb1_3_6A pb1_3_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.1 (edges edge1_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.1 >>> 48) (edges edge1_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_3_6 := combineSides pc1_3_6A pc1_3_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.2 (edges edge1_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.2 >>> 48) (edges edge1_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_3_6 := combineSides pd1_3_6A pd1_3_6B

def prod1_3_6 := joinSigns edge1_3 edge1_6 pa1_3_6 pb1_3_6 pc1_3_6 pd1_3_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.1 (edges edge1_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_4_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.1 >>> 48) (edges edge1_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_4_7 := combineSides pa1_4_7A pa1_4_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.2 (edges edge1_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_4_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.2 >>> 48) (edges edge1_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_4_7 := combineSides pb1_4_7A pb1_4_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).1.1 (edges edge1_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_4_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).1.1 >>> 48) (edges edge1_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_4_7 := combineSides pc1_4_7A pc1_4_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_4.val).2.2 (edges edge1_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_4_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_4.val).2.2 >>> 48) (edges edge1_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_4_7 := combineSides pd1_4_7A pd1_4_7B

def prod1_4_7 := joinSigns edge1_4 edge1_7 pa1_4_7 pb1_4_7 pc1_4_7 pd1_4_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_5_9 := combineSides pa1_5_9A pa1_5_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_5_9 := combineSides pb1_5_9A pb1_5_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_5_9 := combineSides pc1_5_9A pc1_5_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_5_9 := combineSides pd1_5_9A pd1_5_9B

def prod1_5_9 := joinSigns edge1_5 edge1_9 pa1_5_9 pb1_5_9 pc1_5_9 pd1_5_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_7_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_7_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_7_8 := combineSides pa1_7_8A pa1_7_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_7_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_7_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_7_8 := combineSides pb1_7_8A pb1_7_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_7_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_7_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_7_8 := combineSides pc1_7_8A pc1_7_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_7_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_7.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_7_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_7.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_7_8 := combineSides pd1_7_8A pd1_7_8B

def prod1_7_8 := joinSigns edge1_7 edge1_8 pa1_7_8 pb1_7_8 pc1_7_8 pd1_7_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_10_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_10.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_10_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_10.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_10_10 := combineSides pa1_10_10A pa1_10_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_10_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_10.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_10_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_10.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_10_10 := combineSides pb1_10_10A pb1_10_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_10_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_10.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_10_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_10.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_10_10 := combineSides pc1_10_10A pc1_10_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_10_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_10.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_10_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_10.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_10_10 := combineSides pd1_10_10A pd1_10_10B

def prod1_10_10 := joinSigns edge1_10 edge1_10 pa1_10_10 pb1_10_10 pc1_10_10 pd1_10_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_7 := combineSides pa2_0_7A pa2_0_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_7 := combineSides pb2_0_7A pb2_0_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_7 := combineSides pc2_0_7A pc2_0_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_7 := combineSides pd2_0_7A pd2_0_7B

def prod2_0_7 := joinSigns edge2_0 edge2_7 pa2_0_7 pb2_0_7 pc2_0_7 pd2_0_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_5 := combineSides pa2_1_5A pa2_1_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_5 := combineSides pb2_1_5A pb2_1_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_5 := combineSides pc2_1_5A pc2_1_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_5 := combineSides pd2_1_5A pd2_1_5B

def prod2_1_5 := joinSigns edge2_1 edge2_5 pa2_1_5 pb2_1_5 pc2_1_5 pd2_1_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.1 (edges edge2_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.1 >>> 48) (edges edge2_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_2_4 := combineSides pa2_2_4A pa2_2_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.2 (edges edge2_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.2 >>> 48) (edges edge2_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_2_4 := combineSides pb2_2_4A pb2_2_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.1 (edges edge2_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.1 >>> 48) (edges edge2_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_2_4 := combineSides pc2_2_4A pc2_2_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.2 (edges edge2_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.2 >>> 48) (edges edge2_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_2_4 := combineSides pd2_2_4A pd2_2_4B

def prod2_2_4 := joinSigns edge2_2 edge2_4 pa2_2_4 pb2_2_4 pc2_2_4 pd2_2_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.1 (edges edge2_4.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.1 >>> 48) (edges edge2_4.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_3_4 := combineSides pa2_3_4A pa2_3_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.2 (edges edge2_4.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.2 >>> 48) (edges edge2_4.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_3_4 := combineSides pb2_3_4A pb2_3_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.1 (edges edge2_4.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.1 >>> 48) (edges edge2_4.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_3_4 := combineSides pc2_3_4A pc2_3_4B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_4A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.2 (edges edge2_4.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_4B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.2 >>> 48) (edges edge2_4.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_3_4 := combineSides pd2_3_4A pd2_3_4B

def prod2_3_4 := joinSigns edge2_3 edge2_4 pa2_3_4 pb2_3_4 pc2_3_4 pd2_3_4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.1 (edges edge2_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.1 >>> 48) (edges edge2_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_4_5 := combineSides pa2_4_5A pa2_4_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.2 (edges edge2_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.2 >>> 48) (edges edge2_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_4_5 := combineSides pb2_4_5A pb2_4_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.1 (edges edge2_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.1 >>> 48) (edges edge2_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_4_5 := combineSides pc2_4_5A pc2_4_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.2 (edges edge2_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.2 >>> 48) (edges edge2_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_4_5 := combineSides pd2_4_5A pd2_4_5B

def prod2_4_5 := joinSigns edge2_4 edge2_5 pa2_4_5 pb2_4_5 pc2_4_5 pd2_4_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.1 (edges edge2_7.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_5_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.1 >>> 48) (edges edge2_7.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_5_7 := combineSides pa2_5_7A pa2_5_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.2 (edges edge2_7.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_5_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.2 >>> 48) (edges edge2_7.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_5_7 := combineSides pb2_5_7A pb2_5_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).1.1 (edges edge2_7.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_5_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).1.1 >>> 48) (edges edge2_7.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_5_7 := combineSides pc2_5_7A pc2_5_7B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_7A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_5.val).2.2 (edges edge2_7.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_5_7B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_5.val).2.2 >>> 48) (edges edge2_7.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_5_7 := combineSides pd2_5_7A pd2_5_7B

def prod2_5_7 := joinSigns edge2_5 edge2_7 pa2_5_7 pb2_5_7 pc2_5_7 pd2_5_7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_6_10 := combineSides pa2_6_10A pa2_6_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_6_10 := combineSides pb2_6_10A pb2_6_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_6_10 := combineSides pc2_6_10A pc2_6_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_6_10 := combineSides pd2_6_10A pd2_6_10B

def prod2_6_10 := joinSigns edge2_6 edge2_10 pa2_6_10 pb2_6_10 pc2_6_10 pd2_6_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_9_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_9_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_9_9 := combineSides pa2_9_9A pa2_9_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_9_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_9_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_9_9 := combineSides pb2_9_9A pb2_9_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_9_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_9_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_9_9 := combineSides pc2_9_9A pc2_9_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_9_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_9.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_9_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_9.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_9_9 := combineSides pd2_9_9A pd2_9_9B

def prod2_9_9 := joinSigns edge2_9 edge2_9 pa2_9_9 pb2_9_9 pc2_9_9 pd2_9_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.1 (edges edge1_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_0_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.1 >>> 48) (edges edge1_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_0_5 := combineSides pa1_0_5A pa1_0_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.2 (edges edge1_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_0_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.2 >>> 48) (edges edge1_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_0_5 := combineSides pb1_0_5A pb1_0_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).1.1 (edges edge1_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_0_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).1.1 >>> 48) (edges edge1_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_0_5 := combineSides pc1_0_5A pc1_0_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_0.val).2.2 (edges edge1_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_0_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_0.val).2.2 >>> 48) (edges edge1_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_0_5 := combineSides pd1_0_5A pd1_0_5B

def prod1_0_5 := joinSigns edge1_0 edge1_5 pa1_0_5 pb1_0_5 pc1_0_5 pd1_0_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.1 (edges edge1_3.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_1_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.1 >>> 48) (edges edge1_3.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_1_3 := combineSides pa1_1_3A pa1_1_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.2 (edges edge1_3.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_1_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.2 >>> 48) (edges edge1_3.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_1_3 := combineSides pb1_1_3A pb1_1_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).1.1 (edges edge1_3.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_1_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).1.1 >>> 48) (edges edge1_3.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_1_3 := combineSides pc1_1_3A pc1_1_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_1.val).2.2 (edges edge1_3.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_1_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_1.val).2.2 >>> 48) (edges edge1_3.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_1_3 := combineSides pd1_1_3A pd1_1_3B

def prod1_1_3 := joinSigns edge1_1 edge1_3 pa1_1_3 pb1_1_3 pc1_1_3 pd1_1_3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_2.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_2.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_2 := combineSides pa1_2_2A pa1_2_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_2.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_2.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_2 := combineSides pb1_2_2A pb1_2_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_2.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_2.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_2 := combineSides pc1_2_2A pc1_2_2B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_2A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_2.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_2B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_2.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_2 := combineSides pd1_2_2A pd1_2_2B

def prod1_2_2 := joinSigns edge1_2 edge1_2 pa1_2_2 pb1_2_2 pc1_2_2 pd1_2_2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_2_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_2_10 := combineSides pa1_2_10A pa1_2_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_2_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_2_10 := combineSides pb1_2_10A pb1_2_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_2_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_2_10 := combineSides pc1_2_10A pc1_2_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_2.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_2_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_2.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_2_10 := combineSides pd1_2_10A pd1_2_10B

def prod1_2_10 := joinSigns edge1_2 edge1_10 pa1_2_10 pb1_2_10 pc1_2_10 pd1_2_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.1 (edges edge1_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_3_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.1 >>> 48) (edges edge1_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_3_10 := combineSides pa1_3_10A pa1_3_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.2 (edges edge1_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_3_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.2 >>> 48) (edges edge1_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_3_10 := combineSides pb1_3_10A pb1_3_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).1.1 (edges edge1_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_3_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).1.1 >>> 48) (edges edge1_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_3_10 := combineSides pc1_3_10A pc1_3_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_3.val).2.2 (edges edge1_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_3_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_3.val).2.2 >>> 48) (edges edge1_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_3_10 := combineSides pd1_3_10A pd1_3_10B

def prod1_3_10 := joinSigns edge1_3 edge1_10 pa1_3_10 pb1_3_10 pc1_3_10 pd1_3_10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.1 (edges edge1_5.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_5_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.1 >>> 48) (edges edge1_5.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_5_5 := combineSides pa1_5_5A pa1_5_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.2 (edges edge1_5.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_5_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.2 >>> 48) (edges edge1_5.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_5_5 := combineSides pb1_5_5A pb1_5_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).1.1 (edges edge1_5.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_5_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).1.1 >>> 48) (edges edge1_5.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_5_5 := combineSides pc1_5_5A pc1_5_5B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_5A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_5.val).2.2 (edges edge1_5.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_5_5B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_5.val).2.2 >>> 48) (edges edge1_5.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_5_5 := combineSides pd1_5_5A pd1_5_5B

def prod1_5_5 := joinSigns edge1_5 edge1_5 pa1_5_5 pb1_5_5 pc1_5_5 pd1_5_5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_6_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).2.1 (edges edge1_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_6_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).2.1 >>> 48) (edges edge1_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_6_8 := combineSides pa1_6_8A pa1_6_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_6_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).1.2 (edges edge1_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_6_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).1.2 >>> 48) (edges edge1_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_6_8 := combineSides pb1_6_8A pb1_6_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_6_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).1.1 (edges edge1_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_6_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).1.1 >>> 48) (edges edge1_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_6_8 := combineSides pc1_6_8A pc1_6_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_6_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_6.val).2.2 (edges edge1_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_6_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_6.val).2.2 >>> 48) (edges edge1_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_6_8 := combineSides pd1_6_8A pd1_6_8B

def prod1_6_8 := joinSigns edge1_6 edge1_8 pa1_6_8 pb1_6_8 pc1_6_8 pd1_6_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_8_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).2.1 (edges edge1_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa1_8_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).2.1 >>> 48) (edges edge1_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa1_8_9 := combineSides pa1_8_9A pa1_8_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_8_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).1.2 (edges edge1_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb1_8_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).1.2 >>> 48) (edges edge1_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb1_8_9 := combineSides pb1_8_9A pb1_8_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_8_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).1.1 (edges edge1_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc1_8_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).1.1 >>> 48) (edges edge1_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc1_8_9 := combineSides pc1_8_9A pc1_8_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_8_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge1_8.val).2.2 (edges edge1_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd1_8_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge1_8.val).2.2 >>> 48) (edges edge1_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd1_8_9 := combineSides pd1_8_9A pd1_8_9B

def prod1_8_9 := joinSigns edge1_8 edge1_9 pa1_8_9 pb1_8_9 pc1_8_9 pd1_8_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.1 (edges edge2_3.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_0_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.1 >>> 48) (edges edge2_3.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_0_3 := combineSides pa2_0_3A pa2_0_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.2 (edges edge2_3.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_0_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.2 >>> 48) (edges edge2_3.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_0_3 := combineSides pb2_0_3A pb2_0_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).1.1 (edges edge2_3.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_0_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).1.1 >>> 48) (edges edge2_3.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_0_3 := combineSides pc2_0_3A pc2_0_3B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_3A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_0.val).2.2 (edges edge2_3.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_0_3B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_0.val).2.2 >>> 48) (edges edge2_3.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_0_3 := combineSides pd2_0_3A pd2_0_3B

def prod2_0_3 := joinSigns edge2_0 edge2_3 pa2_0_3 pb2_0_3 pc2_0_3 pd2_0_3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_1.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_1.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_1 := combineSides pa2_1_1A pa2_1_1B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_1.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_1.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_1 := combineSides pb2_1_1A pb2_1_1B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_1.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_1.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_1 := combineSides pc2_1_1A pc2_1_1B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_1A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_1.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_1B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_1.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_1 := combineSides pd2_1_1A pd2_1_1B

def prod2_1_1 := joinSigns edge2_1 edge2_1 pa2_1_1 pb2_1_1 pc2_1_1 pd2_1_1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_1_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_1_9 := combineSides pa2_1_9A pa2_1_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_1_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_1_9 := combineSides pb2_1_9A pb2_1_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_1_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_1_9 := combineSides pc2_1_9A pc2_1_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_1.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_1_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_1.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_1_9 := combineSides pd2_1_9A pd2_1_9B

def prod2_1_9 := joinSigns edge2_1 edge2_9 pa2_1_9 pb2_1_9 pc2_1_9 pd2_1_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_2_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_2_8 := combineSides pa2_2_8A pa2_2_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_2_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_2_8 := combineSides pb2_2_8A pb2_2_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_2_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_2_8 := combineSides pc2_2_8A pc2_2_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_2.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_2_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_2.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_2_8 := combineSides pd2_2_8A pd2_2_8B

def prod2_2_8 := joinSigns edge2_2 edge2_8 pa2_2_8 pb2_2_8 pc2_2_8 pd2_2_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.1 (edges edge2_8.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_3_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.1 >>> 48) (edges edge2_8.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_3_8 := combineSides pa2_3_8A pa2_3_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.2 (edges edge2_8.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_3_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.2 >>> 48) (edges edge2_8.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_3_8 := combineSides pb2_3_8A pb2_3_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).1.1 (edges edge2_8.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_3_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).1.1 >>> 48) (edges edge2_8.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_3_8 := combineSides pc2_3_8A pc2_3_8B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_8A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_3.val).2.2 (edges edge2_8.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_3_8B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_3.val).2.2 >>> 48) (edges edge2_8.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_3_8 := combineSides pd2_3_8A pd2_3_8B

def prod2_3_8 := joinSigns edge2_3 edge2_8 pa2_3_8 pb2_3_8 pc2_3_8 pd2_3_8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.1 (edges edge2_9.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_4_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.1 >>> 48) (edges edge2_9.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_4_9 := combineSides pa2_4_9A pa2_4_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.2 (edges edge2_9.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_4_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.2 >>> 48) (edges edge2_9.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_4_9 := combineSides pb2_4_9A pb2_4_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).1.1 (edges edge2_9.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_4_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).1.1 >>> 48) (edges edge2_9.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_4_9 := combineSides pc2_4_9A pc2_4_9B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_9A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_4.val).2.2 (edges edge2_9.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_4_9B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_4.val).2.2 >>> 48) (edges edge2_9.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_4_9 := combineSides pd2_4_9A pd2_4_9B

def prod2_4_9 := joinSigns edge2_4 edge2_9 pa2_4_9 pb2_4_9 pc2_4_9 pd2_4_9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.1 (edges edge2_6.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_6_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.1 >>> 48) (edges edge2_6.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_6_6 := combineSides pa2_6_6A pa2_6_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.2 (edges edge2_6.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_6_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.2 >>> 48) (edges edge2_6.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_6_6 := combineSides pb2_6_6A pb2_6_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).1.1 (edges edge2_6.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_6_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).1.1 >>> 48) (edges edge2_6.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_6_6 := combineSides pc2_6_6A pc2_6_6B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_6A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_6.val).2.2 (edges edge2_6.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_6_6B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_6.val).2.2 >>> 48) (edges edge2_6.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_6_6 := combineSides pd2_6_6A pd2_6_6B

def prod2_6_6 := joinSigns edge2_6 edge2_6 pa2_6_6 pb2_6_6 pc2_6_6 pd2_6_6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_7_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).2.1 (edges edge2_10.val).2.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pa2_7_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).2.1 >>> 48) (edges edge2_10.val).2.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pa2_7_10 := combineSides pa2_7_10A pa2_7_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_7_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).1.2 (edges edge2_10.val).1.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pb2_7_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).1.2 >>> 48) (edges edge2_10.val).1.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pb2_7_10 := combineSides pb2_7_10A pb2_7_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_7_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).1.1 (edges edge2_10.val).2.2 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pc2_7_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).1.1 >>> 48) (edges edge2_10.val).2.2 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pc2_7_10 := combineSides pc2_7_10A pc2_7_10B

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_7_10A : {v : ℕ // v = directProduct 200 N 97 (edges edge2_7.val).2.2 (edges edge2_10.val).1.1 48} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pd2_7_10B : {v : ℕ // v = directProduct 200 N 97 ((edges edge2_7.val).2.2 >>> 48) (edges edge2_10.val).1.1 49} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def pd2_7_10 := combineSides pd2_7_10A pd2_7_10B

def prod2_7_10 := joinSigns edge2_7 edge2_10 pa2_7_10 pb2_7_10 pc2_7_10 pd2_7_10

end
end Outer186
