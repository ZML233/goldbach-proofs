import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations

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

Check the Dickman table in eight consecutive intervals per parameter.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_0 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_1 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_2 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_3 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_4 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_5 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_6 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2331_7 : {v : ℕ // v = RhoFast.assemble 2331 (tiltSize 2331) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span2331 : {v : ℕ // v = (append 480 (min 2331 (tiltSize 2331)) (DickmanNat.rep 480 (min 2331 (tiltSize 2331))*RhoFast.scale)
    (append 480 (RhoFast.lo 2331 (tiltSize 2331) 300 - RhoFast.lo 2331 (tiltSize 2331) 20)
    (append 480 (RhoFast.lo 2331 (tiltSize 2331) 160 - RhoFast.lo 2331 (tiltSize 2331) 20)
    (append 480 (RhoFast.lo 2331 (tiltSize 2331) 90 - RhoFast.lo 2331 (tiltSize 2331) 20)
    block2331_0.val block2331_1.val) (append 480 (RhoFast.lo 2331 (tiltSize 2331) 230 - RhoFast.lo 2331 (tiltSize 2331) 160)
    block2331_2.val block2331_3.val)) (append 480 (RhoFast.lo 2331 (tiltSize 2331) 440 - RhoFast.lo 2331 (tiltSize 2331) 300)
    (append 480 (RhoFast.lo 2331 (tiltSize 2331) 370 - RhoFast.lo 2331 (tiltSize 2331) 300)
    block2331_4.val block2331_5.val) (append 480 (RhoFast.lo 2331 (tiltSize 2331) 510 - RhoFast.lo 2331 (tiltSize 2331) 440)
    block2331_6.val block2331_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span2331Eq : span2331.val = RhoFast.raw 2331 (tiltSize 2331) := by
  rw [span2331.property,block2331_0.property,block2331_1.property,block2331_2.property,block2331_3.property,block2331_4.property,block2331_5.property,block2331_6.property,block2331_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank2331 : {v : ℕ // v = capResult (tiltSize 2331) span2331.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank2331Eq : bank2331.val = rhoRow 2331 (tiltSize 2331) := by
  rw [bank2331.property,span2331Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_0 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_1 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_2 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_3 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_4 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_5 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_6 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block940_7 : {v : ℕ // v = RhoFast.assemble 940 (tiltSize 940) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span940 : {v : ℕ // v = (append 480 (min 940 (tiltSize 940)) (DickmanNat.rep 480 (min 940 (tiltSize 940))*RhoFast.scale)
    (append 480 (RhoFast.lo 940 (tiltSize 940) 300 - RhoFast.lo 940 (tiltSize 940) 20)
    (append 480 (RhoFast.lo 940 (tiltSize 940) 160 - RhoFast.lo 940 (tiltSize 940) 20)
    (append 480 (RhoFast.lo 940 (tiltSize 940) 90 - RhoFast.lo 940 (tiltSize 940) 20)
    block940_0.val block940_1.val) (append 480 (RhoFast.lo 940 (tiltSize 940) 230 - RhoFast.lo 940 (tiltSize 940) 160)
    block940_2.val block940_3.val)) (append 480 (RhoFast.lo 940 (tiltSize 940) 440 - RhoFast.lo 940 (tiltSize 940) 300)
    (append 480 (RhoFast.lo 940 (tiltSize 940) 370 - RhoFast.lo 940 (tiltSize 940) 300)
    block940_4.val block940_5.val) (append 480 (RhoFast.lo 940 (tiltSize 940) 510 - RhoFast.lo 940 (tiltSize 940) 440)
    block940_6.val block940_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span940Eq : span940.val = RhoFast.raw 940 (tiltSize 940) := by
  rw [span940.property,block940_0.property,block940_1.property,block940_2.property,block940_3.property,block940_4.property,block940_5.property,block940_6.property,block940_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank940 : {v : ℕ // v = capResult (tiltSize 940) span940.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank940Eq : bank940.val = rhoRow 940 (tiltSize 940) := by
  rw [bank940.property,span940Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_0 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_1 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_2 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_3 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_4 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_5 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_6 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block5644_7 : {v : ℕ // v = RhoFast.assemble 5644 (tiltSize 5644) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span5644 : {v : ℕ // v = (append 480 (min 5644 (tiltSize 5644)) (DickmanNat.rep 480 (min 5644 (tiltSize 5644))*RhoFast.scale)
    (append 480 (RhoFast.lo 5644 (tiltSize 5644) 300 - RhoFast.lo 5644 (tiltSize 5644) 20)
    (append 480 (RhoFast.lo 5644 (tiltSize 5644) 160 - RhoFast.lo 5644 (tiltSize 5644) 20)
    (append 480 (RhoFast.lo 5644 (tiltSize 5644) 90 - RhoFast.lo 5644 (tiltSize 5644) 20)
    block5644_0.val block5644_1.val) (append 480 (RhoFast.lo 5644 (tiltSize 5644) 230 - RhoFast.lo 5644 (tiltSize 5644) 160)
    block5644_2.val block5644_3.val)) (append 480 (RhoFast.lo 5644 (tiltSize 5644) 440 - RhoFast.lo 5644 (tiltSize 5644) 300)
    (append 480 (RhoFast.lo 5644 (tiltSize 5644) 370 - RhoFast.lo 5644 (tiltSize 5644) 300)
    block5644_4.val block5644_5.val) (append 480 (RhoFast.lo 5644 (tiltSize 5644) 510 - RhoFast.lo 5644 (tiltSize 5644) 440)
    block5644_6.val block5644_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span5644Eq : span5644.val = RhoFast.raw 5644 (tiltSize 5644) := by
  rw [span5644.property,block5644_0.property,block5644_1.property,block5644_2.property,block5644_3.property,block5644_4.property,block5644_5.property,block5644_6.property,block5644_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank5644 : {v : ℕ // v = capResult (tiltSize 5644) span5644.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank5644Eq : bank5644.val = rhoRow 5644 (tiltSize 5644) := by
  rw [bank5644.property,span5644Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_0 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_1 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_2 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_3 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_4 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_5 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_6 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block14045_7 : {v : ℕ // v = RhoFast.assemble 14045 (tiltSize 14045) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span14045 : {v : ℕ // v = (append 480 (min 14045 (tiltSize 14045)) (DickmanNat.rep 480 (min 14045 (tiltSize 14045))*RhoFast.scale)
    (append 480 (RhoFast.lo 14045 (tiltSize 14045) 300 - RhoFast.lo 14045 (tiltSize 14045) 20)
    (append 480 (RhoFast.lo 14045 (tiltSize 14045) 160 - RhoFast.lo 14045 (tiltSize 14045) 20)
    (append 480 (RhoFast.lo 14045 (tiltSize 14045) 90 - RhoFast.lo 14045 (tiltSize 14045) 20)
    block14045_0.val block14045_1.val) (append 480 (RhoFast.lo 14045 (tiltSize 14045) 230 - RhoFast.lo 14045 (tiltSize 14045) 160)
    block14045_2.val block14045_3.val)) (append 480 (RhoFast.lo 14045 (tiltSize 14045) 440 - RhoFast.lo 14045 (tiltSize 14045) 300)
    (append 480 (RhoFast.lo 14045 (tiltSize 14045) 370 - RhoFast.lo 14045 (tiltSize 14045) 300)
    block14045_4.val block14045_5.val) (append 480 (RhoFast.lo 14045 (tiltSize 14045) 510 - RhoFast.lo 14045 (tiltSize 14045) 440)
    block14045_6.val block14045_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span14045Eq : span14045.val = RhoFast.raw 14045 (tiltSize 14045) := by
  rw [span14045.property,block14045_0.property,block14045_1.property,block14045_2.property,block14045_3.property,block14045_4.property,block14045_5.property,block14045_6.property,block14045_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank14045 : {v : ℕ // v = capResult (tiltSize 14045) span14045.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank14045Eq : bank14045.val = rhoRow 14045 (tiltSize 14045) := by
  rw [bank14045.property,span14045Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_0 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_1 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_2 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_3 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_4 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_5 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_6 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block16854_7 : {v : ℕ // v = RhoFast.assemble 16854 (tiltSize 16854) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span16854 : {v : ℕ // v = (append 480 (min 16854 (tiltSize 16854)) (DickmanNat.rep 480 (min 16854 (tiltSize 16854))*RhoFast.scale)
    (append 480 (RhoFast.lo 16854 (tiltSize 16854) 300 - RhoFast.lo 16854 (tiltSize 16854) 20)
    (append 480 (RhoFast.lo 16854 (tiltSize 16854) 160 - RhoFast.lo 16854 (tiltSize 16854) 20)
    (append 480 (RhoFast.lo 16854 (tiltSize 16854) 90 - RhoFast.lo 16854 (tiltSize 16854) 20)
    block16854_0.val block16854_1.val) (append 480 (RhoFast.lo 16854 (tiltSize 16854) 230 - RhoFast.lo 16854 (tiltSize 16854) 160)
    block16854_2.val block16854_3.val)) (append 480 (RhoFast.lo 16854 (tiltSize 16854) 440 - RhoFast.lo 16854 (tiltSize 16854) 300)
    (append 480 (RhoFast.lo 16854 (tiltSize 16854) 370 - RhoFast.lo 16854 (tiltSize 16854) 300)
    block16854_4.val block16854_5.val) (append 480 (RhoFast.lo 16854 (tiltSize 16854) 510 - RhoFast.lo 16854 (tiltSize 16854) 440)
    block16854_6.val block16854_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span16854Eq : span16854.val = RhoFast.raw 16854 (tiltSize 16854) := by
  rw [span16854.property,block16854_0.property,block16854_1.property,block16854_2.property,block16854_3.property,block16854_4.property,block16854_5.property,block16854_6.property,block16854_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank16854 : {v : ℕ // v = capResult (tiltSize 16854) span16854.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank16854Eq : bank16854.val = rhoRow 16854 (tiltSize 16854) := by
  rw [bank16854.property,span16854Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_0 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_1 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_2 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_3 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_4 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_5 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_6 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block202_7 : {v : ℕ // v = RhoFast.assemble 202 (tiltSize 202) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span202 : {v : ℕ // v = (append 480 (min 202 (tiltSize 202)) (DickmanNat.rep 480 (min 202 (tiltSize 202))*RhoFast.scale)
    (append 480 (RhoFast.lo 202 (tiltSize 202) 300 - RhoFast.lo 202 (tiltSize 202) 20)
    (append 480 (RhoFast.lo 202 (tiltSize 202) 160 - RhoFast.lo 202 (tiltSize 202) 20)
    (append 480 (RhoFast.lo 202 (tiltSize 202) 90 - RhoFast.lo 202 (tiltSize 202) 20)
    block202_0.val block202_1.val) (append 480 (RhoFast.lo 202 (tiltSize 202) 230 - RhoFast.lo 202 (tiltSize 202) 160)
    block202_2.val block202_3.val)) (append 480 (RhoFast.lo 202 (tiltSize 202) 440 - RhoFast.lo 202 (tiltSize 202) 300)
    (append 480 (RhoFast.lo 202 (tiltSize 202) 370 - RhoFast.lo 202 (tiltSize 202) 300)
    block202_4.val block202_5.val) (append 480 (RhoFast.lo 202 (tiltSize 202) 510 - RhoFast.lo 202 (tiltSize 202) 440)
    block202_6.val block202_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span202Eq : span202.val = RhoFast.raw 202 (tiltSize 202) := by
  rw [span202.property,block202_0.property,block202_1.property,block202_2.property,block202_3.property,block202_4.property,block202_5.property,block202_6.property,block202_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank202 : {v : ℕ // v = capResult (tiltSize 202) span202.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank202Eq : bank202.val = rhoRow 202 (tiltSize 202) := by
  rw [bank202.property,span202Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_0 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_1 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_2 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_3 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_4 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_5 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_6 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6_7 : {v : ℕ // v = RhoFast.assemble 6 (tiltSize 6) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span6 : {v : ℕ // v = (append 480 (min 6 (tiltSize 6)) (DickmanNat.rep 480 (min 6 (tiltSize 6))*RhoFast.scale)
    (append 480 (RhoFast.lo 6 (tiltSize 6) 300 - RhoFast.lo 6 (tiltSize 6) 20)
    (append 480 (RhoFast.lo 6 (tiltSize 6) 160 - RhoFast.lo 6 (tiltSize 6) 20)
    (append 480 (RhoFast.lo 6 (tiltSize 6) 90 - RhoFast.lo 6 (tiltSize 6) 20)
    block6_0.val block6_1.val) (append 480 (RhoFast.lo 6 (tiltSize 6) 230 - RhoFast.lo 6 (tiltSize 6) 160)
    block6_2.val block6_3.val)) (append 480 (RhoFast.lo 6 (tiltSize 6) 440 - RhoFast.lo 6 (tiltSize 6) 300)
    (append 480 (RhoFast.lo 6 (tiltSize 6) 370 - RhoFast.lo 6 (tiltSize 6) 300)
    block6_4.val block6_5.val) (append 480 (RhoFast.lo 6 (tiltSize 6) 510 - RhoFast.lo 6 (tiltSize 6) 440)
    block6_6.val block6_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span6Eq : span6.val = RhoFast.raw 6 (tiltSize 6) := by
  rw [span6.property,block6_0.property,block6_1.property,block6_2.property,block6_3.property,block6_4.property,block6_5.property,block6_6.property,block6_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank6 : {v : ℕ // v = capResult (tiltSize 6) span6.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank6Eq : bank6.val = rhoRow 6 (tiltSize 6) := by
  rw [bank6.property,span6Eq,cap_eq]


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

Check the Dickman table in eight consecutive intervals per parameter.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_0 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_1 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_2 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_3 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_4 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_5 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_6 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2667_7 : {v : ℕ // v = RhoFast.assemble 2667 (tiltSize 2667) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span2667 : {v : ℕ // v = (append 480 (min 2667 (tiltSize 2667)) (DickmanNat.rep 480 (min 2667 (tiltSize 2667))*RhoFast.scale)
    (append 480 (RhoFast.lo 2667 (tiltSize 2667) 300 - RhoFast.lo 2667 (tiltSize 2667) 20)
    (append 480 (RhoFast.lo 2667 (tiltSize 2667) 160 - RhoFast.lo 2667 (tiltSize 2667) 20)
    (append 480 (RhoFast.lo 2667 (tiltSize 2667) 90 - RhoFast.lo 2667 (tiltSize 2667) 20)
    block2667_0.val block2667_1.val) (append 480 (RhoFast.lo 2667 (tiltSize 2667) 230 - RhoFast.lo 2667 (tiltSize 2667) 160)
    block2667_2.val block2667_3.val)) (append 480 (RhoFast.lo 2667 (tiltSize 2667) 440 - RhoFast.lo 2667 (tiltSize 2667) 300)
    (append 480 (RhoFast.lo 2667 (tiltSize 2667) 370 - RhoFast.lo 2667 (tiltSize 2667) 300)
    block2667_4.val block2667_5.val) (append 480 (RhoFast.lo 2667 (tiltSize 2667) 510 - RhoFast.lo 2667 (tiltSize 2667) 440)
    block2667_6.val block2667_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span2667Eq : span2667.val = RhoFast.raw 2667 (tiltSize 2667) := by
  rw [span2667.property,block2667_0.property,block2667_1.property,block2667_2.property,block2667_3.property,block2667_4.property,block2667_5.property,block2667_6.property,block2667_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank2667 : {v : ℕ // v = capResult (tiltSize 2667) span2667.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank2667Eq : bank2667.val = rhoRow 2667 (tiltSize 2667) := by
  rw [bank2667.property,span2667Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_0 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_1 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_2 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_3 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_4 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_5 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_6 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3497_7 : {v : ℕ // v = RhoFast.assemble 3497 (tiltSize 3497) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span3497 : {v : ℕ // v = (append 480 (min 3497 (tiltSize 3497)) (DickmanNat.rep 480 (min 3497 (tiltSize 3497))*RhoFast.scale)
    (append 480 (RhoFast.lo 3497 (tiltSize 3497) 300 - RhoFast.lo 3497 (tiltSize 3497) 20)
    (append 480 (RhoFast.lo 3497 (tiltSize 3497) 160 - RhoFast.lo 3497 (tiltSize 3497) 20)
    (append 480 (RhoFast.lo 3497 (tiltSize 3497) 90 - RhoFast.lo 3497 (tiltSize 3497) 20)
    block3497_0.val block3497_1.val) (append 480 (RhoFast.lo 3497 (tiltSize 3497) 230 - RhoFast.lo 3497 (tiltSize 3497) 160)
    block3497_2.val block3497_3.val)) (append 480 (RhoFast.lo 3497 (tiltSize 3497) 440 - RhoFast.lo 3497 (tiltSize 3497) 300)
    (append 480 (RhoFast.lo 3497 (tiltSize 3497) 370 - RhoFast.lo 3497 (tiltSize 3497) 300)
    block3497_4.val block3497_5.val) (append 480 (RhoFast.lo 3497 (tiltSize 3497) 510 - RhoFast.lo 3497 (tiltSize 3497) 440)
    block3497_6.val block3497_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span3497Eq : span3497.val = RhoFast.raw 3497 (tiltSize 3497) := by
  rw [span3497.property,block3497_0.property,block3497_1.property,block3497_2.property,block3497_3.property,block3497_4.property,block3497_5.property,block3497_6.property,block3497_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank3497 : {v : ℕ // v = capResult (tiltSize 3497) span3497.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank3497Eq : bank3497.val = rhoRow 3497 (tiltSize 3497) := by
  rw [bank3497.property,span3497Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_0 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_1 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_2 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_3 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_4 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_5 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_6 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block8128_7 : {v : ℕ // v = RhoFast.assemble 8128 (tiltSize 8128) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span8128 : {v : ℕ // v = (append 480 (min 8128 (tiltSize 8128)) (DickmanNat.rep 480 (min 8128 (tiltSize 8128))*RhoFast.scale)
    (append 480 (RhoFast.lo 8128 (tiltSize 8128) 300 - RhoFast.lo 8128 (tiltSize 8128) 20)
    (append 480 (RhoFast.lo 8128 (tiltSize 8128) 160 - RhoFast.lo 8128 (tiltSize 8128) 20)
    (append 480 (RhoFast.lo 8128 (tiltSize 8128) 90 - RhoFast.lo 8128 (tiltSize 8128) 20)
    block8128_0.val block8128_1.val) (append 480 (RhoFast.lo 8128 (tiltSize 8128) 230 - RhoFast.lo 8128 (tiltSize 8128) 160)
    block8128_2.val block8128_3.val)) (append 480 (RhoFast.lo 8128 (tiltSize 8128) 440 - RhoFast.lo 8128 (tiltSize 8128) 300)
    (append 480 (RhoFast.lo 8128 (tiltSize 8128) 370 - RhoFast.lo 8128 (tiltSize 8128) 300)
    block8128_4.val block8128_5.val) (append 480 (RhoFast.lo 8128 (tiltSize 8128) 510 - RhoFast.lo 8128 (tiltSize 8128) 440)
    block8128_6.val block8128_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span8128Eq : span8128.val = RhoFast.raw 8128 (tiltSize 8128) := by
  rw [span8128.property,block8128_0.property,block8128_1.property,block8128_2.property,block8128_3.property,block8128_4.property,block8128_5.property,block8128_6.property,block8128_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank8128 : {v : ℕ // v = capResult (tiltSize 8128) span8128.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank8128Eq : bank8128.val = rhoRow 8128 (tiltSize 8128) := by
  rw [bank8128.property,span8128Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_0 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_1 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_2 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_3 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_4 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_5 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_6 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block404_7 : {v : ℕ // v = RhoFast.assemble 404 (tiltSize 404) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span404 : {v : ℕ // v = (append 480 (min 404 (tiltSize 404)) (DickmanNat.rep 480 (min 404 (tiltSize 404))*RhoFast.scale)
    (append 480 (RhoFast.lo 404 (tiltSize 404) 300 - RhoFast.lo 404 (tiltSize 404) 20)
    (append 480 (RhoFast.lo 404 (tiltSize 404) 160 - RhoFast.lo 404 (tiltSize 404) 20)
    (append 480 (RhoFast.lo 404 (tiltSize 404) 90 - RhoFast.lo 404 (tiltSize 404) 20)
    block404_0.val block404_1.val) (append 480 (RhoFast.lo 404 (tiltSize 404) 230 - RhoFast.lo 404 (tiltSize 404) 160)
    block404_2.val block404_3.val)) (append 480 (RhoFast.lo 404 (tiltSize 404) 440 - RhoFast.lo 404 (tiltSize 404) 300)
    (append 480 (RhoFast.lo 404 (tiltSize 404) 370 - RhoFast.lo 404 (tiltSize 404) 300)
    block404_4.val block404_5.val) (append 480 (RhoFast.lo 404 (tiltSize 404) 510 - RhoFast.lo 404 (tiltSize 404) 440)
    block404_6.val block404_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span404Eq : span404.val = RhoFast.raw 404 (tiltSize 404) := by
  rw [span404.property,block404_0.property,block404_1.property,block404_2.property,block404_3.property,block404_4.property,block404_5.property,block404_6.property,block404_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank404 : {v : ℕ // v = capResult (tiltSize 404) span404.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank404Eq : bank404.val = rhoRow 404 (tiltSize 404) := by
  rw [bank404.property,span404Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_0 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_1 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_2 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_3 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_4 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_5 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_6 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block18257_7 : {v : ℕ // v = RhoFast.assemble 18257 (tiltSize 18257) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span18257 : {v : ℕ // v = (append 480 (min 18257 (tiltSize 18257)) (DickmanNat.rep 480 (min 18257 (tiltSize 18257))*RhoFast.scale)
    (append 480 (RhoFast.lo 18257 (tiltSize 18257) 300 - RhoFast.lo 18257 (tiltSize 18257) 20)
    (append 480 (RhoFast.lo 18257 (tiltSize 18257) 160 - RhoFast.lo 18257 (tiltSize 18257) 20)
    (append 480 (RhoFast.lo 18257 (tiltSize 18257) 90 - RhoFast.lo 18257 (tiltSize 18257) 20)
    block18257_0.val block18257_1.val) (append 480 (RhoFast.lo 18257 (tiltSize 18257) 230 - RhoFast.lo 18257 (tiltSize 18257) 160)
    block18257_2.val block18257_3.val)) (append 480 (RhoFast.lo 18257 (tiltSize 18257) 440 - RhoFast.lo 18257 (tiltSize 18257) 300)
    (append 480 (RhoFast.lo 18257 (tiltSize 18257) 370 - RhoFast.lo 18257 (tiltSize 18257) 300)
    block18257_4.val block18257_5.val) (append 480 (RhoFast.lo 18257 (tiltSize 18257) 510 - RhoFast.lo 18257 (tiltSize 18257) 440)
    block18257_6.val block18257_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span18257Eq : span18257.val = RhoFast.raw 18257 (tiltSize 18257) := by
  rw [span18257.property,block18257_0.property,block18257_1.property,block18257_2.property,block18257_3.property,block18257_4.property,block18257_5.property,block18257_6.property,block18257_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank18257 : {v : ℕ // v = capResult (tiltSize 18257) span18257.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank18257Eq : bank18257.val = rhoRow 18257 (tiltSize 18257) := by
  rw [bank18257.property,span18257Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_0 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_1 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_2 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_3 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_4 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_5 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_6 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block101_7 : {v : ℕ // v = RhoFast.assemble 101 (tiltSize 101) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span101 : {v : ℕ // v = (append 480 (min 101 (tiltSize 101)) (DickmanNat.rep 480 (min 101 (tiltSize 101))*RhoFast.scale)
    (append 480 (RhoFast.lo 101 (tiltSize 101) 300 - RhoFast.lo 101 (tiltSize 101) 20)
    (append 480 (RhoFast.lo 101 (tiltSize 101) 160 - RhoFast.lo 101 (tiltSize 101) 20)
    (append 480 (RhoFast.lo 101 (tiltSize 101) 90 - RhoFast.lo 101 (tiltSize 101) 20)
    block101_0.val block101_1.val) (append 480 (RhoFast.lo 101 (tiltSize 101) 230 - RhoFast.lo 101 (tiltSize 101) 160)
    block101_2.val block101_3.val)) (append 480 (RhoFast.lo 101 (tiltSize 101) 440 - RhoFast.lo 101 (tiltSize 101) 300)
    (append 480 (RhoFast.lo 101 (tiltSize 101) 370 - RhoFast.lo 101 (tiltSize 101) 300)
    block101_4.val block101_5.val) (append 480 (RhoFast.lo 101 (tiltSize 101) 510 - RhoFast.lo 101 (tiltSize 101) 440)
    block101_6.val block101_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span101Eq : span101.val = RhoFast.raw 101 (tiltSize 101) := by
  rw [span101.property,block101_0.property,block101_1.property,block101_2.property,block101_3.property,block101_4.property,block101_5.property,block101_6.property,block101_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank101 : {v : ℕ // v = capResult (tiltSize 101) span101.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank101Eq : bank101.val = rhoRow 101 (tiltSize 101) := by
  rw [bank101.property,span101Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_0 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_1 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_2 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_3 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_4 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_5 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_6 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block12_7 : {v : ℕ // v = RhoFast.assemble 12 (tiltSize 12) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span12 : {v : ℕ // v = (append 480 (min 12 (tiltSize 12)) (DickmanNat.rep 480 (min 12 (tiltSize 12))*RhoFast.scale)
    (append 480 (RhoFast.lo 12 (tiltSize 12) 300 - RhoFast.lo 12 (tiltSize 12) 20)
    (append 480 (RhoFast.lo 12 (tiltSize 12) 160 - RhoFast.lo 12 (tiltSize 12) 20)
    (append 480 (RhoFast.lo 12 (tiltSize 12) 90 - RhoFast.lo 12 (tiltSize 12) 20)
    block12_0.val block12_1.val) (append 480 (RhoFast.lo 12 (tiltSize 12) 230 - RhoFast.lo 12 (tiltSize 12) 160)
    block12_2.val block12_3.val)) (append 480 (RhoFast.lo 12 (tiltSize 12) 440 - RhoFast.lo 12 (tiltSize 12) 300)
    (append 480 (RhoFast.lo 12 (tiltSize 12) 370 - RhoFast.lo 12 (tiltSize 12) 300)
    block12_4.val block12_5.val) (append 480 (RhoFast.lo 12 (tiltSize 12) 510 - RhoFast.lo 12 (tiltSize 12) 440)
    block12_6.val block12_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span12Eq : span12.val = RhoFast.raw 12 (tiltSize 12) := by
  rw [span12.property,block12_0.property,block12_1.property,block12_2.property,block12_3.property,block12_4.property,block12_5.property,block12_6.property,block12_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank12 : {v : ℕ // v = capResult (tiltSize 12) span12.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank12Eq : bank12.val = rhoRow 12 (tiltSize 12) := by
  rw [bank12.property,span12Eq,cap_eq]


end
end Outer186
