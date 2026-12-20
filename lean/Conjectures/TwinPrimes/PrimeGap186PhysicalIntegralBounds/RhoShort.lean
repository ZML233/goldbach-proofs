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
def block2116_0 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_1 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_2 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_3 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_4 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_5 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_6 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block2116_7 : {v : ℕ // v = RhoFast.assemble 2116 (tiltSize 2116) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span2116 : {v : ℕ // v = (append 480 (min 2116 (tiltSize 2116)) (DickmanNat.rep 480 (min 2116 (tiltSize 2116))*RhoFast.scale)
    (append 480 (RhoFast.lo 2116 (tiltSize 2116) 300 - RhoFast.lo 2116 (tiltSize 2116) 20)
    (append 480 (RhoFast.lo 2116 (tiltSize 2116) 160 - RhoFast.lo 2116 (tiltSize 2116) 20)
    (append 480 (RhoFast.lo 2116 (tiltSize 2116) 90 - RhoFast.lo 2116 (tiltSize 2116) 20)
    block2116_0.val block2116_1.val) (append 480 (RhoFast.lo 2116 (tiltSize 2116) 230 - RhoFast.lo 2116 (tiltSize 2116) 160)
    block2116_2.val block2116_3.val)) (append 480 (RhoFast.lo 2116 (tiltSize 2116) 440 - RhoFast.lo 2116 (tiltSize 2116) 300)
    (append 480 (RhoFast.lo 2116 (tiltSize 2116) 370 - RhoFast.lo 2116 (tiltSize 2116) 300)
    block2116_4.val block2116_5.val) (append 480 (RhoFast.lo 2116 (tiltSize 2116) 510 - RhoFast.lo 2116 (tiltSize 2116) 440)
    block2116_6.val block2116_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span2116Eq : span2116.val = RhoFast.raw 2116 (tiltSize 2116) := by
  rw [span2116.property,block2116_0.property,block2116_1.property,block2116_2.property,block2116_3.property,block2116_4.property,block2116_5.property,block2116_6.property,block2116_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank2116 : {v : ℕ // v = capResult (tiltSize 2116) span2116.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank2116Eq : bank2116.val = rhoRow 2116 (tiltSize 2116) := by
  rw [bank2116.property,span2116Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_0 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_1 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_2 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_3 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_4 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_5 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_6 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block4703_7 : {v : ℕ // v = RhoFast.assemble 4703 (tiltSize 4703) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span4703 : {v : ℕ // v = (append 480 (min 4703 (tiltSize 4703)) (DickmanNat.rep 480 (min 4703 (tiltSize 4703))*RhoFast.scale)
    (append 480 (RhoFast.lo 4703 (tiltSize 4703) 300 - RhoFast.lo 4703 (tiltSize 4703) 20)
    (append 480 (RhoFast.lo 4703 (tiltSize 4703) 160 - RhoFast.lo 4703 (tiltSize 4703) 20)
    (append 480 (RhoFast.lo 4703 (tiltSize 4703) 90 - RhoFast.lo 4703 (tiltSize 4703) 20)
    block4703_0.val block4703_1.val) (append 480 (RhoFast.lo 4703 (tiltSize 4703) 230 - RhoFast.lo 4703 (tiltSize 4703) 160)
    block4703_2.val block4703_3.val)) (append 480 (RhoFast.lo 4703 (tiltSize 4703) 440 - RhoFast.lo 4703 (tiltSize 4703) 300)
    (append 480 (RhoFast.lo 4703 (tiltSize 4703) 370 - RhoFast.lo 4703 (tiltSize 4703) 300)
    block4703_4.val block4703_5.val) (append 480 (RhoFast.lo 4703 (tiltSize 4703) 510 - RhoFast.lo 4703 (tiltSize 4703) 440)
    block4703_6.val block4703_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span4703Eq : span4703.val = RhoFast.raw 4703 (tiltSize 4703) := by
  rw [span4703.property,block4703_0.property,block4703_1.property,block4703_2.property,block4703_3.property,block4703_4.property,block4703_5.property,block4703_6.property,block4703_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank4703 : {v : ℕ // v = capResult (tiltSize 4703) span4703.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank4703Eq : bank4703.val = rhoRow 4703 (tiltSize 4703) := by
  rw [bank4703.property,span4703Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_0 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_1 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_2 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_3 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_4 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_5 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_6 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block6773_7 : {v : ℕ // v = RhoFast.assemble 6773 (tiltSize 6773) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span6773 : {v : ℕ // v = (append 480 (min 6773 (tiltSize 6773)) (DickmanNat.rep 480 (min 6773 (tiltSize 6773))*RhoFast.scale)
    (append 480 (RhoFast.lo 6773 (tiltSize 6773) 300 - RhoFast.lo 6773 (tiltSize 6773) 20)
    (append 480 (RhoFast.lo 6773 (tiltSize 6773) 160 - RhoFast.lo 6773 (tiltSize 6773) 20)
    (append 480 (RhoFast.lo 6773 (tiltSize 6773) 90 - RhoFast.lo 6773 (tiltSize 6773) 20)
    block6773_0.val block6773_1.val) (append 480 (RhoFast.lo 6773 (tiltSize 6773) 230 - RhoFast.lo 6773 (tiltSize 6773) 160)
    block6773_2.val block6773_3.val)) (append 480 (RhoFast.lo 6773 (tiltSize 6773) 440 - RhoFast.lo 6773 (tiltSize 6773) 300)
    (append 480 (RhoFast.lo 6773 (tiltSize 6773) 370 - RhoFast.lo 6773 (tiltSize 6773) 300)
    block6773_4.val block6773_5.val) (append 480 (RhoFast.lo 6773 (tiltSize 6773) 510 - RhoFast.lo 6773 (tiltSize 6773) 440)
    block6773_6.val block6773_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span6773Eq : span6773.val = RhoFast.raw 6773 (tiltSize 6773) := by
  rw [span6773.property,block6773_0.property,block6773_1.property,block6773_2.property,block6773_3.property,block6773_4.property,block6773_5.property,block6773_6.property,block6773_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank6773 : {v : ℕ // v = capResult (tiltSize 6773) span6773.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank6773Eq : bank6773.val = rhoRow 6773 (tiltSize 6773) := by
  rw [bank6773.property,span6773Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_0 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_1 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_2 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_3 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_4 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_5 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_6 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block9753_7 : {v : ℕ // v = RhoFast.assemble 9753 (tiltSize 9753) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span9753 : {v : ℕ // v = (append 480 (min 9753 (tiltSize 9753)) (DickmanNat.rep 480 (min 9753 (tiltSize 9753))*RhoFast.scale)
    (append 480 (RhoFast.lo 9753 (tiltSize 9753) 300 - RhoFast.lo 9753 (tiltSize 9753) 20)
    (append 480 (RhoFast.lo 9753 (tiltSize 9753) 160 - RhoFast.lo 9753 (tiltSize 9753) 20)
    (append 480 (RhoFast.lo 9753 (tiltSize 9753) 90 - RhoFast.lo 9753 (tiltSize 9753) 20)
    block9753_0.val block9753_1.val) (append 480 (RhoFast.lo 9753 (tiltSize 9753) 230 - RhoFast.lo 9753 (tiltSize 9753) 160)
    block9753_2.val block9753_3.val)) (append 480 (RhoFast.lo 9753 (tiltSize 9753) 440 - RhoFast.lo 9753 (tiltSize 9753) 300)
    (append 480 (RhoFast.lo 9753 (tiltSize 9753) 370 - RhoFast.lo 9753 (tiltSize 9753) 300)
    block9753_4.val block9753_5.val) (append 480 (RhoFast.lo 9753 (tiltSize 9753) 510 - RhoFast.lo 9753 (tiltSize 9753) 440)
    block9753_6.val block9753_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span9753Eq : span9753.val = RhoFast.raw 9753 (tiltSize 9753) := by
  rw [span9753.property,block9753_0.property,block9753_1.property,block9753_2.property,block9753_3.property,block9753_4.property,block9753_5.property,block9753_6.property,block9753_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank9753 : {v : ℕ // v = capResult (tiltSize 9753) span9753.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank9753Eq : bank9753.val = rhoRow 9753 (tiltSize 9753) := by
  rw [bank9753.property,span9753Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_0 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_1 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_2 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_3 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_4 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_5 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_6 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block22247_7 : {v : ℕ // v = RhoFast.assemble 22247 (tiltSize 22247) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span22247 : {v : ℕ // v = (append 480 (min 22247 (tiltSize 22247)) (DickmanNat.rep 480 (min 22247 (tiltSize 22247))*RhoFast.scale)
    (append 480 (RhoFast.lo 22247 (tiltSize 22247) 300 - RhoFast.lo 22247 (tiltSize 22247) 20)
    (append 480 (RhoFast.lo 22247 (tiltSize 22247) 160 - RhoFast.lo 22247 (tiltSize 22247) 20)
    (append 480 (RhoFast.lo 22247 (tiltSize 22247) 90 - RhoFast.lo 22247 (tiltSize 22247) 20)
    block22247_0.val block22247_1.val) (append 480 (RhoFast.lo 22247 (tiltSize 22247) 230 - RhoFast.lo 22247 (tiltSize 22247) 160)
    block22247_2.val block22247_3.val)) (append 480 (RhoFast.lo 22247 (tiltSize 22247) 440 - RhoFast.lo 22247 (tiltSize 22247) 300)
    (append 480 (RhoFast.lo 22247 (tiltSize 22247) 370 - RhoFast.lo 22247 (tiltSize 22247) 300)
    block22247_4.val block22247_5.val) (append 480 (RhoFast.lo 22247 (tiltSize 22247) 510 - RhoFast.lo 22247 (tiltSize 22247) 440)
    block22247_6.val block22247_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span22247Eq : span22247.val = RhoFast.raw 22247 (tiltSize 22247) := by
  rw [span22247.property,block22247_0.property,block22247_1.property,block22247_2.property,block22247_3.property,block22247_4.property,block22247_5.property,block22247_6.property,block22247_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank22247 : {v : ℕ // v = capResult (tiltSize 22247) span22247.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank22247Eq : bank22247.val = rhoRow 22247 (tiltSize 22247) := by
  rw [bank22247.property,span22247Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_0 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_1 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_2 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_3 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_4 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_5 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_6 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block50_7 : {v : ℕ // v = RhoFast.assemble 50 (tiltSize 50) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span50 : {v : ℕ // v = (append 480 (min 50 (tiltSize 50)) (DickmanNat.rep 480 (min 50 (tiltSize 50))*RhoFast.scale)
    (append 480 (RhoFast.lo 50 (tiltSize 50) 300 - RhoFast.lo 50 (tiltSize 50) 20)
    (append 480 (RhoFast.lo 50 (tiltSize 50) 160 - RhoFast.lo 50 (tiltSize 50) 20)
    (append 480 (RhoFast.lo 50 (tiltSize 50) 90 - RhoFast.lo 50 (tiltSize 50) 20)
    block50_0.val block50_1.val) (append 480 (RhoFast.lo 50 (tiltSize 50) 230 - RhoFast.lo 50 (tiltSize 50) 160)
    block50_2.val block50_3.val)) (append 480 (RhoFast.lo 50 (tiltSize 50) 440 - RhoFast.lo 50 (tiltSize 50) 300)
    (append 480 (RhoFast.lo 50 (tiltSize 50) 370 - RhoFast.lo 50 (tiltSize 50) 300)
    block50_4.val block50_5.val) (append 480 (RhoFast.lo 50 (tiltSize 50) 510 - RhoFast.lo 50 (tiltSize 50) 440)
    block50_6.val block50_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span50Eq : span50.val = RhoFast.raw 50 (tiltSize 50) := by
  rw [span50.property,block50_0.property,block50_1.property,block50_2.property,block50_3.property,block50_4.property,block50_5.property,block50_6.property,block50_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank50 : {v : ℕ // v = capResult (tiltSize 50) span50.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank50Eq : bank50.val = rhoRow 50 (tiltSize 50) := by
  rw [bank50.property,span50Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_0 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_1 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_2 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_3 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_4 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_5 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_6 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block25_7 : {v : ℕ // v = RhoFast.assemble 25 (tiltSize 25) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span25 : {v : ℕ // v = (append 480 (min 25 (tiltSize 25)) (DickmanNat.rep 480 (min 25 (tiltSize 25))*RhoFast.scale)
    (append 480 (RhoFast.lo 25 (tiltSize 25) 300 - RhoFast.lo 25 (tiltSize 25) 20)
    (append 480 (RhoFast.lo 25 (tiltSize 25) 160 - RhoFast.lo 25 (tiltSize 25) 20)
    (append 480 (RhoFast.lo 25 (tiltSize 25) 90 - RhoFast.lo 25 (tiltSize 25) 20)
    block25_0.val block25_1.val) (append 480 (RhoFast.lo 25 (tiltSize 25) 230 - RhoFast.lo 25 (tiltSize 25) 160)
    block25_2.val block25_3.val)) (append 480 (RhoFast.lo 25 (tiltSize 25) 440 - RhoFast.lo 25 (tiltSize 25) 300)
    (append 480 (RhoFast.lo 25 (tiltSize 25) 370 - RhoFast.lo 25 (tiltSize 25) 300)
    block25_4.val block25_5.val) (append 480 (RhoFast.lo 25 (tiltSize 25) 510 - RhoFast.lo 25 (tiltSize 25) 440)
    block25_6.val block25_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span25Eq : span25.val = RhoFast.raw 25 (tiltSize 25) := by
  rw [span25.property,block25_0.property,block25_1.property,block25_2.property,block25_3.property,block25_4.property,block25_5.property,block25_6.property,block25_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank25 : {v : ℕ // v = capResult (tiltSize 25) span25.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank25Eq : bank25.val = rhoRow 25 (tiltSize 25) := by
  rw [bank25.property,span25Eq,cap_eq]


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
def block3175_0 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_1 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_2 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_3 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_4 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_5 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_6 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3175_7 : {v : ℕ // v = RhoFast.assemble 3175 (tiltSize 3175) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span3175 : {v : ℕ // v = (append 480 (min 3175 (tiltSize 3175)) (DickmanNat.rep 480 (min 3175 (tiltSize 3175))*RhoFast.scale)
    (append 480 (RhoFast.lo 3175 (tiltSize 3175) 300 - RhoFast.lo 3175 (tiltSize 3175) 20)
    (append 480 (RhoFast.lo 3175 (tiltSize 3175) 160 - RhoFast.lo 3175 (tiltSize 3175) 20)
    (append 480 (RhoFast.lo 3175 (tiltSize 3175) 90 - RhoFast.lo 3175 (tiltSize 3175) 20)
    block3175_0.val block3175_1.val) (append 480 (RhoFast.lo 3175 (tiltSize 3175) 230 - RhoFast.lo 3175 (tiltSize 3175) 160)
    block3175_2.val block3175_3.val)) (append 480 (RhoFast.lo 3175 (tiltSize 3175) 440 - RhoFast.lo 3175 (tiltSize 3175) 300)
    (append 480 (RhoFast.lo 3175 (tiltSize 3175) 370 - RhoFast.lo 3175 (tiltSize 3175) 300)
    block3175_4.val block3175_5.val) (append 480 (RhoFast.lo 3175 (tiltSize 3175) 510 - RhoFast.lo 3175 (tiltSize 3175) 440)
    block3175_6.val block3175_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span3175Eq : span3175.val = RhoFast.raw 3175 (tiltSize 3175) := by
  rw [span3175.property,block3175_0.property,block3175_1.property,block3175_2.property,block3175_3.property,block3175_4.property,block3175_5.property,block3175_6.property,block3175_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank3175 : {v : ℕ // v = capResult (tiltSize 3175) span3175.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank3175Eq : bank3175.val = rhoRow 3175 (tiltSize 3175) := by
  rw [bank3175.property,span3175Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_0 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_1 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_2 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_3 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_4 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_5 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_6 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block1411_7 : {v : ℕ // v = RhoFast.assemble 1411 (tiltSize 1411) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span1411 : {v : ℕ // v = (append 480 (min 1411 (tiltSize 1411)) (DickmanNat.rep 480 (min 1411 (tiltSize 1411))*RhoFast.scale)
    (append 480 (RhoFast.lo 1411 (tiltSize 1411) 300 - RhoFast.lo 1411 (tiltSize 1411) 20)
    (append 480 (RhoFast.lo 1411 (tiltSize 1411) 160 - RhoFast.lo 1411 (tiltSize 1411) 20)
    (append 480 (RhoFast.lo 1411 (tiltSize 1411) 90 - RhoFast.lo 1411 (tiltSize 1411) 20)
    block1411_0.val block1411_1.val) (append 480 (RhoFast.lo 1411 (tiltSize 1411) 230 - RhoFast.lo 1411 (tiltSize 1411) 160)
    block1411_2.val block1411_3.val)) (append 480 (RhoFast.lo 1411 (tiltSize 1411) 440 - RhoFast.lo 1411 (tiltSize 1411) 300)
    (append 480 (RhoFast.lo 1411 (tiltSize 1411) 370 - RhoFast.lo 1411 (tiltSize 1411) 300)
    block1411_4.val block1411_5.val) (append 480 (RhoFast.lo 1411 (tiltSize 1411) 510 - RhoFast.lo 1411 (tiltSize 1411) 440)
    block1411_6.val block1411_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span1411Eq : span1411.val = RhoFast.raw 1411 (tiltSize 1411) := by
  rw [span1411.property,block1411_0.property,block1411_1.property,block1411_2.property,block1411_3.property,block1411_4.property,block1411_5.property,block1411_6.property,block1411_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank1411 : {v : ℕ // v = capResult (tiltSize 1411) span1411.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank1411Eq : bank1411.val = rhoRow 1411 (tiltSize 1411) := by
  rw [bank1411.property,span1411Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_0 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_1 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_2 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_3 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_4 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_5 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_6 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block809_7 : {v : ℕ // v = RhoFast.assemble 809 (tiltSize 809) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span809 : {v : ℕ // v = (append 480 (min 809 (tiltSize 809)) (DickmanNat.rep 480 (min 809 (tiltSize 809))*RhoFast.scale)
    (append 480 (RhoFast.lo 809 (tiltSize 809) 300 - RhoFast.lo 809 (tiltSize 809) 20)
    (append 480 (RhoFast.lo 809 (tiltSize 809) 160 - RhoFast.lo 809 (tiltSize 809) 20)
    (append 480 (RhoFast.lo 809 (tiltSize 809) 90 - RhoFast.lo 809 (tiltSize 809) 20)
    block809_0.val block809_1.val) (append 480 (RhoFast.lo 809 (tiltSize 809) 230 - RhoFast.lo 809 (tiltSize 809) 160)
    block809_2.val block809_3.val)) (append 480 (RhoFast.lo 809 (tiltSize 809) 440 - RhoFast.lo 809 (tiltSize 809) 300)
    (append 480 (RhoFast.lo 809 (tiltSize 809) 370 - RhoFast.lo 809 (tiltSize 809) 300)
    block809_4.val block809_5.val) (append 480 (RhoFast.lo 809 (tiltSize 809) 510 - RhoFast.lo 809 (tiltSize 809) 440)
    block809_6.val block809_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span809Eq : span809.val = RhoFast.raw 809 (tiltSize 809) := by
  rw [span809.property,block809_0.property,block809_1.property,block809_2.property,block809_3.property,block809_4.property,block809_5.property,block809_6.property,block809_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank809 : {v : ℕ // v = capResult (tiltSize 809) span809.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank809Eq : bank809.val = rhoRow 809 (tiltSize 809) := by
  rw [bank809.property,span809Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_0 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_1 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_2 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_3 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_4 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_5 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_6 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block11704_7 : {v : ℕ // v = RhoFast.assemble 11704 (tiltSize 11704) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span11704 : {v : ℕ // v = (append 480 (min 11704 (tiltSize 11704)) (DickmanNat.rep 480 (min 11704 (tiltSize 11704))*RhoFast.scale)
    (append 480 (RhoFast.lo 11704 (tiltSize 11704) 300 - RhoFast.lo 11704 (tiltSize 11704) 20)
    (append 480 (RhoFast.lo 11704 (tiltSize 11704) 160 - RhoFast.lo 11704 (tiltSize 11704) 20)
    (append 480 (RhoFast.lo 11704 (tiltSize 11704) 90 - RhoFast.lo 11704 (tiltSize 11704) 20)
    block11704_0.val block11704_1.val) (append 480 (RhoFast.lo 11704 (tiltSize 11704) 230 - RhoFast.lo 11704 (tiltSize 11704) 160)
    block11704_2.val block11704_3.val)) (append 480 (RhoFast.lo 11704 (tiltSize 11704) 440 - RhoFast.lo 11704 (tiltSize 11704) 300)
    (append 480 (RhoFast.lo 11704 (tiltSize 11704) 370 - RhoFast.lo 11704 (tiltSize 11704) 300)
    block11704_4.val block11704_5.val) (append 480 (RhoFast.lo 11704 (tiltSize 11704) 510 - RhoFast.lo 11704 (tiltSize 11704) 440)
    block11704_6.val block11704_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span11704Eq : span11704.val = RhoFast.raw 11704 (tiltSize 11704) := by
  rw [span11704.property,block11704_0.property,block11704_1.property,block11704_2.property,block11704_3.property,block11704_4.property,block11704_5.property,block11704_6.property,block11704_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank11704 : {v : ℕ // v = capResult (tiltSize 11704) span11704.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank11704Eq : bank11704.val = rhoRow 11704 (tiltSize 11704) := by
  rw [bank11704.property,span11704Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_0 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_1 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_2 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_3 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_4 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_5 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_6 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block20225_7 : {v : ℕ // v = RhoFast.assemble 20225 (tiltSize 20225) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span20225 : {v : ℕ // v = (append 480 (min 20225 (tiltSize 20225)) (DickmanNat.rep 480 (min 20225 (tiltSize 20225))*RhoFast.scale)
    (append 480 (RhoFast.lo 20225 (tiltSize 20225) 300 - RhoFast.lo 20225 (tiltSize 20225) 20)
    (append 480 (RhoFast.lo 20225 (tiltSize 20225) 160 - RhoFast.lo 20225 (tiltSize 20225) 20)
    (append 480 (RhoFast.lo 20225 (tiltSize 20225) 90 - RhoFast.lo 20225 (tiltSize 20225) 20)
    block20225_0.val block20225_1.val) (append 480 (RhoFast.lo 20225 (tiltSize 20225) 230 - RhoFast.lo 20225 (tiltSize 20225) 160)
    block20225_2.val block20225_3.val)) (append 480 (RhoFast.lo 20225 (tiltSize 20225) 440 - RhoFast.lo 20225 (tiltSize 20225) 300)
    (append 480 (RhoFast.lo 20225 (tiltSize 20225) 370 - RhoFast.lo 20225 (tiltSize 20225) 300)
    block20225_4.val block20225_5.val) (append 480 (RhoFast.lo 20225 (tiltSize 20225) 510 - RhoFast.lo 20225 (tiltSize 20225) 440)
    block20225_6.val block20225_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span20225Eq : span20225.val = RhoFast.raw 20225 (tiltSize 20225) := by
  rw [span20225.property,block20225_0.property,block20225_1.property,block20225_2.property,block20225_3.property,block20225_4.property,block20225_5.property,block20225_6.property,block20225_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank20225 : {v : ℕ // v = capResult (tiltSize 20225) span20225.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank20225Eq : bank20225.val = rhoRow 20225 (tiltSize 20225) := by
  rw [bank20225.property,span20225Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_0 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_1 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_2 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_3 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_4 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_5 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_6 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block24270_7 : {v : ℕ // v = RhoFast.assemble 24270 (tiltSize 24270) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span24270 : {v : ℕ // v = (append 480 (min 24270 (tiltSize 24270)) (DickmanNat.rep 480 (min 24270 (tiltSize 24270))*RhoFast.scale)
    (append 480 (RhoFast.lo 24270 (tiltSize 24270) 300 - RhoFast.lo 24270 (tiltSize 24270) 20)
    (append 480 (RhoFast.lo 24270 (tiltSize 24270) 160 - RhoFast.lo 24270 (tiltSize 24270) 20)
    (append 480 (RhoFast.lo 24270 (tiltSize 24270) 90 - RhoFast.lo 24270 (tiltSize 24270) 20)
    block24270_0.val block24270_1.val) (append 480 (RhoFast.lo 24270 (tiltSize 24270) 230 - RhoFast.lo 24270 (tiltSize 24270) 160)
    block24270_2.val block24270_3.val)) (append 480 (RhoFast.lo 24270 (tiltSize 24270) 440 - RhoFast.lo 24270 (tiltSize 24270) 300)
    (append 480 (RhoFast.lo 24270 (tiltSize 24270) 370 - RhoFast.lo 24270 (tiltSize 24270) 300)
    block24270_4.val block24270_5.val) (append 480 (RhoFast.lo 24270 (tiltSize 24270) 510 - RhoFast.lo 24270 (tiltSize 24270) 440)
    block24270_6.val block24270_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span24270Eq : span24270.val = RhoFast.raw 24270 (tiltSize 24270) := by
  rw [span24270.property,block24270_0.property,block24270_1.property,block24270_2.property,block24270_3.property,block24270_4.property,block24270_5.property,block24270_6.property,block24270_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank24270 : {v : ℕ // v = capResult (tiltSize 24270) span24270.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank24270Eq : bank24270.val = rhoRow 24270 (tiltSize 24270) := by
  rw [bank24270.property,span24270Eq,cap_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_0 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 20 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_1 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 90 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_2 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 160 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_3 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 230 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_4 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 300 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_5 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 370 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_6 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 440 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def block3_7 : {v : ℕ // v = RhoFast.assemble 3 (tiltSize 3) 7 510 70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def span3 : {v : ℕ // v = (append 480 (min 3 (tiltSize 3)) (DickmanNat.rep 480 (min 3 (tiltSize 3))*RhoFast.scale)
    (append 480 (RhoFast.lo 3 (tiltSize 3) 300 - RhoFast.lo 3 (tiltSize 3) 20)
    (append 480 (RhoFast.lo 3 (tiltSize 3) 160 - RhoFast.lo 3 (tiltSize 3) 20)
    (append 480 (RhoFast.lo 3 (tiltSize 3) 90 - RhoFast.lo 3 (tiltSize 3) 20)
    block3_0.val block3_1.val) (append 480 (RhoFast.lo 3 (tiltSize 3) 230 - RhoFast.lo 3 (tiltSize 3) 160)
    block3_2.val block3_3.val)) (append 480 (RhoFast.lo 3 (tiltSize 3) 440 - RhoFast.lo 3 (tiltSize 3) 300)
    (append 480 (RhoFast.lo 3 (tiltSize 3) 370 - RhoFast.lo 3 (tiltSize 3) 300)
    block3_4.val block3_5.val) (append 480 (RhoFast.lo 3 (tiltSize 3) 510 - RhoFast.lo 3 (tiltSize 3) 440)
    block3_6.val block3_7.val))))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem span3Eq : span3.val = RhoFast.raw 3 (tiltSize 3) := by
  rw [span3.property,block3_0.property,block3_1.property,block3_2.property,block3_3.property,block3_4.property,block3_5.property,block3_6.property,block3_7.property,RhoFast.raw,link (d:=9) (m:=20) (n:=560) (l:=280) (r:=280) (t:=300) (by decide) rfl rfl rfl,link (d:=8) (m:=20) (n:=280) (l:=140) (r:=140) (t:=160) (by decide) rfl rfl rfl,link (d:=7) (m:=20) (n:=140) (l:=70) (r:=70) (t:=90) (by decide) rfl rfl rfl,link (d:=7) (m:=160) (n:=140) (l:=70) (r:=70) (t:=230) (by decide) rfl rfl rfl,link (d:=8) (m:=300) (n:=280) (l:=140) (r:=140) (t:=440) (by decide) rfl rfl rfl,link (d:=7) (m:=300) (n:=140) (l:=70) (r:=70) (t:=370) (by decide) rfl rfl rfl,link (d:=7) (m:=440) (n:=140) (l:=70) (r:=70) (t:=510) (by decide) rfl rfl rfl]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank3 : {v : ℕ // v = capResult (tiltSize 3) span3.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem bank3Eq : bank3.val = rhoRow 3 (tiltSize 3) := by
  rw [bank3.property,span3Eq,cap_eq]


end
end Outer186
