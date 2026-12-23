import Conjectures.Erdos.P931.Forms01
import Conjectures.Erdos.P931.Identities02
import Conjectures.Erdos.P931.Slopes05

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- SmallUse -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open Polynomial JSP773.DChain JSP773.DSec1
open JSP773.TriC7 JSP773.TriC9 OAI.NumberTheory.Vojta.Unbounded.Four
open scoped Classical
noncomputable section

abbrev Segment := ℕ × ℕ × Link

def Stops (a : Segment) : Prop :=
  (∀ D : OnePoleData a.1 a.2.1, a.2.2.covers D.F.natDegree D.G.natDegree → False) ∧
  (∀ D : TwoPoleData a.1 a.2.1, a.2.2.covers D.m D.n → False)

def seg (a : Bundle) : Segment := (a.head.k,a.head.l,srecLink a.head)

private def preP (k : ℕ) (f : K[X]) : K[X] :=
  C (-(1/2 : K)) * f - C (((k : K) + 1) / 2)

private lemma preP_deg (k : ℕ) (f : K[X]) : (preP k f).natDegree = f.natDegree := by
  rw [preP, natDegree_sub_C, natDegree_C_mul (by norm_num)]

private def toP (k : ℕ) (f : K[X]) := coordP 2 ((k : ℤ)+1) (preP k f)

private lemma toP_inf (k : ℕ) (f : K[X]) : RF.ordInf (toP k f) = -(f.natDegree : ℤ) := by
  rw [toP, coordP, RF.ordInf_ofPoly, natDegree_add_C, natDegree_C_mul (by norm_num), preP_deg]

private lemma toP_marks {k : ℕ} (hk : 1 ≤ k) {f : K[X]} (hf : 1 ≤ f.natDegree) (τ : K) :
    IsMarkG k 2 ((k : ℤ)+1) (toP k f) τ ↔ τ ∈ marksP (pg (k-1)) f (k-1+1) := by
  have hp : 1 ≤ (preP k f).natDegree := by rwa [preP_deg]
  rw [toP, isMarkG_coordP (by norm_num) hp, Finset.prod_eq_zero_iff, mem_marksP hf]
  simp only [Finset.mem_Icc, preP, eval_sub, eval_mul, eval_C, pg, Nat.cast_sub hk, Nat.cast_one]
  constructor
  · rintro ⟨i, ⟨hi, hi'⟩, he⟩
    refine ⟨i-1, by omega, ?_⟩
    rw [Nat.cast_sub hi, Nat.cast_one]
    linear_combination -2 * he
  · rintro ⟨i, hi, he⟩
    refine ⟨i+1, ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -(1/2 : K) * he

variable {R : SHead} {c : Cert}

theorem Ready.small (h : Ready R c) (data : CheckedMarks R c) (hk : 1 ≤ R.k) (hl : 1 ≤ R.l) :
    SmallIdExcl K R := by
  intro f g hf hg δ match' cov
  refine h.one (f := toP R.k f) (g := toP R.l g) data hf hg cov (fun τ => RF.OrdGE.ofPoly τ _) (fun τ => RF.OrdGE.ofPoly τ _)
    (toP_inf R.k f) (toP_inf R.l g) (δ := δ) ?_
  intro τ ht
  rw [toP_marks hk hf, toP_marks hl hg]
  exact ⟨fun a => Classical.byContradiction fun b => ht (match' τ (.inl ⟨a,b⟩)),
         fun b => Classical.byContradiction fun a => ht (match' τ (.inr ⟨b,a⟩))⟩

private lemma toL_info {m : ℕ} (hm : 1 ≤ m) {F : K[X]} (h0 : F.eval 0 ≠ 0)
    (hd : F.natDegree = 2*m) (s : ℤ) :
    (∀ τ : K, τ ≠ 0 → RF.OrdGE τ 0 (coordL 2 s m F)) ∧
    RF.ordInf (coordL 2 s m F) = -(m : ℤ) ∧ RF.ordAt 0 (coordL 2 s m F) = -(m : ℤ) := by
  let P := C (2 : K)*F + C ((s : K)-2)*X^m
  have he : coordL 2 s m F = triL m P := by
    have eqP : C ((2 : ℤ) : K) * F + C (s : K) * X^m = P + C 2 * X^m := by
      unfold P
      rw [map_sub]
      norm_num
      <;> ring
    rw [coordL, triL, eqP]
  have hp : P.eval 0 ≠ 0 := by
    simp [P, zero_pow (by omega : m ≠ 0), h0, two_ne_zero]
  have hd' : P.natDegree = 2*m := by
    have h1 : (C ((s : K)-2)*X^m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (le_of_eq (natDegree_X_pow m))
    have h2 : (C (2 : K)*F).natDegree = 2*m := by rw [natDegree_C_mul (by norm_num), hd]
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  rw [he]
  exact ⟨fun _ ht => triL_reg hm hp ht, ordInf_triL hm hd', ordAt_triL_zero hm hp⟩

theorem Ready.laurent (h : Ready R c) (data : CheckedMarks R c) :
    ∀ D : TwoPoleData R.k R.l, (srecLink R).covers D.m D.n → False := by
  intro D cov
  have hn := D.m_pos.trans D.m_le
  obtain ⟨fr, fi, fz⟩ := toL_info D.m_pos D.F0 D.degF ((R.k : ℤ)+1)
  obtain ⟨gr, gi, gz⟩ := toL_info hn D.G0 D.degG ((R.l : ℤ)+1)
  refine h.two data D.m_pos hn cov fr gr fi gi fz gz ?_
  intro τ ht
  rw [isMarkG_coordL D.m_pos (by norm_num) D.F0 ht, isMarkG_coordL hn (by norm_num) D.G0 ht]
  exact D.matching τ ht


theorem checked_stops {a : Bundle} (ha : Checked a) (hk : 1 ≤ a.head.k) (hl : 1 ≤ a.head.l) :
    Stops (seg a) := by
  refine ⟨?_,ha.1.laurent ha.2⟩
  intro D hD
  obtain ⟨f,g,z,hf,hg,hz⟩ := Sym.lone_grid hk hl D
  have hf' : 1 ≤ f.natDegree := hf.symm ▸ D.degF_pos
  have hg' : 1 ≤ g.natDegree := hg.symm ▸ (D.degF_pos.trans D.deg_le)
  exact ha.1.small ha.2 hk hl hf' hg' hz (by rw [hf,hg];exact hD)

def Good (ts : List Segment) := ∀ z∈ts, Stops z

lemma good_nil : Good [] := by simp [Good]

lemma good_cons {a : Segment} {ts : List Segment} (h : Stops a) (t : Good ts) :
    Good (a::ts) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hm
  · exact h
  · exact t _ hm

lemma good_append {a b : List Segment} (ha : Good a) (hb : Good b) : Good (a++b) :=
  fun _ h => (List.mem_append.mp h).elim (ha _) (hb _)

end

end JSP773.Sm
end

/- SmallData000 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def coeff0_0 : List (Jet × List Row) := [
 (sj10_3_1,[⟨0,0,0x130532dc7dfbed66a30a1e48b7ba0900,0⟩]),
 (sj10_3_2,[⟨1,0,0,0x1fd3d462c86b49eccd115d7ee0fbc400⟩]),
 (sj10_3_3,[⟨0,0,0,0x4c0c7c497fda9979b83f434f9a3e5300⟩,⟨0,2,0,0x1fb70ba8f6f3241edd91e5508c7de600⟩,⟨2,0,0x1044b40e1326d053da5f068b019f2140,0⟩]),
 (sj10_3_4,[⟨1,0,0x5bd399e4b9e18496e5bfffa671da2eb0,0⟩,⟨1,2,0x1af07569df1582609eac93cab4c3d780,0⟩,⟨3,0,0,0x27a9db4e793d0f465c4716d12a2ef0⟩]),
 (sj10_3_5,[⟨0,0,0x60e3eaf2c976061063a78977805424b8,0⟩,⟨0,2,0,0x3471c85e0b4be34bcf19f78a947e16d0⟩,⟨0,4,0,0x3236388d1e1557e962a1221ddfed880⟩,⟨2,0,0,0x1180118edeef071de66ed7c520a22ab0⟩,⟨2,2,0x119f0424d604404399c8044cf7416a90,0⟩,⟨4,0,0,0x2d0bd7a0afbd131115a6008b4a20048⟩]),
 (sj10_3_6,[⟨1,0,0,0x1912a93cb71f21a3d898b568b63c0040⟩,⟨1,2,0xcfa0fb98beb48b0a916da9006385720,0⟩,⟨1,4,0x26b14f04814fa734107bf0d9be37810,0⟩,⟨3,0,0,0x22c1e6284d0fd1753f7917cf958fb4b0⟩,⟨3,2,0,0xb964f494432fb380637dafd8eb637a0⟩,⟨5,0,0x2d28f30dc267f46b1feb25a8ea0df30,0⟩]),
 (sj10_3_7,[⟨0,0,0,0x25fe18b6fc446349fc73120a129b621c⟩,⟨0,2,0x33ecbe2990618e5d7e07eec15323d10e,0⟩,⟨0,4,0,0xc8a905722811d1465020e0e5f6a86e4⟩,⟨0,6,0x2dcd87ec29c23f1a78c934ce8e9fc8,0⟩,⟨2,0,0,0xb68272e3d8950e176d38f00a4f87914⟩,⟨2,2,0xc8603774366a38a84bb5c635146a124,0⟩,⟨2,4,0x201df7028c3ea6915bba2ae9bc4a5b0,0⟩,⟨4,0,0xa4cfbf18c283a41095d079d01c8da3c,0⟩,⟨4,2,0,0x4694da1d88ad6307718ce4e224b00b2⟩,⟨6,0,0,0xa1c828b77ea6b7eef88d4c2fec760c⟩]),
 (sj10_3_8,[⟨1,0,0,0x9f99312bcf9032660ced1c80619c5f8⟩,⟨1,2,0,0x2f49f549d7ee7d156f5ac6597e5d68c⟩,⟨1,4,0x110637c27bcc216e4ad5667aa18bc85,0⟩,⟨1,6,0,0x2e4ad1005d458c9ad5e9920b375c64⟩,⟨3,0,0x8babf572057bc51c0314a9fb9013688,0⟩,⟨3,2,0,0x439d06f423b4a7c8c6cafc0bd052148⟩,⟨3,4,0,0x2effefce27320471558dfe7f66da71⟩,⟨5,0,0x6929b6e28dc68e692256809aad4bad8,0⟩,⟨5,2,0x157cfd3b7910f3303ac7e82c8b5cd54,0⟩,⟨7,0,0,0xb1274a99abeb77d1680582763edf68⟩]),
 (sj10_3_9,[⟨0,0,0x40658d54b5e8543acf63874c98e7edc,0⟩,⟨0,2,0,0x852eb24be51d6884ec11512ab7a46b5⟩,⟨0,4,0x37c0f2e55944902646160a3e19be472,0⟩,⟨0,6,0,0x572b45bc938fc2160afc8aba990cd8⟩,⟨2,0,0x1db131a2d466b4a491447e442461fe0,0⟩,⟨2,2,0,0x51f55bb99cc4ec7ed67d743c34cfa63⟩,⟨2,4,0x14a59f097cc1d5a95892eea8f489b10,0⟩,⟨4,0,0,0x15f2f7746bd9042771bc5b045428128⟩,⟨4,2,0x4c41c49d76e500b2069ab9d50a7695,0⟩,⟨4,4,0,0x4e216ab9883db3d135a34714964b6e⟩,⟨6,0,0,0x1171aef71c7ba07d0c1ed97515e57c0⟩,⟨6,2,0x600e4ff93b59d4a35d98d82a86c043,0⟩,⟨8,0,0x2138ee106a35aab94eb63f2aa4ca2c,0⟩]),
 (sj10_3_10,[⟨1,0,0x1d7fe43de14f308dd3686a594faf3e0,0⟩,⟨1,2,0xb4a1a774240554b70562c3871ab46a,0⟩,⟨1,4,0,0xd60d0ef6851fb75f038541f576f0c1⟩,⟨1,6,0x2080e7103a010b9c4fd8756733e2b4,0⟩,⟨3,0,0x5cd4513742c2dc958da27f6ded70e0,0⟩,⟨3,2,0x168b659677f41a763659d812a174aca,0⟩,⟨3,4,0,0x60e0d8c951aa6dd1e75c7f2e222dc3⟩,⟨5,0,0,0x1c2996fc208d1de02e1f87f1cb21d60⟩,⟨5,2,0xb7b2eef1237135ba4c5ded301a6d0e,0⟩,⟨7,0,0,0x70f9c698d3bce9ca19455ff3630060⟩,⟨7,2,0,0xbaf8185b6b89195f92d6807768fc2⟩,⟨9,0,0x1020b83c62f6bb0de54b43230f3500,0⟩]),
 (sj10_3_13,[⟨0,0,0x1016b61645bab5d845351deb5a9b2000,0⟩]),
 (sj10_3_14,[⟨1,0,0,0x1271681f02117c8bb28cc11ab4fa600⟩]),
 (sj10_3_15,[⟨0,0,0,0xe598b686f44cebc446c81923ae96ad80⟩,⟨0,2,0x76efe04721034b77995548f6a73a1040,0⟩,⟨2,0,0x238f1ad7129af99214d6953809a5d80,0⟩]),
 (sj10_3_16,[⟨1,0,0,0x404c6883a2a8a05649f6675dd7a88b40⟩,⟨1,2,0,0x1f2c381f9f3720a2a66a5bff72d93680⟩,⟨3,0,0xdc78c3079b9bdeb54d984b66a9c2640,0⟩]),
 (sj10_3_17,[⟨0,0,0x4c13d3d6e2092bbae467f7ed5e920760,0⟩,⟨0,2,0,0x563f056ac52b46c622ba3468e247b1e0⟩,⟨0,4,0x1768aa4eba0d62194540e3dd90c79350,0⟩,⟨2,0,0x40f6cd0e274a2134a99003377767b040,0⟩,⟨2,2,0,0x2026eaccfe4b3170e307b7a1a0c483a0⟩,⟨4,0,0,0x42fa9ba3de8ab05a9b7eaeb5eb673a0⟩]),
 (sj10_3_18,[⟨1,0,0x2ab1565b222dc3a3834065e8a80db100,0⟩,⟨1,2,0,0x12864f61879fc4a2b27ef25653b1aef0⟩,⟨1,4,0x1849c73612a6e078b8fabd1fe44de00,0⟩,⟨3,0,0x7f93d518478d32ed6eeb65b266d8d00,0⟩,⟨3,2,0,0x4f6071a4358e2552e254c714d149d0⟩,⟨5,0,0,0x200121e490bd6d2b3ae0bff23d39200⟩]),
 (sj10_3_26,[⟨0,0,0x72b8ebfdfeaee8ca8bc5fe060eeeae00,0⟩]),
 (sj10_3_27,[⟨0,0,0,0x8175acbe63555fe5a1a64d6a3b134200⟩]),
 (sj10_3_28,[⟨1,0,0,0x1e97b665dd83f9cf9cbd54ce6a61c800⟩]),
 (sj10_3_29,[⟨1,0,0x5220178dcbba821a9d8ddc648ba51000,0⟩]),
 (sj10_3_30,[⟨0,0,0x2de39198cc45f6b76b1bff359f92ac00,0⟩,⟨0,2,0,0x113556994c9a3c84c82a7fb41bd70080⟩,⟨2,0,0x197e6d54e343502d029dc6ac03517c00,0⟩])]

def idc0 : Cert := build 10 3 2 4 1 4 (coeff0_0)
def offset0 : Grid := ⟨262,3,[0,0,1,2]⟩

end JSP773.Sm
end

/- SmallData001 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def coeff1_0 : List (Jet × List Row) := [
 (sj10_3_0,[⟨1,0,0x9d2fb0213d0a6601a000,0⟩]),
 (sj10_3_1,[⟨0,0,0,0xdbf2119409d2a99a32c00⟩,⟨0,2,0x158c328aa538c8dde9c00,0⟩,⟨2,0,0x18898e92193c5c7a02c00,0⟩]),
 (sj10_3_2,[⟨1,0,0,0x46b4bed034cf1f3169000⟩,⟨1,2,0x2c671a5353bbc7c749800,0⟩,⟨3,0,0,0x103d8f786053d05ab4800⟩]),
 (sj10_3_3,[⟨0,0,0xb503e48c0fd12712c4600,0⟩,⟨0,2,0,0x17110287cdf0bcbb38d800⟩,⟨0,4,0x500958d2f85a074a15d00,0⟩,⟨2,0,0x12c09f56ca2ac7fdce5300,0⟩,⟨2,2,0,0x29fac699a725565cf8300⟩,⟨4,0,0,0x167f15d778756b2196900⟩]),
 (sj10_3_4,[⟨1,0,0x2207814ed20a33fbb6fbc0,0⟩,⟨1,2,0,0x3537c2bb4c7c6211d6bc0⟩,⟨1,4,0,0x1ab0c067f50520fb7ee00⟩,⟨3,0,0,0x3e68a436f603dbf0b2680⟩,⟨3,2,0,0x20d8291fd39b1554cf40⟩,⟨5,0,0x7341fb42ebb486b632c0,0⟩]),
 (sj10_3_5,[⟨0,0,0x15bcb79bc52cad47074fd0,0⟩,⟨0,2,0x1e9bbd7b3d92056410060,0⟩,⟨0,4,0,0x80aea79523a29713deda0⟩,⟨0,6,0x19b08e7a118b8994935e8,0⟩,⟨2,0,0,0x1a9ad09316337531aa0070⟩,⟨2,2,0x13159f027081e4babe0700,0⟩,⟨2,4,0,0x2cbc251de950a7a446380⟩,⟨4,0,0,0x4632405df639f017b3190⟩,⟨4,2,0x12405c060899545d12a0,0⟩,⟨6,0,0x7c412951a355bbd7f230,0⟩]),
 (sj10_3_6,[⟨1,0,0,0xb14c9019cd81e9e2b4360⟩,⟨1,2,0xcfcc801d1d00ec92e3ab0,0⟩,⟨1,4,0,0x3964b3fd67f6bdfcde1c0⟩,⟨1,6,0x2aaf0e40fd656dc5ca40,0⟩,⟨3,0,0,0x111d92751b1426ea4bfaa0⟩,⟨3,2,0x2213572e96a88e3b1bde0,0⟩,⟨3,4,0xcc3d05b9bf498e91d4c0,0⟩,⟨5,0,0x252370780eef5cabda660,0⟩,⟨5,2,0,0x56eb05225d8e05ad1090⟩,⟨7,0,0,0x14561bc52c3c5591f860⟩]),
 (sj10_3_7,[⟨0,0,0,0xdf32221d8aa8c79e7746c⟩,⟨0,2,0x8fdc9f5370b7125a00e04,0⟩,⟨0,4,0,0x29495577e350faacb2278⟩,⟨0,6,0x78959e6555fa82571f5c,0⟩,⟨0,8,0,0x970b9afe313d8a5a958⟩,⟨2,0,0,0xc2b40626c7c822a7cb00⟩,⟨2,2,0x25a0183677e1a1e7677f4,0⟩,⟨2,4,0xdbce18ef00741c9fba80,0⟩,⟨2,6,0,0x583a6a7b5e61fab50cec⟩,⟨4,0,0x4615b7c4d9f684e357808,0⟩,⟨4,2,0,0x4ada2327aabb519bf8d34⟩,⟨4,4,0xb38c5b5be185f7cd0a38,0⟩,⟨6,0,0xa9afc69118686a50f6a0,0⟩,⟨6,2,0x2b39d2dfbcced96c0e3c,0⟩,⟨8,0,0,0x170cbece6b6b99e5ef3c⟩]),
 (sj10_3_8,[⟨1,0,0,0x29b1b544836e63cf3ac14⟩,⟨1,2,0x13e7afd25cfc1ba5d2788,0⟩,⟨1,4,0,0xf9bb3d4a696a85ca8708⟩,⟨1,6,0x2edacbff687f33d5c934,0⟩,⟨3,0,0x1be84832cf89624a4230,0⟩,⟨3,2,0,0x1408c17385fe0f8919d68⟩,⟨3,4,0xe337640be0f923a27f40,0⟩,⟨3,6,0,0x1910a75d14d782b1f5f4⟩,⟨5,0,0x4596e46409f932f66ac68,0⟩,⟨5,2,0,0x18faa6d02782731282c48⟩,⟨5,4,0x552bb40ed8bcbc97ac8,0⟩,⟨7,0,0,0x83e9ef4f0b969b49cb10⟩,⟨7,2,0x275c2aa1392e6933bd28,0⟩,⟨9,0,0x1ee1d31e548827f088c,0⟩]),
 (sj10_3_9,[⟨0,0,0x1eb16a90e034d2cf276f8,0⟩,⟨0,2,0,0x20cb166d2d9e3b8e48895⟩,⟨0,4,0x13a9bc59f010d748d9122,0⟩,⟨0,6,0,0x49ae059e414e6da717e4⟩,⟨0,8,0x53ea00c61b5b13f96f8,0⟩,⟨2,0,0xab226585d4598f2afc08,0⟩,⟨2,2,0x79c5baf4e2b9e21575d0,0⟩,⟨2,4,0,0x55afeafda6f003d50326⟩,⟨2,6,0x9d96612bad0251de08c,0⟩,⟨4,0,0,0x25e617fccfbfa13c28710⟩,⟨4,2,0xfd094c4f9bfdd71aaee,0⟩,⟨4,4,0x1f8960f70b53c9363d36,0⟩,⟨6,0,0x1276290f8d87a84fbd950,0⟩,⟨6,2,0,0x172349207275e65e2378⟩,⟨6,4,0,0x638ee6f364141a88b52⟩,⟨8,0,0,0x3af132f24d5cf3528068⟩,⟨8,2,0x48e44b81732f702594f,0⟩,⟨10,0,0x36195aa2ff444d5bb28,0⟩]),
 (sj10_3_10,[⟨1,0,0xae08291857ea0e976428,0⟩,⟨1,2,0,0xbe214e6fcc2a3baad00f⟩,⟨1,4,0xf014c873f20c10be480,0⟩,⟨1,6,0xaac9af80d228bee17ac,0⟩,⟨1,8,0,0x166088bd5ca0d220620⟩,⟨3,0,0x11863969acc3b8dcc4e8,0⟩,⟨3,2,0xce43968b9383b1df4934,0⟩,⟨3,4,0,0x4329c169d9d802d3af30⟩,⟨3,6,0x4c3c38d1f12207005d4,0⟩,⟨5,0,0,0xb9701e9471a7941eb2b0⟩,⟨5,2,0x1b40c75c65256b42991e,0⟩,⟨5,4,0,0xc48087b64be9312f50⟩,⟨7,0,0x2191c768ce8efdc19b10,0⟩,⟨7,2,0x3089d68a91c483ce564,0⟩,⟨9,0,0,0x6fee2c884fc4f7a6678⟩,⟨9,2,0,0x869ee9951f2e0727a7⟩,⟨11,0,0x8f55ae1ab697d05508,0⟩]),
 (sj10_3_11,[⟨0,0,0x3e8b2c1b8bfd02de7e000,0⟩]),
 (sj10_3_12,[⟨1,0,0,0x1791f1334f839154ca000⟩]),
 (sj10_3_13,[⟨0,0,0x794e217e75151d6055800,0⟩,⟨0,2,0,0x4776fdd46a36f7603c400⟩,⟨2,0,0,0x2b143a898b5ef4c1ff800⟩]),
 (sj10_3_14,[⟨1,0,0x19a113bdb38daf092d5c00,0⟩,⟨1,2,0,0x1243e216c4ee6489ffa00⟩,⟨3,0,0,0x283030399371688c44c00⟩]),
 (sj10_3_15,[⟨0,0,0x421db08cbda4b86f35880,0⟩,⟨0,2,0xfcc113ef534c45c31b800,0⟩,⟨0,4,0,0x4e8b0f2aac7d9c06dce80⟩,⟨2,0,0,0x1018ba6f1d0497bab07100⟩,⟨2,2,0x3f89ea2eeeea90289b800,0⟩,⟨4,0,0x1634d8798d66a9a792880,0⟩]),
 (sj10_3_16,[⟨1,0,0x141729f502b54802341000,0⟩,⟨1,2,0,0xda37635d0dcafc6bbf600⟩,⟨1,4,0x2d32834b202992f81f200,0⟩,⟨3,0,0,0xd0de85fa7ad6beb477c00⟩,⟨3,2,0xdae47744df3bebc09200,0⟩,⟨5,0,0x179bfb596734a7eb35c00,0⟩]),
 (sj10_3_17,[⟨0,0,0x83acfacdf8e1ed5332a00,0⟩,⟨0,2,0,0x1124910f2a4cbdc989a1a0⟩,⟨0,4,0x75f486b8d7d402ffca700,0⟩,⟨0,6,0,0xf0afc1c272939eec3a00⟩,⟨2,0,0x1813bd93005506a17ec200,0⟩,⟨2,2,0,0xc687968b9ddf45ba2ebc0⟩,⟨2,4,0x1c607f5a088798c4cc680,0⟩,⟨4,0,0,0x2bc89779c60e65aa1f600⟩,⟨4,2,0x820d0b585cdcd934dd60,0⟩,⟨6,0,0x2262c5350d59de4cfa00,0⟩]),
 (sj10_3_18,[⟨1,0,0x404bc5618bf9c04f00f00,0⟩,⟨1,2,0,0x3ac2997f6809fb0efe900⟩,⟨1,4,0xb5c7014948a0e8120cc0,0⟩,⟨3,0,0x5ee763b9a978c21adc900,0⟩,⟨3,2,0,0x146573d30c1523a328b00⟩,⟨3,4,0,0x20ddd913714a70e647c0⟩,⟨5,0,0,0x94d76d570124c46fff00⟩,⟨5,2,0x4b12f187515640b6de00,0⟩,⟨7,0,0,0xbf26be6321d96f27900⟩]),
 (sj10_3_22,[⟨0,0,0,0x3d86ba5f3b34b8424800⟩]),
 (sj10_3_23,[⟨0,0,0,0x180ef02a94b7f6303a800⟩]),
 (sj10_3_24,[⟨1,0,0,0xf3b67721dcadb6b1000⟩]),
 (sj10_3_25,[⟨1,0,0,0x30e17318810bfd863000⟩]),
 (sj10_3_26,[⟨0,0,0,0x6b195f3791300899c000⟩,⟨0,2,0x1dea220b9051d4a06400,0⟩,⟨2,0,0x198ca1616d156229e800,0⟩]),
 (sj10_3_27,[⟨0,0,0,0x1ea821ea8f7527a9ab5400⟩,⟨0,2,0x7a40fb7187b80e6921e00,0⟩,⟨2,0,0x4bc46a7992dff660b400,0⟩]),
 (sj10_3_28,[⟨1,0,0,0x2ba43b5ae6c69a8e0000⟩,⟨1,2,0x45024b9dbc37c02d000,0⟩,⟨3,0,0x10b084273a7ce0fcb000,0⟩]),
 (sj10_3_29,[⟨1,0,0x1d80e4dd3609aba9c3800,0⟩,⟨1,2,0,0x75ca605ec0740ac60400⟩,⟨3,0,0,0x22b45f4fe3b5b52800⟩]),
 (sj10_3_30,[⟨0,0,0,0x1d62001f4a72a2927800⟩,⟨0,2,0x68234ee99f4144e9c00,0⟩,⟨0,4,0,0x68c32c66a42ee99000⟩,⟨2,0,0x6894d1ff230c7bd8800,0⟩,⟨2,2,0x186d8092d5b322d1800,0⟩,⟨4,0,0,0x311eb08740b7e519000⟩]),
 (sj10_3_36,[⟨0,0,0x48a6d8466fc955e1000,0⟩])]

def idc1 : Cert := build 10 3 2 3 1 4 (coeff1_0)
def offset1 : Grid := ⟨220,4,[0,0,1,3]⟩

end JSP773.Sm
end

/- SmallCheck000 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def ib0 : Bundle := ⟨⟨4,3,10,3,2,4,1,4,1,1,15,14,true,false,15,-14⟩,idc0,offset0,3,1,0,11,[]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules0 : basic ib0=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope0 : intervalTest ib0=true ∧ rootTest ib0=true := by decide +kernel

theorem ready0 : Ready ib0.head ib0.cert := interval_ready rules0 slope0.1 (.inl slope0.2)

def ib1 : Bundle := ⟨⟨4,3,10,3,2,3,1,4,15,14,13,12,false,false,13,-12⟩,idc1,offset1,4,1,0,13,[]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules1 : basic ib1=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope1 : intervalTest ib1=true ∧ rootTest ib1=true := by decide +kernel

theorem ready1 : Ready ib1.head ib1.cert := interval_ready rules1 slope1.1 (.inl slope1.2)

end JSP773.Sm
end

/- SmallMT000 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem trialMark0 : sampleMarks offset0 idc0 4 3 3 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem trialMark1 : sampleMarks offset1 idc1 4 3 4 = true := by decide +kernel

end JSP773.Sm
end

/- SmallData002 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def coeff2_0 : List (Jet × List Row) := [
 (sj11_2_0,[⟨1,0,0,0x780a3d273285b7e00da775406d0000⟩,⟨1,2,0xe1b5969e7efe6f391d1b7f1624000,0⟩,⟨3,0,0x7b555a1c123bd452aec0e94080000,0⟩]),
 (sj11_2_1,[⟨0,0,0,0x3ddb51c20eab5824226c2405c56a000⟩,⟨0,2,0,0x1379453b5789b0fe251973a08137000⟩,⟨0,4,0x89b57f3171b231543f33078b6e5000,0⟩,⟨2,0,0x132d0bcea46c6118e467005a6cc0000,0⟩,⟨2,2,0,0x3a7edbe6e77f30428d20cdad741000⟩,⟨4,0,0,0x5e7c303d383ace1eb4b8559986000⟩]),
 (sj11_2_2,[⟨1,0,0,0x9dc04598cb384984b3c41c944cd000⟩,⟨1,2,0x14b0dd02f1a119621176cf0372f4000,0⟩,⟨1,4,0,0x4f99d2614490ee7166d26aaf266400⟩,⟨3,0,0x5e9086ff5091773604e9373f2a6000,0⟩,⟨3,2,0x1de24c0e8936f1d4e2152efd57d000,0⟩,⟨5,0,0,0x14317fdb8be2985f26d6a267be9000⟩]),
 (sj11_2_3,[⟨0,0,0x10454a2d6bb2504947a44f4cab13da00,0⟩,⟨0,2,0x52664a3caac446aa8e4de8926fa080,0⟩,⟨0,4,0,0x1aa9fb35ed8640bd6978ed52380de80⟩,⟨0,6,0x258c93dad6650a66809f63647f3800,0⟩,⟨2,0,0,0x60b661a3c58b780663031bf057a2800⟩,⟨2,2,0x202cb4685441ce5cfa28fbcc19f3700,0⟩,⟨2,4,0,0x2e7b9e6e3a89c1c6c4f17dc3b40f80⟩,⟨4,0,0x83a6c83395d5bddc1e9c2a4ac70a00,0⟩,⟨4,2,0,0xac49e7f89233912801fed376a1780⟩,⟨6,0,0,0x531ab93396199ac4a0482823adc00⟩]),
 (sj11_2_4,[⟨1,0,0xaf2d21f140342d1df504fa31ff97300,0⟩,⟨1,2,0,0x94fad9309b1789579bc6fc626c4ebc0⟩,⟨1,4,0x15fcf6fd2a53784cddb1f5cc4f23a00,0⟩,⟨1,6,0x12aa3f60b5100571cae1949884de00,0⟩,⟨3,0,0,0x46630460d8b3a5348c816a9d359a00⟩,⟨3,2,0,0x2f1e6ed149f0190d4f6bde28adfa80⟩,⟨3,4,0xc58760e498d744e83d6636d853600,0⟩,⟨5,0,0,0x38e98799ec757e047f6676f0ed5d00⟩,⟨5,2,0,0x55b4f6c560b4196480306ebae91c0⟩,⟨7,0,0xa84b0dfd119873f4f2964aca5e400,0⟩]),
 (sj11_2_5,[⟨0,0,0,0xde5e7e3982cce9db0aa58f049f2f5c0⟩,⟨0,2,0,0xa4013a205e0b37794626c4e6e5dddf0⟩,⟨0,4,0x966e28d85e65335f679f0e0c3d66e28,0⟩,⟨0,6,0,0x1f942244e6255048b480bb7a7627b00⟩,⟨0,8,0x1eb7041494eae14f1291147049c3e0,0⟩,⟨2,0,0x9149addc4838e083ceaf4f0b8f1e740,0⟩,⟨2,2,0x1f8615c3fa3f6f2060e00ab428509f0,0⟩,⟨2,4,0,0x20d6f62c4380bc2f188a3c856a71410⟩,⟨2,6,0x4203b83fe461ae54d860616cea6f00,0⟩,⟨4,0,0x20264184053efd7c32a73d6b1dc0,0⟩,⟨4,2,0,0xa91a9bc641ad257a0137b08217a310⟩,⟨4,4,0x28aa6ecb0b7769008c884dea71b9e8,0⟩,⟨6,0,0,0x53dff9e1bc35c34937e398747ffa40⟩,⟨6,2,0x997267362eed3585349f203404710,0⟩,⟨8,0,0x5b9f8feab903669bca13e08be8b00,0⟩]),
 (sj11_2_6,[⟨1,0,0,0x62ef50aacf934094a7eaee219276f80⟩,⟨1,2,0xaad6328b1b097918142d9ae7a81550,0⟩,⟨1,4,0x20f1c492f1d57de1a2d30a947749a80,0⟩,⟨1,6,0,0xdbe656c12452890d9cd05e85a077c0⟩,⟨1,8,0x18a4c9499116a590a9e84891241f00,0⟩,⟨3,0,0,0x62d6c6c7f5ccd14860c3c99de329740⟩,⟨3,2,0x73e430900c9e09fad4acc4ec9c31490,0⟩,⟨3,4,0,0x1b4933fe7cb2f00357a49b9b5630080⟩,⟨3,6,0x1552600dd691f91f1342f80c0a5c40,0⟩,⟨5,0,0x143bf2dc9ad8f464c582ab2243df8c0,0⟩,⟨5,2,0,0xe4ff1df27a3e2959c7fbe63b365b10⟩,⟨5,4,0x22719488639ebd6523477a4be27a00,0⟩,⟨7,0,0,0x103b5dd8022b9c9aea872d2ebc1dc0⟩,⟨7,2,0x76d5c93e5fdea5acb399043779130,0⟩,⟨9,0,0,0x10ce68775cab8c87e92120debb440⟩]),
 (sj11_2_7,[⟨0,0,0x34c00a1efdb4cba847ee720afc3f120,0⟩,⟨0,2,0x83179cb803df670e50535c6e18a0888,0⟩,⟨0,4,0,0x6a0fbf47d8be98c8b74e4183f82b634⟩,⟨0,6,0x18edff37f2dda404e066391a2f94ab6,0⟩,⟨0,8,0,0x1d67164229144ff6defb743c288a88⟩,⟨2,0,0,0x27abfe9ec3de0c7baa865a4db720fc0⟩,⟨2,2,0,0x13399f59bf454077c6d6f0c37ebc4c0⟩,⟨2,4,0x190ee16af0be648d1e00df0c1b67664,0⟩,⟨2,6,0,0x5f35d932d01b1e93520b128e9596dc⟩,⟨2,8,0x5f6532cb21d51983cf2b916f59b28,0⟩,⟨4,0,0,0x6346ea33fc86285b233f1fdccf9b100⟩,⟨4,2,0x1b59ae4ca92d49c18100ce46b4d8d50,0⟩,⟨4,4,0,0x1d9409652b02da12704b57cd2e056c⟩,⟨4,6,0x2f4bc200ce6d9471633e2e5865026,0⟩,⟨6,0,0x1735eaf79795a014f58bc8252108740,0⟩,⟨6,2,0,0x49bd9b3a092e2cf69f705f57771680⟩,⟨6,4,0,0x90995f653be1d77957d82af8f0c4⟩,⟨8,0,0,0x91a5791a5fdc02f5dd5c8324eba20⟩,⟨8,2,0x323ae27d19b15f8c39950c5f9b568,0⟩,⟨10,0,0,0xffd9f4834223109bfd487ee9fd80⟩]),
 (sj11_2_8,[⟨1,0,0,0x19e2bd9246b08f296e879808fa9f840⟩,⟨1,2,0x3c2f43d9fc0bd68dc8985d12be638a0,0⟩,⟨1,4,0,0x2245259c68129c9b13587f5a52375ec⟩,⟨1,6,0x7a0f4063fb7a5f9fa5b9c19209514c,0⟩,⟨1,8,0,0xa019401190579b7c6be4ed63b7b60⟩,⟨3,0,0x415401860d78a3c9281428369bb8dc0,0⟩,⟨3,2,0,0x3cf447d957e5bd71b3b6639c2e69720⟩,⟨3,4,0x15ecc043d9eac0acbf966b6cfdd3424,0⟩,⟨3,6,0,0x2751ef262a56f4933a5b06b928d158⟩,⟨5,0,0,0x1776f78d02d04616650927a82946640⟩,⟨5,2,0,0x183824cfb120499513cdd6b6559ce0⟩,⟨5,4,0xa48e2ba99108cb8ec83f14c38007c,0⟩,⟨5,6,0x14dffbe0985de70960c0dc361370c,0⟩,⟨7,0,0x2d5f60bc07c0321004724fc2bc73c0,0⟩,⟨7,2,0x1954e2b0c96dce21396d1b413feea0,0⟩,⟨7,4,0,0x4a8614152707029c3c17bb4708eb4⟩,⟨9,0,0,0xed3badef38472fbebb295d91da80⟩,⟨9,2,0,0x120a4fbecb6b2eb73833964e38b40⟩,⟨11,0,0,0x1d6cc526eff00ac2b1e9f4fc880⟩]),
 (sj11_2_9,[⟨0,0,0,0x13f0568787ebc64cf74b9fbb0a442c⟩,⟨0,2,0,0x1884bf7d502a86cbf041c5d9093b0f4⟩,⟨0,4,0x11972e3c14aec09a0b6e6e0384c7124,0⟩,⟨0,6,0,0x3f44f8b754091b1c9fa62492baaf84⟩,⟨0,8,0x3e99a938defbfc8a9e8348f2790b8,0⟩,⟨0,10,0x25a91c4878febf9740e3ecf96ce0,0⟩,⟨2,0,0,0x2a935a294f1ac08fac2d449cd440c38⟩,⟨2,2,0x1d4862808e55f40b0e5b279ef7d6198,0⟩,⟨2,4,0,0x6e44bcee1cc31645415adf8ebe2d94⟩,⟨2,6,0,0x1b00ba7f5b147ebe9a79c7d413a78⟩,⟨2,8,0x245d0466cd94db484c25313685788,0⟩,⟨4,0,0x44d78412b369e3a7d232499060a9b5c,0⟩,⟨4,2,0,0x25b65e58ed617245b84bba65cfa6ea8⟩,⟨4,4,0x8ec0939c3dc807bfecb4d0711b50ac,0⟩,⟨4,6,0,0xcd6561079140b294076e9511f7904⟩,⟨6,0,0,0x582216053831ee95fab44d3a277dd0⟩,⟨6,2,0x130d3afac228f53fdd222e4c783d90,0⟩,⟨6,4,0,0x4c49c9150c99df1631b57c94cd4ec⟩,⟨8,0,0,0x1b046a8c491fcf67d7b54b74686ff4⟩,⟨8,2,0xe3ab65906e2a5d4d7a98fcf42fc3c,0⟩,⟨8,4,0,0x95b7def1458a87f39adc867a7f50⟩,⟨10,0,0x1e56de0ae1caf4c193ba1154c3208,0⟩,⟨10,2,0,0xf508e73cae11e7697a692674bbc8⟩,⟨12,0,0xfbfd51c15656b7122e370f370c4,0⟩]),
 (sj11_2_10,[⟨1,0,0x4eee203756ee3b0a0d7d897126cae8,0⟩,⟨1,2,0,0x1f5309f915cf8ee1ffe62f7a53ab78⟩,⟨1,4,0,0xdd67d263ef11a4738b2b92a266c4⟩,⟨1,6,0,0xf865f6a7667b6c41716846ea5204⟩,⟨1,8,0x2011f6e5bfcadbc6653c4686e1500,0⟩,⟨1,10,0,0x5ccc4a71de893bb15283b8afa320⟩,⟨3,0,0,0x1464d75d06df4ab1db4b2b0269288d0⟩,⟨3,2,0x5e47db5691bc580531512a6efe9788,0⟩,⟨3,4,0x2691e993af94b1ed68c6a7acdeffcc,0⟩,⟨3,6,0,0x16413d05615f3fc7c9a9be5863d3b8⟩,⟨3,8,0x2c5753e01f9a6433e6f6a926e06e0,0⟩,⟨5,0,0x14ff9e0a74e34bb0dc76f65a778ca78,0⟩,⟨5,2,0,0xc63ed7bca0d04071543084e18159e0⟩,⟨5,4,0x2bb59524b9a443ef6c1e9cedd02034,0⟩,⟨5,6,0,0x330b033cba74d42300bf8cb87f9c4⟩,⟨7,0,0,0xd4dce1e41784969735ad87b361ce0⟩,⟨7,2,0xa2a14c45e95f426553d2082f84c60,0⟩,⟨7,4,0,0x27581236542d7fcfe8d3d968b993c⟩,⟨9,0,0,0x7235f6d2d5a7fc2190afebe29c7a8⟩,⟨9,2,0x2123f0e3efcf28cd973c4c713ce18,0⟩,⟨11,0,0x7e3d0dc683cdedc687b0db7646b0,0⟩,⟨11,2,0,0x23473cc7ea830c9e2cc127248ca8⟩,⟨13,0,0xf3d61113561ea6a4c304e29148,0⟩]),
 (sj11_2_11,[⟨0,0,0,0x1096baeb10bf328448c6e26dc2630a⟩,⟨0,2,0x216c45d7f73884ac844f58d295e684,0⟩,⟨0,4,0,0x1a31aa0b7bb36cf4a3bb51b111d7ef⟩,⟨0,6,0x8fb7e2afc9ab4b7f2cc9c924ad990,0⟩,⟨0,8,0,0x1405af6ace54f6c3301ec3b17be98⟩,⟨0,10,0,0xca17bf1467336ebc49b8cbbb28⟩,⟨0,12,0x2eecdfb852341577d1730234f90,0⟩,⟨2,0,0x4aab1bc1c009db633ed7997cc6579a,0⟩,⟨2,2,0,0xe01b09a8636e10549db458baf5fa8⟩,⟨2,4,0x13891006fb6da4da378a911cda974,0⟩,⟨2,6,0,0x5144decc4f2b702c6783c29e3a38a⟩,⟨2,8,0x1d4e971739dac4a6378231e717160,0⟩,⟨2,10,0,0x2ad9b0622a2ad1b7227ae02c01d8⟩,⟨4,0,0,0x67d7de06680263362645ab5dabd0aa⟩,⟨4,2,0xa17fa59489becabdec052cfac0d38,0⟩,⟨4,4,0x171fa9adc1c27503bdfc33c30ffa26,0⟩,⟨4,6,0,0x69587553a32b9ca5c60e9512f906c⟩,⟨4,8,0x6811b8524c896563893e0f78dcf8,0⟩,⟨6,0,0x34a1b985f5e992d04a62590178a6ea,0⟩,⟨6,2,0,0x2392efb8cbb744db0d2fb5c25c1be0⟩,⟨6,4,0x5fbc5314ffd50206a8925442be554,0⟩,⟨6,6,0,0x6e4e731e63d18834416789f089a⟩,⟨8,0,0,0xd17c8b4cf8b4268f06152f4706ae⟩,⟨8,2,0x22d557c52da9de9ca430bc4d27e24,0⟩,⟨8,4,0,0x82a2276d181f28aef88e3bf990ff⟩,⟨10,0,0,0x8f53eaf548e5c1506f139fc0a902⟩,⟨10,2,0x1755a890ec7b05704004f62b89a8,0⟩,⟨12,0,0x78db8e22427e46b7c8c35c94562,0⟩,⟨14,0,0,0x40d4ca8e60a30f5882b0ca6082⟩]),
 (sj11_2_12,[⟨0,0,0x9a6cd4b948c7477b1f42cd387f8000,0⟩,⟨0,2,0x4218f3524672b4f458e7674e82000,0⟩,⟨2,0,0,0x4acaa8531a34e329f02d451680000⟩]),
 (sj11_2_13,[⟨1,0,0x2686535bbb615a06eb49a93c9060000,0⟩,⟨1,2,0,0x80244dd4f7c710cbe25b32c3dbc000⟩,⟨3,0,0x53348366b559ce3955a91cc9b0000,0⟩]),
 (sj11_2_14,[⟨0,0,0x54624e0cb84b7a47c8e6784e7d63800,0⟩,⟨0,2,0x29a1c5ca6f905d029515cb16f19c600,0⟩,⟨0,4,0,0x101a9ef989e80c485353bbc7e858800⟩,⟨2,0,0,0x6c498a77956f02d51b4e12f4b708800⟩,⟨2,2,0xe2376ff937f64ba405db5899d0ea00,0⟩,⟨4,0,0x573b46772e3e069bff90c636a91000,0⟩]),
 (sj11_2_15,[⟨1,0,0,0x195cbb51008f3e79718f72d667b7c000⟩,⟨1,2,0x789c0329a54004a02e2d6c8f5f5b400,0⟩,⟨1,4,0x2d8a138163deca8fc2153923a2700,0⟩,⟨3,0,0x27ada9826c2226d6d076fc0f2c72000,0⟩,⟨3,2,0,0xda69c248959cf369d4d763a7604800⟩,⟨5,0,0,0x83cc536aea05b18f2e7f396028000⟩]),
 (sj11_2_16,[⟨0,0,0,0x15eddd4517a04c268ad61ee7b3afdb00⟩,⟨0,2,0xdf20b55096e51a7666ca5d326808dc0,0⟩,⟨0,4,0,0xf5935bdd15115a60633632722c7540⟩,⟨0,6,0,0x509e7431d9214548a587e6fe616200⟩,⟨2,0,0,0xa199a41fa5c4b3638325a95dbba9a00⟩,⟨2,2,0,0x16b039b3789f6aa8d53966eeb349680⟩,⟨2,4,0xc9a66ddd0b433614e8317203b1ea40,0⟩,⟨4,0,0x5a9c6da15c25d984a1e6eb894bef500,0⟩,⟨4,2,0,0xb179ef37c275ee6c05f72cc4116b40⟩,⟨6,0,0,0x5431a2747a11edf8a1d6e033f58000⟩]),
 (sj11_2_17,[⟨1,0,0,0x11affeed5dfdfff1ffd5e38e09456e00⟩,⟨1,2,0x9b8770e2af56be07ce8b204c744e280,0⟩,⟨1,4,0,0x2be9ba6a059bbb8d54684d0a1f21000⟩,⟨1,6,0x68d6bf1285bb7253dbeeaa9cb4ad40,0⟩,⟨3,0,0x10f3ac4b8143487691c94e724d827000,0⟩,⟨3,2,0,0x43e1a8f4b68b7cd0b94845bebdfe900⟩,⟨3,4,0,0x34b0fe43ba65b1c97ffc9c6cab9600⟩,⟨5,0,0,0x15d51c79ac0ba2afa23f9a25f1ba600⟩,⟨5,2,0x7af46f115b42f20ae5a61168fc8280,0⟩,⟨7,0,0,0xaa4dfd34a32dc617675f580f83c00⟩]),
 (sj11_2_18,[⟨0,0,0,0x22d03d2a91e89a62d04a91a69d16a80⟩,⟨0,2,0,0x503e2fd81032191d28cadb551efa80⟩,⟨0,4,0x109257c8a1b2c84de4210621c7e8910,0⟩,⟨0,6,0,0x3835963b2883b4b23f4ddc4cfa3e10⟩,⟨2,0,0x6738a059db9c299eda1f22d65fc1c00,0⟩,⟨2,2,0,0x498dda4bee7feb090d4c2f11ef89800⟩,⟨2,4,0xb28999afd09ed031733b5cfdc07e0,0⟩,⟨2,6,0x2b64e8b8216c9d77a5a4942c9479d0,0⟩,⟨4,0,0x748884d8f4516cde2d534bda43df800,0⟩,⟨4,2,0,0x71b4d2f2cedda9177fa933827c6d80⟩,⟨4,4,0,0x335ca8b6064035ce8926d017e9fcf0⟩,⟨6,0,0,0x1f7e77a6986a06a59bb34ff2d12a200⟩,⟨6,2,0x2ff355d433df18f5c3c9858407a400,0⟩,⟨8,0,0x1ae41ab3e5958b7027ac4820e43880,0⟩]),
 (sj11_2_19,[⟨1,0,0x3596c8cf91274c1483e1d508ad3ee00,0⟩,⟨1,2,0,0x35b8b99b88dd43dc6159bd56e9e6b40⟩,⟨1,4,0x153026f0edce7ee5d2e2a9bc58bbd60,0⟩,⟨1,6,0,0x27319727fb0a5fd77a35347be91f40⟩,⟨3,0,0xe66ed059b5006250746679666c2700,0⟩,⟨3,2,0,0x1d4055e5193909a190df8fa45ed54c0⟩,⟨3,4,0x381af2e8b9ea4d1248cf36e0c8ec40,0⟩,⟨5,0,0xe00f03513a9c8ade49fecd22536b00,0⟩,⟨5,2,0x5e02f7907a72d4ee6c702cf0619740,0⟩,⟨5,4,0,0x25a816302b9139b193d45d54c62a0⟩,⟨7,0,0,0x8664c52e410752ab2fb1fb77f32300⟩,⟨7,2,0,0x71ad15c1ad6794a7602af865b9f40⟩,⟨9,0,0xc0dba57d40e8a135b72e5df8b2300,0⟩]),
 (sj11_2_20,[⟨0,0,0x23a0778b181906b80686242dc146c00,0⟩,⟨0,2,0,0x17fedf22ab2298dac4c5720e16860b0⟩,⟨0,4,0x6ba84787c16129f9f7b9d48765bfd0,0⟩,⟨0,6,0,0x17e575459cff3675fc6dc78ddd98f0⟩,⟨0,8,0x2c0b9663ce68eb9601797ec80ad00,0⟩,⟨2,0,0,0x20abfa46ec47f9e5a952aebb11b2cc0⟩,⟨2,2,0xf356bd3eaf31213aafc2f69ec39b40,0⟩,⟨2,4,0x1248c01dba04c19f794b4c4ce767a0,0⟩,⟨2,6,0,0x88c4fb686b93a524fc2161fbd3ed0⟩,⟨4,0,0x8a6a16329e3deb100c1beb0aaba300,0⟩,⟨4,2,0,0x855b3ea9f309e1d956991accdf8ce0⟩,⟨4,4,0xb4627f4b743d743ee74d32a1c8f90,0⟩,⟨6,0,0,0xd73cddc1052783beab3ba341df080⟩,⟨6,2,0x1e64daa95fba86f08023caf13910c0,0⟩,⟨8,0,0,0xc70678f652b175bd9c51b14869100⟩,⟨8,2,0,0x2bc995ae5752c80bb64fbe8469e70⟩,⟨10,0,0x186ebf0627c26e60533e1e07a9f40,0⟩]),
 (sj11_2_21,[⟨1,0,0,0x101a93402946e379a181c1663fb0000⟩]),
 (sj11_2_22,[⟨0,0,0x4f7d5c5584c7ae554a7ab70dd9a0000,0⟩,⟨0,2,0,0x8bfd9988286a412be29b9ce3ff8000⟩,⟨2,0,0,0x1f803898705876a0cfcffe8714f0000⟩]),
 (sj11_2_23,[⟨1,0,0x1302533a48df4fe74a2e93a34c7e2000,0⟩,⟨1,2,0,0x474b79d8667585fbde1f2f522c40800⟩,⟨3,0,0,0x130f5dfd6369489c6a49a65a3460000⟩]),
 (sj11_2_24,[⟨0,0,0,0x252e488b619f5cc1758917bbeb90800⟩,⟨0,2,0,0x6413c1cbb7617627de5dc7b0c507e00⟩,⟨0,4,0x19f31ad7e2f9c256d9b3cfa446c6800,0⟩,⟨2,0,0xc0c53674903b69e62e3d3547c536800,0⟩,⟨2,2,0,0x2929088b53aebcd0aaf332918c97a00⟩,⟨4,0,0,0x80e79d6e7884f196e22fd21e930000⟩]),
 (sj11_2_25,[⟨1,0,0,0x365515dc70de68d5db7dedb612f0000⟩,⟨1,2,0x2ff134c621656ab26a41cc3ba215800,0⟩,⟨1,4,0,0x8d51380762dfcb34d96d5e4b732600⟩,⟨3,0,0,0x6e5c272b9e0f6b45985c5a9f7a0000⟩,⟨3,2,0x33160766f0fda03a66c4043af10000,0⟩,⟨5,0,0,0x15f3f8b01e3ff11f28c4c060a30000⟩]),
 (sj11_2_26,[⟨0,0,0x6eca78c57c2661bf297cd11400f6000,0⟩,⟨0,2,0,0x2ea4b27a24ba8b667fe80d9bc45c600⟩,⟨0,4,0x4c5b91042579d03ca65f97e0bb5380,0⟩,⟨2,0,0,0x90f1f239838d6461bdaf5acfedbe000⟩,⟨2,2,0x3e132ae81b41d924534800a4b882e00,0⟩,⟨2,4,0,0x6735a38ea500180cd924414fd8b580⟩,⟨4,0,0,0x53478287b40dcc9a261a507520000⟩,⟨4,2,0,0x1f5a6fe6fe1f5c4c79c7ee0120000⟩,⟨6,0,0xb5ff542fb51fb7eab21f55880000,0⟩]),
 (sj11_2_27,[⟨0,0,0,0x1d8faadc9501ba2482cd6ed900000⟩]),
 (sj11_2_28,[⟨1,0,0x589ee7c2bb092d68c253547080000,0⟩]),
 (sj11_2_29,[⟨0,0,0x65fbd93e20512f854d0ad79280000,0⟩,⟨0,2,0,0x2bd9a49fff5fc95bbf34245480000⟩,⟨2,0,0x3906c9c77d1a8d8413ead599c0000,0⟩])]

def idc2 : Cert := build 11 2 2 3 1 4 (coeff2_0)
def offset2 : Grid := ⟨275,3,[0,0,1]⟩

end JSP773.Sm
end

/- SmallCheck002 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def ib2 : Bundle := ⟨⟨4,3,11,2,2,3,1,4,13,12,11,10,false,false,11,-10⟩,idc2,offset2,5,1,0,16,[]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules2 : basic ib2=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope2 : intervalTest ib2=true ∧ rootTest ib2=true := by decide +kernel

theorem ready2 : Ready ib2.head ib2.cert := interval_ready rules2 slope2.1 (.inl slope2.2)

end JSP773.Sm
end

/- LocalConditions002 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def listM2 : List Part :=
  (blocksG idc2 (gridSideF idc2 4) (gridSideG idc2 3)).filter fun d =>
    decide (d.1.1 ≤ 0 ∧ d.2.1.1 ≤ 0)
def markM2 := submark offset2 idc2 (gridSideF idc2 4) (gridSideG idc2 3) 5
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark2p0 : ((listM2.drop 0).take 90).all markM2 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark2p1 : (listM2.drop 90).all markM2 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark2 : sampleMarks offset2 idc2 4 3 5 = true := by
  change (listM2.drop 0).all markM2 = true
  rw [← List.take_append_drop 90 (listM2.drop 0), List.all_append, trialMark2p0, Bool.true_and, List.drop_drop]
  change (listM2.drop 90).all markM2 = true
  exact trialMark2p1

end JSP773.Sm
end

/- SmallData003 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def coeff3_0 : List (Jet × List Row) := [
 (sj11_3_0,[⟨1,0,0,0x52dd662414853b61899727000⟩,⟨1,2,0x7c3711560372f2e5bb6bc000,0⟩,⟨3,0,0xbe8894fbefbe30b0377f3000,0⟩]),
 (sj11_3_1,[⟨0,0,0,0x3089e44949476c99768a3d0700⟩,⟨0,2,0x28a9410e580ba87a7da57c4000,0⟩,⟨0,4,0,0x3827403b8422af800bc739c00⟩,⟨2,0,0,0x11fb6774a3d90bf60e3883a00⟩,⟨2,2,0x43e45aa5fc2d17497515e000,0⟩,⟨4,0,0x2b9ee4119685717ac6544100,0⟩]),
 (sj11_3_2,[⟨1,0,0,0xf6d4fb25be9f889949ecf50300⟩,⟨1,2,0,0x8e4869c280e456fce968e6e00⟩,⟨1,4,0xbcf98367b4b45e1372dec5000,0⟩,⟨3,0,0x38b4e80a7a9554c35f8432ba00,0⟩,⟨3,2,0,0x3f81c72d176ec6711720ad200⟩,⟨5,0,0,0x2b24802893021558d29d78700⟩]),
 (sj11_3_3,[⟨0,0,0,0x1b4fecfb1797c87f76fc88e8940⟩,⟨0,2,0x242839b2812fd4e43d991820600,0⟩,⟨0,4,0,0xca7e72c2026f2a3bb35b1b3200⟩,⟨0,6,0x152161b6dfbe6fd277457d00c0,0⟩,⟨2,0,0x113199ace06292d60b331aa8d80,0⟩,⟨2,2,0,0x8536d15873fbfce29a6f603900⟩,⟨2,4,0xe05417e20db2474bc5caea000,0⟩,⟨4,0,0,0x1e143283aecdf661bec5180940⟩,⟨4,2,0x77bef782c47e7b16e4e57e700,0⟩,⟨6,0,0x813ea80fa65effdb80592500,0⟩]),
 (sj11_3_4,[⟨1,0,0x2cd47424413c4f3d62e2717710,0⟩,⟨1,2,0x8554347057d6d39fad4db67f00,0⟩,⟨1,4,0,0x2f39e02a9182ce616b06a0fa20⟩,⟨1,6,0x3de4bc2e9958566f2b6080260,0⟩,⟨3,0,0xf058c467e53f7f5a3db24db0d0,0⟩,⟨3,2,0,0x328cf50e5c9220437e2d5b3680⟩,⟨3,4,0x57275cc0b3cf598b40810220,0⟩,⟨5,0,0,0x329f5d4e5ee5bfef8c7dd44ed0⟩,⟨5,2,0x5514aadc815157e4e20e99180,0⟩,⟨7,0,0x25ecf404f6cfb155b904156f0,0⟩]),
 (sj11_3_5,[⟨0,0,0x23b9bdcfd9ebf527877ad324ea4,0⟩,⟨0,2,0,0x1477c442d7ce8f9ef0fe0dffed8⟩,⟨0,4,0,0x31dee70aea721f1496981a0a5c⟩,⟨0,6,0x2c6220171c039e8ec2badecba4,0⟩,⟨0,8,0,0x5436058c1ff981a25fedebe8c⟩,⟨2,0,0x415764f82c46de8c33522a85f0,0⟩,⟨2,2,0,0xd15bf78628b9029547b6cf2e18⟩,⟨2,4,0x57ca87ad622675adc44ec8dcc8,0⟩,⟨2,6,0,0xa16a152bd6f6d7644db095664⟩,⟨4,0,0,0x6c3b54d34b9ed3cd11237fcfa8⟩,⟨4,2,0x35acb8f3e62015c6b2e01782b8,0⟩,⟨4,4,0,0x61df60ec8a7fb4696be2912ac⟩,⟨6,0,0xbb3c405a5e65f5793c2cff2f0,0⟩,⟨6,2,0,0x3684aa56a19f52428f729d9c8⟩,⟨8,0,0,0x11ceb397c4df016e4a47c7dc⟩]),
 (sj11_3_6,[⟨1,0,0x19ca47b6577a265178615195038,0⟩,⟨1,2,0,0x686c6c91213375f57cbdf825fc⟩,⟨1,4,0,0x232340e8c0e3a85bd13c43da70⟩,⟨1,6,0x100abfaa30ff9aa5d5fd1e6154,0⟩,⟨1,8,0,0x19f68d8292c46b6479242b128⟩,⟨3,0,0,0x650ed10ecce0ddee42dd2426a0⟩,⟨3,2,0,0x6426bf7e96bc00a44af6a31e0c⟩,⟨3,4,0x32136ffee08363af19d1435d10,0⟩,⟨3,6,0,0x517e295fda58a4c3a323174b4⟩,⟨5,0,0,0x5ca04de6374da7a6efab1b7170⟩,⟨5,2,0x221278ce014111d360fbf08b0c,0⟩,⟨5,4,0,0x3839eec6333464bd64dc55ca0⟩,⟨7,0,0x1323d19597f2b1b15010dba5e0,0⟩,⟨7,2,0,0x29757311e5b74d3ba95d3c304⟩,⟨9,0,0,0xde35917c8c1efef773109e08⟩]),
 (sj11_3_7,[⟨0,0,0,0xe8066939df24eeee56d562b494⟩,⟨0,2,0x17dc6ff3c56f9b738eb0610219,0⟩,⟨0,4,0x49f303dc5892471a2eb5b904ca,0⟩,⟨0,6,0,0x1b05f0f42ef32d665a3e8c6097⟩,⟨0,8,0x2a78e15c9cf5d18e60a06e8d8,0⟩,⟨2,0,0x8976c2e7fdd88adec5193ca278,0⟩,⟨2,2,0x59c39f4df8905d419f8b603dd4,0⟩,⟨2,4,0,0x38ef9233cf5ed77997e856b3da⟩,⟨2,6,0x64fb47401e6896f61982a9046,0⟩,⟨4,0,0,0x3e37a3ccee46d65462d2a27db8⟩,⟨4,2,0,0x3d487e7c7550ee5b674d385f2⟩,⟨4,4,0x8796925fcb54c04ead82f5736,0⟩,⟨4,6,0,0xc0fdeea830269003d20abaaf⟩,⟨6,0,0x75786e37a6c7f3b7e35b1f960,0⟩,⟨6,2,0x119f6411cb83c0af3e4b2cc04,0⟩,⟨6,4,0,0x9a80cb58b12f1188f42111a6⟩,⟨8,0,0x10859b8ffb72bc49e74b12d6c,0⟩,⟨8,2,0,0xa0888929e054bcc693671ff⟩,⟨10,0,0,0x27100a0403b0f892dfcae6f8⟩]),
 (sj11_3_8,[⟨1,0,0,0xe44c253b9970dbcc7bae5a46f0⟩,⟨1,2,0x72dbb31a0a577c5da76819b848,0⟩,⟨1,4,0,0x20d83f157ca5134d013ef70f80⟩,⟨1,6,0x68d5fde529e7fdcc35d32b658,0⟩,⟨1,8,0,0x7b3089f84bede81aef7d1270⟩,⟨3,0,0x3880669c3033a7265f4bfd6b68,0⟩,⟨3,2,0x295e25c2d22a9e0dcc93491370,0⟩,⟨3,4,0,0x1555f731d393b7f3511a0b0748⟩,⟨3,6,0x20e6b0320ea2e78a74e0fa4c8,0⟩,⟨5,0,0,0x21f08458a29898facf1fee18d0⟩,⟨5,2,0,0x1a94b29a8522c585790b34760⟩,⟨5,4,0xeff7fb2e3ad6563b1dcc3490,0⟩,⟨7,0,0x1774c1eed44c5ce40db20e3360,0⟩,⟨7,2,0,0x26c108ab72bc7335e72e11e30⟩,⟨7,4,0x15f930526015af19249138,0⟩,⟨9,0,0,0x36e41a2e1f30d0f0eb0ae9b40⟩,⟨9,2,0x40ac59a0683076bd134e93d8,0⟩,⟨11,0,0x212f0e177ec843bc06383c38,0⟩]),
 (sj11_3_9,[⟨0,0,0x20739d16b1bc5d9d2895ab12bb,0⟩,⟨0,2,0x1cbbecefa22ab3bbff1c66099b,0⟩,⟨0,4,0,0x21575bd59ed3acc7f0b995133a⟩,⟨0,6,0xb9223d91d0696d6a8940e2f8a,0⟩,⟨0,8,0,0x1c341026b01052adfd0b83dc4⟩,⟨0,10,0x18a5c5f7d81d93254290eb80,0⟩,⟨2,0,0,0x8120fc0b9a6b644778104d44ba⟩,⟨2,2,0x5669ef33bbdb15e817a4a382d2,0⟩,⟨2,4,0,0x1efdad5c4fb17dc95ccc1a22e6⟩,⟨2,6,0x5f09ff495bca743e619f7efb0,0⟩,⟨2,8,0,0x75f71e7a0bf4ba2bc25ee5e8⟩,⟨4,0,0x23dbcec9c779ae075c85c05225,0⟩,⟨4,2,0,0x5db5d0af72b13320bdf275d2e⟩,⟨4,4,0x1df8dd526d4ca9ae43a2dc44a,0⟩,⟨4,6,0,0x266eb8405c0a369f12d436fa⟩,⟨6,0,0,0x139770a92cd3193c6891f4f9cc⟩,⟨6,2,0,0x21d6f66dcc1764fa9ce1b6970⟩,⟨6,4,0x48f8678e34ee699e923f8696,0⟩,⟨8,0,0x891f27ad52a795bb74f54a1d5,0⟩,⟨8,2,0,0x5f8163522f53b43a39a0bfe5⟩,⟨10,0,0,0x13f4c4489d59b7de55352b79a⟩,⟨10,2,0xbf60b2b86fc88519c1ec616,0⟩,⟨12,0,0xec8a238502a1e6856a2af6b,0⟩]),
 (sj11_3_10,[⟨1,0,0x153f9bac0a81f4d992e8ea0708,0⟩,⟨1,2,0x205582adb1c396e32b6099510,0⟩,⟨1,4,0,0xc70cfd2e9ec3d09f37aa3b328⟩,⟨1,6,0x58d66c5d64f9d59132c78b2b0,0⟩,⟨1,8,0,0xf6b2a198d28d6c3c6a1bde78⟩,⟨1,10,0x102f3c182aaf2b250bab5d10,0⟩,⟨3,0,0,0x2c697340623885f0da96918da8⟩,⟨3,2,0x21f9379b12539e3f793e88574c,0⟩,⟨3,4,0,0xa4b25fd93a3980042607a1db0⟩,⟨3,6,0x12f92c01244faba08d2422f54,0⟩,⟨3,8,0,0xc96f32590cc4f02d19e6970⟩,⟨5,0,0xe9ac9516d518e8b1100dba690,0⟩,⟨5,2,0,0x5a19cb266d493030dfe0459a4⟩,⟨5,4,0x1ac47a1c0405044511e6a34c8,0⟩,⟨5,6,0,0x24f956e24decfbfae0666324⟩,⟨7,0,0,0x544d98b49590dd933857d7510⟩,⟨7,2,0x3aad872f489ef2858aea8624,0⟩,⟨7,4,0x330e4d7c0a7795288751310,0⟩,⟨9,0,0x105b4ed9d1792313d5a42b2e8,0⟩,⟨9,2,0,0x7bc0b9c42f6244cee2290dc⟩,⟨11,0,0,0x1fa8ba9ce04a55a8a4eb56c8⟩,⟨13,0,0x1ca8fd480cf309731b67900,0⟩]),
 (sj11_3_11,[⟨0,0,0,0x1a9dcfbff728bcfaf4a2376c3⟩,⟨0,2,0,0x2f553fac83a9af8992d16c436⟩,⟨0,4,0x195984b4b53aec9f59ab8f4f0,0⟩,⟨0,6,0x5016257b350e6397d78e42d2,0⟩,⟨0,8,0,0x54f67581603b9b0214a5fbb6⟩,⟨0,10,0x122df2fef9cd4f5a3d0ee874,0⟩,⟨0,12,0,0x1436400b668b1fceae8a498⟩,⟨2,0,0x829dd0c6b55ba67ecd766be8a,0⟩,⟨2,2,0x1ad01df882082576905222868,0⟩,⟨2,4,0,0x3dca47747f7621c38aa44f55c⟩,⟨2,6,0x18f4e8864ce5e7b619e7b178f,0⟩,⟨2,8,0,0x4339f94acf61c4075cdf987c⟩,⟨2,10,0x401430af9c5b367bd774c9c,0⟩,⟨4,0,0,0xac929e8451b4e12108f20cb25⟩,⟨4,2,0x4689fcec3c414ea056807f0a4,0⟩,⟨4,4,0,0x1233aa36023d8b7a7eeb37920⟩,⟨4,6,0x2d2154cf5e7e83c682d3034c,0⟩,⟨4,8,0,0x19541f9ad7009d1ab22b06e⟩,⟨6,0,0x44a7852f718e26ab6ecc85dec,0⟩,⟨6,2,0,0xceb37ee251c62ffe4b9fca80⟩,⟨6,4,0x1d7b63c71d317af4e8b9e94,0⟩,⟨6,6,0,0x2afba70e2562469c2de9fed⟩,⟨8,0,0,0xe75bee3214d81aa8ed652add⟩,⟨8,2,0x36e5cb8bed2faefe62979c82,0⟩,⟨8,4,0x1e9d71c649af74dbe7429f8,0⟩,⟨10,0,0x6cbdb22035691737271186a,0⟩,⟨10,2,0,0x46e3f72df92a46a5a8c76d8⟩,⟨12,0,0xdc79a73b92cb83ca8b37e5,0⟩]),
 (sj11_3_12,[⟨0,0,0,0x1beec5784c6111ab524d6d5800⟩,⟨0,2,0xd9a1e2e67391d2f34c5799000,0⟩,⟨2,0,0,0x9c546b2e3af8a6363d8e4800⟩]),
 (sj11_3_13,[⟨1,0,0,0xe0b4113747d674430fa715e000⟩,⟨1,2,0,0xd677e85121c2290a0ac1f1000⟩,⟨3,0,0x20edda8a53d39eda22bd5a3000,0⟩]),
 (sj11_3_14,[⟨0,0,0,0x262535dfb31de21da74f0875600⟩,⟨0,2,0x247913d4a8c3a76446ba4334800,0⟩,⟨0,4,0,0x5659ab8784ea64188c96772700⟩,⟨2,0,0,0x162cefa81113bbe0e719568800⟩,⟨2,2,0,0x13051df620b964c124c6a0b400⟩,⟨4,0,0x632857a1982b5d2c0b4be7e00,0⟩]),
 (sj11_3_15,[⟨1,0,0,0x38617fed17f3f664c43a6873000⟩,⟨1,2,0xb0a007e53dc3f6ea2eb763c200,0⟩,⟨1,4,0,0x657c8d5de6a6efb48013cbb00⟩,⟨3,0,0x1712cba112200ef32229d598600,0⟩,⟨3,2,0,0xf8202fc00d21dae05307f6a00⟩,⟨5,0,0,0x1f9d32bb3a74b4c9a0f4890600⟩]),
 (sj11_3_16,[⟨0,0,0,0x1a82b7a2f27d2da5d5326a11d20⟩,⟨0,2,0x30596df29612af06c33556351e0,0⟩,⟨0,4,0,0x123bd5b4f870bd2db5f6f10ca40⟩,⟨0,6,0x2045462d408e1aa417c4f63cc0,0⟩,⟨2,0,0xfdc7f3378c1cdc1dac84731c60,0⟩,⟨2,2,0,0x11547d6f8ae0429b912f2450bc0⟩,⟨2,4,0x265be00187a9f4a12968cc4b40,0⟩,⟨4,0,0x467687c84f2a6790031da0c8a0,0⟩,⟨4,2,0x886c94cea8606d3683c5715e0,0⟩,⟨6,0,0,0x9434e429c8725053af84167e0⟩]),
 (sj11_3_17,[⟨1,0,0,0x205f47b4d578587e414282b8400⟩,⟨1,2,0x18199486fdb3fb5326122902100,0⟩,⟨1,4,0,0x52d9fb7c4c4668dc7fa400e3c0⟩,⟨1,6,0x5cd8d5969702b1e412e8cf780,0⟩,⟨3,0,0x24ec009bdb9a6953a7621b20e00,0⟩,⟨3,2,0,0xd189665308b2ca29a38ed48480⟩,⟨3,4,0x11d707a81360fcfad6164da3c0,0⟩,⟨5,0,0,0x799b119b56f00edd828633fe00⟩,⟨5,2,0xc8475c361f63a87193abe8f80,0⟩,⟨7,0,0x744acbac81b84d0bfff185400,0⟩]),
 (sj11_3_18,[⟨0,0,0x9379befa1df1355206ff0980d0,0⟩,⟨0,2,0,0xd8f25d17df7212477afb968758⟩,⟨0,4,0x47e5ba6ce5f015b0cfe7d244d0,0⟩,⟨0,6,0,0x74138b17e6dba3d862273fb80⟩,⟨2,0,0,0x1e24e374a0bee3f8b94c5c8f0a0⟩,⟨2,2,0xb745734a25344fb7a237e1f488,0⟩,⟨2,4,0,0x11c42b5ded5a21781c3fcfa8a0⟩,⟨4,0,0x12182051cd2371a703ce0bb2a00,0⟩,⟨4,2,0,0x38b594191c86f7f80b1d11a588⟩,⟨4,4,0x2b2ff44f44d04682771e6b9d0,0⟩,⟨6,0,0,0x450996fbd43e5c48e645eb4360⟩,⟨6,2,0x41340cbb94786842ea15dc058,0⟩,⟨8,0,0x49795d422b4f4244d3bb46930,0⟩]),
 (sj11_3_19,[⟨1,0,0x6e4e21406a7b24a276715eb710,0⟩,⟨1,2,0x282e8d05f52174183088c158d0,0⟩,⟨1,4,0,0x195676874dd3599a3964353ec0⟩,⟨1,6,0x2ca17d596070b5c6b0ad37f00,0⟩,⟨3,0,0,0xf36def8be5e58aa4391ec50680⟩,⟨3,2,0x2aa8275735b0af85bfecc23750,0⟩,⟨3,4,0,0x12ecf95966aebdc34efde8e40⟩,⟨5,0,0x6142994d7bb61627fa3770e820,0⟩,⟨5,2,0,0x870edf1b67ca53c1314eaf290⟩,⟨7,0,0,0x123d176c92fb75534d7fc05100⟩,⟨7,2,0x90cdc1dc84969e4491a0b670,0⟩,⟨9,0,0x11c1f9febc0eeae18752df850,0⟩]),
 (sj11_3_20,[⟨0,0,0,0x4f26d6e01cf5f71c58326dc0⟩,⟨0,2,0,0x8d28f1e462f780d5fedd268⟩,⟨0,4,0,0x4c9a6c2a4ebab7d7aace71fe0⟩,⟨0,6,0x1bfbe973d66f174b57cc64060,0⟩,⟨0,8,0,0x2ac600252aebac29e4984400⟩,⟨2,0,0x7760e3b9e1200d7863bd3f180,0⟩,⟨2,2,0xe801518eda81cc705b47c5718,0⟩,⟨2,4,0,0x36304051e2a3cd2721d49de00⟩,⟨2,6,0x2ff22a41f33a42986d26cae0,0⟩,⟨4,0,0,0x185cd40da36b3ab7a1606d8b80⟩,⟨4,2,0,0x19d85bef0cf5b12173e48c078⟩,⟨4,4,0x5738b7ba571c58c3bc3dede0,0⟩,⟨6,0,0xc748b03c448dcff9b3d538900,0⟩,⟨6,2,0,0x200f3dfa5932dedcd1136438⟩,⟨8,0,0,0x21d81220e178f4acbb43d98c0⟩,⟨10,0,0x1e6c1c8658e6cf17f1a11780,0⟩]),
 (sj11_3_21,[⟨0,0,0,0xd02a7ae6f55c1605442fe000⟩]),
 (sj11_3_22,[⟨1,0,0,0x6f1bcb3b89523669867e0f000⟩]),
 (sj11_3_23,[⟨1,0,0x21150cd33506e9010651b01000,0⟩]),
 (sj11_3_24,[⟨0,0,0x7655e61363ed73bb8c77872e00,0⟩,⟨0,2,0,0x212181699202fdc6495321b800⟩,⟨2,0,0,0x3ebb83efc7495e27483d14e00⟩]),
 (sj11_3_25,[⟨0,0,0,0x1f42918561af73c26828c659e00⟩,⟨0,2,0x912a55f5f91324317b5f6c2800,0⟩,⟨2,0,0x23029eb837ccf7432c25a17e00,0⟩]),
 (sj11_3_26,[⟨1,0,0x2a3eabfb8d0eabdfd1cf101a00,0⟩,⟨1,2,0,0x2c7d7745e6987732df2bfc800⟩,⟨3,0,0,0x3878f51b97ff430f5bd9a2a00⟩]),
 (sj11_3_27,[⟨1,0,0,0x20e8c6500c68f674ab04c866600⟩,⟨1,2,0x464ba0954355fa27769e16a000,0⟩,⟨3,0,0x2f13b55dc7e8e039bdf2c0b600,0⟩]),
 (sj11_3_28,[⟨0,0,0,0x67bb6c39d48ff865f4f184ed00⟩,⟨0,2,0x302102239fc537b754b4cf2480,0⟩,⟨0,4,0,0x69ca23681bfa3070e8608ec00⟩,⟨2,0,0,0x1f8809a4c010af83c3bd613c00⟩,⟨2,2,0x83a9fdcb0da92b04bbb688b80,0⟩,⟨4,0,0x1557f2c4b941e49d23561e900,0⟩]),
 (sj11_3_29,[⟨0,0,0,0x3dc3b4e5fc68ce72fce3e1100⟩,⟨0,2,0xd99d77d0500b5a5945cab7dc80,0⟩,⟨0,4,0,0x2c7bbf0919e416b2a708c9f400⟩,⟨2,0,0,0x2a07cf3882c6eefe9093e96c00⟩,⟨2,2,0,0x34998caf053f92ac13a85e880⟩,⟨4,0,0x6e155ec01f2c3e540e306ad00,0⟩]),
 (sj11_3_30,[⟨1,0,0,0x3dee3e787b423e653651fd4800⟩,⟨1,2,0x1e737f3b04b6eadfa50afdc980,0⟩,⟨1,4,0,0x2d49e99eb614ab323a0273300⟩,⟨3,0,0,0xaabb8a56ded24f5261a2e6200⟩,⟨3,2,0,0x89477071e13e349d7e0ec980⟩,⟨5,0,0x1c16396bc16c46b2b9f3c2a00,0⟩]),
 (sj11_3_31,[⟨1,0,0,0xc4382fc601e674d9c39d4a8800⟩,⟨1,2,0x7ffafa373aa729f4ad890bc80,0⟩,⟨1,4,0x4873d732ff6a5c1388754bb00,0⟩,⟨3,0,0x8286f550c0000fa0968271fa00,0⟩,⟨3,2,0,0xdd0d1cfc3e65b4df5a0afb480⟩,⟨5,0,0,0x7bab129a1ec8154b07160b200⟩]),
 (sj11_3_32,[⟨0,0,0xe5c73cb98d52da35adec86600,0⟩,⟨0,2,0,0x40920079dcdbcc878c934ca00⟩,⟨0,4,0,0x19ceaef1c1ec959935bd8800⟩,⟨2,0,0,0x53350169d894b2118cd095d00⟩,⟨2,2,0x2354723d39b7b2e0154a9a780,0⟩,⟨4,0,0x2d242f5a9fd3f5d084d94d000,0⟩,⟨4,2,0,0xe5f6fd939bd31db37b782580⟩,⟨6,0,0x20166d257ee0cbe2173fe700,0⟩]),
 (sj11_3_33,[⟨0,0,0,0x2687f798ebdd16370e21a44000⟩,⟨0,2,0x27b322bbdf77836245013d9740,0⟩,⟨0,4,0,0x5fe6fd5795da12577af9f8b00⟩,⟨2,0,0,0x58b72118d9be95650afd0fb400⟩,⟨2,2,0xdd0172de27b33c432fea9fa00,0⟩,⟨4,0,0xf503851f01cd2703a1bbe1000,0⟩,⟨4,2,0,0xb1f2407cabf0c0effb784540⟩,⟨6,0,0,0x12ff19ea4839cc1c5f26e1c00⟩]),
 (sj11_3_34,[⟨1,0,0,0x4eb018572c498fff788496e00⟩,⟨1,2,0x35b57bf4e41d81ff82b6e5980,0⟩,⟨1,4,0,0x97ce4d6f8b702996618fb700⟩,⟨3,0,0,0x2280924d07cc906e50902ac00⟩,⟨3,2,0xf9a1b1ba21ec074f7eeaee80,0⟩,⟨5,0,0,0xda687046bea8612da49ce600⟩,⟨7,0,0x11f2bd39a1ca363e5f4d8000,0⟩]),
 (sj11_3_36,[⟨0,0,0x22250e3048192fec820182000,0⟩]),
 (sj11_3_37,[⟨0,0,0xcd953b5651824e1a1394000,0⟩]),
 (sj11_3_38,[⟨1,0,0xeffe69deef1dec0e7f650000,0⟩]),
 (sj11_3_39,[⟨1,0,0,0x11bab986d93b4a3f51304000⟩]),
 (sj11_3_40,[⟨0,0,0xa43b85e1feef1728b2fe000,0⟩,⟨0,2,0,0xbcc42c3f7fc8c4e1eb5c000⟩,⟨2,0,0x196f8b6bc06fc5de41838000,0⟩]),
 (sj11_3_41,[⟨0,0,0x1e2cd9206834a5b220ee000,0⟩,⟨0,2,0,0x135438b9afac7e3f9914c000⟩,⟨2,0,0x69ca75b7f9131d5acb8a000,0⟩]),
 (sj11_3_42,[⟨1,0,0,0x103d7073c35e1d0d16f7e000⟩,⟨1,2,0x5518512f8e8e94fbf23e000,0⟩,⟨3,0,0x2b0715750a1f3fab3446000,0⟩]),
 (sj11_3_48,[⟨0,0,0x11ac598a4456e09ceecfc000,0⟩])]

def idc3 : Cert := build 11 3 2 3 1 4 (coeff3_0)
def offset3 : Grid := ⟨255,5,[0,0,1,3]⟩

end JSP773.Sm
end

/- SmallCheck003 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def ib3 : Bundle := ⟨⟨4,3,11,3,2,3,1,4,11,10,9,8,false,false,9,-8⟩,idc3,offset3,5,1,0,16,[]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules3 : basic ib3=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope3 : intervalTest ib3=true ∧ rootTest ib3=true := by decide +kernel

theorem ready3 : Ready ib3.head ib3.cert := interval_ready rules3 slope3.1 (.inl slope3.2)

end JSP773.Sm
end

/- LocalConditions003 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def listM3 : List Part :=
  (blocksG idc3 (gridSideF idc3 4) (gridSideG idc3 3)).filter fun d =>
    decide (d.1.1 ≤ 0 ∧ d.2.1.1 ≤ 0)
def markM3 := submark offset3 idc3 (gridSideF idc3 4) (gridSideG idc3 3) 5
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark3p0 : ((listM3.drop 0).take 90).all markM3 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark3p1 : (listM3.drop 90).all markM3 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark3 : sampleMarks offset3 idc3 4 3 5 = true := by
  change (listM3.drop 0).all markM3 = true
  rw [← List.take_append_drop 90 (listM3.drop 0), List.all_append, trialMark3p0, Bool.true_and, List.drop_drop]
  change (listM3.drop 90).all markM3 = true
  exact trialMark3p1

end JSP773.Sm
end

/- SmallData004 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def coeff4_0 : List (Jet × List Row) := [
 (sj12_3_0,[⟨1,0,0,0xa10512a8b820d13aa3e0dac0b01ad4698021ced9a28368097cb78c11b0c4ba84338a811a2580c1bff25bede44e0ca6ef22114c7b8507f0df9c9d0da9e69e467282fdc3a8d398000⟩,⟨1,2,0,0xfe93c1ec7f398ebeac1a426291774acd15c311eac96e386999d1d1ce97a30fe34051d2a785141a2e486648eb14c9b60a6fad226ddbffe1bb500462d7829956fde53d8f5a410000⟩,⟨3,0,0x1307090bb44cd2c6d481cecde1bdf6126599081e9b0d23341d374a0b993eb8e44ba5d802b5d88890c941eea6a2177467106939db11f9ddbb34168910f211f7b38bedd2816298000,0⟩]),
 (sj12_3_1,[⟨0,0,0,0x28015647af80f5b051687f0463164d370d2507dd68f4cdd40f15270dcec53680e487436b5234dfc58f3440e75356364441d4a294897ca1ffefb9042a61e2e35f5c36266a7931f800⟩,⟨0,2,0,0x2cf6cf1f31430a1b9395e45acda6937f4b84336891251f3d4542d97a6863ae1951698983ce8928b47c66487368680e1a0558ef4ff4bbcd329bdae91f3a43da4a8aa112b97de41800⟩,⟨0,4,0,0x2b119dd47e7af070044540b6e6662995be82cc43a95f5e154b6848ecae9f33a7c1ac674dc3ba56dd87e8827f9f9ae5f49716387d5cb6d44ed0d5b20e4fe523fe978c2a6b3c45400⟩,⟨2,0,0x2441d9e3fac4a1f404c460c932e7c4c27bd8b35e57414f0b6fd9211d525b8ab6ee16e7883d6dc8fba7d4cd9914301ec643c69ea15faf7d0d3ffef08084d13b460237c4064ad4b000,0⟩,⟨2,2,0x5e09c0607caa6fdb84cba2b4ac8cd51acc2f3d23d4b4873d0d689f4f7fdc5b3c3fbab0e1a5eb6ccda77c9d3ba8b4d759ca2d0388963a5752496736db3527d29c2ccd82a634f7800,0⟩,⟨4,0,0,0x3c08817703d58a041ef96f7ea43fbeb01eb8d1aa047bd4ede7b779aabe0bb90be8cdabd2b8f3a500b8a3e98d9a40a1d16e85d7c9b690cd2b168a9081b53362a00cecacc69807800⟩]),
 (sj12_3_2,[⟨1,0,0x3c10a014c420c95e7b301a32038d0f69548cd18d37fda7b859f954edb0740a967e1b9668f81d82dcaa846506146fa599ebd4e28173f78c9381b46b45d3c78cfaca36d957c26cec00,0⟩,⟨1,2,0x44d8ef3c5b4358d92f58cb8fa7ed8c9dfcff91d27bd6817d4e621b4260e4d9274a4b45b5258b8dd1f82a1f5c40a3d3105ad6918f9c21ecc8f8e2ce7b8c3012bf0618ae6d9158f000,0⟩,⟨1,4,0x525f771b2667aa9e6f5aa02580b0515007aa4cd2648874500896608256217a78dc68bed103bb6b587154194160086f47d9367197fe62d75a84ae5da67904093faedd6c4d4c69400,0⟩,⟨3,0,0,0x1d7999e9a1110ab080e9777bd30ca91b3c0143159b4277bf2cc97d8a5747d2925438d8b66fff91db9ed627fa54d605f765bd1636353fd76b32ed2d1e3e0819d04af2785bc47f6800⟩,⟨3,2,0,0x87261a80bc622b6adfef737838382cc6b7748234acdd509f9230487f58bcacd37babf76233b786135e259b4f1b2dc96f6c1850dd4168bc985462bf2e2f601b3b034c6e773e57000⟩,⟨5,0,0x2b817c3a52f9bfdaa658099fc60b78cda5d6334462cbdae10bf989721c6db846896c78f5be9d5d6b71fc33a5616a71468e7c90e4286ec9100a7a41dbb9f3cbd0faa571e0c123c00,0⟩]),
 (sj12_3_3,[⟨0,0,0x933a7cf0a3aaee6541a1c80905f94d57a4c824af9f2d5c9c667274bfb5e2ea11fb16397aff903eac2632a0beb4f32397422c7bbd5327e005827a16b81495380cdb41367c1a8e1200,0⟩,⟨0,2,0xd0c760cc2101e7bd6576214cd3b877c20ee84243bb4e3a6aa54847369db9f75b89b206370b6aa22b344ae23f9a12d04268889bde5cf07f947935273b78c0e59c5f4c0de94a3c500,0⟩,⟨0,4,0,0x7be66e45a2c516c85ac0a0c1227a58002e0c2b71505c63dbe3c4ca5c2eb1930fbfa020960ca96181f9dc72382d9dd617056a78a2b791535f16f93ef34fd80582724275873ea62200⟩,⟨0,6,0x1f2730dfc6122a6bde4d6200c1f024ae209cd22e727f8072a080695b39f728f8043937b1714cf7837c6226f6a56c1353f0a09acc5b5091265b6df8a4ded8a3ce40ab88faeaabdf00,0⟩,⟨2,0,0,0x6a698e4cf852215855944ffec5581c264594758cdcdf33cc4186322cd1c4433d8f8c7b7c897a3aafdcfaaa09af2d1f0d22afcb108f28ef176862f3b3743d0829c37c6f9ee0b3be00⟩,⟨2,2,0x25ec54a0e5714863e4d12eefef28add57d9e87e2d0071cf36bd25c8ee6de065f6fa96ff74e7eb674928534e4d5cb5745c152f73f01e0a6352acd5ac4a1f4feacc707044691873400,0⟩,⟨2,4,0xdc1425982926a9313deb609c358c631ab92772f36c6f4759be334c072e620b5ff394d1645098834f46c2c2046fbbf1a347d7b42dcdd6aa1a1b4000bc2fa783c34b88518d836f00,0⟩,⟨4,0,0x5bf8f22d1fe3f13ac88c95b5aa4a76b64a0935db2ad08f8970713c091ea8aef3c0a17d3f74931045e028a1d2607266e2ea37b6e475be50ce4ca61b9e6a45de302456632a4514600,0⟩,⟨4,2,0,0x221d0b31e920fd1d67e86a5fbbeba782c5b38c59b30dce645f7ed155a2cbd2990ab5d9adb14523a924f98f9e3b9531e7bbf1e8ea8e8ea0700497cef8e88eda001ebc5a6aa337100⟩,⟨6,0,0x8234311f367da2cdd2698e94048443f4dd18dcebb4b11e403e2baf6f6964ee3678c00b478dbe5656d83c52d6f1884428a63d8f2f443a003a2bac65f1dae63d425db4498a6ed600,0⟩]),
 (sj12_3_4,[⟨1,0,0,0x3be6caade176df377997710867ca9f99d8ff791199542f4e222a1f284d76420a0f1adcb8b6a6d2fdbc0bc02c81590fb2846bd55bc3308d0f60f4a4dd5e84070e3efb17120859a800⟩,⟨1,2,0,0x6d66d176fb7c89b68fa6641d7b0b4dca4f00f72bc95d40b8d92f2b9257c2d80165644096abc49aaac7ca890df59384b735ed716fec7ac146cfdef9be1fb3c9382eb4b0a162e96ec0⟩,⟨1,4,0,0x135800f526789b8ce64222b45486495c07595901e26974b1fb18c59193883ee68550887b52b5a41e3b1e41c34c44d9e3c3aaca042dfbdd3b38bd853ec60d3cad94e19279b9d86200⟩,⟨1,6,0x22e12e874473f456ede6a7b4715a97caeb6faa544c86a2ed975f36fbccf8023f788006ca4ecfcae5caebafd3092819937ae96cf5cb43ce8a0b227b9d14b2f34040538f5133f2880,0⟩,⟨3,0,0x33a181a46d79fce3909a32de9dffd9c75e526fec05654db3880e39a1fb01120d0a74a90d5fe0184fa05ff21391a9ae7bbc13047b090ba6b2f79361dd2e5a52718906a31192de9e00,0⟩,⟨3,2,0,0x2018313299289acc634c4ceb9e87894d8ad6a1eefb59c4ff3c30cb6d2eff6401345e842751fe81faa1a69df3a44cdd5b30d9f55dc92eab96fb9baef743b3b2369ebf55f349986080⟩,⟨3,4,0x46051be8fc5fcbd8eb36f0ce7ba4dfb3f8e6843b7e0967baa7ae42f5517eb158171b666a9de8f649f67526bf4cbf389332f2cc196e3d4fde8814f005debf689ff682d2732244300,0⟩,⟨5,0,0x2ff84ec1797ded6889c57711da317826b441ec3603f09ade96e9f007f51f7d39a162174e602349913011ce4795ae9846c167f63f8bf0afde4439457b5d70dce9a407f674f604800,0⟩,⟨5,2,0x44855715a04355cb8f499f80924e12b10b8bc90d69513acc4687461f5a776887ee0c870580475611b62a2eb924ad9a0484b68bcf9ee9c7bbd4390f5724a091fb0441fb4157f5f40,0⟩,⟨7,0,0,0x1010a8e2dc1d75475e377b0538315bbebc82d1b735aa6f2d896c80b9364f52a096379e94471d922414e20cc5cd12c6ec6410f32545bce6ccd5191fa106cc559a934b1fa25e44e00⟩]),
 (sj12_3_5,[⟨0,0,0,0x6d7d0c318a6971701ddd4d6ccd54d9da7c3d0315a5b5bd81e94e187d6e5855f9426e470db4fe63c0c9d15ac1d317f82333d09a374c9cf6d3cf0eecce482d14c90cf0602225b6acc0⟩,⟨0,2,0,0x54b14ef67bb331ab7b336e637b0b147c621791045129f7498edcc739b2e47f5a1d6cc02fb9befde7f8a02405639b96e20c5731b5070e3abf66028478c920d5b50496a8a81d7513e0⟩,⟨0,4,0x647dba73cbbe43544b038e7e339e946c34a005a42e46d1ab2a7618c5e9c86e19a5041790a488db94c6c13669155628bb5bb37f1c1a305e53cb6676ece82645ea4b87fa5f82c5cbb0,0⟩,⟨0,6,0x24f532856c563873f9acf224ed67a4a3f1664415c3747ebe59ccf9dde24a4394777aed146732dfb9ef30a7709947f577e53d7d9da0d72b56634f6c3fa89d2bcd17d31c161886790,0⟩,⟨0,8,0,0x337c12a70d36cf1a1208c8d04be43dac2765a1b6a0c275325aeb0ab4d481b22b2150b6b756b705a4fb6198637f51a06fc9ace316ffe3c6f877d645bc4f9ad22f2493612315cea80⟩,⟨2,0,0x1bd86642ac095b6d850fe5c5ecc0be9aa28b89fc01f76d8c27c924b06bd36027ed93312689df45a81bfefa82d25f9cac040daf7d6991b69c9d8e3212a8aaf4f709e01433c0397200,0⟩,⟨2,2,0,0x2c350ea447e93649c9c473e39bef8b99bcec1577d7684b1b6e92c4721ba24da0803ea14fe293279b5b43a69736d3b823cb33b0821a24b015c2646a9647f5e6137cd9435f90ea0a60⟩,⟨2,4,0x29da1bedffe04094c42d5a3fe1e706efeae2db31bbc62c0400867b0a02e9245fe053d2e5d59d9375d8464a8cec15df9e509835e68566932cae1ae7aaba848ac9c6ce3ba8872cd3e0,0⟩,⟨2,6,0,0xc02dec6c396bc03fc68db3c09dc84d2f9699abcf3ea8b5853fd89876123187e6d941ad387dd8621d8e13366b51914bdb2c1edeebf7dc07cc135556a0ef6d7805cd722527c6c9010⟩,⟨4,0,0x23cba122619f5e39bcdb84d37655cbc9a302325f92f18d8d4a1140538432de404f33d2a0ac66d8ab7c77e5718081d17674dde9fd0750abe11910d7e2e79d345fc409b2e28926ae80,0⟩,⟨4,2,0,0x7eba25378df1597c2b9f7279ffa1f01bdbfd9c00da7e83ea55e73c11b38c572e2464561058ecf694c71f572f02a3b6962a526e6c6edc50b674900def48ffcecef020a5b5b57f1a0⟩,⟨4,4,0xb95b622786ea4d236166c1deead1d1b436911a37af7144fe3fb410b47a0560b1557ebda5dd2fd1af412e2e43ef9a2c166751c2708df5a53426e80c51a68e94316feda8563a7170,0⟩,⟨6,0,0,0x65087e97332dc8d65edf515cfe7af040f783d865778ba45fb533fd871883e36bb0e69cf533a828325f1c8e517e7877a3890b95b2126fa85c32f15e72ffe57eefdc383ef99640000⟩,⟨6,2,0x538a12a2652bb170d6def74dd462723bb39c0ee796c1bc1e2b5dd59d10f7aeced313f366f3758557c260d08d943be5a36fff2bf5a6f97edb731029e7326c748a9397bdf11a17e0,0⟩,⟨8,0,0x43c14110eb606e0c3c0ffdb9d1f6be5e11f0d340d5cbf5f29622968ab2a995465506239b62a478047fb74a5fa29eda8fc5494eac47911e549d655f727ddddfc3bff5189e8dbc40,0⟩]),
 (sj12_3_6,[⟨1,0,0x1f6453871bee9d9bea848cf86e37409302be715bb92236ebe4a6354072410b5aa3312372fde5cdb50311f332003e29aa91d69971f6bdd20ee70ab90bb037913777df01ddd9fe29b0,0⟩,⟨1,2,0,0x16135e957e949221b6014541551b454ed51db0d255e15a57afc14f254deaf15b6cc408a2b390b9427f3a157f6a9a4a9f36745b50d1e367141df0c6e2d3415db6cf4f9c3420275200⟩,⟨1,4,0,0x4f4bcc83e3a261dd9d171860085f07dde5f22befb2429319c362c3bed04ddb82145d164e1913fff0eca7bc2891856e918e3d2f88a7bfcb55ef7fe205d3287a4309445029473ff0⟩,⟨1,6,0,0x2c76bbdb6affaf050e56674a6e65a53c6e67b31573479fe5f9300026c0c27e92a7d632a7d7ec64ce6b9eca045066ae5704e0fc1167d27ad0aa6efa41ba6cab944eb036a5337bea0⟩,⟨3,0,0,0x42c600e9dbdea4f3f9d23751d2cb1b535e64cfb4bfaabfebdbb7f3c40242228805ff9a48d3ee9e56e87703621b8d119a820bbea4bcc4e93ab06ad9610761780b03097b1826c1fbc0⟩,⟨3,2,0x52a7ed09fc0efa393132ac8a1e1dbb6a7392972aab787f286b7dd2703e1b2d7963cfb71a04c3be5bb2616af9f8cdc7af19c7c854ba13030563ac63ce0bf1ffad31c402e1bc6a9c00,0⟩,⟨3,4,0x1a0412a5d224156628e125acc7039b572a83e6cbbbdbdd6943676da0fb8cc49a1330fa89f1a0c65ad871af8baec875c13b68251e19d27020e93264263502c8dc127ca9b4db9f64e0,0⟩,⟨3,6,0,0x3ba71f10b8bc2cab591166b0ed3396aee5615e645c98fb5060b2c1ca33fcb0dfb300e8689c9ce5867bd6608db11cbbd2f3b8ee1684dc41515e49c364b84f9a3bccab8f376118860⟩,⟨5,0,0,0xe6f4d03e6fb45d4cd28fd05523a4852080f42713cfa7d96d0c29ff732840926e5f0c926040aa8712eb485b510440e93c7cf3825ee6c1c8364e580d8136effc21e1ebe12659692e0⟩,⟨5,2,0,0x487942a7078b0ddb9e4e7ea179b1e8286c421cd9855347462ddb707c89a0d65272c3a378fddd28d44f70a867e687c816a28c666d798ea75193663172547bc5fc4d551b1b46aa400⟩,⟨5,4,0,0x3142c4718c8182bf64b98420cf5c63c3465f9db5f2476dcad12c0fcdc5e58810eae8ad6f6936b5e6eaf1104b9495931af8a96b642a3408d2184a8aae80a3f4c7e5ca68ad8f53bf0⟩,⟨7,0,0x28fa48201f4490ccf5205dbf51d33f7ca8480bd0e36f911312cec54aa8980fb351253ce37562dedc7ecfb7c106f31963e80215fa3d26a16cd2a6c1ea18d3cc67667feaa54a5a640,0⟩,⟨7,2,0,0x37e68a58a88c00732391e9ec2629eca11ec28f702d67c165804d6ad1bc004893a624f22f0b9afa88bbcc19223e7768e63431cca0cacd63f1f888fc52be4869119aa5633a2ea600⟩,⟨9,0,0x15cc7fb38af006eebdb27ac3b7572c6df8365e053337ae02ed2f994747e2dfd10266864cf14a8bb451fb035acf2c1b25483d8286f2ba4f9cdb4332841f1bb893e1c2d78e18eb0,0⟩]),
 (sj12_3_7,[⟨0,0,0x166ef772345a4f85b1ee239eb18a5e401fb34bb440e5da2c3f4ad54a68390568039e859a6f3d3885fe7e73b6686df70a60d6c61c69cca2cfdeb0655b0ed337c19236079116688630,0⟩,⟨0,2,0x3947f94d4b53887db814962b96c3f71be13e4aaf39560f953be030abb9fec95d0c4f0baa5baaa848519f84fd95a197c2efb175b3220ba607409fb12ea361a61d4bb1a0c5e30f5440,0⟩,⟨0,4,0,0x41b1512ef874dee4f7e77ab8690e5d53cfb3831e756cfc56f56b7871137f6380fc1c8fdcbf25bb4ab248b02942efc1d93b81335cc9e9f6e6011e81df34128f7b2986755cd2212e8⟩,⟨0,6,0,0x1040d6a40e16ee46643b68248a064eba173831b2301324d172153ee6b01a2283dc68e868ee7f02183790fb4d713a22e2d59a760be88d8fa8ad686157b4a4434f27147d58a38d6160⟩,⟨0,8,0x319f69ce9f754112b89570278dc96300ad9e9066a8c828122534e2950a433ae5ee6107dc0b69843c7963c0cf0d73434d6e14b2e5036b285d62185a87dbd25ecd930e17bccfa53d0,0⟩,⟨2,0,0,0x1b053986d703eb9e94d0fa3978c89927a52d5008721f564521d2d6faf78eb0aa51ce170952c12690bed9575c43fa96c872e1f4c3f6058669743c72b5f0c7413bfbd43bed994d5580⟩,⟨2,2,0x1217a8adb0580422f1d118cf125caf9d4be08ebf24a85939c45146ba64bf332352f904e5fa02792eb71060dbf4fb4f8df666d09368afe44869641db29e0dfc262edaaff783c6fa20,0⟩,⟨2,4,0,0x325b4ccf1deed213c20aa3a1e138d20e6932f11219a558c371e242730fe951eb26c4cb94b542e4faf06d1ab61c9a3628f8480a2324387be63637083e23599bdef53f0a4113eaa818⟩,⟨2,6,0x8b3b27a0998d66b8a1366f63d1f50b1fba472472eacd6a20e1197dc0557a84cb5e363345d6d9278a4371d570fdc1d461b51a526824bc9759923b0050ec767027d51bdf2a0c659e0,0⟩,⟨4,0,0,0xd54dcb4ce49f32addda80779c92f472c0d316103392751b9a473501d8b271519f9d5b297883165f6604124ef1c1f6d0defbb316ae9df4ec6b55977f06da742f40fb2e908974e860⟩,⟨4,2,0x24eb61227b7b0cfdcac23cbd909c29ba6da37b9f11509e3de69cd5274d34752b2394d261347e15382fc102d4e25c50b1a28e7e91c3736083083fd53c3adbb56918950e9ebf8e0f20,0⟩,⟨4,4,0x12fcc44e6d2a12322d6893ce084af80cb97327caf271da7240ca499c08d2f60658fd4c156fcf4f659b88007adba0b536b22f111a77888bc7d1132850c6fcd499d9a7aa1aa64e068,0⟩,⟨6,0,0,0x52ee51ce688c5dccf377be19d68f242866849e35c84cc2412e85dc32a09c7c997372175182b68023765082ab10943ce9947934f0251288b2760b129b761ea0cac1d43ab9527c1c0⟩,⟨6,2,0,0x1ac8810de432773af8621ff7ca9b6066d2b2c703c75459a05787c1e50866d7b413ddf729647932461086a6f5c3fed3fca5c2ee329abda6d9484278351eefede14217027a9af61a0⟩,⟨6,4,0,0xd87dac914e4f3de4751d7213dbcf807333b40441bf2b0f4197be0747f33c6f704fc28d9145ce40c8821be2ad2c77e954269c086b0d1b814c71fe448b519e60fecb3950dae40668⟩,⟨8,0,0x14d2afa171f7105c57e16f31686e36b772f3321cbc78086d34fdebf9e83313c258f2beb8e70f7a849d79b5d966712d8fc2f98b2f41bb8fea02ec0d0368734c1856471d5dfd1c3b0,0⟩,⟨8,2,0,0x296f2d33d215bd0a55d2006d1c2ce7f7d13b84d75b5b536a660db6f44aba6c2ae9a252f384adca543fdfd4967a23680f3290c4ea9eecd4b9d6cd279f22cca4205045207d9be0⟩,⟨10,0,0,0x11c8dcb651ecc2506118c3fe9ec6d6661e577dda33853ef4a9d6c1f85c051ba2c8d9b13158dc00ec17b31becbe545640484c1986fb7666613ab509efa2b9b4bacd57b6ec05aa40⟩]),
 (sj12_3_8,[⟨1,0,0,0x379aad27b286eb43eec6b98553c059ff0dda57a0da6a7151a3c8960321d82d21b2a20e5c1f5777cbfe1fb6d0f84515a77ad0b0f6cacde95e9bd66db1d14a02b0635fafd69b285160⟩,⟨1,2,0x312a4bb946225abe4b2e448d0b7358edc679cae9ac7ccbe3e03c80e06e4576a7f8be6b422097fa7323edad4adb261cfc9168e54d592ec58cac0af41146c58d40a07f7f98efc08d44,0⟩,⟨1,4,0,0xbc593433bb6f8373139a9a1fbe6d33f7497212234e20cf74ed3aec89588bc87c470ff136d04c9d0743889f03da1c371c102a108483e19245b0d06b303782618976346573651eb00⟩,⟨1,6,0x904d9b0182b400f643700cf627beb5caeb025f2d46692d6cf124958467a5ebd1bdf82333f6d0292ee467af6d071d8e0611572bf2c06664201cebe27f409cfbffb5a495df11e20f0,0⟩,⟨1,8,0,0x1488e7e8d0fec165a01032503ea92c737dc4df2d7e3713451fb59d75f2c4549de649a516b30ad7efb733b7ad7cf888c69449a025065d2c45d5b958a963d89229154a54deb562550⟩,⟨3,0,0x17c4c902aa1b1424688e66284ab4c9e4bdf4b7a466863147439aa13d58fdb62dc5d2fb145e5043fe50dc0b014e26cf6d5f736242a01f8904566ff53a603610bbe66b51c97d888da0,0⟩,⟨3,2,0,0x1b9ba77be6a76a46201873cb4878a280ee3ca974d0232de623dae505afab040d1e4d437124d1f973f0d8f89041624061919de743a154d5bd31b61011c7b9992685bd0a4aa5518e50⟩,⟨3,4,0,0x12e32701a977c4a11eb79d82d90a9b86a8ed76b2da451402ba52237511e85845f145454062f0a50755323c97e1d269437aa82892b8593280e847ac024b2ae0ed74d457485b865d00⟩,⟨3,6,0x34f0a3a1308333dccb899d180cd7095d09fc05f1c131c84144e16d0bd2bf551a929041e075190c7f2bbad11e1877bcef05c09083c8f4d42fc17dab45dfbd1ff9c7da5cccf678490,0⟩,⟨5,0,0x1d80450d5b39af4d10bef32e3f91ef1a9840588d9267975dc1c2c6b094e37ef7fd1a78a10bd16d0b509d67bcd8fdd6568131e2faeadbd7734055d2dfe5c0497def45895b0ca7dc40,0⟩,⟨5,2,0,0x4ec2398f7fde695e9ea4fe8832c5566759c4290d64e73ecc78000d6031c39826b4ddaf2d26dda4d7e59feaed32f9bc4c77cea9186153f5d3479d7a0ec4b2d2b296e9fe60baf9568⟩,⟨5,4,0x1120e1ed466dd0c0cda7479db377af307896935668c114895c0a504d812bbaadcadd971d30df18c360dfe80f7551f7d309c825f9b1dd1029fc555838fe2070e5c2d94350b8b2100,0⟩,⟨7,0,0,0x16fcd062b22b8b48093ce7a029ed2d2caf3de204521a0bfb7f7b860b36d55eb86af4d1e05079975307a2bbb704487b0c77f19c875b3be3185444b8db6aa340e1d16a6a9c258e4c0⟩,⟨7,2,0x970d3ffdd35c2f92df77e1cadf5e84cf41a3fdb63fb22ee2b38f35a1830688be3e5bf44537847ed5733928a258eb30c4f951e33abb86d62612db653d4983a7a30c51ffbb5eb4b0,0⟩,⟨9,0,0,0x78f70312f320cf809e2f795bc11e4c623b26602a8060cd2e4dd75c56f662f9d259148cf537b60ea7bbeb226d2d0a12e7c16c80cdc6ccc39ef682a9fbeccb831c06158cec7e4ae0⟩,⟨9,2,0,0xf5c9e90482d77ae731930d7172274d0dc5778d464979801f2211cebbcf02ea67cf33ceae7b62b0c528b0df800160ff43fd051ccd76f3bad2dae9ebe6cb4e16d978cd2d48ce3c⟩,⟨11,0,0x68ec2f7fdbaf08127d0fbb0a3a2c501ac9855bdedcc86225a30bf9d04b04dd585afea6606ba9770b9389523c3aa0d0d1e46f69d4067c8396b70ce638b19b9e35a46d313d81720,0⟩]),
 (sj12_3_9,[⟨0,0,0,0x4d40a3159f2ffd6213d6f70901036a40f3b459506b7a90ff84d15545aad91b1a38c1129956675c3e864d3190ae6f31657cfda6d3ef7558ae1c2ada557795d814458fcf4060a95c0⟩,⟨0,2,0,0x4ff75f6c0b53b2b6c4bf1d1ac4e9f84bf2f94bb14bfc5bf2d81b3663ddfae8b4b780f86908a0d6e4af2b6e0cb69884979d47591186c4120eea605d9de98a2a02c506bcf500bbff8⟩,⟨0,4,0,0xb151597fd5e6a211730a19d168a39084c75958c42a3e44eefbf690fbd94d9c13fff78f038a9074a18255959e523ceccebd5aaece4ff5aef484c3d18c7f89dd389939ec6a5fcad00⟩,⟨0,6,0x5a4bbad0b50df75336a2e23144d12e5ff6aebec83824e7e87c2f1760d568ce4012dde7780ecdddf267a9b0bdd99a232bbf211c5c8213d6f62038b137d7f40f9930d543517677858,0⟩,⟨0,8,0,0xef43c551c1d08e124d80201cbdd0699bc40d4cde95e1ad360c4765e409fb70b0a77565a8b1b220b2e34fae99f2eab4c3bdffc50c545779e74ddffe32ebabe68fed8760b0eedc48⟩,⟨0,10,0x7dd16a0fb8cfae9a36693ed67b978692cb6eaa17b45fb175b0a908cd21a6dcf3eacd65d16e10f84c814d4e301d02823667ac6bac81282e1af956d6092faf0dc97abc08729a088,0⟩,⟨2,0,0,0x22f8995761caee32268fd64aae17a3abb96cb8af57a8919da61a3b4fbc4445a16ef19c9d2f28a2ade4dc47f39ed02add33bee3ce598ed16963f10338c6c223e35f92b74678f04900⟩,⟨2,2,0x15ccce82c2b2d91f549462a97abb265d3f18f34182d969ebd0b365b859a194e03251465903d0ac27bea06e67c78850dd5938a7f2439b94f676592286b90ca55f5da373e0d0a6e940,0⟩,⟨2,4,0xd3ff4cdd4c27a048f8ad785bcffd2c75430caae152c803d46aef575f21193d7aafe532c58012dc8865d51da8c50fc910132d4d18d7eec8659a28e24dc596b46036b8910749f6b10,0⟩,⟨2,6,0,0x25a22b62de7766c92cca2fde06d0280f4717651f88e9984bea381871f84f1361c9d1dbd592b10bf071c56d465d31207b78cc2a1eef1a83f7e2f0c2a1f211091365a9521a6fec880⟩,⟨2,8,0,0x2b87c62598a4167c4ebc2113bcbad571168ee2d73478fefed0924301933904f7fa8906a9171eb8593672b636193c6c59842231f421a5f0b2d170b9ed96289a9f6f37751b29ad88⟩,⟨4,0,0x283b95c714a27526e959baed4e03aec4f8e3b2efe0b8c793fe3088f42a405841fc41666c824ae0070ce4a2dfe8898432e541cd88a10161b2c0b67b37dd6d608cabc86ff933d4b6c0,0⟩,⟨4,2,0,0x24d08505ed1880e04ee34cb49daed2b315b38fea77f5b6b982c9c651fd6cd1b20c154af62ac51fb9b7dbc71935486774e4c879265298aa1f96289d0f63b39a12b2ed1c5ae8aa3870⟩,⟨4,4,0x3e3c525e268e4fd7f5e1bbdfec520270fa463e4d3e53321de87701a6a3b6bc4f5a0185af5a1787f38d5d49c97eab81c35ccb48a234a835642528251258f9066ccd8f7714161aaa0,0⟩,⟨4,6,0x1a95b0afd36b90a309006f1423e7174e1d59fe2cdef107dd6a6b46a8064b3360a7f8df568bad5d87c33c46967d724851bd116a003996b45587f2557a7055da1592766697ac3ba8,0⟩,⟨6,0,0x10c6280b797debf13f5c4c7727c4113da6ae290f246fbe6d4dd1dd13964b00487e5b12ae1560f33325a2f8eae41292acf1cb49d6e03b3e52fc5a08b9b9601be918515e0c6b80a00,0⟩,⟨6,2,0x7fea528b88eb2d4a649a2de0119a93f1ae39567ab6d20c6aaa295fd843eed86195fed13a74243c73e1becfcd5a5a405fad3320e0e50276f2f144d104bed7508eba12745922c900,0⟩,⟨6,4,0x2daff809f3e34b09ebcdec066e85f96fb629ec19715033b7cb00965a36968d3495ff82f005b10c58943313391d8d1a62589a477a50aa951e2f9c3c71c9a2b05cffaa4c1715d450,0⟩,⟨8,0,0,0x363177aab66a3c7f70028228312fc2186bc94307264e97690765fa22db8e14251e4934e1125a7c5adeadf59915c47d3e868fc9240e91e4f630213a82cc1dd76565bd4fc74a0640⟩,⟨8,2,0x1122060ac473486e18dbcdd3321a4d94b2ecd96e4dfb87e01d69859a79449a9cb9da5ed440e38458dd5b0e2f3af90ddc7f3804fa14fb21ad35f0675e98684ad881beea4e21f628,0⟩,⟨10,0,0,0x19f5989fa991073128a80c74f3f5742eaf6dc0f370cf93ff6775c3d26e152d50f852f43208bd4dddedfdafcd052fd81b3cc3992eb9c5bff998153af8787c3bfb6b0ae4a27cfd00⟩,⟨12,0,0x21a01d29eeebac0afd8f011fc395eb98f2743e0fad60a56414710e7c02413bb99f127f0b37380228a53280077e8a4356b46aa43b32e9d44c2500ec26c6456a5d71f54a80f2140,0⟩]),
 (sj12_3_10,[⟨1,0,0x70b1bc4a89115fb653ea3b5b146c0073f6f5b4c1458104a9d3bb70f666a12ec4215872276a26180cda8cde230bf7097bb0766c5b9da20fd0534d11f0f788f3c0a3267f30e323a00,0⟩,⟨1,2,0x382af668760f39820fe6f24512374a4e8ebf88bfdb50ce5ffe2043730e5838ad0ccff783a26e68776baca3f1ca67a88a1f91243c5456394f5587cad3ec260e3ed6cd8af887e0ac4,0⟩,⟨1,4,0x2b31258964aab61e129c53790ac627df5629cd5b83220c048a250cefe15f8b0b16f5f5b6746636959b957a5f104048699200eb836430b2d63a74091e77b1318ee6d126afe6a7730,0⟩,⟨1,6,0,0x388ab77486212140a965994389aec4b3559506fa04b0ad97dbe27030c033f22d418fa6e367fb41e4398a8e8d1795dc902ca07dcf4e3454ccbc2bdc1e027516477b8c218e02bda78⟩,⟨1,8,0x9d34975d322ff85fc4d3a40507f96829e07744354eb75a3ee2fd04d7b9e53759fdbb8320363333095d1ec1859f88651021f546b6632f311d9632264b4dae4310e7e3c1bcacddb4,0⟩,⟨1,10,0xafee9fceb05a0fc00ed133fb74b2f8a61caddb4aab99640066dd970368b09ad07e7566a47ba115db8bb1deab4a17667ef3d55d34b9737345a80b432c38400cf92c624679cbf0,0⟩,⟨3,0,0,0xee9ffa347d56003c5790d6add6750458c1534b09aa2724017ba2a4510cf601692e994878c04da272bbbf39ae7e8a8a5dd683892f8ad9813b5c340df51d85e27c715d31f9174c200⟩,⟨3,2,0,0xc5faed99956f537567845cd07ccd0148c62ea42f4da3655aabfbf797ddbdc74807302c1cff3a2005c2c2ce168f51b68bb1fb7b8befc0d6bd87587c0fcbdeaa8d75c4a7406b706d0⟩,⟨3,4,0x7120abdfb28e7b3d0c289e875168cdb3b74120495b0e1115f1f5220ad281c386ed5645f512afc81ce6f531fa9eca8fd162df3814d24ed0fe4d8cd1f285a534ad3ef75674d393fc0,0⟩,⟨3,6,0,0xbbab779ee01db5c9e066916b7fa96c60f854205599607745b4a668a4ab290350c601961352c1f896ce28d327858643e20154298e33fa29bd90541d295c3a114c151e567fa75c30⟩,⟨3,8,0,0x7b03ce5f594b9965f85c322749df65f844378999db5fcbfbd6a2917bc95ba93cbaa5907232fab53bd8f80c462651cb41fb87a97e1ad7f99b6c37a90b974b45d453c94bbd2f764⟩,⟨5,0,0x12801b142f051e11aa6e906828440c28ba4bdc1bcad45177db64f01d031f05c3e1bfcac30264b098cacc6bb968bcbe45819a3c0373dedfc7faa7842a0a5f27d5318823613fb12c00,0⟩,⟨5,2,0x3f49e09c3179fe9862af4ef451eb07e2416917260624b29389cabe7bfd30c2d617d1958218c9ae6f6330c02ab8f33c5f5361c14f589b5259692eeee3b2d02d1179ff3c354032cd8,0⟩,⟨5,4,0,0x17db85d15e6ff5681053c4240df674b9fad3a83044c4ebbd72187124d121a715b8561f8ae774aae4fa62a485f668404f87262b431f2990700f96d88b1359800aa7b1b20eccce310⟩,⟨5,6,0x12190c9bd1f08b8b4131833ccf26cc4cf8798a11123bc2df7f7f110a64904af7e7419174d3aa369cb422bb985ba7b05e5bc58df0b33cf3f3088820791798696d2320ad15f88fa8,0⟩,⟨7,0,0,0xb4cffc9f763c94c72262f6d2159cf432d99d4ba44c869dc9232e99c58b9819e7d28dd7a76d27b931ffce8502319997f2d8a6fcf4b46fee373df55dbcbda278cb597a3e5cfcf7c00⟩,⟨7,2,0xb5d69ee1f26848ab7968434db48e68681c3a6934591e1a95bedbb87db42a36f3130ef66d768c7947acb4e9c321fa1d21188ba2e40c37670f5002bb5725a5d599e5fa11516ce7b0,0⟩,⟨7,4,0x17808a4f5a04fb48b938c39340fe7c014d687ddddb72adb86a190e30d20ef779599e00ca45d0c3c02b7b9983c915ed8bf1affd90f08a94553d75ecd831a75325c9ab51b6e83d20,0⟩,⟨9,0,0x1a6eb8d537935cb17364cea918cbda093476fd5ff247c43f3932388c58fa5b51b863d4476a125535227b82119d1b1bdd66d7c23ecb810d87d7156ae0f50d819909a466dd5389a00,0⟩,⟨9,2,0,0x1b1862e79463e9a23ef1ea6b958778b61da84a5720b3f54ce169799c758cf23ce6da379528c3e5250112bb74bc1a69033beed9d26173b10d334106f8da3c6106b17ebcb2e8f87c⟩,⟨11,0,0,0x1161f0129a6b3d01a95028d950b20a7d682cc599baced4f993b669615aecc857e1f92fb86087f06b2b07c6ed2a98c3988232f7fcd79cb9fa48e733b7c365d87985261ebf06c200⟩]),
 (sj12_3_11,[⟨0,0,0,0xad2074980b4719e04f4e1f91b3a2b582f660a71bb3230cadb525dc22c7eac30caceb55fc2617fa93c0bd86b4ef46b7d84b6f49eced731d4d549538107e4b44021f98360459280⟩,⟨0,2,0x17b30ccacac7553d03a2ea8fcf7b6eff5909514317df7053ba36c29f564fec6ffea246bff34d8d4e8b6f237150482aa5ef9780177e1aca2a7d6ab8e12aea6ba9ea12f4f118b2480,0⟩,⟨0,4,0x1b938e54f3456b21a482f99bcb769db1a429f6f5fbc4d29d4760bc7957baf9b219fad0013fc72540eb20dd3a0e7e0a5632c1e1b71b022afbafaf464286b6df81976db243fa5d87,0⟩,⟨0,6,0,0x2fee12186a306e6cb9fb1a338faefcf53fa9779ad82184a8c47b8764b27ed1c1fac4e81eae3eecc5691638ddb6735d3d2ba2fa8d2cdf8ce6df690526e21766e8f0e76c76c7a1ea⟩,⟨0,8,0x1811e21eb9d519277a1b0759db1b8baa6c32883fb7bb448299c24d0bb230a2e39e0384c005c49a8fa34e5fec69f0ccb9ae8bd7170e91d9399e26418430d611eceb07f8c2e8e94c,0⟩,⟨0,10,0,0x373ce67e9f168a5b008c97778928d27c994b6fc6f25a287a3d20c68702dc34f62292fe3bf9f4e49118a33c7002d4c6e8fa9c3b29aa13d00211d9f86c15cdb13eb96045ee68228⟩,⟨2,0,0x49fcbbcc98be58ef15fb08809d8d54d208b7eed6315ee8c11c9a8b1a4f3a3a754e3b3a7452596655d00984da416661865d22d8851f985b96efaeb96708acfcf767e160de5c99f00,0⟩,⟨2,2,0,0x649084280fb79011aa73962d2de220329fe20e3b492800c2bf01b55a6a2f091bf68e3f040b27f9c6a32da520bda9079f28a538451c61dd125eb486d60ac5c659c2a75e022b96bf0⟩,⟨2,4,0x14d5852c4c63d3291db24506b9723e91d92fd2962cfdf42f3dde26fc198142b3c2e8271633c2104e506fdab6222a344f2699f483c717b334f9834d2f55f36340fa0816eb191b164,0⟩,⟨2,6,0xa69214cd854419ab4a0fa40e79549ee4317ba25847cb66f8413a926eaaad46590c2fda98a032d2613765bb3cae782b508d1a647482b272315d011af6325ad1bc1e77f5cb8095e,0⟩,⟨2,8,0,0xbe1621d68b45df490432cafbc5df260e65a5846d3df42f53d296f10f8beee05d40b8e9d538ae9e858a1f542828edeeb604b9bff66afeb442e399fa960d8077e8debd5d91a8870⟩,⟨4,0,0,0x2ae2b7cb638e4bbb16ae265ac8dd17d0eaf700920f726cc1c827ea1677e522ffcf3bcb09e73edc0b7a3e4f3b0c2d7210d1b45411291352ab1183def0dafe0250af98c1319199a80⟩,⟨4,2,0x269aa5ed4a9d06fe421d955e8fc689e7719265ceb2728491ea530a3b57e6181e8096841921f0fa70a5dd55b17c2713828267cf108ed93b9ee940ead8a50f59c6595c40f70f4aa40,0⟩,⟨4,4,0,0x1fd160273545290646b49996f59f853b062a7d071b6024634aeb28f9a5680faa7c6a0a3bd4a071e5313c92cbe95d237708cb830a1ea122ebc7ff8d99eba62ea1a02ff7453f1b866⟩,⟨4,6,0x6bf69435b6639d90672ffd1c387413be255e763be9dde0868ffa867fa6c987d85a57cca3019b792abfdba70352280b850031c6583e083c9c46e6e405547128908b22a30d2e2b62,0⟩,⟨4,8,0,0x10e99046930db2887dc26c6ca0571bd21b8c6ae3cea05a99cc5776065f8206bd0c52a143585b17d68d0487ac22d991d4389c3213ff18100a9325328d9355e577ee5e9f48d1c5c⟩,⟨6,0,0x2c7c0cb8c00a22be4292a7330c461e37f1e63293c3f30fc84c518f459ee84308b3e648dfb2825d81fac4966abb65f88e439aa555c4a2dd21688100f09a41a040447384bf9ae00,0⟩,⟨6,2,0x3903cc65a370a1fa6294d5665eb4da408fb41fb5fb3c072a89fe4f4305dd55ff7ffdf16c3a920dcfe01ff467e85e609528342ce9f56c42872a27fd15bb09dfb40a1c0db8462cde0,0⟩,⟨6,4,0,0xa1a791fbbd97cf775464298dff1aad560b4af8c5c31d58cab6bb784c57df3a678aee6aea0bdcff2c7eb3ffa860b46843a127d2e3b9491954bd9e3243e7a6c44b6cbe1dfaaf35fc⟩,⟨6,6,0,0x28b4492667a8a380e6916f760ce9f168f73d63e1091fedfb27c82fb8b36b80cd7a48320b6a878a1e0b9d28be1d594e727a016fdafe9ef73c0ca7ca44e357004e557c968262756⟩,⟨8,0,0,0x221900b42d5cebf07d8b3c50170b1d5599f12634f4858678fb2ee0b9d6a13eb23c92009fdc4c73999a79f9e0a1d41252cdfd64e389a1c6da8a8594705412af9e8402f89e9ba2b80⟩,⟨8,2,0,0x2eb1403b393d73fca9b68d2aa2331c5d74e51bcf9d3258407f6c66143571316e206a3a567659170f903161eed7553245379c2a6d27f76f637502c83573dc9f3845b9d135ca9140⟩,⟨8,4,0xdee93a4f5c8c14383b2d450ee54ba2177da3d49259004bed64eec0b6b96d7a04b9a88b8bc4abe895ede3636bb1cea5dec8cc244a3152c8ff4ccdc100b318b0184d2f3796e1177,0⟩,⟨10,0,0x720073d6e150031d325af7163708521dc73c6bc43c0eb1e31790aeba114d0abdb00932dbfd51859d216aecf51b0b2e52f5a6ffebc34c47bc48e4a6561d6a0eab836a69024c0b00,0⟩,⟨10,2,0,0x3a8276bb27894932cf7ef8c8a2a02640682d533f8526d172252a50f9a00c5bb32b8796b9773a0fa26d09456aa14d37db83c024100f6e17715aefeb8c03fea4c078cbbdae95f70⟩,⟨12,0,0,0x5f60a8a0467f7b8d0009e4a4b0391e1aeda83b68818b0824691f16a82f37bb3449f52337032d7bea89f28021d5ad49ed2ce352ebd9c391c5c0421d74b224152d36841e0c3ff80⟩]),
 (sj12_3_12,[⟨1,0,0,0xd4cf6332d85f342491d428d5d02d8ef50c9a6a0b472f25051cb4e62feb0bc41e214dd2b8fbd59b34db17e825861fd699a0a485fc6f05c5cea391d842b40e2102766fd63c47af00⟩,⟨1,2,0,0xadbbd2a7aec6dfad2c8c1af6cf06ed5f138b4c54d93a4bea2867d05df735d6707453ace944223583b2e9cbab6a55ccc32a63e1345cce32582cb8bcacd06cba64d4abe9a7f205c8⟩,⟨1,4,0x2af30948a67deb7706f66834cc1a8f4c265a6d845bee1803638d81697bd2439b981297e2f1d808a3441e6bcd6d76fcb3ce66f9b89c1ce0df8721f9dc71acd850471a50faba00d3,0⟩,⟨1,6,0x453936f592ac5e8898909b02ca06294f187f336a491bb98790bb41502fcf4f2f992f23b2a3680ac41809350c4eba74164c5dfe8140fda7406c7e6477c7b1a89bd697107368f68,0⟩,⟨1,8,0,0x548b5c27a389a84479d6c48f0c72c0392a745d89d425d3ae6b501f0366d0d0409c495f2b5d4403733a7c05bca44e1eae754482c59cf1abece319e94f9f52c25d84a6f27f5ea14⟩,⟨1,10,0xc87ec88c83815c3bbb1cf35442f0c7d0440e066409d97692014e751d3b883a7902c2172344f4a8b6a283d55541872b1dfc80fada6c4e82947fe4056efc71e09585871c473e30,0⟩,⟨3,0,0x349283a1bb3cacb0754d6f6dfafef5da56c4807b1ea90bc5892200d5d9eedd63fd8f98383360fbfdabaa8149c367849af6042e7660381e9c645801dc9e967cab37d76b65ecd8400,0⟩,⟨3,2,0x7b694808a438ee46926d2a7d6a314c021ecc9403af88f1f23088ef4728566a35c703d5c0bc1a93f753442b3bb4cd502ea18e6ebbc58d510230a70a7b6ead915747499002c03af8,0⟩,⟨3,4,0,0x3175d3b5779e2c28ef5f16e417338bbacb64abc885daf63b398776be1c77889647591a6d88e9166abddeb95af357f63532cab78c76671206760a1bd12b2e80c2dfdd3833e397cc⟩,⟨3,6,0x18ae55a7966bee11f329c24ac7d080311c7df6ec0b17f4cae48ef3a7b2586faf6fa77a7907fa3ece79af662d104820a88117e63c9a6208cc6b4ca089cd1c6469260790e6a7e608,0⟩,⟨3,8,0,0x3667b58f94342b2812cd33e994da08a7a45dc0afd49e3e1e2d6113028c484d9d79924130c30401fa7ed9ead614222edbb005e53a300f2ab5130c687a1e888d71cdcc7503c19ec⟩,⟨5,0,0,0x31338b1f5085a0361f46a47111c385e3721ad22162549858aeec215274a3a57db6a3875dfc7ead37c0db08aa1d6a33d0c3f58acf2f2fd622d22f3914a995f9d5a6ebf8f5103ab00⟩,⟨5,2,0x23296e5e39e635a436f577bad16f0a6f4dc68f54c510af7f58c67d001e5d532aabfe9d6187897c2c30a22b7f518b836a3516a234cdd611d0ce161382ea5698c471285b1dcaaef0,0⟩,⟨5,4,0,0x3e0ff439d9c088f709ed38e8794d1d5c274267c71a5e0586592cc9655850008bfca48fcd4ac48e62615f852cdaf3051658ab99afd65a51ad4ffc6f9516137f3019229ff415aace⟩,⟨5,6,0x7d9fb01f16209cd8d9ab8c38b6e32132b1858821ce09419cfa617087069d5a1eff61cdd8325098888805cc5054dc33efa7922a4ba89f55f9d85e9294be03c473b599fcc63ac48,0⟩,⟨7,0,0xc97a8813b69dc572bc96d3f9ec12056c3a7c7f8f91c16cb99df54472da6a9f4e607b379f655b708440b1f1836d35086d72b36b0dc43688890ca32a8ae05499dacf550b881bc000,0⟩,⟨7,2,0x51e14a4627f4aac5fa9aab5420fdfa8f53cf4d1bb4796704d60362abb83056b6e880ad717df179f770d4c3c6d83b74625b1b45dd8a59feccfe22af5d08e6be44c67b7e1d7d7330,0⟩,⟨7,4,0,0x298d06252331270b6a1fa24778a7e4abdf6247f4894555556decaeddd3e729fd07eec49a0c8a57a00507a53d8df1a4dd70b4f4bd2260036d4b4b6a057fe6feb7aaf926b1bb14c⟩,⟨7,6,0,0x665891ddee862cb8eee9eff33da65da92366a0345c98bad322709b271d0df39d7a31ff4e8994b4c39b4366514032378a674ac3ebc74038901d4b16a2a11c5e905ea81dbff3b8⟩,⟨9,0,0,0x2e46345dc0f454f7517cc1614dda5634b7f340c0fbcf38e2edaecabb7fcf5e9f5005fc76e651535d39becb99357f09b0c2163c1556fbfd478c7a1b7620d473227d47e4dc296500⟩,⟨9,2,0,0xdcd9ffb36d237d6a388c4b0afb9c973075dd605f34081b6b0e92836c1a2d70d110c457287c51204fdbbf02fa2edbe992c196d137a33508d71270c5466fe448215a7e43cef2228⟩,⟨9,4,0x94adaa2200cfb80d101539e74aa26ac14b6890721ab9c27a7c48c9c54a5670a73207a75cfce076c38e64a4193bd2821d6b10043b3fb46f722c454be26d7c8f2e30accc432313,0⟩,⟨11,0,0x839678404f2533dde47f48f6b7cfc19d638bf3529b59279f313c301de1fcd6b8bc818efa8feb62e2b616157871bcee5afa2216665982475fc4f40b0ef708b726e8df3ed9cbc00,0⟩,⟨11,2,0x8c01c8ba6705fcc54a86a9f114598c9ccbf439e1a6e5c60054e5a636ccc13c1320b066ed34157494a1ff6f83e8fb2161bfcf8268abf57d30aaac822182e2e8383af915134ad8,0⟩,⟨13,0,0,0x7f91c6e4dcc43bb009cf96e21de29cee026048fa3633437f816dea7d6e2c26b6793f02419cb46e1a36cc5ab62c70f86b20371ca690ee0463b27804df7b3af3d285fa41094100⟩]),
 (sj12_3_13,[⟨0,0,0x2778f86a700f5b62ceb4d7b1b828c8d34966d3b702a2934f952254f03e0ae13b3906f6646756b7aa0fcd7cf262b757597902fc54607d3c168950f566331b276462e6c25f752ae000,0⟩,⟨0,2,0x11d6c96ca6a1bf787be51c20c234b8b2fa622a5d341728f57bd42ffc6169e470835d38fbb3708cff6f84b30a2f2c2ecb1fc6dc5b9c3b9d9e0d227c8261ae73a9b6bf8c02784a000,0⟩,⟨2,0,0,0x93be4b0494f85d5316a1cc33f5ef4c2b7364715a1e2066cd69d7140093d8bd93b47fc3e5c355e89f9524f5e16bf05c70a18fc0a7b55092403c541e767f61cc81289a90dcefde000⟩]),
 (sj12_3_14,[⟨1,0,0x27c302cfeacce51d5e5f2da6c3580b42fa449a4f4e2a5807c7e4688feafb1bbecb36aaeb37d3796c925f0eb8b7103b825121574f43c2904cb171da5512828e4cf7caa604da634000,0⟩,⟨1,2,0,0x4a9cf633f047d84f4f5f7198e7a1073ec7c1f2e3ab8ef461fa8b6ea79989f9ef505f474fdf6d9c643a813e2b623b6f900e3779dc6489cb29225245e13b4fc5d94033d3c8e906d000⟩,⟨3,0,0xa2abfa7a8a7551a3946c5161ef1fb35162c808567ef6047ca0afc650bbe1c299cabc2cbba051b757819559e50edec508954dbe9b94e58adacf585416a25af664db94070393d0000,0⟩]),
 (sj12_3_15,[⟨0,0,0x8848f4772cb9d5b45191c966dd6b2818d43f4db0231c0f6d232075bf810ea79431dc050195e9fa1804978136e917990e66cace857b87f0e30efb9320682b847e72c1d5d55ebc5400,0⟩,⟨0,2,0x19cba1ead495a3cdd34855370aee55df33d183b218908220474c8da1487a06f2bd87e0d3a3b91d5f14fcd0997f7b59ee36318664e64ea4cb406af9c4469a035222ec51b41cd99b600,0⟩,⟨0,4,0,0xd14a18236046d483b1cec6175cf692f25d24387a7d81c6ee02abcee43d024f0eeda5c0746fb2751fe58789c6e90c5697678db10c447a1cc1068e90a282ec25924293b2de31d3ce00⟩,⟨2,0,0,0x650993228d364909c1a5a90c2fc0c423d12d4dd70ca21bbf9b9968c8f72c6b243c64638efc0301274bd10f7dcb8297a9339bc223799ee86157f781da1282c7260c53a8a2b4566800⟩,⟨2,2,0x32dc94703b9e08a7ab4a9698f1cd31a001f5e371940a238cdb3ee3371ddc33202910859d5cec398b0caae4c5080c7b7f66d19629d30d0c5246021aed8d48c85c7ecdf90dae3d2200,0⟩,⟨4,0,0,0x38890495742e1ebcf4d50fb7fb8402f7e5c9152b0959999e9c2f5e9f282732ec12942e7bfd6f491ca01e75ec13d4549fb3d44528062c08550dcdf22e3c1595b0f697b53378c8c00⟩]),
 (sj12_3_16,[⟨1,0,0x4145fd487a0ea4f6a37ab8f88ac9499ccf819c73c512f9a3943afec008ccb70ba34b15f0626d6eedf1fc2f7adee8e68f72dbc4f6b8f51280fad36bb66ce4996bb7f9c5028ea2f600,0⟩,⟨1,2,0x1b299cfcf00040508fa92e8db14b132562bf8555c9fd46122f6ea4964c9b004e5ed934cd815c8c19855f09e2a7094a6ba4f66278b2ed58d51dc16f16ae2c512de533f103285c3e600,0⟩,⟨1,4,0,0x64e04919db9c33f89621fa7e17cc3737132f2bb686c7212a0c6aefabdb76e3bb3991a479c2680e183a8f3c26b974a32a22ee85088a8b3cd3cdcd21f1ea19c3e668b87b9a14f4a00⟩,⟨3,0,0,0x542f48f45097f4536dc697d98ce0b3e7f39fd2cc6e80d3dadde03ed6455ce629fff2134c97bcc4ac19030522f018cba6a978d53d0c2392639868ab6f38fb9ddc31ebafafbe344400⟩,⟨3,2,0,0x2742d7073cfd9912b42117ee01f3b1c708510023c1e29bbc68e4aa9dd6e3af124ca7a79958de4a5de85bcf3746b6a158d5a29d6f590383bec53025f25c639d3730d8986abc4a9e00⟩,⟨5,0,0x9c35acaa943f1ab41f38d75eabbbffe37b5e6b828b1d0b17531aef4dca7bf07edabf162c3834fb5236fb3f7a6e7ca4020c7308670e5edcadc56f33ec729a24ed9bf84593b5eee00,0⟩]),
 (sj12_3_17,[⟨0,0,0x5a18ead2836c7817576abd0bd84224af9cb17c6a036d835fbcbe97cec6da1ae62a1ad360910f9dff37af40a942df99c7dadba89f88a2e2b174d70a1bd4721e1dd4307393ebf58100,0⟩,⟨0,2,0,0x18e4a2a8dbb5fe7674e6a0a2edbd62d5196fb790f2445379cf9b08f37388e47f420f18c192487b3eb1761a04697da03887e5aeb52401b415c211fad4d8902d27e04a32ea310325980⟩,⟨0,4,0,0x2319a340d2a81b350c7b502700980816a3e5b8e73823b44017c8aeb1273b6cf973ad19d240d378e5a69bcd95e9a29e7d98e61671c668309b01d42d4390ed86c958a7ae995bb66680⟩,⟨0,6,0x1d7fbfb4d5819a31b8d9f008e729290701cd3a1010934f2147c7993f2b33a0616e277c1f8a9a8d9280441d56c14d34e043b06845942f7a5f9469035960263ff92bae3e26c02fba80,0⟩,⟨2,0,0,0xab0941576ae422cfebe800864d9ff062b9a18d626ed3777740f3abf861dae9899ccd2554c8be5cfacae7bed99220a85884a92ea4338f438e4bcc54b57d4d92998a1a903231f75700⟩,⟨2,2,0,0x780039189e642a0c4cbb76ade21fb6322da8a8a4b313b962b4281367800eee0256dd5172b187d67914451622ab1285bd997f55a1e92bcb6eeee9b88457b3e15d6ee0e5ef4ed6bd00⟩,⟨2,4,0x391b20e86b2527c802dd40de7101c313fe20994d80174c58c0368952eec55aa5a2d7eb7c37031f2c7f0d512d57bdef2572060347056425628c4aa97dd8734ad4a59d529ad34afe80,0⟩,⟨4,0,0x5d26a1957d1ca288e5f03b9b347b5c1f6a335c9cb5beea775ffc3eaaf1edec19c5e1a3e9e1b39f42b8e7d661c043ab052c8656837bc31153819a53a5d8d1bf1df70b5808fa638b00,0⟩,⟨4,2,0,0x68ca3048b7e823ba9f9d29d72e8c97de2dda1402387e3dbddf4bb1e260d5f0e8750c4e66ad54d7baa938d3ed5f823c33d05d5352a76ea1fc4fcbb8dc69ea52fc8a2486651f8c980⟩,⟨6,0,0,0x4fc6088fb3d5d4e6229d145b05778740580544cc07ad7b27f60547b034e2f5169cbe3fc12b09df8c249f6d4781d1cffbbeb6679b8e3648d95e995d93217e3f8a2f976f5f4479500⟩]),
 (sj12_3_18,[⟨1,0,0xa23bda7d033609049c083748e2066ce52dc360637ebd3febc2db01bed1473bb04eae3554d4b780fac36475486a43403bb55f36264a9f9a56fc35993d0c03624bb3dc03771e7af600,0⟩,⟨1,2,0x706455f87716bf12ace6ab461cd77769a250a36710cc55bcb75fb660789d9e6f6872622b4ac8de868fa56bc2cd2a123ab5555221180c8ab25e32c8c3120e444e770ad2029364a80,0⟩,⟨1,4,0,0x504373b584130deaad57a3cb5251006ded4f4d2a53bc75600b03378bd147e23c25e1cdbfe3f7cc1bb13649cbcb195cefaf8f83a365e87d1c0cdacf9533555ebdbf1470cd3326680⟩,⟨3,0,0,0x61cebf0a3802460fab3d93fad9d804ea1ddc2e6fc7753e889b34cc0cea2671cff3c43e5ef85133e7f07c69b53f07cca7ba7418163dd7e33fa2d6fc6fd34eae8f2373d1d47b59d000⟩,⟨3,2,0,0x10c9f2b117a9f03cb9bdbb3dd2e1e7d9fdbbcdccd057ffac903ad54aee46c5c13b32a436e4f0bddf39b86ea4739de2f59e942b21706a3b451834788464350a65bed26bd6ef054e500⟩,⟨3,4,0x15816d34de93d9946dbd7cec2bd72d9905d3dfef9612a515eae7d0229a1057b408ca39576bdae202e7c050cdec582e3f55934724221d4f6a25e4550eaf3bd959d3e44074c6a67880,0⟩,⟨5,0,0x2909b166058ace48f4d5ffdb8dfacad2fbf7cf8ff2dd58bcd73a9f098cf85c28473661b3ac344249833b60568359388b932d4d6851179337f67f526d0e3b4b0f73ec3773c0aa2600,0⟩,⟨5,2,0x1961ad03fa5f30a3b8724891ae42ab1bfee9998ca10a81e69af0a612e9d3fd8c6087f92b83daebf529ac80cc563a644a200aca8e39e695659ce2a20d1c7b2f86fef022f5e02eaa80,0⟩,⟨7,0,0,0x47c25d7f188e0504b6da1502d2fdb0fc4834e8272feeebb219717098894af55b2b21ce139bb6f75b349911c8403c89a1af107adbaef9311d0076314168ee70feb93238eb7aaec00⟩]),
 (sj12_3_19,[⟨0,0,0x4f78de38dce5dbdb23ab14c348334fac5f0428825cdc947f790ea790619b37e0e1372b7c3ea50de873f8b19d876f55bd7f3af6ebb94d3de377ed9b6fec7724efec791f60e9fecd80,0⟩,⟨0,2,0,0x3b17944d1c914760298aadd7a02890f54a5645331bd38f6852f683466f4962a976fd50b3dbbb1d00c36d581ac98cad9bd1c42ca7de1aab9082734e0a2b519bed01c299a712011d40⟩,⟨0,4,0x5cb779b52180e8cca7866a9a5c3c703922ae4d576e3fee24341ebc50504a03227a3a54b37b087641a16074ebddec5fef81f2ae21b48425901a5311d9744b58bb6d79c3836de8e700,0⟩,⟨0,6,0,0x13a18a68b3abdd852d2c00c65c077061c737395906ee989723a928d1490e1d4caadb73411315737b93e34d96edc0e5d388f2c3f6f068d4b2e6eb802fb73d061bb7c49e7bf0dfe300⟩,⟨2,0,0x194756091f048009bfeb15a9f5cab20308f1eb80e76c495b622218a7c559864631792037100693f3b7fc5b3dedb6b580d4fef90865723f618fae53734d48ea2ff8d7d583390ecb00,0⟩,⟨2,2,0xaa1ef5c96214d60223cc308e1782c8f96f14f16b9ef952aa0a3f3368d09853f41b989d151fb7d665a808a70643282fb0681ed8f6c1dc98f049a868eb6f5c2c816374e82c56241ac0,0⟩,⟨2,4,0,0x12e7913a0277b01c3b825c44f099646618baa8cf0adc0ef382a591d5fa858b1ae34a3e63850cd18e90646061210c28ecc1b273603ae5c881b0c1286d5e4084ca40f7a73230141b00⟩,⟨4,0,0x30b4af312c5933cfc4065c2506dd45a0bd286b733405250d0f9583c2251175b004f6819540f9015bd8a8417c04bbf95db5d129acc55901d309ce1dc6c7a6eb3346467a461385c200,0⟩,⟨4,2,0,0x4468ffd6ffa07e124d82415207b6d10d34f561263f52593920409be6f86793f771f94a0bc11942707d2a4187f781a9c1abd8bb12eecda488e291d2f5aa1b9826641b0f6b3c7d9fc0⟩,⟨6,0,0,0x1c1b83a3fedb837a6f0e24c71a5a168be441581026febea1aa1cba7da4706ce2a89410a389f7b4fb8ee0efd38aadaaeadfe830e6746743844cdd130c1f1d0737b40c009dba18fb00⟩,⟨6,2,0x6c7a41a71d8d52b1243d941f2666308d0d06e28ad390df7dd76f11e6de1426d58a12d507802b63ad96c35ae5c09224596ac72f96819a9447658ccaf1e45706b001e6c31a2da4a40,0⟩,⟨8,0,0x21e43923835438a2b8528421b50b92bc4142de77ffa614bbc807d7e939520ca209e05142020a9fb36e992ab45b9b6d1dd429a1348abe0c7f1622606b0ccfe0c58d6532c5f736080,0⟩]),
 (sj12_3_20,[⟨1,0,0xb37d78a1ca589f4dc24d73a6acd888246ce4d2763af2b8c835a0ac72e37465da079ded11dcc9c5b46398ac5169817b65254e35620bc419ab8f28cc50a22bd37a75740d359b987880,0⟩,⟨1,2,0,0x109ee76c855f62313a8d443df92a63af7ef05b3b556423e525aaff8bd0a23173acd792c27adbb165cb270d8d8703d7600019570b770eda39f9ce1cd05452c278be42fcc7976a60880⟩,⟨1,4,0xb8476253089abd0f65a2d04f0459f4fae93b8fb89385b1c5b168c7e54e0daba8666d6dd2c3f3b45f3b4069ae16000ec7860f9c80b25a3b9bc60dba1e9767411f8aacf97450d8e80,0⟩,⟨1,6,0x53535fceffa47006ca6e210cc95fa28ca359ad263e708b6cf8433ca7a6843ee6d8835029baa281a9911fd3caefd32a525c819d9e420769a9714b1257976d641d571ee14120f8100,0⟩,⟨3,0,0,0x95ea281aeefe7567c2849ed38cf7dbc59295b8071c66762f1c9dc026267e9b6f80c15aaa4a15f1b15e3dd8099c7db3fe07a8ebffea504335b6ce8f14f77b45947c40a1c7d24d4600⟩,⟨3,2,0xcf0b2bf576bb57ebb6f6aba9ed35996376d622d49f50858ec1268e97b9926ce1722ed591e51bc7bfd40417a56d5a75c5d0aebb2efa25cf66c86e4f13f809d7cf93f9d13a4c3ecf00,0⟩,⟨3,4,0,0x1468e0a2be8d696cd4ffa56d943764c1621c8799118b234b2cefd6c61126f4e56cd16aa88edc915fef01b1a885989af196a56ff0964685babe29841050ecd861b047e86de371ea80⟩,⟨5,0,0x2bab017471fe12acd3f297e45ba7401b041e0a518325a078ac7888835186f40e8f10ebfbec6034c0ce028058857b24239399fc7d7f5d4791f36be1d98217b14b17827d155f26e700,0⟩,⟨5,2,0,0x1131d0850be6093ac1995da73df0dcf11b856964ceea5a71689643fa3347164a43717df15e280b0f80ee54f009f09862e2e4b2f9b227fa25d4d230d60748895b51517bf5ebde5e80⟩,⟨7,0,0,0x878d4eca75f5545216abce5e8b6753760dfe95a90abb31a10232f064a0cc1a64ffab43b895bb6679435d547e90349cc09556acc0ed390abfd7e0f2ce90016ab4316042aeb30be00⟩,⟨9,0,0xb1806e6e7030c89fa3e29ce31c9b8cc60900127d35f0c31bde3cc63e303a507e8c0da32bb4090cdafc43567d48dc735dd75aa69aa06446306f15e4dde36dd671aba8e1b39c2480,0⟩]),
 (sj12_3_21,[⟨0,0,0,0x300f82ec04f11017a85f4ca898352a3086305ca81feb1dc0cba70f59761ef4be03cb7e18a39d32d7eae1114213cd06087c1f58c0d6c492fb0fd5778334a154a23740cfe0bf8da00⟩,⟨0,2,0,0x1f9bf5280079e97ebe8ab5bc54503ae41b4b6761d1af400c3d90da4aa3f96b740523cc73618bc90e219ee0d5c71ab64b2f6a23f49e7b80bf1582c2d509c725e2a155b3db38b8bfc0⟩,⟨0,4,0x1e509da84306d4542fcf6038394fc4eb21d94c7c29dbb08a7e02e8d4f43773f4925f92ee0c453d64d2ee49aa3375a8c2211cbebde7cee60eab71664ba3d7a2a1baadd781797f6a00,0⟩,⟨0,6,0,0x521c6b32cb38bdd3ddee49bf142f99354ce51076980432d32fe3e157ccda46f0dc22f7b16e2ad6107761220f9b8c1c774b02c060fb0ec3fa05953b8cfaaf6f9bfacb4c7466bbd80⟩,⟨0,8,0x36c43f23aa0713b0f8f445c91f8a7f25abe0fa6fc257860aec3fee9587de04cad5319967345fa2a188e9b0a66113e277be1b1e05de23e262670e48d0387cb498dc283f52e8fd80,0⟩,⟨2,0,0x918b1e379e7ca49a06f57e59ea593da19a0262d60d6cd04b99a44645be8c8a961a946e334f7126e3ec186cc4a62ab1d5e4abcade37dbb9e4628442757622cec15f3f98c371286c00,0⟩,⟨2,2,0,0x1c2b2f827ed2b50e91e6bd6b78d1c8315f8a2c7421566a4b5b21d1691557aa9367c2f0d4ebb8961c581d9f85d03cdb94c762afb53986da707efef02ada81736a6baa07e448a47d40⟩,⟨2,4,0,0xc05a49ab0913f862233bdc8a8c975da01d55955a413093588e4bcaaf889074351f5495bdbbc0661f19ae5f8dcb442fc54725a40f84c2064e9ce9fe1d23205ae80292b343ddf8680⟩,⟨2,6,0x1ad2e068b15d026e862357a96482b6a837b857b90fc9b2cd349478e83f760318909e55553da2db7a7a8e985c4240ddd02daf4340435086ed69ca2254a72ef3cf034857a66da7500,0⟩,⟨4,0,0,0xa86fbefbfb48d2a23b4fcd079ae2d13815012fdb50f62c00516970a33ec0688cfd21bde5c3d6cf402ea688b207fff7e159fc3cffacfb01889827bc41a8ab1e521f7ad8c454005800⟩,⟨4,2,0x272348003d4280746cfcabc274c3f5665ca630a837ab9f8ac8d0d27db8593a838fc3320eeb34126add5431f03eb8325651e23d8aad7c9cdde4cea42c35a018af326f26682edb6dc0,0⟩,⟨4,4,0,0x28fee6253762f9b82bd309e4063865f5f925cd6906f28ccab254557aeafef91bbf31e62072e14bb2cc254d4851d4643f3aa925ff23c6790e351a60ce4e11863c1cdfbb5cc4c6d80⟩,⟨6,0,0x2bf6cef0c51c1c5d7493d9d2d19b76e7a3b8853fcb1cd989d123b664645f128a63ff2bbeb378046346dddb2220f48e96c8f4cfac64f9bf4e0394b9b36720feeb7e599fd4853e5400,0⟩,⟨6,2,0,0x3653bc2d9ca4e3a506fa8adbb85cff77ae6518552c199adfe052463fcfa5f0a57f744187d117eb31eea3a33540401f2272637659070d9b75cf5faab049cacbe01c7945fccfa40c0⟩,⟨8,0,0,0x2d70afc543303e3525a6c1cef579adf208ae8b33e4ee1b78a9185cc2e841b906954d18386fb27285bb2adf3b27f3190e8d3be1133ec5c1d8bc66e130ac63edf513c3753e3b68e00⟩]),
 (sj12_3_22,[⟨1,0,0x267cce4de784db80a8b1561de380714b6f1fe1848f590aac21ed95cfba1a2369e57d7d2abc9edf6547609be200e102f7ad067836d1d55cd3218397d547ca19f8bdf847a29730200,0⟩,⟨1,2,0,0xa9915d8815a8eb26bb776547334dd0b6bceb29de6825802c593228ca5484586b0d08408e31539050220c6989f6c17ff86c1f6bdc54247cbe8049a2c913145ba7aff3673b060d800⟩,⟨1,4,0,0x7a27322c8489eb51785f99255d195e289885c476418f0ca9819387775eb0e2d80ee36c027cc42eb6f5015ea59ce5664d202eadd75e65469999f070682a5f7851ae5c93e2b74a80⟩,⟨1,6,0xad19490744873c1f743eb78a3194b8795cadb5a8321d8b274045bd3200ecc63a8ea2e0f7fff699a9e76358de86b5fc541e4b819abf8cf2cb1f4122be07be4febb5125cc97db3c0,0⟩,⟨1,8,0,0x16c97efd9365ff1c4f3618f362ecb281d5447e7bf1c70aedeafda1754548b6dc80df32c7f00b11ae94aa1ac02066308a4f4191b41021f2b5e476483c8d19171d25d03a957cfa00⟩,⟨3,0,0x1547ddc2731bdd3eecd91c0c8558221938faa51b1954e2c90befb7c43c12a25477e1770447e3770ad14446ba00d39c9ad68130979ded999aa64295945e1f1bfc00d5a88a48636800,0⟩,⟨3,2,0xf9ebffbf79eb1f38caabdd034427717e4e7f17376ffdddd513afa165ec77bcdd1a83dc6a816248e603217fa90a5bf1481906f4ff823786dddf3937d14de67635e78983ec8876000,0⟩,⟨3,4,0,0x3805e33745e1115651e43ea81d3e257b37b139c7eeab78a3ce0ac3b3659ab04960e5caa7464a21c501fab0c3a258e27444130da9af00a1528f4cb98e711e07d722ff702a4b66c00⟩,⟨3,6,0x68531e8120ed2c5937ccff798528f0bf75714951944830b579a53f1fb76d0741fc632d1ba27f2f1d4375f55e7bbb1c26ec9b90f1ec2a96e91b54e2e1ccc03b2086eda36c7d2a40,0⟩,⟨5,0,0,0x1db68513b7b83b3500db9ba1d6a561d5df191e8fe42f3f94f2634e53091d17bb42814fa5dbb55a9681f40a073afced8ecfde24a419a8bf051f114b5de9b64524bed47d686016c400⟩,⟨5,2,0x2b212a56626c59123ebb5c67c9826d0b2c61d291586d86942aa90b116bb0ac995f6316ca181797a05dc2f2a5fa4d69fe76d494c7e8326158cf381a871be73b6b11a09e3a755800,0⟩,⟨5,4,0,0x5bf4d17cba41de23c40ca9b6eef8258409cc87dd487c6f132c53be19ac99b2be9c278924ae1f49e4bff6d3f5137bb2c652899beaee247f84a0b7806b7fd5718f565374f9e73980⟩,⟨7,0,0x7f3a0f516fa86916da99f00f2c49f0f9bebd19b8daec1f2f1ff72ec404c2c6f1f17175aa33b0ab63069d92b0c68afc8d75d5c47c39c5fabb18ee8449d0ff5eac80eede706104800,0⟩,⟨7,2,0x25c1b2a469a97770e508a087ee819796fc115691c41fbbab91d1825faaa1916333d3c05a5e0486121260731cd4a427afd9dc4ba9e8b6c959b6de8f0ba8c29358c5ed53d91ae000,0⟩,⟨9,0,0,0x9913fbe87348311d374fd78154caacd5379f9d1090ea3eb91c98cb7a67af547f43458a3a78b766a94905d28033000904f0d386303bd30552243608e0fc681b0bc6e04a04c3ee00⟩]),
 (sj12_3_23,[⟨0,0,0x2004912d8f3f308c16b48e7981410d9e9f935840c4095cde64f9f3f51d196bbbb52455653e15cddc6624b60c36ceb9d8ea4391a3f3f5f14fdc13b55bb691a840bd59aa1e2f208000,0⟩]),
 (sj12_3_24,[⟨1,0,0,0xb0f2429469a54175ea1233857a6fa019a992ff8d4566de60372c4333a0af6b4f5e980caebb0ea576929723991322b428ed16f70059bdb7f866542c125add853630c580168240000⟩]),
 (sj12_3_25,[⟨1,0,0xda1d6ab0ad9af71d1e0e961c942f343b4d192ea607e0afa3eecceaf322f7cce28f60cf44687098d03f6adfef3d72d3933f294f048dd1d183caebd482f1d4714778c1d984f3c8000,0⟩]),
 (sj12_3_26,[⟨0,0,0x3cbcc04a98035d26fc5bc43c9894d0729a31abb8e3051b4f0904cf4521b0a25ed51e6eb06d71ffad8e2733263a961ebd58f0b94ce0bebd6ef2f3f23aff60b355f79d07aa19a5a000,0⟩,⟨0,2,0x10e887cc43d51cd1c8738842ee8e211c4fa9c825ba86e4eb9b1c0b56eeaa06c1da843854f035852d37894c7dff1521e8479d90ea685b722b11190b9f547dea99ae238a3d4f7b9800,0⟩,⟨2,0,0,0x27088e235dc1ecc8e38babc32e13fe4bd11707ad6ae3848980117c203ca7c1b1b3d93f3c10b61e4e0c6ae19847be7a39c14975e210c3aaf8131e1ca3dcc1006f716f36f5179a2000⟩]),
 (sj12_3_27,[⟨0,0,0x5905d06ed3261f123a4ca70c7b999c5469047badf630f708bc5ebe9aa94ad182ff80af6975d6c350facb4b5dcb1004d7a49802f9a1178939c06f384f9f961096f88a319e64807000,0⟩,⟨0,2,0,0x17dd1b255906aa70674bc8003a0c2a1a8dce7532aba9a7392e3db3bc2517f1bb33fce2905f9e8cd88e1d143c87d2e336e835bb8fa747231e0fdb1d9a82bd5054f45f7254ef5d5800⟩,⟨2,0,0x21019b2c02e214e85ff0abfd121a1bb392d6eb169eab5d72c8aead72c5a81df95b94995e067b6685905fe778dcfad820e1d608220c40d351b4fd17608a42a395c76fb19ac8c01000,0⟩]),
 (sj12_3_28,[⟨1,0,0,0x3e740eb9fd324e5aee7f5e22340f03eed262eec13a663b1f1534536e0ecd215005a7dee0da64d28943e98cf710bc867d3da4fa20d19eb7bdbbc0ee2575857342832b65bee0b81000⟩,⟨1,2,0,0x38c0eae182b25fc9d3c7a4ed9fb6cecdd228ac85e1fff8842d60b42ad7e8333d2609f2b4a5b90a1800268eeb94cc2aceb7a025c97c2ae8f9c385896d914f3710ae5c28ddcfec000⟩,⟨3,0,0x1131a5985f9fa82b07acc3e9fbdcd6c31e444bbf3d0a5b48948311b8a26d9ec85629b9437e4c6d6df8fba94e850802381621da27779b50136f3ab186afbf8bcd2a0a47cefd45d000,0⟩]),
 (sj12_3_29,[⟨1,0,0x229af67f3f4a1461b3b2deabf3a1e4b6489dadd4e28b2f528276826aaf290599571824ebf81e22df9f511c2461ae52407a898f701d27f5b1b6ddb9cfb3266723221df8f00f516000,0⟩,⟨1,2,0x8b6a55dd452035ddddd88f16062f018a031ddfac4df954cbebfb4a2b18830165e1ead6384aed7593ea21159fb0c83659b4a6e40aaeb1624bc3d3db5366f31190feae05c8a8d64000,0⟩,⟨3,0,0,0x143bca1d6d9c48bbfa21295315ab68a4a3e010be585141d0d7bad4bd9652d137f2e9a1ca7ddbad7d9824f1123d20d9a940c0e4c2a9620179f617672960bc6004758387f711a72000⟩]),
 (sj12_3_30,[⟨0,0,0,0xd275610af34e12d0d41e7b0984e75496a18f088158060c834f15a656c67674be5447c0edb1db2977aee51606301309e4c99a51850f46b535787931f3bca722bce1f4fe2043a22c00⟩,⟨0,2,0x28c372afae26ea1040385fe3561dec47171e3dd61de372e30f60ed78faeea002ddda9e87d2481997bd1b146398d36119c243325914d258622a9d422ebc71d544d0e98fe480329800,0⟩,⟨0,4,0,0x50194ac1437f81778a65e6f722db1cfd55951d99886b5c9c20d68d021a9f3ae30e53852fa203d2aa7890dd56bbe3c76b7aa2f13f937eaa5a6590c95b8a880919e97968132e5e00⟩,⟨2,0,0x3bd06139848e01bb2db88a17ce4b3adcbf0383e34be5375e5b3bf0552ba12cfc44c7feaf46affcfa7d25861caa0e5de76a0bb38c374f21d822f7fc967f5d6f0f31d90f4657595800,0⟩,⟨2,2,0,0x73c314c54ce625154fffd3168a42d79f4bb53e5b2eb6f7b8019bf72009e4b01b839cbe3ea666bc63395d68fc58fe39af08a9249b0dc40b1ba6cd32cb6b33e614022919e64aaf800⟩,⟨4,0,0x58fc1a517ce993ad2a6f9b9eb5a6f5d1c494f85a6f0222d9f03b8944356ed7e9cb91b4caa094c0e1236eb756bf736ef775d779b79d6425c63de02cceacaec1b308e85f78e7bd400,0⟩]),
 (sj12_3_31,[⟨0,0,0x1c10d7d897311a30b66f613122c78bc4706fe246d008d9f551502e1cb4d4cbae4b598d479faf9851d8aeb37343563f5211e25aad0730ef6c3658f5f4d0fa8e78fa3793eb005e48c00,0⟩,⟨0,2,0x4dccd3f747f829787b8f9e25ad45103fb10c4a399701632c040a810edd4b961fd43b8f4c88461b1df23c228b1f9c5c0ae0945b735e758992397a765e920e6ce21735d24234410800,0⟩,⟨0,4,0,0x7b2349a6b1090210b7a5db1962578c71f38cb833b54d179018550897551f079f89bc5eb8f6f0fa1952387af2d30e32aa2251607b5e7b4f4c74368a012a808da56e9c34dc228b1e00⟩,⟨2,0,0,0xa51d95a79b6ba75153d95312357a8be30d4f460f4c75171e20e987771ea5950b05ab97ef87091ea6c64fa81bd8059b84613e06827952d3350cfb595927999aee98e2bd55ef1df800⟩,⟨2,2,0x9a75e96ea456506d485b47479a6c450f7ea5f0aa5f336740b0c8d33456c5ced58595b73045f30a1e1dd3400172ac985b26776f82a29c728c57ed481b440f696b00115a98d31af800,0⟩,⟨4,0,0,0x135791c4811a455f2b5efc86a9acc893661d42c6a2d23a92b80aebd0370a5728e7cc346f802c295e2108c2feb3dbf8f67700ac01876b6eeaf8c9666ce7d8608ed9a9c6911d691400⟩]),
 (sj12_3_32,[⟨1,0,0,0x16f16587cd14f1866dd74e8d63f99c183039a088e35d449b7c3651ae9c8e333ebe1ba149ef604de9834eb6de883d038479bce817e153373e0c767f18c507894a37774ae1d4538000⟩,⟨1,2,0x11441a3cd64b1127b08004152bb7b53c7892205189af68292f387f2799a351a644a9edaad58cb12f51615455dfeb0f22e87e85cd8e8ffa6504b35081878ff2f7f5abe4f302c09400,0⟩,⟨3,0,0x2be1744b447858c4fdce616f21c6e463a4e93027e5bfe7559d93a9a13c911a2be9614f1d1f0207ebf4ba8a6032880504365e84526d222ed5d8eee359ff91b566083b041c5247000,0⟩,⟨3,2,0,0x25822d7c14df91fa2914172a2cbf219d910d1883fcafdbf4869c4f42e1df5ab09e0482da2346862420322ab1aef9d5e6814e12d0ceba39647c58260e22afdb3164830122da0400⟩,⟨5,0,0,0x1ec7c04ea623c8a92fd675b0910b391318eb88d1069ab87086dfb99628f9316abaf28e6d70382b4466452119239519ca412148a62d57c46beb043e2860bfa2e9c9f2fe760a93000⟩]),
 (sj12_3_33,[⟨1,0,0x1ea4401dc771e604dd0efd14b2c0b7378dc0d5fd527dff3f66a9bd52b5440d43c93ad1778865a871b7c9e523371994c06761bff8a52a74528be1c03dd6ade4e462b522a4abd5a5800,0⟩,⟨1,2,0,0xacb263f40508686626b45c7c074bd3a92450f7c6a9009dd08fe3bed0436c50113fb7476723f1f47c4c146d79846fb02e57a443bd9fc65038b174d55b44fb28d1449ffd78ec94800⟩,⟨3,0,0,0xc433a3218ba3a09d2978800ad7c5fdf700a38821b075a8dfada6ab853fe1f373a2a7952dfdafb3126ffb6571cba73432bc84315c7e83990dedb72ba760bb70142fb15cfa88d9e000⟩,⟨3,2,0,0x6f3766ee12b122e23671324557320206ea474b8c374b9e7933e0d71d37bf99ffb131b7e8059148a11c7caa6d78dcf28e1446d1cb2d507813b94a30a7243d92a6b61f1e06294e800⟩,⟨5,0,0x19386edeb1375847860db1ec5f838cb82c226b9c5461a019ad65f74aea7d489b3e383c7de94e61b9f7e4843075551313b51728af905f13858b28d3468ec367fe0d7ff91a1e4ec800,0⟩]),
 (sj12_3_34,[⟨0,0,0x5d022a7bc56f093384e1861c8e16d5ea86d6e55c79d7d1c6d28de827af346b6c437847819b566147c36da704468c2507d038c1105b9e843501efdf5a0106790735b549c313b70c00,0⟩,⟨0,2,0,0x1c5bf6fcb3a7028d4824c44fa91ea0b7fdb601b7f333b5293da103bb78e8d0d555019ce52596bb4034780a75e720c091c25350659af4258cc62e8d9827598991b9f233a68dd5d000⟩,⟨0,4,0x9bc65ee76ebb7a9d61c7528eb1f132732accfc64b123ca2bfa907d88372b826ba4dfd584358572a7dc68be56a446fd3dcb85871316d70f35c0b8eab25b9abb0029e2ca2a548800,0⟩,⟨2,0,0,0x8bb81307af9a063db09ba212b70d00855c97ed9fbc8f48998205a7adaf1815279fd9d7d0bd926b1d1dd58b9e638420e0d66d40997d001ee34540cfa3d5dac3138bcd13ba5955400⟩,⟨2,2,0x143714013b1f3c3b0c1a4d769f4b4e7c81ed602ab3f9fb64497be9052325fb5f86a46756b005a354c18d4c62647ab7ee1d6ac340a876c5f1ef6a4e1cd009bf17cd7a200055cb800,0⟩,⟨4,0,0,0x9e620d44f099930d0e54c79079ab6dab9332acaa863ed9494360a19ad48eca0b92b0a86e9039fbc66baee0460c224e2a43a2b274b2c0a3799f4b485d8101a50fbe406adac62fc00⟩,⟨6,0,0,0x3bfbb6b985ff2dc9790c36fd1a5723506a8734ac11ed1dc6486cf68ff95bc43ed4ffaf3072cb744d5d71c27da9038a89dd88689507428488569bb7f3a19c08a999b9b22ef23c00⟩]),
 (sj12_3_35,[⟨0,0,0,0x68a1d3b8ec6b2bdf05f0800cc8faa5972f41378097d7be0cb1a21c3b4ff38ce86d8b04551ea52ef7e211d4896027de31774f7b580c9ea1352715e0a7280071fd772c0d586b765000⟩,⟨0,2,0,0x7df442dbfb85898f0a63f6c403e6ee486bec951157e60df3f4477d2097f48cd8fc917b9a422bdfee71c600be3165f64c565160d2023ff8aaa110d6dbd75468b824a45a69b2675c00⟩,⟨0,4,0x24aca10f5381fd63dab19e3a6d5da3e3dbb4a2e38afb06993f5ae03cf8ba6f65139d227f12dbf095ee4ffa0c2e3eea83654a8ed70c7f59300afd03d7b6d90c1ea5e8b78681f77800,0⟩,⟨2,0,0x77973d2add10f399ad804b00366030391720ab67b567d32762492e6b595deb78b66611b659eec9f8bfc71a14d433ad27c525277f8ec2ea093cbfefa555483f12cf6d9843213ab000,0⟩,⟨2,2,0,0x162325483766930bb070efe54986601664a531371fe0f9b4a99443552456f49b87f02366f32a515f0cf0d9cbd6c5f41a34a3f22c87bf4eba9797a971c3b68d052e5e30c5a24a4c00⟩,⟨4,0,0,0xfabac76bfbfd89cb68dd3bf0930ee6e3e4102b830c35757a1edcf723fdfa3e67d5e8db48c14b640ba9e77924381343012e6148ea7021dc67dca174d22de1d655d781c419a93f000⟩,⟨6,0,0x4615a685edcb2d903ccfa09b6e52ab47f2abee6687ee5b943c23b468c2348441312b8a9de72a3a77fed5c74247270bdaca6719404f4c3c2b9f8103b76652527d13a3da9c82c1000,0⟩]),
 (sj12_3_36,[⟨1,0,0xe3ee546d300d11bc60f85fa2e8cb655a68703ac9a7fd9fd7ee21951a7d0e6a9f5a4678e7a82bf9460e9119b109c2103648ac6fbea0ec842e60decbeebe2aa9255d717c8a92c2000,0⟩,⟨1,2,0,0x11fa7b5e7382bffa3223aaf78755440ba08fa07a807c018fb0d68cdba9cf77703be51d73087ece9244a56f5e675cc7e49b899f82556df89aa32c62eee02b443bae1e187696efcc00⟩,⟨1,4,0x40afc0efec1d931c6316f4f54a774f78296ba420c553555ab9a4eca89b0030fb59dc72008de8d78fc858c5e0e8f7450241c0d010bf5d236a7f168a6789530a3662b3ae188ea7000,0⟩,⟨3,0,0x1b7e0eee6d02dd55300928cfdaa47e4663318bd8eee92d1c5032c17d6868c03fe168453e30df3d606c03ae992f776a7078fb1582d7ce253ee652ccfb690d2bbecb57d2679e2f0000,0⟩,⟨3,2,0,0x6c544db8584263a6945e9e0142c30d95ae44dc588147f7b4223caa2ca839d967159abcf3282e14a33769498fdad771d7b4672e6907b9199fa1f67b86d4e8d9ddbc059df8aa86400⟩,⟨5,0,0,0x26189606e8c0deb5d3324fc11cbed7e17ee4643a9213b12afe0f139daaf4753fda4562d623761760373d2e8becf50beda2764fda20873efbdbc45de775aaf8702748eeb54ae2000⟩]),
 (sj12_3_37,[⟨1,0,0xe25d0399ce8db69f035cdcb4cb5e582cb531538baa42fdc00575abe3438151ca3a5d61c1b9da96071302da2d44830c8f75117ad8e52d47ba45f28371abaed62e2f0646fff7a2000,0⟩,⟨1,2,0x2c90fbc0e9e802aab593e8b43b017418fda0d83730acc87f5c3eaefd2937b0d778d61c0dc9601523cd5632b4c4d5478fd03d9d61718456fb4c585ec3856deaf1ad6e8b393d81dc00,0⟩,⟨1,4,0,0xdeb736a474f29b07541c59f1422d7cb98e8631905ab4277ee9c81c739d5140d90801640f1014bf3d0f564d0b11abc83de1710d3f48155155dd4c91180cc0250db2a179748074800⟩,⟨3,0,0,0x5b0402ce1c41d302804183e189ded5ebb529d80d3cdefc189c2dc2b9bf4931576c492d52fd689b0c8b6550bc29d304db82f08631733523ea6a112da3a2b70fb4c37a574a1fab0000⟩,⟨3,2,0x1af8b896028eaf8d74187a31609a7957b3776a03f4d9b2aaaaae8bb387ef05edf999ba2d133d770f4868c6765e6415b56b4c0a7771692f0520ad3ec394903e418cd1ed248ad8b400,0⟩,⟨5,0,0x4108c78fcfab0ee9b1b52e5afcd796ba041868abd650eb28914aeaa4b99382108e9d6aac6f5bb026a1667d33af9466cb2a65b81cddd28c5c555c42e9a4bef4a89d4668a67dde000,0⟩]),
 (sj12_3_38,[⟨0,0,0xb753c1f6ea4e6dae2299538501c6bb0789d7c7e1237740c901d1e5abdaeaedb2b403e4ae186091626c4c767bfce1807ae30b61646d2c63bfe599007fc8913bb5333ed62117aa000,0⟩,⟨0,2,0,0x354a0e2b05374642d84ac5484eac1aa650c5b8a6d923b391f8813d8a3ad597f7dbdbcbe06a8253fcda7c52726d5db05027bef5f70dfbabfc921e2bfd90c44f1a5c4f2796e46ab00⟩,⟨0,4,0,0x1794266b169df12e5f875eb25fbeeaf1a0381ad0931823f6141328ff847996ba49bb34eb32081e032ab601475c4eff0b52e34cac6aadd4e495f7206db8334ae8b82200c1f01ce00⟩,⟨0,6,0x60ddd14c591e61bc828ec394d18f9996bfd6a4997a1f2e74de323c5504c4f820810af9cb2e902515955fc026c956daea0dd9af0c8ef7dd4b859ca48b44f2c382404ccee26e0c00,0⟩,⟨2,0,0,0x78ce5cb9e7183eebcda8c83a0dcfa4f0b97f867e8e73e0033f148177ca894e1d97360c08633d1c0e6c06d958aecb1003a53bc34446583987027918ffdf822318517981de6942000⟩,⟨2,2,0x9f84bbba08595d345b5391e63208a832dbe6e34c8ef7e7fb418112bd72121ea78e06cd871982d26246858d4f0ca2b84731629cb34b575dc5e7248ba2dbe928d7c12b298c561be00,0⟩,⟨2,4,0,0x1a7d2f1f818a6ca74fccb875bce025ec819f253b926fbf1f31fd130585258ca62db110d2d74444b880e6f599d4574e4fc2a23fb7560c37ab50a5463bfd9a14cdf876ac48e6aa800⟩,⟨4,0,0,0xa1e36dcf8640560478ea13610649b5901afaf5f206c1b9e8a8a2c67442d785cb524f4bc3dfb43d5085a9ec6b0d67c2ad92bfa7f52c841a6b42be604dd4d447dfd15fab1f71da000⟩,⟨4,2,0x151c4554774d74aaa596d7c157a109e3311d7036867b02fe3e374d77e4bdca2a0f38fe2294b2c8c0beb7627b51b80d00bf3db1836d4955f6f84e48b86cc241c13deff21d86e2d00,0⟩,⟨6,0,0x956fdd0ee5736503fb12ae0a0054fc77e7dcfc75d7fb0db566878f39378ce45aa16e3c56770f4002a00a70597ddc781e20690c5f43cbe20a9cd62776c7447cd7d8812dbec92000,0⟩]),
 (sj12_3_40,[⟨0,0,0xcab4dba3d1564db3e245daa4a07eed249d2cc64e6c07da913f371d1574c7229b1d1bd255284c46f528412be77b517306c1902f9a5c454c7ce2e19bf65f1fe83bbb0050e56bdc0000,0⟩]),
 (sj12_3_41,[⟨0,0,0x753e78573aae71d543283749cf05988a0adb0396d5b15af7393fa290ae1b1a3f064e8b9f1b85569e0f667d925b5dcd39ac7a883b2cb9349e2985d9ab540624dfd785bc89df770000,0⟩]),
 (sj12_3_42,[⟨1,0,0,0x366b62c5ed30f38aa28cd581443f0f2ca604795e2faa97fa41adb881e652533e212bffb4070b45741252c9da3f176fa404e1364783b408a484553c15f64aaf7ea43bff95da880000⟩]),
 (sj12_3_43,[⟨1,0,0x27a706f5eaa8b681d79fd2e5c511eb577113d98b5a6c8503e3d71a758abdd45adef9d97f537bdd08f2d11d7dbe548bdb0500b728f063613e03a9dd44d6aecc87b8c80a9712e58000,0⟩]),
 (sj12_3_44,[⟨0,0,0,0x2f234adfe82d3a86b1873ac8d9b9e68944a4506f1d417a02be20a0f28f8f481eb3c4eb4b4fab4e49c3a3cb59c479bf567bf8f82bc449fe6a0933c87ae87a6f7ab775ea83bb708000⟩,⟨0,2,0,0xa83d35172e68bc434510147e05cc4fb1781666311d96c7896d66354dd92e1a715d8e91f6e7fcfa5dc926e14e9bdb77f3906a1db56007133f93eae99fea04d86796eadf6e3306000⟩,⟨2,0,0,0x3362e2eec92755a25ed5eb1e34f43c28660a601fadf385b2ad51600468156a99173b98f72d403f6a8446a8b9e7ff0ecbddf9a69dd30fdde68081a29eec95b6870d59643bf06f0000⟩]),
 (sj12_3_45,[⟨0,0,0x50ed1e28ed86fc7ff5aae0839558413efac3421aaad1128a5cb302cfaefc1977d7e90d9b7393639946e090b4fd377dc27eb4b82fbbd00459bb0612172a9ba6f92d024cc5dac90000,0⟩,⟨0,2,0x6cc4509c506dee0ba60dd88d707e31fdf9669d7bce90f22ed6b13fb3acfffde520fc6fb8eb570cd00084cd48367042f65d6a3abfc017d1ae99824338a14d187ce2cd47e1b40c000,0⟩,⟨2,0,0x8fda2981ec3a97bc6abec3a6f01e1e8f4d36b2e724b6c7627bf183e485f24dc41b5919f8f6ed26354fe717c1910193f0fb705e662be3955867bf7a6863b371b140ae0868ec508000,0⟩]),
 (sj12_3_46,[⟨1,0,0x41cccfdcc9ab2aaa8883c2face5185249dec1f5c32e3078882e6fad6958e876dd5c2af9b66accc7397c7e8b939fe35fa15f4e211b5da1932a8fdc8a5659f001ff63d7c93f422c000,0⟩,⟨3,0,0,0x844840db53133187e7037ae731d39278bc2a220c44607ef9d8b4e5e2dac29817c500c3bb0ae072880080ba38e51c42e5a9d6e41f0e7a608f5050d72756732b2b6c88e343e0fc000⟩]),
 (sj12_3_47,[⟨1,0,0,0x9e25f81307e21463e25c3fa04d2fbd907c21e609153492dcadc77e0fdee8fc6101badb23e2ad8505d0b5e9c7faa3f15a8a0e94d9851b1087a72bf08e0f42678ad7a4266749e64000⟩,⟨3,0,0x21315d0390bf200946cf07274f2fb1aa4bd947a37f32e55ebfbdd9b2dd61048e229b64132315d83c45177d83010a583079af52498a91daff93d36b1b500a7050537b4ba533134000,0⟩]),
 (sj12_3_48,[⟨0,0,0,0xa1dd1ffd15a733e83594c4a917a0f3571a92c591215a684152d4e71478b9fb9e81885d320f5b2680e985735cd6cbcfff3ef648369e166c4e0efdff24d43369b6da465ee42520000⟩,⟨0,2,0x8a9b0e7eb29241f929c7901db78ec4723bd6d12fd221b916ea687d103ac5d352b8cb03b866cc66de457b359efeb081a731757b768175c8ae55d69bb5398da2837b35d0bc6858000,0⟩,⟨2,0,0,0x12f2a8bbd3993b2e623f218e7151d89ec9b5eb8520257837f7944f7c2ab42c7378a33141d3d56efb6fe86ce5a7d60acf8e0c8eb93e8473e8c710a4f151fad77879090a29fa7a0000⟩]),
 (sj12_3_55,[⟨0,0,0,0x96359ef91a39563edcef05e12cc879d7c5814a7869fdc85cb4bbfb50cdca2e99f59f0942ab405ceb7d011a4ed8a539332a81111fdf109d1ae71a2e9a515b1289529a57fcb840000⟩]),
 (sj12_3_56,[⟨0,0,0x712d6a51824d938fcfa9bafea79f0a65a5a7a6429b15ab949be6b6597ff262b9336600540cd8cff53ee8fd86a8ef04a8b817b1a99098d5b09e77fa4aa544bd68ba7fa871c5f0000,0⟩])]

def idc4 : Cert := build 12 3 2 4 1 4 (coeff4_0)
def offset4 : Grid := ⟨744,5,[0,0,1,3]⟩

end JSP773.Sm
end

/- SmallCheck004 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def ib4 : Bundle := ⟨⟨4,3,12,3,2,4,1,4,9,8,7,6,false,false,7,-6⟩,idc4,offset4,5,1,0,15,[]⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem rules4 : basic ib4=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem slope4 : intervalTest ib4=true ∧ rootTest ib4=true := by decide +kernel

theorem ready4 : Ready ib4.head ib4.cert := interval_ready rules4 slope4.1 (.inl slope4.2)

end JSP773.Sm
end

/- LocalConditions004 -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def listM4 : List Part :=
  (blocksG idc4 (gridSideF idc4 4) (gridSideG idc4 3)).filter fun d =>
    decide (d.1.1 ≤ 0 ∧ d.2.1.1 ≤ 0)
def markM4 := submark offset4 idc4 (gridSideF idc4 4) (gridSideG idc4 3) 5
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark4p0 : ((listM4.drop 0).take 55).all markM4 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark4p1 : ((listM4.drop 55).take 55).all markM4 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark4p2 : ((listM4.drop 110).take 55).all markM4 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark4p3 : (listM4.drop 165).all markM4 = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem trialMark4 : sampleMarks offset4 idc4 4 3 5 = true := by
  change (listM4.drop 0).all markM4 = true
  rw [← List.take_append_drop 55 (listM4.drop 0), List.all_append, trialMark4p0, Bool.true_and, List.drop_drop]
  change (listM4.drop 55).all markM4 = true
  rw [← List.take_append_drop 55 (listM4.drop 55), List.all_append, trialMark4p1, Bool.true_and, List.drop_drop]
  change (listM4.drop 110).all markM4 = true
  rw [← List.take_append_drop 55 (listM4.drop 110), List.all_append, trialMark4p2, Bool.true_and, List.drop_drop]
  change (listM4.drop 165).all markM4 = true
  exact trialMark4p3

end JSP773.Sm
end
