import Conjectures.TriangleLogSaving.Jr16.Chain
import Conjectures.TriangleLogSaving.Je09.Geometry
import Conjectures.TriangleLogSaving.Je09.Covers

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

def privB (i : ℕ) : Bool :=
  Nat.ble 5 i && (!(Nat.beq i 70) && (!(Nat.beq i 84) && !(Nat.beq i 98)))

lemma privB_iff {i : ℕ} : privB i = true ↔ isPriv i := by
  simp only [privB,isPriv,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,
    ← Bool.not_eq_true,Nat.beq_eq]

lemma child_priv {r : ℕ} (h : 140 ≤ r) : isPriv r := by
  unfold isPriv
  omega

def sepRule (x : ℕ) : Bool :=
  (1131 :: cols x).all fun e =>
    (cols x).any fun r => privB r && (r != e && (cols x).any fun t =>
      privB t && (t != e && ((rb r &&& rb t) == 2 ^ x)))

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert0 : Checked sepRule 0 161 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert1 : Checked sepRule 161 322 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert2 : Checked sepRule 322 483 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert3 : Checked sepRule 483 644 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert4 : Checked sepRule 644 805 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert5 : Checked sepRule 805 966 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma sep_cert6 : Checked sepRule 966 1127 := by
  apply checked_range
  decide +kernel

lemma sep_pass : Checked sepRule 0 1127 :=
  (Checked.merge (Checked.merge (Checked.merge (Checked.merge (Checked.merge (Checked.merge sep_cert0 sep_cert1) sep_cert2) sep_cert3) sep_cert4) sep_cert5) sep_cert6)

lemma private_meet {x : ℕ} (hx : x ∈ D) (e : ℕ) :
    ∃ r ∈ C x, isPriv r ∧ r ≠ e ∧
    ∃ t ∈ C x, isPriv t ∧ t ≠ e ∧ ∀ y ∈ R r, y ∈ R t → y = x := by
  have ha := sep_pass x (Nat.zero_le x) (mem_range.mp hx)
  let f := if e ∈ cols x then e else 1131
  have hf : f ∈ 1131 :: cols x := by by_cases he : e ∈ cols x <;> simp [f,he]
  have h := List.all_eq_true.mp ha f hf
  simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,privB_iff] at h
  obtain ⟨r,hr,hp,he,t,ht,hq,he',hx'⟩ := h
  have hh {a} (hm : a ∈ cols x) (hn : a ≠ f) : a ≠ e := by
    rintro rfl
    exact hn (by simp [f,hm])
  exact ⟨r,List.mem_toFinset.mpr hr,hp,hh hr he,t,List.mem_toFinset.mpr ht,hq,hh ht he',
    fun _ h j => meet_at hx' h j⟩

end TLS09.J16
