import Conjectures.TriangleLogSaving.Je09.Base

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset

def localTag (r : ℕ) := rb r &&& (2^1120 - 1)
def tripleRule (x : ℕ) : Prop :=
  (∀ p ∈ parents x, ∀ q ∈ parents x, p ≠ q → rb p &&& rb q = 2 ^ x) ∧
  (∀ p ∈ parents x, (∀ r ∈ C x, par r = p → r = p) →
    ∀ q ∈ parents x, q ≠ p →
      ∃ r ∈ C x, par r = q ∧ 140 ≤ r ∧ (R r).card ≤ 2) ∧
  (∀ r ∈ C x, ∀ t ∈ C x, r ≠ t → localTag r ≠ localTag t ∨
    (1124 ≤ r ∧ 1124 ≤ t ∧ rb r ≠ rb t)) ∧
  (∀ e ∈ insert 1131 (C x),
    ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧
    ∃ t ∈ C x, 5 ≤ t ∧ t ≠ e ∧ rb r &&& rb t = 2 ^ x)

instance (x : ℕ) : Decidable (tripleRule x) := by unfold tripleRule; infer_instance

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert0 : ∀ z : Fin 120, tripleRule (0 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert1 : ∀ z : Fin 120, tripleRule (120 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert2 : ∀ z : Fin 120, tripleRule (240 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert3 : ∀ z : Fin 120, tripleRule (360 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert4 : ∀ z : Fin 120, tripleRule (480 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert5 : ∀ z : Fin 120, tripleRule (600 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert6 : ∀ z : Fin 120, tripleRule (720 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert7 : ∀ z : Fin 120, tripleRule (840 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert8 : ∀ z : Fin 120, tripleRule (960 + z.val) := by decide +kernel

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma triple_cert9 : ∀ z : Fin 47, tripleRule (1080 + z.val) := by decide +kernel

lemma triple_cert {i : ℕ} (hi : i < 1127) : tripleRule i := by
  by_cases h0 : i < 120
  · have h : tripleRule (0 + (i - 0)) := triple_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 240
  · have h : tripleRule (120 + (i - 120)) := triple_cert1 ⟨i - 120, by omega⟩
    rwa [show 120 + (i - 120) = i by omega] at h
  by_cases h2 : i < 360
  · have h : tripleRule (240 + (i - 240)) := triple_cert2 ⟨i - 240, by omega⟩
    rwa [show 240 + (i - 240) = i by omega] at h
  by_cases h3 : i < 480
  · have h : tripleRule (360 + (i - 360)) := triple_cert3 ⟨i - 360, by omega⟩
    rwa [show 360 + (i - 360) = i by omega] at h
  by_cases h4 : i < 600
  · have h : tripleRule (480 + (i - 480)) := triple_cert4 ⟨i - 480, by omega⟩
    rwa [show 480 + (i - 480) = i by omega] at h
  by_cases h5 : i < 720
  · have h : tripleRule (600 + (i - 600)) := triple_cert5 ⟨i - 600, by omega⟩
    rwa [show 600 + (i - 600) = i by omega] at h
  by_cases h6 : i < 840
  · have h : tripleRule (720 + (i - 720)) := triple_cert6 ⟨i - 720, by omega⟩
    rwa [show 720 + (i - 720) = i by omega] at h
  by_cases h7 : i < 960
  · have h : tripleRule (840 + (i - 840)) := triple_cert7 ⟨i - 840, by omega⟩
    rwa [show 840 + (i - 840) = i by omega] at h
  by_cases h8 : i < 1080
  · have h : tripleRule (960 + (i - 960)) := triple_cert8 ⟨i - 960, by omega⟩
    rwa [show 960 + (i - 960) = i by omega] at h
  have h : tripleRule (1080 + (i - 1080)) := triple_cert9 ⟨i - 1080, by omega⟩
  rwa [show 1080 + (i - 1080) = i by omega] at h

lemma geom {x : ℕ} (hx : x ∈ D) : tripleRule x := triple_cert (mem_range.mp hx)

lemma meet_at {x r t : ℕ} (he : rb r &&& rb t = 2 ^ x)
    {y : ℕ} (hr : y ∈ R r) (ht : y ∈ R t) : y = x := by
  have h : (rb r &&& rb t).testBit y = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
    exact ⟨hr,ht⟩
  rw [he,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm

lemma private_meet {x : ℕ} (hx : x ∈ D) (e : ℕ) :
    ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧
    ∃ t ∈ C x, 5 ≤ t ∧ t ≠ e ∧ ∀ y ∈ R r, y ∈ R t → y = x := by
  have ha := (geom hx).2.2.2
  let f := if e ∈ C x then e else 1131
  have hf : f ∈ insert 1131 (C x) := by by_cases he : e ∈ C x <;> simp [f,he]
  obtain ⟨r,hr,hp,he,t,ht,hq,he',hx'⟩ := ha f hf
  have hh {a} (hm : a ∈ C x) (hn : a ≠ f) : a ≠ e := by
    rintro rfl
    exact hn (by simp [f,hm])
  exact ⟨r,hr,hp,hh hr he,t,ht,hq,hh ht he',fun _ h j => meet_at hx' h j⟩

lemma distinguish {x : ℕ} (hx : x ∈ D) {r t : ℕ} (hr : r ∈ C x) (ht : t ∈ C x)
    (h : ∀ y, y < 1120 ∨ (1120 ≤ x ∧ x < 1126 ∧ y < 1126) →
      (y ∈ R r ↔ y ∈ R t)) : r = t := by
  by_contra hn
  rcases (geom hx).2.2.1 r hr t ht hn with bad|⟨ha,hb,bad⟩
  · apply bad
    apply Nat.eq_of_testBit_eq
    intro y
    apply Bool.eq_iff_iff.mpr
    simp only [localTag,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      bit,decide_eq_true_eq]
    exact ⟨fun w => ⟨(h y (.inl w.2)).mp w.1,w.2⟩,fun w => ⟨(h y (.inl w.2)).mpr w.1,w.2⟩⟩
  have info {a} (hca : a ∈ C x) (hle : 1124 ≤ a) :
      1120 ≤ x ∧ (1130 ≤ a → x = 1126) ∧ (x = 1126 → 1130 ≤ a) := by
    obtain ⟨hi,hm⟩ := col_row hx hca
    have he := ((row_info hi).1 x hm).2.2
    exact ⟨he.1 hle,he.2.2,fun hx' => le_of_not_gt fun ha' =>
      (he.2.1 hle ha').ne hx'⟩
  have h1 := info hr ha
  have h2 := info ht hb
  have h3 : r < 1131 := mem_range.mp (col_subset hx hr)
  have h4 : t < 1131 := mem_range.mp (col_subset hx ht)
  have h5 : x < 1127 := mem_range.mp hx
  have hl : x < 1126 := by omega
  apply bad
  apply Nat.eq_of_testBit_eq
  intro y
  apply Bool.eq_iff_iff.mpr
  rw [bit,bit]
  by_cases hy : y < 1126
  · exact h y (.inr ⟨h1.1,hl,hy⟩)
  · exact iff_of_false
      (fun w => hy ((((row_info (col_subset hx hr)).1 y w).2.2).2.1 ha (by omega)))
      (fun w => hy ((((row_info (col_subset hx ht)).1 y w).2.2).2.1 hb (by omega)))

end TLS09
