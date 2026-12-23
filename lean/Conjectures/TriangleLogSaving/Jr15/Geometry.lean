import Conjectures.TriangleLogSaving.Jr15.Base
import Conjectures.TriangleLogSaving.Jr15.GeoCheck

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

lemma meet_at {x r t : ℕ} (he : rb r &&& rb t = 2 ^ x)
    {y : ℕ} (hr : y ∈ R r) (ht : y ∈ R t) : y = x := by
  have h : (rb r &&& rb t).testBit y = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
    exact ⟨hr,ht⟩
  rw [he,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm


lemma geo {x : ℕ} (hx : x ∈ D) : triplet x = true ∧ sepRule x = true ∧ freeRule x = true := by
  have h := geo_all x (Nat.zero_le x) (mem_range.mp hx)
  simpa only [geoRule,Bool.and_eq_true] using h

/- Any two points can be avoided by a row of column `x`. -/
lemma miss_two {x : ℕ} (hx : x ∈ D) {w z : ℕ} (hw : w ≠ x) (hz : z ≠ x) :
    ∃ r ∈ C x, w ∉ R r ∧ z ∉ R r := by
  have h := (geo hx).1
  simp only [triplet,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,ha,b,hb,hab,c,hc,hac,hbc⟩ := h
  by_contra! hn
  have ka := hn a (List.mem_toFinset.mpr ha)
  have kb := hn b (List.mem_toFinset.mpr hb)
  have kc := hn c (List.mem_toFinset.mpr hc)
  have w1 (h : w ∈ R a) (h' : w ∈ R b) : False := hw (meet_at hab h h')
  have w2 (h : w ∈ R a) (h' : w ∈ R c) : False := hw (meet_at hac h h')
  have w3 (h : w ∈ R b) (h' : w ∈ R c) : False := hw (meet_at hbc h h')
  have z1 (h : z ∈ R a) (h' : z ∈ R b) : False := hz (meet_at hab h h')
  have z2 (h : z ∈ R a) (h' : z ∈ R c) : False := hz (meet_at hac h h')
  have z3 (h : z ∈ R b) (h' : z ∈ R c) : False := hz (meet_at hbc h h')
  by_cases a1 : w ∈ R a
  · exact z3 (kb fun h => w1 a1 h) (kc fun h => w2 a1 h)
  by_cases b1 : w ∈ R b
  · exact z2 (ka a1) (kc fun h => w3 b1 h)
  · exact z1 (ka a1) (kb b1)

/- A row number that is either `e` or not in the column. -/
lemma stand_in {x : ℕ} (e : ℕ) : ∃ f ∈ 2962 :: cols x, (∀ a ∈ cols x, a ≠ f → a ≠ e) ∧
    (f = e ∨ e ∉ cols x ∧ f = 2962) := by
  by_cases h : e ∈ cols x
  · exact ⟨e,List.mem_cons_of_mem _ h,fun _ _ h => h,.inl rfl⟩
  · exact ⟨2962,List.mem_cons_self,fun a ha _ he => h (he ▸ ha),.inr ⟨h,rfl⟩⟩

lemma private_meet {x : ℕ} (hx : x ∈ D) (e : ℕ) :
    ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧
    ∃ t ∈ C x, 5 ≤ t ∧ t ≠ e ∧ ∀ y ∈ R r, y ∈ R t → y = x := by
  obtain ⟨f,hf,hh,_⟩ := stand_in (x := x) e
  have h := List.all_eq_true.mp (geo hx).2.1 f hf
  simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Nat.ble_eq] at h
  obtain ⟨r,hr,hp,he,t,ht,hq,he',hx'⟩ := h
  exact ⟨r,List.mem_toFinset.mpr hr,hp,hh r hr he,t,List.mem_toFinset.mpr ht,hq,hh t ht he',
    fun _ h j => meet_at hx' h j⟩

lemma core_bit {e p z : ℕ} (hz : z ∈ D) : ∀ {l : List ℕ},
    (∀ r ∈ l, par r = p → r ≠ e → z ∈ R r) → (coreOf e p l).testBit z = true := by
  intro l
  induction l with
  | nil =>
    intro _
    have := mem_range.mp hz
    change (2^2958 - 1).testBit z = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact this
  | cons r l ih =>
    intro h
    have hh := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    change (if par r = p ∧ r ≠ e then rb r &&& coreOf e p l else coreOf e p l).testBit z = true
    split
    · next hc =>
      rw [Nat.testBit_and,Bool.and_eq_true,bit]
      exact ⟨h r List.mem_cons_self hc.1 hc.2,hh⟩
    · exact hh

/- Two parents of `x` with rows free of `e` and `z`, or a row of size two. -/
lemma escape {x : ℕ} (hx : x ∈ D) {z : ℕ} (hz : z ∈ D) (hne : z ≠ x) (e : ℕ) :
    (∃ r ∈ C x, r ≠ e ∧ z ∉ R r ∧ ∃ t ∈ C x, t ≠ e ∧ z ∉ R t ∧ par r ≠ par t) ∨
    (e ∈ C x ∧ ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧ z ∉ R r ∧ (R r).card ≤ 2) := by
  obtain ⟨f,hf,hh,hf'⟩ := stand_in (x := x) e
  have h := List.all_eq_true.mp (geo hx).2.2 f hf
  rcases Bool.or_eq_true_iff.mp h with h|h
  · left
    have key {p q : ℕ} (hp : p ∈ parents x) (hq : q ∈ parents x) (hpq : p ≠ q) :
        (∃ r ∈ C x, r ≠ e ∧ z ∉ R r ∧ par r = p) ∨ (∃ r ∈ C x, r ≠ e ∧ z ∉ R r ∧ par r = q) := by
      by_contra! hn
      obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
      obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
      have h1 := List.all_eq_true.mp h p (List.mem_toFinset.mp hp1)
      have h1 := (Bool.or_eq_true_iff.mp h1).resolve_left (by rw [Nat.ble_eq]; omega)
      have h1 := List.all_eq_true.mp h1 q (List.mem_toFinset.mp hq1)
      have h1 := (Bool.or_eq_true_iff.mp h1).resolve_left (by rw [Nat.ble_eq]; omega)
      have h1 := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp h1).resolve_left (by simpa using hpq))
      have side {s : ℕ} (hs : ∀ r ∈ C x, r ≠ e → z ∉ R r → par r ≠ s) :
          (core x f s).testBit z = true := by
        refine core_bit hz fun r hr hs' hrf => by_contra fun hzr => ?_
        exact hs r (List.mem_toFinset.mpr hr) (hh r hr hrf) hzr hs'
      have h2 : (core x f p &&& core x f q).testBit z = true := by
        rw [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨side hn.1,side hn.2⟩
      rw [h1,Nat.testBit_two_pow,decide_eq_true_eq] at h2
      exact hne h2.symm
    obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := card_eq_three.mp (parent_three hx)
    have ia : a ∈ parents x := by rw [heq]; simp
    have ib : b ∈ parents x := by rw [heq]; simp
    have ic : c ∈ parents x := by rw [heq]; simp
    have fin {p q : ℕ} (hpq : p ≠ q) (h1 : ∃ r ∈ C x, r ≠ e ∧ z ∉ R r ∧ par r = p)
        (h2 : ∃ r ∈ C x, r ≠ e ∧ z ∉ R r ∧ par r = q) :
        ∃ r ∈ C x, r ≠ e ∧ z ∉ R r ∧ ∃ t ∈ C x, t ≠ e ∧ z ∉ R t ∧ par r ≠ par t := by
      obtain ⟨r,hr,h3,h4,h5⟩ := h1
      obtain ⟨t,ht,h6,h7,h8⟩ := h2
      exact ⟨r,hr,h3,h4,t,ht,h6,h7,by rwa [h5,h8]⟩
    rcases key ia ib hab with h1|h1
    · rcases key ib ic hbc with h2|h2
      · exact fin hab h1 h2
      · exact fin hac h1 h2
    · rcases key ia ic hac with h2|h2
      · exact fin hab.symm h1 h2
      · exact fin hbc h1 h2
  · right
    simp only [tiny,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Nat.ble_eq,Nat.blt_eq] at h
    obtain ⟨hlt,r,hr,h5,hrf,hl,t,ht,h6,htf,hm,hi⟩ := h
    have hfe : f = e := hf'.resolve_right fun hh => by omega
    subst hfe
    have hex : f ∈ C x := by
      rcases List.mem_cons.mp hf with rfl|h'
      · omega
      · exact List.mem_toFinset.mpr h'
    refine ⟨hex,?_⟩
    have small {i : ℕ} (hi : (rows i).length = 2) : (R i).card ≤ 2 :=
      hi ▸ List.toFinset_card_le (rows i)
    by_cases hzr : z ∈ R r
    · exact ⟨t,List.mem_toFinset.mpr ht,h6,htf,fun h => hne (meet_at hi hzr h),small hm⟩
    · exact ⟨r,List.mem_toFinset.mpr hr,h5,hrf,hzr,small hl⟩

end TLS09.J15
