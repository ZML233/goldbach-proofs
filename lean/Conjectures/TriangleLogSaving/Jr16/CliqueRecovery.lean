import Conjectures.TriangleLogSaving.Jr16.ClearCore
import Conjectures.TriangleLogSaving.Jr16.Packets
import Conjectures.TriangleLogSaving.Jr16.FullRank
import Conjectures.TriangleLogSaving.Jr16.Triangles

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

variable {L : Layout} {e : Pos} {m d : Pos → ℝ}

lemma bv_mod (i r : ℕ) (u : Bool) : bv i r u = bv (i % 2) r u := by
  unfold bv
  rw [tvec_mod i r,tvec_mod i (par r)]

lemma specialization (h : Uniform L.K) (hu : L.u < 560)
    {a b c t : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (ht : t ∈ I) (i j : ℕ)
    (p q r : Bool) :
    Stable L.K L.u (bv i a p) (bv i b q) (bv i c r) (tvec j t)
      (amount a p) (amount b q) (amount c r) (countRow t) := by
  rw [bv_mod i a,bv_mod i b,bv_mod i c,tvec_mod j t]
  exact h ⟨_,hu⟩ ⟨_,mem_range.mp ha⟩ ⟨_,mem_range.mp hb⟩ ⟨_,mem_range.mp hc⟩
    ⟨_,mem_range.mp ht⟩ ⟨_,Nat.mod_lt i (by decide)⟩ ⟨_,Nat.mod_lt j (by decide)⟩ p q r

lemma exterior_form {a : Pos} (ha : a ∈ readers L) :
    ∃ j t : ℕ, j ≤ L.K ∧ t ∈ I ∧ ¬ outPort j t ∧ a = link j t := by
  obtain ⟨k,r,hk,hr,_,rfl⟩ := reader_rep ha
  by_cases h : outPort k r
  · have hin := out_in h
    have hno : ¬ outPort (k+1) (fore r) := by
      unfold inPort at hin
      unfold outPort
      omega
    refine ⟨k+1,fore r,hk,?_,hno,?_⟩
    · have := mem_range.mp hr
      apply mem_range.mpr
      unfold fore
      split_ifs <;> omega
    · rw [link_out h,link_stay hno]
  · exact ⟨k,r,hk.le,hr,h,rfl⟩

lemma exterior_clear {i j a b c t : ℕ} {u v w : Bool}
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c)
    (hc : tcheck a b c = true) (he : t ∈ I) (hout : ¬ outPort j t)
    (hx : link j t ∉ ({link i a,link i b,link i c} : Finset Pos)) :
    Clear (bv i a u) (bv i b v) (bv i c w) (tvec j t) (i/2) (j/2) := by
  simp only [mem_insert,mem_singleton,not_or] at hx
  obtain ⟨da,db,dc⟩ := hx
  obtain ⟨RY,RX,RS,RD⟩ := residues i hc hu hv hw he rfl
  exact clear_core hu hv hw hout da db dc RY RX RS RD

lemma comparable {i r t : ℕ} (h : par r < par t) :
    tag (link i r) ≠ tag (link i t) := by
  rw [link_parent,link_parent]
  exact fun e => h.ne (link_inj i e)

lemma off_reps {A : Finset Pos} {a b c : Pos} {r : Pos}
    (hr : r ∉ packets A a b c) : r ∉ ({a,b,c} : Finset Pos) := by
  intro hh
  simp only [mem_insert,mem_singleton] at hh
  apply hr
  rcases hh with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ (packet_mem ..))
  · exact mem_union_left _ (mem_union_right _ (packet_mem ..))
  · exact mem_union_right _ (packet_mem ..)

/- The triangle test, as delivered by the certificates. -/
def TriTests : Prop := ∀ {a b c : ℕ}, a ∈ I → b ∈ I → c ∈ I → par a < par b → par b < par c →
  ¬ Disjoint (R a) (R b) → ¬ Disjoint (R b) (R c) → ¬ Disjoint (R a) (R c) →
  tcheck a b c = true

set_option maxHeartbeats 4000000 in
lemma clique_recovery (tests : TriTests)
    (hU : Uniform L.K) (hu : L.u < 560)
    (he : e ∈ readers L) (h : Scene L e m d)
    (pairs : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j) :
    ∀ x ∈ pts L, d x = 0 := by
  obtain ⟨W,hW,fam,h3⟩ := (rep_fam (act_in L e d) pairs).fill
  obtain ⟨i,a,b,c,ht⟩ := fam.triangle h3
  have hs := fam.rows
  rw [ht.eq] at hW hs
  have ha := hs (show link i a ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hb := hs (show link i b ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hc := hs (show link i c ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hab := comparable (i := i) ht.rs
  have hac := comparable (i := i) (ht.rs.trans ht.st)
  have hbc := comparable (i := i) ht.st
  have cover := packets_cover (act_in L e d) hW
  obtain ⟨o,ho,hout,hoff⟩ := outside_packets he cover
  obtain ⟨j,t,hj,hk,hn,rfl⟩ := exterior_form ho
  let flag := fun p => paired (active L e d) (link i p)
  have pass := tests ht.r_in ht.s_in ht.t_in ht.rs ht.st ht.hit_rs ht.hit_st ht.hit_rt
  have clear' : Clear (bv i a (flag a)) (bv i b (flag b)) (bv i c (flag c)) (tvec j t)
      (i/2) (j/2) :=
    exterior_clear paired_high paired_high paired_high pass hk hn (off_reps hout)
  apply from_zero d
  apply no_scores h hoff
  apply specialization hU hu ht.r_in ht.s_in ht.t_in hk i j (flag a) (flag b) (flag c)
    (i/2) (j/2) (Nat.div_le_div_right ht.pos.le) (Nat.div_le_div_right hj) clear' _ _ _ _
    (total L d)
  · intro l
    have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => pot r l)).trans (pot_equation L d l)
    rw [packet_pot _ _ ht.r_in,packet_pot _ _ ht.s_in,packet_pot _ _ ht.t_in,pot_link,
      gvec_form] at eq
    exact eq
  · have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => (countRow r.2 : ℝ))).trans (parent_equation L d)
    rw [packet_count _ _ ht.r_in,packet_count _ _ ht.s_in,packet_count _ _ ht.t_in,
      count_link] at eq
    exact eq

end TLS09.J16
