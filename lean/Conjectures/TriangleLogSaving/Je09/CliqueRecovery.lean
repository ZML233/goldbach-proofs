import Conjectures.TriangleLogSaving.Je09.Packets
import Conjectures.TriangleLogSaving.Je09.FullRank

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS09
open Finset

variable {L : Layout} {e : Pos} {m d : Pos → ℝ}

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

set_option maxHeartbeats 4000000 in
lemma clique_recovery (tests : ∀ r ∈ I, rootTest r = true)
    (hU : Uniform L.K) (hu : L.u < 560) (hv : L.v < 1120)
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
  obtain ⟨j,t,hj,hk,hn,hg,rfl⟩ := exterior_form i ht.pos ho
  let flag := fun p => paired (active L e d) (link i p)
  have pass := tested ht.r_in ht.s_in ht.t_in ht.rs ht.st ht.hit_rs ht.hit_st ht.hit_rt
    (tests _ ht.r_in)
  have clear' : Clear (bv a (flag a)) (bv b (flag b)) (bv c (flag c)) (vec t) i j :=
    exterior_clear paired_high paired_high paired_high pass hk hn hg (off_reps hout)
  apply from_zero d
  apply no_scores h hoff
  apply specialization hU hu hv ht.r_in ht.s_in ht.t_in hk (flag a) (flag b) (flag c)
    i j ht.pos.le hj clear' _ _ _ _ (total L d)
  · intro l
    have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => pot r l)).trans (pot_equation L d l)
    rw [packet_pot _ _ ht.r_in,packet_pot _ _ ht.s_in,packet_pot _ _ ht.t_in,pot_link] at eq
    exact eq
  · have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => (countRow r.2 : ℝ))).trans (parent_equation L d)
    rw [packet_count _ _ ht.r_in,packet_count _ _ ht.s_in,packet_count _ _ ht.t_in,
      count_link] at eq
    exact eq

end TLS09
