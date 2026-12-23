import Conjectures.TriangleLogSaving.Jr15.Packets
import Conjectures.TriangleLogSaving.Jr15.Excused
import Conjectures.TriangleLogSaving.Jr15.DenseAll

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

noncomputable section
open scoped Classical

variable {L : Layout} {e : Pos} {m d : Pos → ℝ}

lemma comparable {i r t : ℕ} (h : par r < par t) :
    tag (link i r) ≠ tag (link i t) := by
  rw [link_parent,link_parent]
  exact fun e => h.ne (link_inj i e)

def onSet (a : ℕ) : Finset ℕ := {a,up a,par a,exN a - 1}

lemma on_set {a k t : ℕ} (h : On a k t) : t ∈ onSet a := by
  simp only [onSet,mem_insert,mem_singleton]
  rcases h with (h|⟨_,h⟩|⟨_,h⟩)|⟨_,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (by omega)))

lemma on_card (a : ℕ) : (onSet a).card ≤ 4 := card_le_four

/- Some small private parent is outside all segments and not excused. -/
lemma free_row (a b c u v w : ℕ) :
    ∃ t ∈ I, 5 ≤ t ∧ ¬ On a u t ∧ ¬ On b v t ∧ ¬ On c w t := by
  have hc : (onSet a ∪ onSet b ∪ onSet c).card ≤ 12 :=
    (card_union_le ..).trans (add_le_add ((card_union_le ..).trans
      (add_le_add (on_card a) (on_card b))) (on_card c))
  have hn : ¬ Ico 5 20 ⊆ onSet a ∪ onSet b ∪ onSet c := by
    intro hs
    have := (card_le_card hs).trans hc
    rw [Nat.card_Ico] at this
    omega
  obtain ⟨t,ht,ho⟩ := not_subset.mp hn
  obtain ⟨h1,h2⟩ := mem_Ico.mp ht
  exact ⟨t,mem_range.mpr (by omega),h1,
    fun h => ho (mem_union_left _ (mem_union_left _ (on_set h))),
    fun h => ho (mem_union_left _ (mem_union_right _ (on_set h))),
    fun h => ho (mem_union_right _ (on_set h))⟩

lemma exc_amount {a k x : ℕ} (ha : a ∈ I) (h : Exc a k x) :
    bv a k = vec x ∧ amount a k = 1 ∧ countRow x = 1 := by
  obtain ⟨hk,hx⟩ := h
  obtain ⟨h1,h2,h3⟩ := excused_facts ha hx
  have h4 := par_lt ha
  have h5 : 287 ≤ a := by
    by_contra! hh
    rw [up_fixed hh] at h2
    omega
  match k, hk with
  | k+2, _ =>
    refine ⟨h3,?_,by simp [countRow,h1]⟩
    change countRow a + countRow (up a) + countRow (par a) = 1
    simp [countRow,h4,h5.not_gt,h2.not_gt]

/- The end of the excused case. -/
lemma excused_finish (h : Scene L e m d) {i a x : ℕ} (hi : i < L.K) (ha : a ∈ I)
    (hx : Exc a (height L m (link i a)) x)
    (hs : score L d (link i a) + score L d (link i x) = 0)
    (rest : ∀ q ∈ readers L, q ∉ bundle L m (link i a) → q ≠ link i x → score L d q = 0) :
    ∀ z ∈ pts L, d z = 0 := by
  obtain ⟨hk,he⟩ := hx
  obtain ⟨_,b1,_⟩ := height_one (show 1 ≤ height L m (link i a) by omega)
  have b2 := (height_two hk).2
  rw [link_parent] at b2
  have m1 : link i (up a) ∈ bundle L m (link i a) := pack_seg (.inr (.inl ⟨by omega,rfl⟩))
  have m2 : link i (par a) ∈ bundle L m (link i a) := pack_seg (.inr (.inr ⟨hk,rfl⟩))
  refine excused_recovery h hi ha he b1 b2 rfl (bundle_score h m1) (bundle_score h m2)
    (by linarith) ?_
  intro q hq h1 h2 h3 h4
  refine rest q hq (fun hm => ?_) h4
  rcases pack_cases hm with hh|⟨_,hh⟩|⟨_,hh⟩
  · exact h1 hh
  · rw [link_rise] at hh; exact h2 hh
  · rw [link_parent] at hh; exact h3 hh

set_option maxHeartbeats 4000000 in
lemma clique_recovery (hU : Uniform L.K) (hu : L.u < 492)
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
  have cover := bundles_cover h pairs hW
  obtain ⟨o,ho,hout,hoff⟩ := outside_bundles he cover
  have pass := tested ht.r_in ht.s_in ht.t_in ht.rs ht.st ht.hit_rs ht.hit_st ht.hit_rt
    (rootTest_all (I_lt ht.r_in))
  have da : height L m (link i a) ≤ dep a := height_dep ht.r_in
  have db : height L m (link i b) ≤ dep b := height_dep ht.s_in
  have dc : height L m (link i c) ≤ dep c := height_dep ht.t_in
  have inA (q : Pos) (hq : q ∈ bundle L m (link i a)) : q ∈ bundles L m (link i a) (link i b) (link i c) :=
    mem_union_left _ (mem_union_left _ hq)
  have inB (q : Pos) (hq : q ∈ bundle L m (link i b)) : q ∈ bundles L m (link i a) (link i b) (link i c) :=
    mem_union_left _ (mem_union_right _ hq)
  have inC (q : Pos) (hq : q ∈ bundle L m (link i c)) : q ∈ bundles L m (link i a) (link i b) (link i c) :=
    mem_union_right _ hq
  have E (l : Fin 4) := (bundles_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => pot r l)).trans (pot_equation L d l)
  have P := (bundles_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => (countRow r.2 : ℝ))).trans (parent_equation L d)
  simp only [bundle] at E P
  simp only [pack_pot ht.r_in da,pack_pot ht.s_in db,pack_pot ht.t_in dc] at E
  rw [pack_count ht.r_in da,pack_count ht.s_in db,pack_count ht.t_in dc] at P
  have split (q : Pos) (hq : q ∈ readers L) (hne : q ≠ o)
      (za : q ∈ bundle L m (link i a) → score L d q = 0)
      (zb : q ∈ bundle L m (link i b) → score L d q = 0)
      (zc : q ∈ bundle L m (link i c) → score L d q = 0) : score L d q = 0 := by
    by_cases hm : q ∈ bundles L m (link i a) (link i b) (link i c)
    · rcases mem_union.mp hm with hm|hm
      · rcases mem_union.mp hm with hm|hm
        · exact za hm
        · exact zb hm
      · exact zc hm
    · exact hoff q hq hm hne
  by_cases hex : ∃ x, link i x = o ∧ (Exc a (height L m (link i a)) x ∨
      Exc b (height L m (link i b)) x ∨ Exc c (height L m (link i c)) x)
  · obtain ⟨x,rfl,hx⟩ := hex
    obtain ⟨t,htI,ht5,f1,f2,f3⟩ := free_row a b c (height L m (link i a))
      (height L m (link i b)) (height L m (link i c))
    have clear' := clear_cert (i := i) (j := i) pass ht.r_in ht.s_in ht.t_in da db dc htI
      (by omega) (fun _ => rfl) (fun _ => ⟨f1,f2,f3⟩) (fun hh => by omega)
    have S := specialization hU hu ht.r_in ht.s_in ht.t_in htI da db dc i i ht.pos.le ht.pos.le
      clear'
    simp only [pot_link] at E
    rw [count_link] at P
    rcases hx with hx|hx|hx
    · obtain ⟨g1,g2,g3⟩ := exc_amount ht.r_in hx
      obtain ⟨z1,z2,z3,_⟩ := S (score L d (link i a) + score L d (link i x))
        (score L d (link i b)) (score L d (link i c)) 0 (total L d) (by
          intro l
          have hl := E l
          rw [g1] at hl ⊢
          change _ = globalVector L l * total L d
          linear_combination hl) (by
          rw [g2,g3] at P
          rw [g2]
          push_cast at P ⊢
          linear_combination P)
      refine excused_finish h ht.pos ht.r_in hx z1 (fun q hq hm hne => ?_)
      exact split q hq hne (fun hh => absurd hh hm) (fun hh => (bundle_score h hh).trans z2)
        (fun hh => (bundle_score h hh).trans z3)
    · obtain ⟨g1,g2,g3⟩ := exc_amount ht.s_in hx
      obtain ⟨z1,z2,z3,_⟩ := S (score L d (link i a))
        (score L d (link i b) + score L d (link i x)) (score L d (link i c)) 0 (total L d) (by
          intro l
          have hl := E l
          rw [g1] at hl ⊢
          change _ = globalVector L l * total L d
          linear_combination hl) (by
          rw [g2,g3] at P
          rw [g2]
          push_cast at P ⊢
          linear_combination P)
      refine excused_finish h ht.pos ht.s_in hx z2 (fun q hq hm hne => ?_)
      exact split q hq hne (fun hh => (bundle_score h hh).trans z1) (fun hh => absurd hh hm)
        (fun hh => (bundle_score h hh).trans z3)
    · obtain ⟨g1,g2,g3⟩ := exc_amount ht.t_in hx
      obtain ⟨z1,z2,z3,_⟩ := S (score L d (link i a)) (score L d (link i b))
        (score L d (link i c) + score L d (link i x)) 0 (total L d) (by
          intro l
          have hl := E l
          rw [g1] at hl ⊢
          change _ = globalVector L l * total L d
          linear_combination hl) (by
          rw [g2,g3] at P
          rw [g2]
          push_cast at P ⊢
          linear_combination P)
      refine excused_finish h ht.pos ht.t_in hx z3 (fun q hq hm hne => ?_)
      exact split q hq hne (fun hh => (bundle_score h hh).trans z1)
        (fun hh => (bundle_score h hh).trans z2) (fun hh => absurd hh hm)
  · obtain ⟨j,t,hj,htI,hn,hg,rfl⟩ := exterior_form i ht.pos ho
    have off {s : ℕ} (hb' : ∀ q ∈ bundle L m (link i s), q ∈ bundles L m (link i a) (link i b) (link i c))
        (hx' : ∀ x, link i x = link j t → ¬ Exc s (height L m (link i s)) x) :
        (j = i → ¬ On s (height L m (link i s)) t) ∧
        (t = 3 → j = i+1 → ¬ Bridge s (height L m (link i s))) := by
      constructor
      · rintro rfl (hh|hh)
        · exact hout (hb' _ (pack_seg hh))
        · exact hx' t rfl hh
      · rintro rfl rfl hh
        have e4 : link i 4 = link (i+1) 3 := rfl
        rcases hh with ⟨_,rfl⟩|hh
        · exact hout (e4 ▸ hb' _ (pack_mem _ _))
        · exact hx' 4 e4 hh
    have oa := off (s := a) inA (fun x hx hh => hex ⟨x,hx,.inl hh⟩)
    have ob := off (s := b) inB (fun x hx hh => hex ⟨x,hx,.inr (.inl hh)⟩)
    have oc := off (s := c) inC (fun x hx hh => hex ⟨x,hx,.inr (.inr hh)⟩)
    have clear' := clear_cert (i := i) (j := j) pass ht.r_in ht.s_in ht.t_in da db dc htI hn hg
      (fun hh => ⟨oa.1 hh,ob.1 hh,oc.1 hh⟩) (fun h1 h2 => ⟨oa.2 h1 h2,ob.2 h1 h2,oc.2 h1 h2⟩)
    simp only [pot_link] at E
    rw [count_link] at P
    obtain ⟨z1,z2,z3,z4⟩ := specialization hU hu ht.r_in ht.s_in ht.t_in htI da db dc i j
      ht.pos.le hj clear' _ _ _ _ (total L d) (fun l => E l) (by
        push_cast
        linear_combination P)
    apply from_zero d
    intro q hq
    by_cases hne : q = link j t
    · rw [hne]; exact z4
    · exact split q hq hne (fun hh => (bundle_score h hh).trans z1)
        (fun hh => (bundle_score h hh).trans z2) (fun hh => (bundle_score h hh).trans z3)

end

end TLS09.J15
