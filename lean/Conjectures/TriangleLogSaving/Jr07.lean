import Conjectures.TriangleLogSaving.Jr07.Clique
import Conjectures.TriangleLogSaving.Jr07.Pairs

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je01,
goldbach-proofs, SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
This file changes the recovery proof from the public goldbach-proofs module
Conjectures.TriangleLogSaving.Je07, SHA256
18203dd4a10fa235984ca9c473ca36f58b293d86791fe42c35cf88bbf6bae776.
We repartition the children of the 29-parent incidence design from Je07.Rows
(SHA256 9e28aacab3db077b6ab75749ebd8821b255aa8150def0ba5301fc3526da5338f),
permute its points, and recompute the incidence, pair and integral dual certificates.
The recovery argument is reused with attribution under the repository license.
We prove the size and parent constraints and put the odd cut in the large group. -/

namespace TLSR07
open Finset
open Puncture (I fits)

noncomputable section
variable {e p q : ℕ} {m d : ℕ → ℝ}

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size;omega)
  exact sum_pos' (s:=D) (f:=m) h.nn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene e m d) (hp : p < 29) (hq : q < 29)
    (hs : live m ⊆ R p ∪ R q) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨r,hr,hne,hd⟩ := away hp hq e
  have dz : ∑ x ∈ R r,d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside r hx,hn⟩)))
  have mz : ∑ x ∈ R r,m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside r hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside r hx,hn⟩))
  by_contra hn
  have hh := h.bal r (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hr⟩,by simpa [score,dz] using hn⟩)
  rw [Half,mz,mul_zero] at hh
  exact (mass_pos h).ne hh

end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx,hc (mem_filter.mpr ⟨hb hx,hn⟩)⟩)

lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ D) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx];simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d),hx,sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) {i} (hi : i ∈ I)
    (hne : i ≠ e) (hc : (R i ∩ diff d).card = 1) : Half m (R i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,?_⟩
  have hn := one_nonzero (inside i) hc
  simp [score,hz,hn]

lemma pair_bad (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0)
    {x y : ℕ} (hxy : diff d = {x,y}) (ne : x ≠ y) (lt : x ≤ y) : False := by
  have hsub : live m ⊆ diff d := by
    have hx : x ∈ D := supp_in d (by simp [hxy])
    have hy : y ∈ D := supp_in d (by simp [hxy])
    intro z hpos
    rw [hxy]
    apply pair_core (e:=e) hx hy (pos_in m hpos) ne lt
    have one (i) (hi : Single x y e i) : Half m (R i) :=
      iso_bal h hz hi.1 hi.2.1 (by rw [hxy];exact hi.2.2)
    exact fun i hi j hj => bind h (one i hi) (one j hj) hpos
  have le := h.size.trans (card_le_card hsub)
  rw [hxy,card_pair ne] at le
  omega

lemma many (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) (ex : (diff d).Nonempty) :
    3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d),one]) hz
  by_contra lt
  obtain ⟨x,y,hn,hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  rcases le_total (x) (y) with hle|hle
  · exact pair_bad h hz hxy hn hle
  · rw [pair_comm] at hxy
    exact pair_bad h hz hxy (Ne.symm hn) hle

end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

def light (m d : ℕ → ℝ) := (diff d).filter fun x => ¬ Half m {x}

lemma bright_unique (h : Scene e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene e m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx,e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy,e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (he : R i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  have hr : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ B by rw [he];simp)).1
  have hh : R i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr,hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh,card_singleton])
  have hsum : ∑ y ∈ R i ∩ B,m y = ∑ y ∈ R i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside i hy,hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum,he] at bal
  exact hl bal

lemma no_bright (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (hne : i ≠ e) (one : (R i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ R i) : False := by
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hd,fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq,one])
  have sub := full h (inside i) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ R i := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr|hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega
end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

lemma restrict_bal (h : Scene e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : Half m (R i)) : Half m (R i ∩ B) := by
  have eq : ∑ y ∈ R i ∩ B,m y = ∑ y ∈ R i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside i hy,hpos⟩)⟩)
  rw [Half,eq];exact hi

-- Two disjoint half-mass rows exhaust the positive support. Within
-- their parent union a vacant cut forces the total difference to vanish.
-- The light-support obstruction then leaves only the two-point case.
lemma recover_bucket (h : Scene e m d) (hp : p < 29) (hq : q < 29)
    (hs : live m ⊆ R p ∪ R q) : ∀ x ∈ D,d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hp hq hs
  have hc := many h hz ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i,hi,ie,j,hj,je,oi,oj,ds⟩ :=
    clash (A:=light m d) hp hq ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy,fun u => ?_⟩
    by_cases iy : y ∈ R i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy,sub hy⟩) (mem_inter.mpr ⟨jy,sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside i)) (inter_subset_left.trans (inside j))
    (restrict_bal h hs (iso_bal h hz hi ie oi)) (restrict_bal h hs (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro z hz
    rcases mem_union.mp (hh (h.incl hz)) with hi|hj
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi).1,hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj).1,hz⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

lemma recover (he : e ∈ I) (h : Scene e m d) :
    ∀ x ∈ D,d x = 0 := by
  by_cases hs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j
  · exact recover_clique he h hs
  push Not at hs
  obtain ⟨i,hi,j,hj,hno⟩ := hs
  have sub := full h (inside i) (inside j) (h.bal i hi) (h.bal j hj) (not_not.mp hno)
  exact recover_bucket h (Nat.mod_lt i (by decide : 0 < 29)) (Nat.mod_lt j (by decide : 0 < 29))
    (sub.trans (union_subset_union (fun _ hx => par hx) (fun _ hx => par hx)))
end


noncomputable section
open scoped Classical
lemma readout (w : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ D, if x ∈ R i then -w x else w x) = score w i := by
  have e (x : ℕ) : (if x ∈ R i then -w x else w x) =
      w x - 2*(if x ∈ R i then w x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (inside i)]
  rfl

lemma make_scene {w v : ℕ → ℝ} {e}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2) :
    Scene e (w+v) (w-v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a|a <;> linarith [hw x hx,hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ne)
    simp only [score,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at eq hn ⊢
    rcases eq with eq|eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]
end


lemma count_three (x : ℕ) (hx : x ∈ D) :
    ((range 29).filter fun i => x ∈ R i).card = 3 := by
  have eq : ((range 29).filter fun i => x ∈ R i) = parents x := by
    unfold parents
    rw [←point_eq hx]
    ext j
    rw [mem_filter,mem_range,mem_image]
    constructor
    · intro h
      exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),(mem.mp h.2).2⟩,
        Nat.mod_eq_of_lt h.1⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨Nat.mod_lt _ (by decide),par (mem.mpr ⟨hx,(mem_filter.mp hi).2⟩)⟩
  rw [eq]
  exact three_labels ⟨_,mem_range.mp hx⟩

def childSet := Ico 29 175
def children (p : ℕ) := childSet.filter fun i => i % 29 = p
def cardCond (i n : ℕ) : Prop := if i < 3*29 then n = 2 else 3 ≤ n ∧ n ≤ 5
instance (i n : ℕ) : Decidable (cardCond i n) := by unfold cardCond; infer_instance
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma child_limits : ∀ i : Fin 175, 29 ≤ i.val → cardCond i ((rows i).toFinset.card) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma leftover : ∀ p : Fin 29,
    ((rows p).toFinset \ ((children p).biUnion (fun i => (rows i).toFinset))).card = 1 := by
  decide +kernel

lemma parent_gap (p) (hp : p ∈ range 29) :
    (R p \ ((children p).biUnion R)).card = 1 := by
  have eq : ((children p).biUnion (fun i => (rows i).toFinset)) =
      (children p).biUnion R :=
    biUnion_congr rfl fun i hi => tab (mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2)
  have h : ((rows p).toFinset \ ((children p).biUnion (fun i => (rows i).toFinset))).card = 1 :=
    leftover ⟨_,mem_range.mp hp⟩
  rw [eq,tab (mem_range.mpr (lt_trans (mem_range.mp hp) (by decide)))] at h
  exact h

end TLSR07

open TLSR07 Finset in
open Puncture (I) in
theorem Conjectures.TriangleLogSaving.Jr07 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let I := Finset.range 175
let frame := fun (m : ℕ) (r : ℕ → Finset ℕ) =>
  let P := Finset.range m
  let C := Finset.Ico m 175
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun i => x ∈ r i).card = 3) ∧
  (∀ i ∈ C, r i ⊆ r (i % m) ∧ (if i < 3*m then (r i).card = 2
    else 3 ≤ (r i).card ∧ (r i).card ≤ 5)) ∧
  (∀ i ∈ C, ∀ j ∈ C, i ≠ j → i % m = j % m → Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, (r p \ ((C.filter fun i => i % m = p).biUnion r)).card = 1)
∃ r : ℕ → Finset ℕ, frame 29 r ∧ robust D (I.image r) ∧
  ∃ j ∈ Finset.Ico 87 175, (I.filter fun i => Odd (r i ∩ S).card) = {j}) := by
  classical
  intro good sq robust D0 rel S0 I0 frame
  refine ⟨R,⟨fun i _ => inside i,?_,count_three,?_,?_,parent_gap⟩,?_,?odd⟩
  · change (I.image R).card = 175
    rw [card_image_of_injOn distinct,I,card_range]
  · intro i hi
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    refine ⟨fun x hx => par hx,?_⟩
    change cardCond i (R i).card
    rw [←tab (mem_range.mpr iu)]
    exact child_limits ⟨_,iu⟩ il
  · intro i hi j hj hn eq
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    obtain ⟨jl,ju⟩ := mem_Ico.mp hj
    by_contra h
    exact hn (sibling (mem_range.mpr iu) (mem_range.mpr ju) h eq il jl)
  · intro E hE w v hw hv hs a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp hE
    have eq (i) (hi : i ∈ I) (hne : i ≠ e) : score w i ^ 2 = score v i ^ 2 := by
      rw [← readout,← readout]
      exact hs _ (mem_erase.mpr ⟨fun h => hne (distinct hi he h), mem_image_of_mem _ hi⟩)
    exact sub_eq_zero.mp (recover he (make_scene hw.1 hv.1 hw.2 eq) a ha)
  case odd =>
    refine ⟨147,by decide,?_⟩
    change (I.filter fun i => Odd (R i ∩ S).card) = {147}
    ext i
    rw [mem_filter,mem_singleton]
    by_cases hi : i ∈ I
    · have h : ((rows i).toFinset ∩ S).card % 2 = if i = 147 then 1 else 0 :=
        parity ⟨i,mem_range.mp hi⟩
      rw [tab hi] at h
      rw [Nat.odd_iff,h]
      simp only [hi,true_and]
      split <;> omega
    · exact iff_of_false (fun h => hi h.1) (fun h => hi (h.symm ▸ (show 147 ∈ I by decide)))
