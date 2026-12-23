import Conjectures.TriangleLogSaving.Jr08.Clique
import Conjectures.TriangleLogSaving.Jr08.Pairs

/- SPDX-License-Identifier: Apache-2.0
Adapted from the verified goldbach-proofs module
Conjectures.TriangleLogSaving.Jr06, SHA256
1ec332bb05816800c5c74899e7e640c960be76a1674433b75f03d15f48e75776.
Adapted from goldbach-proofs at 584a98cfe0290466e76cc07de4260b9e30c2d92d,
Conjectures.TriangleLogSaving.Je02 and its Rows, Inverse, Dense, Clique,
Screen and Pairs files. Original reference Je01 has SHA256
2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.

For JR08 we retain the 28 parent sets and replace 68 children.
The new column table, inverse, dual relations, and pair hints are
recomputed. We verify a second mark on the same family, reuse the
recovery argument, and omit the JR06 frame constraints. -/

namespace JR08Recovery
open Finset
open Puncture (I fits)

noncomputable section
variable {e p q : ℕ} {m d : ℕ → ℝ}

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size;omega)
  exact sum_pos' (s:=D) (f:=m) h.nn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene e m d) (hp : p < 28) (hq : q < 28)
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
lemma recover_bucket (h : Scene e m d) (hp : p < 28) (hq : q < 28)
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
  exact recover_bucket h (Nat.mod_lt i (by decide : 0 < 28)) (Nat.mod_lt j (by decide : 0 < 28))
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

lemma property (U : Finset ℕ) (h : U ∈ I.image R) : Even (U ∩ S).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [← tab hi,Nat.even_iff]
  exact parity ⟨i,mem_range.mp hi⟩


lemma zero_odd : ((I.image R).filter fun U => Odd (U ∩ S).card).card = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro U hu
  exact Nat.not_odd_iff_even.mpr (property U hu)

lemma one_odd : ((I.image R).filter fun U => Odd (U ∩ Y).card).card = 1 := by
  have profile (i : ℕ) (hi : i ∈ I) : Odd (R i ∩ Y).card ↔ i = 71 := by
    have h : ((rows i).toFinset ∩ Y).card % 2 = if i = 71 then 1 else 0 :=
      yparity ⟨i,mem_range.mp hi⟩
    rw [← tab hi,Nat.odd_iff,h]
    split <;> omega
  refine card_eq_one.mpr ⟨R 71,?_⟩
  ext U
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hu,hodd⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact congrArg R ((profile i hi).mp hodd)
  · rintro rfl
    have hi : 71 ∈ I := mem_range.mpr (by decide)
    exact ⟨mem_image_of_mem R hi,(profile _ hi).mpr rfl⟩

end JR08Recovery

open JR08Recovery Finset in
open Puncture (I) in
theorem Conjectures.TriangleLogSaving.Jr08 : (open scoped Classical in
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
let ok := fun H : Finset (Finset ℕ) =>
  H ⊆ D.powerset ∧ H.card = 175 ∧ robust D H
let oddRows := fun (H : Finset (Finset ℕ)) (X : Finset ℕ) =>
  (H.filter fun U => Odd (U ∩ X).card).card
∃ H, ok H ∧ oddRows H S = 0 ∧
  ∃ Y ∈ D.powersetCard 80, oddRows H Y = 1) := by
  classical
  intro good sq robust D0 rel S0 ok oddRows
  refine ⟨I.image R, ⟨image_subset_iff.mpr (fun i _ => mem_powerset.mpr (inside i)),
    (card_image_of_injOn distinct).trans (card_range 175), ?_⟩, zero_odd, Y,
    mem_powersetCard.mpr ⟨filter_subset _ _,ysize⟩, one_odd⟩
  intro E hE w v hw hv hs a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have eq (i) (hi : i ∈ I) (hne : i ≠ e) : score w i ^ 2 = score v i ^ 2 := by
    rw [← readout,← readout]
    exact hs _ (mem_erase.mpr ⟨fun h => hne (distinct hi he h), mem_image_of_mem _ hi⟩)
  have hm := make_scene hw.1 hv.1 hw.2 eq
  exact sub_eq_zero.mp (recover he hm a ha)
