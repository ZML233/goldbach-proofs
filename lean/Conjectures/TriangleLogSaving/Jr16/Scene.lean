import Conjectures.TriangleLogSaving.Jr16.Readings
import Conjectures.TriangleLogSaving.Jr16.Incidence

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

noncomputable section
open scoped Classical
def live (L : Layout) (m : Pos → ℝ) := (pts L).filter fun x => 0 < m x
def diff (L : Layout) (d : Pos → ℝ) := (pts L).filter fun x => d x ≠ 0
def Half (L : Layout) (m : Pos → ℝ) (B : Finset Pos) :=
  2 * ∑ x ∈ B, m x = ∑ x ∈ pts L, m x
def active (L : Layout) (e : Pos) (d : Pos → ℝ) :=
  ((readers L).erase e).filter fun i => score L d i ≠ 0
def light (L : Layout) (m d : Pos → ℝ) := (diff L d).filter fun x => ¬ Half L m {x}

structure Scene (L : Layout) (e : Pos) (m d : Pos → ℝ) : Prop where
  nn : ∀ x ∈ pts L, 0 ≤ m x
  incl : diff L d ⊆ live L m
  size : 3 ≤ (live L m).card
  bal : ∀ i ∈ active L e d, Half L m (region L i)

lemma act_in (L e d) : active L e d ⊆ readers L := (filter_subset ..).trans (erase_subset ..)
lemma pos_in (L m) : live L m ⊆ pts L := filter_subset _ _
lemma supp_in (L d) : diff L d ⊆ pts L := filter_subset _ _
lemma light_in (L m d) : light L m d ⊆ diff L d := filter_subset _ _

variable {L : Layout} {e : Pos} {m d : Pos → ℝ}

lemma vanish (h : Scene L e m d) {A B : Finset Pos} (ab : A ⊆ B) (hb : B ⊆ pts L)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : Pos} (hz : z ∈ live L m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz,out⟩))

lemma full (h : Scene L e m d) {A B : Finset Pos} (ha : A ⊆ pts L) (hb : B ⊆ pts L)
    (u : Half L m A) (v : Half L m B) (hd : Disjoint A B) : live L m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in L _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith


lemma nested (h : Scene L e m d) {A B : Finset Pos}
    (hab : A ⊆ B) (hb : B ⊆ pts L) (h1 : Half L m A) (h2 : Half L m B)
    {x : Pos} (hx : x ∈ live L m) (hx' : x ∈ B) : x ∈ A := by
  apply vanish h hab hb _ hx hx'
  unfold Half at h1 h2
  linarith

lemma tied (h : Scene L e m d) {a : Pos}
    (hi : Half L m (region L a)) (hp : Half L m (region L (tag a))) :
    score L d (tag a) = score L d a := by
  have sub := parent_region L a
  have eq : (∑ x ∈ region L a,d x) = ∑ x ∈ region L (tag a),d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨region_sub L _ hx,hh⟩)
    exact hn (nested h sub (region_sub L _) hi hp hl hx)
  rw [score,score,eq]

lemma mass_pos (h : Scene L e m d) : 0 < ∑ x ∈ pts L, m x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live L m).card by have := h.size;omega)
  exact sum_pos' (s:=pts L) (f:=m) h.nn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma restrict_sum {B C : Finset Pos} (hb : B ⊆ pts L) (hc : diff L d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx,hc (mem_filter.mpr ⟨hb hx,hn⟩)⟩)

lemma one_nonzero {B : Finset Pos} (hb : B ⊆ pts L) (hc : (B ∩ diff L d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff L d := (mem_inter.mp (show x ∈ B ∩ diff L d by rw [hx];simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff L d ⊆ diff L d),hx,sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene L e m d) (hz : total L d = 0) {i} (hi : i ∈ readers L)
    (hne : i ≠ e) (hc : (region L i ∩ diff L d).card = 1) : Half L m (region L i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,?_⟩
  have hn := one_nonzero (region_sub L i) hc
  simp [score,hz,hn]

lemma bright_unique (h : Scene L e m d) {x y} (hx : x ∈ diff L d) (hy : y ∈ diff L d)
    (u : Half L m {x}) (v : Half L m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset Pos) ⊆ pts L := singleton_subset_iff.mpr (supp_in L d hx)
  have hy' : ({y} : Finset Pos) ⊆ pts L := singleton_subset_iff.mpr (supp_in L d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene L e m d) (hd : 3 ≤ (diff L d).card) :
    1 < (light L m d).card := by
  have hsub : light L m d ⊆ diff L d := filter_subset _ _
  have one : (diff L d \ light L m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx,e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy,e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene L e m d) (hz : total L d = 0)
    {B : Finset Pos} (hs : live L m ⊆ B) (x) (hx : x ∈ light L m d)
    (i) (hi : i ∈ readers L) (he : region L i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  have hr : x ∈ region L i := (mem_inter.mp (show x ∈ region L i ∩ B by rw [he];simp)).1
  have hh : region L i ∩ diff L d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr,hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh,card_singleton])
  have hsum : ∑ y ∈ region L i ∩ B,m y = ∑ y ∈ region L i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (region_sub L i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨region_sub L i hy,hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum,he] at bal
  exact hl bal

lemma no_bright (h : Scene L e m d) (hz : total L d = 0) (hc : 1 < (light L m d).card)
    {i} (hi : i ∈ readers L) (hne : i ≠ e) (one : (region L i ∩ light L m d).card = 1)
    {y} (hy : y ∈ diff L d) (hy' : Half L m {y}) (out : y ∉ region L i) : False := by
  have eq : region L i ∩ diff L d = region L i ∩ light L m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hd,fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq,one])
  have sub := full h (region_sub L i) (singleton_subset_iff.mpr (supp_in L d hy)) hh hy' (by simpa using out)
  have inc : light L m d ⊆ region L i := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr|hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega
lemma restrict_bal (h : Scene L e m d) {B : Finset Pos} (hs : live L m ⊆ B)
    {i} (hi : Half L m (region L i)) : Half L m (region L i ∩ B) := by
  have eq : ∑ y ∈ region L i ∩ B,m y = ∑ y ∈ region L i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (region_sub L i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨region_sub L i hy,hpos⟩)⟩)
  rw [Half,eq];exact hi


lemma clip (h : Scene L e m d) {a : Pos} (ha : Half L m (region L a)) :
    Half L m (region L a ∩ live L m) :=
  restrict_bal h Subset.rfl ha

lemma clip_sub (L : Layout) (a : Pos) (m : Pos → ℝ) :
    region L a ∩ live L m ⊆ pts L := inter_subset_left.trans (region_sub L _)

lemma together (h : Scene L e m d) {a b : Pos} (ha : Half L m (region L a))
    (hb : Half L m (region L b)) {x : Pos} (hx : x ∈ live L m)
    (hx1 : x ∉ region L a) (hx2 : x ∉ region L b) : touch L a b := by
  intro hd
  exact (mem_union.mp (full h (region_sub L a) (region_sub L b) ha hb hd hx)).elim hx1 hx2

lemma difference_ne {L : Layout} {d : Pos → ℝ} (hz : total L d = 0)
    (hd : (diff L d).Nonempty) : 2 ≤ (diff L d).card := by
  have hp := card_pos.mpr hd
  have hn : (diff L d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : pts L ⊆ pts L)
      (by rw [inter_eq_right.mpr (supp_in L d),one]) hz
  omega

end

end TLS09.J16
