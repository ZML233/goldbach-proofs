import Conjectures.TriangleLogSaving.Je09.Base

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

/- Even blocks read labels 0, 1, 2, 3 from the previous block and pass on
70, 84, 98 and 4. Odd blocks read 3, 70, 84, 98 and pass on 0, 1, 2 and 4.
An output label is identified with the input label of the next block. -/
structure Layout where
  K : ℕ
  u : ℕ
  pos : 0 < K
  hu : u ≤ K

abbrev Pos := ℕ × ℕ

def inPort (i r : ℕ) : Prop :=
  (i % 2 = 0 ∧ r < 4) ∨ (i % 2 = 1 ∧ (r = 3 ∨ r = 70 ∨ r = 84 ∨ r = 98))

def outPort (i r : ℕ) : Prop :=
  (i % 2 = 0 ∧ (r = 4 ∨ r = 70 ∨ r = 84 ∨ r = 98)) ∨ (i % 2 = 1 ∧ (r < 3 ∨ r = 4))

instance (i r : ℕ) : Decidable (inPort i r) := by unfold inPort; infer_instance
instance (i r : ℕ) : Decidable (outPort i r) := by unfold outPort; infer_instance

def fore (r : ℕ) : ℕ := if r = 4 then 3 else r
def back (r : ℕ) : ℕ := if r = 3 then 4 else r

def isPriv (r : ℕ) : Prop := 5 ≤ r ∧ r ≠ 70 ∧ r ≠ 84 ∧ r ≠ 98
instance (r : ℕ) : Decidable (isPriv r) := by unfold isPriv; infer_instance

def priv := I.filter isPriv

lemma private_iff {r : ℕ} : r ∈ priv ↔ r ∈ I ∧ isPriv r := mem_filter

def link (i r : ℕ) : Pos := if outPort i r then (i+1, fore r) else (i,r)

def atRow (i : ℕ) (a : Pos) : ℕ :=
  if a.1 = i + 1 ∧ inPort a.1 a.2 then back a.2 else a.2

def tag (a : Pos) := link a.1 (par a.2)
def color (a : Pos) := shade a.2

lemma out_in {i r : ℕ} (h : outPort i r) : inPort (i+1) (fore r) := by
  unfold outPort at h
  unfold inPort fore
  split_ifs <;> omega

lemma out_not_in {i r : ℕ} (h : outPort i r) : ¬ inPort i r := by
  unfold outPort at h
  unfold inPort
  omega

lemma in_not_out {i r : ℕ} (h : inPort i r) : ¬ outPort i r := fun h' => out_not_in h' h

lemma back_fore {i r : ℕ} (h : outPort i r) : back (fore r) = r := by
  unfold outPort at h
  unfold back fore
  split_ifs <;> omega

lemma priv_not_out {i r : ℕ} (h : isPriv r) : ¬ outPort i r := by
  unfold isPriv at h
  unfold outPort
  omega

lemma priv_not_in {i r : ℕ} (h : isPriv r) : ¬ inPort i r := by
  unfold isPriv at h
  unfold inPort
  omega

lemma priv_iff_five {r : ℕ} (h : isPriv r) : 5 ≤ r := h.1

lemma pull_row (i r : ℕ) : atRow i (link i r) = r := by
  unfold link
  split_ifs with h
  · have h1 := out_in h
    have h2 := back_fore h
    simp [atRow,h1,h2]
  · simp [atRow]

lemma link_inj (i : ℕ) : Function.Injective (link i) :=
  Function.LeftInverse.injective (g := atRow i) (pull_row i)

lemma link_spare {r : ℕ} (hr : isPriv r) (i : ℕ) : link i r = (i,r) := by
  simp [link,priv_not_out hr]

lemma fore_priv {r : ℕ} (h : isPriv (fore r)) : fore r = r := by
  unfold fore at *
  split_ifs at * with h' <;> first | rfl | (unfold isPriv at h; omega)

lemma spare_iff {i r : ℕ} {a : Pos} (ha : isPriv a.2) :
    a = link i r ↔ a.1 = i ∧ a.2 = r := by
  unfold link
  split_ifs with h
  · constructor
    · intro e
      have : a.2 = fore r := by rw [e]
      have hp : isPriv (fore r) := this ▸ ha
      exact absurd h (fore_priv hp ▸ priv_not_out hp)
    · rintro ⟨_,e⟩
      exact absurd h (e ▸ priv_not_out ha)
  · simp only [Prod.ext_iff]

/- A label owned by block i: the inputs of block 0 and every
label of block i that is not an input. -/
def owned (i r : ℕ) : Prop := i = 0 ∨ ¬ inPort i r
instance (i r : ℕ) : Decidable (owned i r) := by unfold owned; infer_instance

lemma link_rest {i r j s : ℕ} (hr : owned i r) (hs : owned j s) (he : link i r = link j s) :
    i = j ∧ r = s := by
  unfold link at he
  split_ifs at he with h1 h2 h2
  · simp only [Prod.mk.injEq] at he
    refine ⟨by omega,?_⟩
    rw [← back_fore h1,← back_fore h2,he.2]
  · simp only [Prod.mk.injEq] at he
    have hi := out_in h1
    rw [he.1,he.2] at hi
    rcases hs with hs|hs
    · omega
    · exact (hs hi).elim
  · simp only [Prod.mk.injEq] at he
    have hi := out_in h2
    rw [← he.1,← he.2] at hi
    rcases hr with hr|hr
    · omega
    · exact (hr hi).elim
  · simpa only [Prod.mk.injEq] using he

lemma link_idem (i r : ℕ) : link (link i r).1 (link i r).2 = link i r := by
  unfold link
  split_ifs with h1 h2 h2 <;> simp_all
  · exact (in_not_out (out_in h1) h2).elim

lemma port_small {r : ℕ} (h : ¬ isPriv r) : r < 140 := by
  unfold isPriv at h
  omega

lemma link_parent (i r : ℕ) : tag (link i r) = link i (par r) := by
  by_cases h : isPriv r
  · rw [tag,link_spare h]
  have hr : r < 140 := port_small h
  rw [parent_fixed hr]
  have hs : (link i r).2 < 140 := by
    unfold link
    split_ifs
    · unfold fore; split_ifs <;> simp <;> omega
    · exact hr
  rw [tag,parent_fixed hs,link_idem]

lemma link_shade {r : ℕ} (hr : r < 140) (i : ℕ) : color (link i r) = shade r := by
  unfold color link
  split_ifs
  · unfold fore
    split_ifs with h
    · subst r
      exact (show shade 3 = shade 4 by decide +kernel)
    · rfl
  · rfl

lemma color_lt {r : ℕ} (hr : r < 140) : shade r < 7 :=
  (show ∀ r : Fin 140, shade r < 7 by decide +kernel) ⟨r,hr⟩

lemma port_color {r : ℕ} (hr : ¬ isPriv r) : shade r = 0 := by
  have h : r < 5 ∨ r = 70 ∨ r = 84 ∨ r = 98 := by unfold isPriv at hr; omega
  rcases h with h|h|h|h
  · exact (show ∀ r : Fin 5, shade r = 0 by decide +kernel) ⟨r,h⟩
  all_goals subst r; decide +kernel

lemma link_lt {r : ℕ} (h : r < 140) (i : ℕ) : (link i r).2 < 140 := by
  unfold link fore
  split_ifs <;> simp <;> omega

def accepts (L : Layout) (i x : ℕ) : Prop :=
  x < 1120 ∨ (i < L.u ∧ x < 1126)

def includes (L : Layout) (i r : ℕ) : Prop :=
  r < 1124 ∨ (i < L.u ∧ r < 1130)

instance (L : Layout) (i x : ℕ) : Decidable (accepts L i x) := by
  unfold accepts
  infer_instance

instance (L : Layout) (i r : ℕ) : Decidable (includes L i r) := by
  unfold includes
  infer_instance

def fiber (L : Layout) (i : ℕ) := D.filter (accepts L i)
def portion (L : Layout) (i : ℕ) := I.filter (fun r => includes L i r ∧ owned i r)
def pts (L : Layout) := (range L.K ×ˢ D).filter (fun a => accepts L a.1 a.2)
def pieces (L : Layout) :=
  (range L.K ×ˢ I).filter (fun a => includes L a.1 a.2 ∧ owned a.1 a.2)
def wire (a : Pos) := link a.1 a.2
def readers (L : Layout) := (pieces L).image wire
def column (x : Pos) := (C x.2).image (link x.1)
def labels (x : Pos) := (parents x.2).image (link x.1)
def region (L : Layout) (a : Pos) := (pts L).filter (fun x => a ∈ column x)

variable {L : Layout} {i j x y r s : ℕ} {a b z : Pos}

lemma point_iff : (i,x) ∈ pts L ↔ i < L.K ∧ x ∈ D ∧ accepts L i x := by
  simp [pts,and_assoc]

lemma pt_block (h : z ∈ pts L) : z.1 < L.K := (point_iff.mp h).1
lemma pt_mem (h : z ∈ pts L) : z.2 ∈ D := (point_iff.mp h).2.1
lemma pt_ok (h : z ∈ pts L) : accepts L z.1 z.2 := (point_iff.mp h).2.2

lemma main_pt (hi : i < L.K) (hx : x < 1120) : (i,x) ∈ pts L :=
  point_iff.mpr ⟨hi,mem_range.mpr (by omega),.inl hx⟩

lemma piece_iff : (i,r) ∈ pieces L ↔
    i < L.K ∧ r ∈ I ∧ includes L i r ∧ owned i r := by
  simp [pieces,and_assoc]

lemma wire_inj : Set.InjOn wire (pieces L : Set Pos) := by
  rintro ⟨i,r⟩ hr ⟨j,s⟩ hs he
  have h1 := piece_iff.mp hr
  have h2 := piece_iff.mp hs
  exact Prod.ext_iff.mpr (link_rest h1.2.2.2 h2.2.2.2 he)

lemma back_out {i r : ℕ} (h : inPort (i+1) r) : outPort i (back r) ∧ fore (back r) = r := by
  unfold inPort at h
  unfold outPort back fore
  split_ifs <;> omega

lemma link_valid (hi : i < L.K) (hr : r ∈ I) (h : includes L i r) :
    link i r ∈ readers L := by
  by_cases ho : owned i r
  · exact mem_image_of_mem wire (piece_iff.mpr ⟨hi,hr,h,ho⟩)
  unfold owned at ho
  push Not at ho
  obtain ⟨hi0,hin⟩ := ho
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  obtain ⟨hout,hf⟩ := back_out hin
  have hs : (k,back r) ∈ pieces L := by
    refine piece_iff.mpr ⟨by omega,?_,?_,.inr (out_not_in hout)⟩
    · unfold outPort at hout; exact mem_range.mpr (by omega)
    · unfold outPort at hout; left; omega
  have he : wire (k,back r) = link (k+1) r := by
    simp only [wire,link,ite_cond_eq_true _ _ (eq_true hout),hf,ite_cond_eq_false _ _ (eq_false (in_not_out hin))]
  exact he ▸ mem_image_of_mem wire hs

lemma parent_reader (hi : i < L.K) (hr : r < 140) : link i r ∈ readers L :=
  link_valid hi (parent_valid hr) (.inl (by omega))

lemma reader_rep (ha : a ∈ readers L) :
    ∃ i r, i < L.K ∧ r ∈ I ∧ includes L i r ∧ a = link i r := by
  obtain ⟨⟨i,r⟩,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hm,hv,_⟩ := piece_iff.mp hr
  exact ⟨i,r,hi,hm,hv,rfl⟩

lemma at_valid (ha : a ∈ readers L) (i : ℕ) : atRow i a ∈ I := by
  obtain ⟨j,r,_,hr,_,rfl⟩ := reader_rep ha
  have := mem_range.mp hr
  apply mem_range.mpr
  unfold atRow link back fore
  split_ifs <;> simp_all only <;> omega

lemma tag_valid (ha : a ∈ readers L) : tag a ∈ readers L := by
  obtain ⟨i,r,hi,hr,_,rfl⟩ := reader_rep ha
  rw [link_parent]
  exact parent_reader hi (par_lt hr)

lemma tag_small (ha : a ∈ readers L) : (tag a).2 < 140 := by
  obtain ⟨i,r,_,hr,_,rfl⟩ := reader_rep ha
  rw [link_parent]
  exact link_lt (par_lt hr) i

lemma tag_fixed (ha : a ∈ readers L) (hs : a.2 < 140) : tag a = a := by
  obtain ⟨i,r,_,hr,_,rfl⟩ := reader_rep ha
  have h : r < 140 := by
    by_cases h : isPriv r
    · rwa [link_spare h] at hs
    · exact port_small h
  rw [link_parent,parent_fixed h]

lemma tag_projection (ha : a ∈ readers L) (i : ℕ) : atRow i (tag a) < 140 := by
  have h := tag_small ha
  unfold atRow back
  split_ifs <;> omega

lemma col_in (hz : z ∈ pts L) (h : a ∈ column z) : a ∈ readers L := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hm⟩ := col_row (pt_mem hz) hr
  have hx := ((row_info hi).1 z.2 hm).2.2
  have hv := pt_ok hz
  have := mem_range.mp hi
  apply link_valid (pt_block hz) hi
  unfold includes
  unfold entry at hx
  unfold accepts at hv
  omega

lemma region_mem : z ∈ region L a ↔ z ∈ pts L ∧ a ∈ column z := mem_filter
lemma region_sub (L : Layout) (a : Pos) : region L a ⊆ pts L := filter_subset _ _

lemma here (hz : (i,x) ∈ pts L) (hr : r ∈ I) :
    (i,x) ∈ region L (link i r) ↔ x ∈ R r := by
  rw [region_mem,and_iff_right hz]
  change link i r ∈ (C x).image (link i) ↔ _
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    have he' := link_inj i he
    subst s
    exact (col_row (pt_mem hz) hs).2
  · exact fun h => mem_image_of_mem _ (row_col hr h).2

lemma locate (hz : z ∈ region L a) :
    a = link z.1 (atRow z.1 a) ∧ atRow z.1 a ∈ C z.2 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (region_mem.mp hz).2
  rw [pull_row]
  exact ⟨rfl,hr⟩

lemma projection (hz : (i,x) ∈ region L a) : x ∈ R (atRow i a) :=
  (col_row (pt_mem (region_sub L a hz)) (locate hz).2).2

lemma parent_region (L : Layout) (a : Pos) : region L a ⊆ region L (tag a) := by
  intro z hz
  obtain ⟨hp,hc⟩ := region_mem.mp hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  exact region_mem.mpr ⟨hp,by
    rw [link_parent]
    exact mem_image_of_mem _ (mem_filter.mp (par_in (pt_mem hp) hr)).1⟩

lemma private_region (h : isPriv r) (hz : z ∈ region L (link i r)) :
    z.1 = i ∧ z.2 ∈ R r := by
  rw [link_spare h] at hz
  obtain ⟨ht,hc⟩ := locate hz
  have hw : i = z.1 ∧ r = atRow z.1 (i,r) := (spare_iff (a := (i,r)) h).mp ht
  rw [← hw.2] at hc
  exact ⟨hw.1.symm,(col_row (pt_mem (region_sub _ _ hz)) hc).2⟩

end TLS09.J16
