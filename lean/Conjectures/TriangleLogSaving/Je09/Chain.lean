import Conjectures.TriangleLogSaving.Je09.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS09
open Finset

/- Global labels 0, 1, 2 are shared by the whole chain. The next
input and the preceding output share one label. -/
structure Layout where
  K : ℕ
  u : ℕ
  v : ℕ
  pos : 0 < K
  hu : u ≤ K
  hv : v ≤ K

abbrev Pos := ℕ × ℕ

def link (i r : ℕ) : Pos :=
  if r < 3 then (0,r) else if r = 4 then (i+1,3) else (i,r)

def atRow (i : ℕ) (a : Pos) : ℕ :=
  if a.2 = 3 ∧ a.1 = i + 1 then 4 else a.2

def tag (a : Pos) := link a.1 (par a.2)
def color (a : Pos) := shade a.2

lemma pull_row (i r : ℕ) : atRow i (link i r) = r := by
  unfold atRow link
  split_ifs <;> simp_all

lemma link_inj (i : ℕ) : Function.Injective (link i) :=
  Function.LeftInverse.injective (g := atRow i) (pull_row i)

lemma link_spare {r : ℕ} (hr : 5 ≤ r) (i : ℕ) : link i r = (i,r) := by
  simp [link,show ¬ r < 3 by omega,show r ≠ 4 by omega]

lemma spare_iff {i r : ℕ} {a : Pos} (ha : 5 ≤ a.2) :
    a = link i r ↔ a.1 = i ∧ a.2 = r := by
  unfold link
  split_ifs <;> simp only [Prod.ext_iff] <;> omega

lemma link_rest {i r j s : ℕ} (hr : 4 ≤ r) (hs : 4 ≤ s) (he : link i r = link j s) :
    i = j ∧ r = s := by
  unfold link at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

lemma link_parent (i r : ℕ) : tag (link i r) = link i (par r) := by
  by_cases h : 5 ≤ r
  · rw [tag,link_spare h]
  have : r < 140 := by omega
  rw [parent_fixed this]
  interval_cases r <;> simp [tag,link,par]

lemma link_shade {r : ℕ} (hr : r < 140) (i : ℕ) : color (link i r) = shade r := by
  by_cases h : r = 4
  · subst r
    simp only [color,link,show ¬ (4 : ℕ) < 3 by decide,ite_false,ite_true]
    decide +kernel
  simp only [color,link,h,ite_false]
  split <;> rfl

lemma color_lt {r : ℕ} (hr : r < 140) : shade r < 7 :=
  (show ∀ r : Fin 140, shade r < 7 by decide +kernel) ⟨r,hr⟩

lemma port_color {r : ℕ} (hr : r < 5) : shade r = 0 :=
  (show ∀ r : Fin 5, shade r = 0 by decide +kernel) ⟨r,hr⟩

lemma link_lt {r : ℕ} (h : r < 140) (i : ℕ) : (link i r).2 < 140 := by
  unfold link
  split_ifs <;> simp [h]

def accepts (L : Layout) (i x : ℕ) : Prop :=
  x < 1120 ∨ (i < L.u ∧ x < 1126) ∨ (i < L.v ∧ x = 1126)

def includes (L : Layout) (i r : ℕ) : Prop :=
  r < 1124 ∨ (i < L.u ∧ r < 1130) ∨ (i < L.v ∧ r = 1130)

instance (L : Layout) (i x : ℕ) : Decidable (accepts L i x) := by
  unfold accepts
  infer_instance

instance (L : Layout) (i r : ℕ) : Decidable (includes L i r) := by
  unfold includes
  infer_instance

def fiber (L : Layout) (i : ℕ) := D.filter (accepts L i)
def portion (L : Layout) (i : ℕ) := (Ico 4 1131).filter (includes L i)
def pts (L : Layout) := (range L.K ×ˢ D).filter (fun a => accepts L a.1 a.2)
def initial := (range 4).image (fun r => (0,r))
def pieces (L : Layout) :=
  (range L.K ×ˢ Ico 4 1131).filter (fun a => includes L a.1 a.2)
def wire (a : Pos) := link a.1 a.2
def readers (L : Layout) := initial ∪ (pieces L).image wire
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

lemma initial_iff : a ∈ initial ↔ a.1 = 0 ∧ a.2 < 4 := by
  rcases a with ⟨i,r⟩
  simp [initial,eq_comm,and_comm]

lemma piece_iff : (i,r) ∈ pieces L ↔
    i < L.K ∧ 4 ≤ r ∧ r < 1131 ∧ includes L i r := by
  simp [pieces,and_assoc]

lemma no_overlap : Disjoint initial ((pieces L).image wire) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨⟨i,r⟩,hr,rfl⟩ := mem_image.mp hb
  have h := (piece_iff.mp hr).2.1
  rw [initial_iff] at ha
  change (link i r).1 = 0 ∧ (link i r).2 < 4 at ha
  by_cases he : r = 4
  · subst r
    simp [link] at ha
  · rw [link_spare (by omega : 5 ≤ r)] at ha
    exact h.not_gt ha.2

lemma wire_inj : Set.InjOn wire (pieces L : Set Pos) := by
  rintro ⟨i,r⟩ hr ⟨j,s⟩ hs he
  exact Prod.ext_iff.mpr (link_rest (piece_iff.mp hr).2.1 (piece_iff.mp hs).2.1 he)

lemma link_valid (hi : i < L.K) (hr : r ∈ I) (h : includes L i r) :
    link i r ∈ readers L := by
  by_cases h4 : 4 ≤ r
  · exact mem_union_right _ (mem_image_of_mem wire
      (piece_iff.mpr ⟨hi,h4,mem_range.mp hr,h⟩))
  by_cases h3 : r < 3
  · apply mem_union_left
    rw [initial_iff,link,ite_eq_left h3]
    exact ⟨rfl,by change r < 4; omega⟩
  have : r = 3 := by omega
  subst r
  cases i with
  | zero => exact mem_union_left _ (initial_iff.mpr ⟨rfl,by decide⟩)
  | succ i =>
    have hv : (i,4) ∈ pieces L := piece_iff.mpr
      ⟨by omega,le_rfl,by decide,.inl (by decide)⟩
    exact mem_union_right _ (mem_image_of_mem wire hv)

lemma parent_reader (hi : i < L.K) (hr : r < 140) : link i r ∈ readers L :=
  link_valid hi (parent_valid hr) (.inl (by omega))

lemma reader_rep (ha : a ∈ readers L) :
    ∃ i r, i < L.K ∧ r ∈ I ∧ includes L i r ∧ a = link i r := by
  rcases mem_union.mp ha with h|h
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    have := mem_range.mp hr
    refine ⟨0,r,L.pos,mem_range.mpr (by omega),.inl (by omega),?_⟩
    simp [link,show r ≠ 4 by omega]
  · obtain ⟨⟨i,r⟩,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hi,_,hl,hv⟩ := piece_iff.mp hr
    exact ⟨i,r,hi,mem_range.mpr hl,hv,rfl⟩

lemma at_valid (ha : a ∈ readers L) (i : ℕ) : atRow i a ∈ I := by
  obtain ⟨j,r,_,hr,_,rfl⟩ := reader_rep ha
  have := mem_range.mp hr
  apply mem_range.mpr
  unfold atRow link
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
    by_cases h : 5 ≤ r
    · rwa [link_spare h] at hs
    · omega
  rw [link_parent,parent_fixed h]

lemma tag_projection (ha : a ∈ readers L) (i : ℕ) : atRow i (tag a) < 140 := by
  unfold atRow
  split
  · decide
  · exact tag_small ha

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

lemma private_region (h : 5 ≤ r) (hz : z ∈ region L (link i r)) :
    z.1 = i ∧ z.2 ∈ R r := by
  rw [link_spare h] at hz
  obtain ⟨ht,hc⟩ := locate hz
  have hw : i = z.1 ∧ r = atRow z.1 (i,r) := (spare_iff (a := (i,r)) h).mp ht
  rw [← hw.2] at hc
  exact ⟨hw.1.symm,(col_row (pt_mem (region_sub _ _ hz)) hc).2⟩

end TLS09
