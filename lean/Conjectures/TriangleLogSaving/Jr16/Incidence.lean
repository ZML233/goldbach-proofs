import Conjectures.TriangleLogSaving.Jr16.Chain
import Conjectures.TriangleLogSaving.Jr16.Geometry

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

variable {L : Layout} {a b c d x y z : Pos}
def touch (L : Layout) (a b : Pos) : Prop := ¬ Disjoint (region L a) (region L b)

lemma touch_witness (h : touch L a b) : ∃ x ∈ region L a, x ∈ region L b :=
  not_disjoint_iff.mp h

lemma touch_of_mem (hx : x ∈ region L a) (hy : x ∈ region L b) :
    touch L a b := not_disjoint_iff.mpr ⟨x,hx,hy⟩

lemma touch.symm (h : touch L a b) : touch L b a := fun g => h g.symm

lemma touch.up (h : touch L a b) : touch L (tag a) (tag b) := by
  obtain ⟨x,hx,hy⟩ := touch_witness h
  exact touch_of_mem (parent_region L a hx) (parent_region L b hy)

lemma touch_at {i : ℕ} (h : touch L a b) (h5 : isPriv a.2) (hi : a.1 = i) :
    ∃ t, t ∈ I ∧ b = link i t := by
  obtain ⟨z,hz,hh⟩ := touch_witness h
  have ht := (spare_iff h5).mp (locate hz).1
  obtain ⟨hu,hv⟩ := locate hh
  exact ⟨_,col_subset (pt_mem (region_sub _ _ hh)) hv,by rw [← hi,ht.1]; exact hu⟩

lemma label_mem (hx : x ∈ pts L) (h : a ∈ column x) : tag a ∈ labels x := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  rw [link_parent]
  exact mem_image_of_mem _ (par_in (pt_mem hx) hr)

lemma label_col (h : a ∈ labels x) : a ∈ column x := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mp hr).1

lemma label_eq (h : a ∈ labels x) : tag a = a := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  rw [link_parent,parent_fixed (mem_filter.mp hr).2]

lemma label_count (hx : x ∈ pts L) : (labels x).card = 3 := by
  rw [labels,card_image_of_injOn (link_inj _).injOn,parent_three (pt_mem hx)]

lemma at_label (h : a ∈ labels x) :
    atRow x.1 a ∈ parents x.2 ∧ a = link x.1 (atRow x.1 a) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  rw [pull_row]
  exact ⟨hr,rfl⟩

def near (a b : ℕ) := a ≠ b ∧ (a+3) % 7 ≠ b ∧ (b+3) % 7 ≠ a
instance (a b : ℕ) : Decidable (near a b) := by unfold near; infer_instance

lemma label_colors (hx : x ∈ pts L) (ha : a ∈ labels x) (hb : b ∈ labels x)
    (hne : a ≠ b) : near (color a) (color b) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  have he : r ≠ s := fun h => hne (congrArg _ h)
  have h1 := color_rule (pt_mem hx) hr hs he
  have h2 := color_rule (pt_mem hx) hs hr he.symm
  rw [link_shade (mem_filter.mp hr).2,link_shade (mem_filter.mp hs).2]
  exact ⟨h1.1,h1.2,h2.2⟩

lemma touch.colors (h : touch L a b) (hne : tag a ≠ tag b) :
    near (color (tag a)) (color (tag b)) := by
  obtain ⟨x,hx,hy⟩ := touch_witness h
  have hp := region_sub _ _ hx
  exact label_colors hp (label_mem hp (region_mem.mp hx).2)
    (label_mem hp (region_mem.mp hy).2) hne

lemma port_tag (a : Pos) (h : ¬ isPriv a.2) : color (tag a) = 0 := by
  have hp : a.2 < 140 := port_small h
  rw [tag,parent_fixed hp,link_shade hp,port_color h]

lemma private_side (h : touch L a b) (hne : tag a ≠ tag b) :
    isPriv a.2 ∨ isPriv b.2 := by
  by_contra! hn
  exact (h.colors hne).1 ((port_tag a hn.1).trans (port_tag b hn.2).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma no_four : ∀ i j k l : Fin 7, near i j → near i k → near i l →
    near j k → near j l → near k l → False := by decide +kernel

lemma color_limit {a : Pos} (h : a ∈ readers L) : color (tag a) < 7 :=
  color_lt (tag_small h)

lemma no_clique (ha : a ∈ readers L) (hb : b ∈ readers L) (hc : c ∈ readers L)
    (hd : d ∈ readers L) (hab : touch L a b) (hac : touch L a c) (had : touch L a d)
    (hbc : touch L b c) (hbd : touch L b d) (hcd : touch L c d)
    (ab : tag a ≠ tag b) (ac : tag a ≠ tag c) (ad : tag a ≠ tag d)
    (bc : tag b ≠ tag c) (bd : tag b ≠ tag d) (cd : tag c ≠ tag d) : False :=
  no_four ⟨_,color_limit ha⟩ ⟨_,color_limit hb⟩ ⟨_,color_limit hc⟩ ⟨_,color_limit hd⟩
    (hab.colors ab) (hac.colors ac) (had.colors ad) (hbc.colors bc)
    (hbd.colors bd) (hcd.colors cd)

lemma one_common (hx : x ∈ pts L) (hy : y ∈ pts L) (hne : x ≠ y)
    (ha : a ∈ labels x) (ha' : a ∈ labels y) (hb : b ∈ labels x) (hb' : b ∈ labels y) :
    a = b := by
  by_contra hn
  have hc : touch L a b :=
    touch_of_mem (region_mem.mpr ⟨hx,label_col ha⟩) (region_mem.mpr ⟨hx,label_col hb⟩)
  have htag : tag a ≠ tag b := by rwa [label_eq ha,label_eq hb]
  have same (t : Pos) (h : isPriv t.2) (ht : t ∈ labels x) (ht' : t ∈ labels y) :
      x.1 = y.1 :=
    ((spare_iff h).mp (at_label ht).2).1.symm.trans
      ((spare_iff h).mp (at_label ht').2).1
  have he : x.1 = y.1 := by
    rcases private_side hc htag with h|h
    · exact same a h ha ha'
    · exact same b h hb hb'
  obtain ⟨hp,ea⟩ := at_label ha
  obtain ⟨hq,eb⟩ := at_label hb
  have hd : atRow x.1 a ≠ atRow x.1 b :=
    fun h => hn (ea.trans ((congrArg (link x.1) h).trans eb.symm))
  have rel := (geom (pt_mem hx)).1 _ hp _ hq hd
  have h1 := (col_row (pt_mem hy) (mem_filter.mp (at_label ha').1).1).2
  have h2 := (col_row (pt_mem hy) (mem_filter.mp (at_label hb').1).1).2
  rw [← he] at h1 h2
  exact hne (Prod.ext he (meet_at rel h1 h2).symm)

lemma child_unique (h : touch L a b) (ha : 140 ≤ a.2) (hb : 140 ≤ b.2)
    (he : tag a = tag b) : a = b := by
  obtain ⟨x,hx,hy⟩ := touch_witness h
  obtain ⟨ea,h1⟩ := locate hx
  obtain ⟨eb,h2⟩ := locate hy
  have pa := (spare_iff (child_priv ha)).mp ea
  have pb := (spare_iff (child_priv hb)).mp eb
  have ht : par (atRow x.1 a) = par (atRow x.1 b) := by
    apply link_inj x.1
    rw [← link_parent,← link_parent,← ea,← eb,he]
  exact ea.trans ((congrArg (link x.1)
    (relative (pt_mem (region_sub _ _ hx)) h1 h2 (by omega) (by omega) ht)).trans eb.symm)

lemma child_small (hx : x ∈ pts L) (ha : a ∈ labels x)
    (h : ∀ t ∈ column x, tag t = a → t = a) (hb : b ∈ labels x) (hne : b ≠ a) :
    ∃ t ∈ column x, tag t = b ∧ t ≠ b ∧ (region L t).card ≤ 2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  have hh (r : ℕ) (hr : r ∈ C x.2) (he : par r = p) : r = p := by
    apply link_inj x.1
    exact h _ (mem_image_of_mem _ hr) (by rw [link_parent,he])
  obtain ⟨r,hr,htag,hs,hc⟩ := (geom (pt_mem hx)).2.1 p hp hh q hq
    (fun e => hne (congrArg _ e))
  refine ⟨link x.1 r,mem_image_of_mem _ hr,by rw [link_parent,htag],?_,?_⟩
  · have := (mem_filter.mp hq).2
    exact fun eq => (show r ≠ q by omega) (link_inj x.1 eq)
  have sub : region L (link x.1 r) ⊆ (R r).image (fun y => (x.1,y)) := by
    intro z hz
    obtain ⟨h1,h2⟩ := private_region (child_priv hs) hz
    exact mem_image.mpr ⟨z.2,h2,Prod.ext h1.symm rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans hc)

end TLS09.J16
