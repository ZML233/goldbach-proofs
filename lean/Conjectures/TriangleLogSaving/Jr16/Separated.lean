import Conjectures.TriangleLogSaving.Jr16.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

variable {L : Layout} {x y z e a b c : Pos} {m d : Pos → ℝ}

lemma different_tiles (h : Scene L e m d) (hz : total L d = 0)
    (hd : diff L d = {x,y}) (hne : x.1 ≠ y.1) : False := by
  obtain ⟨z,hl,hzx,hzy⟩ := find_third h x y
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  obtain ⟨a,ha,he,h5,hza⟩ := other_private hx hzx e
  obtain ⟨b,hb,hf,h6,hzb⟩ := other_private hy hzy e
  have ex := private_at h5 ((restricted_col hx).mp ha)
  have ey := private_at h6 ((restricted_col hy).mp hb)
  have hu := solitary h hz hd ha he
    (fun ht => hne (ex.symm.trans (private_at h5 ((restricted_col hy).mp ht))))
  rw [pair_comm] at hd
  have hv := solitary h hz hd hb hf
    (fun ht => hne ((private_at h6 ((restricted_col hx).mp ht)).symm.trans ey))
  obtain ⟨t,ht,ht'⟩ := touch_witness (together h hu hv hl hza hzb)
  exact hne (ex.symm.trans ((private_at h5 ht).trans ((private_at h6 ht').symm.trans ey)))

lemma free_labels (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) :
    ∃ p ∈ labels x, p ∉ labels z ∧ ∃ q ∈ labels x, q ∉ labels z ∧ p ≠ q := by
  have hc : (labels x ∩ labels z).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact one_common hx hz hne.symm (mem_inter.mp hp).1 (mem_inter.mp hp).2
      (mem_inter.mp hq).1 (mem_inter.mp hq).2
  have h := card_sdiff_add_card_inter (labels x) (labels z)
  rw [label_count hx] at h
  obtain ⟨p,q,hp,hq,hn⟩ := one_lt_card_iff.mp
    (show 1 < (labels x \ labels z).card by omega)
  exact ⟨p,(mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2,
    q,(mem_sdiff.mp hq).1,(mem_sdiff.mp hq).2,hn⟩

def lost (x e : Pos) := e ∈ labels x ∧ ∀ a ∈ column x, tag a = e → a = e

lemma usable (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) (he : ¬ lost x e) :
    ∃ a ∈ column x, a ≠ e ∧ z ∉ region L a ∧
      ∃ b ∈ column x, b ≠ e ∧ z ∉ region L b ∧ tag a ≠ tag b := by
  obtain ⟨p,hp,hp',q,hq,hq',hn⟩ := free_labels hx hz hne
  have choose (r : Pos) (hr : r ∈ labels x) (hr' : r ∉ labels z) :
      ∃ t ∈ column x, t ≠ e ∧ z ∉ region L t ∧ tag t = r := by
    obtain ⟨t,ht,hne',ht'⟩ : ∃ t ∈ column x, t ≠ e ∧ tag t = r := by
      by_cases h : r = e
      · subst r
        have hh : ¬ ∀ a ∈ column x, tag a = e → a = e := fun h' => he ⟨hr,h'⟩
        push Not at hh
        obtain ⟨t,ht,htag,ht'⟩ := hh
        exact ⟨t,ht,ht',htag⟩
      · exact ⟨r,label_col hr,h,label_eq hr⟩
    refine ⟨t,ht,hne',fun h => hr' ?_,ht'⟩
    rw [← ht']
    exact label_mem hz (region_mem.mp h).2
  obtain ⟨a,ha,he1,ha',hta⟩ := choose p hp hp'
  obtain ⟨b,hb,he2,hb',htb⟩ := choose q hq hq'
  exact ⟨a,ha,he1,ha',b,hb,he2,hb',by rwa [hta,htb]⟩

lemma small_cut (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) (he : lost x e) :
    ∃ a ∈ column x, a ≠ e ∧ z ∉ region L a ∧ (region L a).card ≤ 2 := by
  obtain ⟨p,hp,hp',q,hq,hq',hn⟩ := free_labels hx hz hne
  obtain ⟨r,hr,hr',hneq⟩ : ∃ r ∈ labels x, r ∉ labels z ∧ r ≠ e := by
    by_cases h : p = e
    · exact ⟨q,hq,hq',h ▸ hn.symm⟩
    · exact ⟨p,hp,hp',h⟩
  obtain ⟨a,ha,htag,_,hc⟩ := child_small hx he.1 he.2 hr hneq
  refine ⟨a,ha,fun h => hneq ?_,fun h => hr' ?_,hc⟩
  · exact htag.symm.trans ((congrArg tag h).trans (label_eq he.1))
  · rw [← htag]
    exact label_mem hz (region_mem.mp h).2

lemma labels_apart (hx : x ∈ pts L) (hy : y ∈ pts L) (hs : Disjoint (labels x) (labels y))
    (ha : a ∈ column x) (hb : b ∈ column y) : tag a ≠ tag b :=
  fun h => disjoint_left.mp hs (label_mem hx ha) (h.symm ▸ label_mem hy hb)

lemma column_miss (hx : x ∈ pts L) (hy : y ∈ pts L) (hs : Disjoint (labels x) (labels y))
    (ha : a ∈ column x) : a ∉ column y := fun h => labels_apart hx hy hs ha h rfl

lemma meet_from_support (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) (hl : z ∈ live L m)
    (ha : a ∈ column x) (he : a ≠ e) (ho : z ∉ region L a)
    (hb : b ∈ column y) (hf : b ≠ e) (ho' : z ∉ region L b) : touch L a b := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  have h1 := solitary h hz hd ha he (column_miss hx hy hs ha)
  rw [pair_comm] at hd
  exact together h h1 (solitary h hz hd hb hf (column_miss hy hx hs.symm hb)) hl ho ho'

lemma lost_case (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) (hl : z ∈ live L m) (hx' : z ≠ x) (hy' : z ≠ y)
    (he : lost x e) : False := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  have hfree : ¬lost y e := fun hu => disjoint_left.mp hs he.1 hu.1
  obtain ⟨a,ha,he1,ho,hc⟩ := small_cut hx (pos_in L m hl) hx' he
  obtain ⟨b,hb,he2,hp,c,ht,he3,hq,hne⟩ := usable hy (pos_in L m hl) hy' hfree
  have pair {w : Pos} := meet_from_support (b := w) h hz hd hs hl ha he1 ho
  obtain ⟨u,hu,hu'⟩ := touch_witness (pair hb he2 hp)
  obtain ⟨v,hv,hv'⟩ := touch_witness (pair ht he3 hq)
  have heq : u = v := by
    have hcard : ((region L a).erase x).card ≤ 1 := by
      rw [card_erase_of_mem ((restricted_col hx).mp ha)]
      omega
    apply card_le_one.mp hcard
    · refine mem_erase.mpr ⟨?_,hu⟩
      rintro rfl
      exact column_miss hy hx hs.symm hb (region_mem.mp hu').2
    · refine mem_erase.mpr ⟨?_,hv⟩
      rintro rfl
      exact column_miss hy hx hs.symm ht (region_mem.mp hv').2
  subst v
  have hne' : u ≠ y := fun hh => column_miss hx hy hs ha (hh ▸ (region_mem.mp hu).2)
  have hu0 := region_sub _ _ hu
  exact hne (one_common hu0 hy hne'
    (label_mem hu0 (region_mem.mp hu').2) (label_mem hy hb)
    (label_mem hu0 (region_mem.mp hv').2) (label_mem hy ht))

lemma no_shared_label (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) : False := by
  obtain ⟨z,hl,hx',hy'⟩ := find_third h x y
  by_cases hlx : lost x e
  · exact lost_case h hz hd hs hl hx' hy' hlx
  by_cases hly : lost y e
  · rw [pair_comm] at hd
    exact lost_case h hz hd hs.symm hl hy' hx' hly
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  obtain ⟨a,ha,he1,ho,b,hb,he2,hp,hab⟩ := usable hx (pos_in L m hl) hx' hlx
  obtain ⟨c,hc,he3,hq,t,ht,he4,hr,hct⟩ := usable hy (pos_in L m hl) hy' hly
  have pair {p q : Pos} := meet_from_support (a := p) (b := q) h hz hd hs hl
  exact no_clique (col_in hx ha) (col_in hx hb) (col_in hy hc) (col_in hy ht)
    (touch_of_mem ((restricted_col hx).mp ha) ((restricted_col hx).mp hb))
    (pair ha he1 ho hc he3 hq) (pair ha he1 ho ht he4 hr)
    (pair hb he2 hp hc he3 hq) (pair hb he2 hp ht he4 hr)
    (touch_of_mem ((restricted_col hy).mp hc) ((restricted_col hy).mp ht))
    hab (labels_apart hx hy hs ha hc) (labels_apart hx hy hs ha ht)
    (labels_apart hx hy hs hb hc) (labels_apart hx hy hs hb ht) hct

end TLS09.J16
