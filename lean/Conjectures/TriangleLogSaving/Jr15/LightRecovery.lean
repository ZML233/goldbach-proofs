import Conjectures.TriangleLogSaving.Jr15.Support
import Conjectures.TriangleLogSaving.Jr15.Boxes

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

variable {L : Layout} {e a b x y : Pos} {m d : Pos → ℝ} {i p q : ℕ}

lemma vacant (h : Scene L e m d) (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) : total L d = 0 := by
  obtain ⟨r,h5,hr,he,hd⟩ := vacancy (tag_projection ha 0) (tag_projection hb 0) (atRow 0 e)
  apply vacancy_zero h (parent_reader L.pos hr) (outside he)
  intro z hz hl
  obtain ⟨he',hm⟩ := private_region h5 hz
  have hc : z.2 ∈ slice 0 (live L m) := (slice_mem (pos_in L m)).mpr (by rwa [← he'])
  exact disjoint_left.mp hd hm (projected_live hs 0 hc)

lemma light_clash (h : Scene L e m d) (hz : total L d = 0)
    (hd : 3 ≤ (diff L d).card) (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hne : a ≠ e) (hne' : b ≠ e)
    (one : (region L a ∩ light L m d).card = 1)
    (one' : (region L b ∩ light L m d).card = 1)
    (bad : Disjoint (region L a ∩ live L m) (region L b ∩ live L m)) : False := by
  classical
  have hc := light_size h hd
  have eq : diff L d = light L m d := by
    apply Subset.antisymm _ (light_in L m d)
    intro z hz'
    refine mem_filter.mpr ⟨hz',fun hu => ?_⟩
    by_cases he : z ∈ region L a
    · exact no_bright h hz hc hb hne' one' hz' hu (fun he' =>
        disjoint_left.mp bad (mem_inter.mpr ⟨he,h.incl hz'⟩) (mem_inter.mpr ⟨he',h.incl hz'⟩))
    · exact no_bright h hz hc ha hne one hz' hu he
  rw [← eq] at one one'
  have sub := full h (clip_sub L a m) (clip_sub L b m)
    (clip h (iso_bal h hz ha hne one)) (clip h (iso_bal h hz hb hne' one')) bad
  have cover : diff L d ⊆ (region L a ∩ diff L d) ∪ (region L b ∩ diff L d) := by
    intro z h'
    rcases mem_union.mp (sub (h.incl h')) with hu|hu
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hu).1,h'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hu).1,h'⟩)
  have := hd.trans ((card_le_card cover).trans (card_union_le ..))
  omega


lemma light_live (h : Scene L e m d) {u : ℕ} (hu : u ∈ slice i (light L m d)) :
    (i,u) ∈ live L m :=
  h.incl (light_in L m d ((slice_mem ((light_in L m d).trans (supp_in L d))).mp hu))

/- Two light points in one tile: only the cases of `Rest` are left. -/
lemma verdict_at (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (hp : p < 287) (hq : q < 287) (sub : slice i (live L m) ⊆ R p ∪ R q)
    (hc : 1 < (slice i (light L m d)).card) :
    Rest p q (slice i (light L m d)) (atRow i e) := by
  let A := slice i (light L m d)
  have inner := (light_in L m d).trans (supp_in L d)
  have inc : A ⊆ slice i (live L m) :=
    fun _ hx => (slice_mem (pos_in L m)).mpr (light_live h hx)
  have exposed (x : ℕ) (hx : x ∈ A) (r : ℕ) (hr : r ∈ priv) (he : R r ∩ (R p ∪ R q) = {x}) :
      r = atRow i e := by
    obtain ⟨hk,h5⟩ := private_iff.mp hr
    have hx' := (slice_mem inner).mp hx
    have hm : x ∈ R r := (mem_inter.mp (show x ∈ R r ∩ (R p ∪ R q) by rw [he]; simp)).1
    have eq : R r ∩ slice i (live L m) = {x} :=
      Subset.antisymm (he ▸ inter_subset_inter Subset.rfl sub)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,inc hx⟩))
    have hh : region L (link i r) ∩ live L m = {(i,x)} := by
      rw [sliced_inter (pos_in L m) hk
        (fun _ hu => (private_region h5 (mem_inter.mp hu).1).1),eq,image_singleton]
    have hv := col_in (inner hx') (mem_image_of_mem (link i) (row_col hk hm).2)
    have he' := expose_light h hz Subset.rfl _ hx' _ hv hh
    rw [← he',pull_row]
  refine (clash hp hq (inc.trans sub) hc (atRow i e) exposed).resolve_left ?_
  rintro ⟨r,hr,he,s,ht,he',h1,h2,h3⟩
  obtain ⟨hr',hr5⟩ := private_iff.mp hr
  obtain ⟨ht',ht5⟩ := private_iff.mp ht
  obtain ⟨hu,hv⟩ := sliced_one inner hr'
    (fun _ hh => (private_region hr5 (mem_inter.mp hh).1).1) h1
  obtain ⟨hu',hv'⟩ := sliced_one inner ht'
    (fun _ hh => (private_region ht5 (mem_inter.mp hh).1).1) h2
  refine light_clash h hz hd hu hu' (outside he) (outside he') hv hv' (disjoint_left.mpr ?_)
  intro z hz1 hz2
  obtain ⟨hrz,hl⟩ := mem_inter.mp hz1
  obtain ⟨heq,hrm⟩ := private_region hr5 hrz
  have hm : z.2 ∈ slice i (live L m) := (slice_mem (pos_in L m)).mpr (by rwa [← heq])
  exact disjoint_left.mp h3 (mem_inter.mpr ⟨hrm,sub hm⟩)
    (mem_inter.mpr ⟨(private_region ht5 (mem_inter.mp hz2).1).2,sub hm⟩)

lemma few_alone (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (hp : p < 287) (sub : slice i (live L m) ⊆ R p) :
    (slice i (light L m d)).card ≤ 1 := by
  by_contra! hc
  have hr := verdict_at h hz hd hp hp (sub.trans subset_union_left) hc
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (slice i (light L m d)).card by omega)
  have hu' := sub ((slice_mem (pos_in L m)).mpr (light_live h hu))
  exact disjoint_left.mp hr.1 hu' hu'

lemma tile_row {z : Pos} (hz : z ∈ pts L) (h : z.1 = i) {r : ℕ} (hr : r ∈ I) :
    z ∈ region L (link i r) ↔ z.2 ∈ R r := by
  subst h
  exact here hz hr

lemma link_port (h : p < 5) (i : ℕ) : (link i p).2 < 5 := by
  unfold link
  split_ifs <;> simp <;> omega

lemma link_apart (hp : p < 287) (hq : q < 287) (hd : Disjoint (R p) (R q)) :
    Disjoint (region L (link i p)) (region L (link i q)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have tp : tag (link i p) = link i p := by rw [link_parent,parent_fixed hp]
  have tq : tag (link i q) = link i q := by rw [link_parent,parent_fixed hq]
  have hne : tag (link i p) ≠ tag (link i q) := by
    rw [tp,tq]
    intro he
    have he' := link_inj i he
    subst he'
    obtain ⟨u,hu,_⟩ := row_point (parent_valid hp)
    exact disjoint_left.mp hd hu hu
  have hx' := region_sub _ _ hx
  have key {r : ℕ} (h : 5 ≤ (link i r).2) (hm : x ∈ region L (link i r)) : x.1 = i :=
    (private_region (le_of_not_gt fun hh => (link_port hh i).not_ge h) hm).1
  have hi : x.1 = i := (private_side (touch_of_mem hx hy) hne).elim
    (fun h => key h hx) (fun h => key h hy)
  exact disjoint_left.mp hd ((tile_row hx' hi (parent_valid hp)).mp hx)
    ((tile_row hx' hi (parent_valid hq)).mp hy)

lemma half_up (h : Scene L e m d) (hs : live L m ⊆ region L a ∪ region L b)
    (dis : Disjoint (region L (tag a)) (region L (tag b))) (ha : Half L m (region L a)) :
    Half L m (region L (tag a)) := by
  have eq : ∑ x ∈ region L a, m x = ∑ x ∈ region L (tag a), m x := by
    refine sum_subset (parent_region L a) fun x hx hn =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn x (region_sub _ _ hx))
    rcases mem_union.mp (hs (mem_filter.mpr ⟨region_sub _ _ hx,hpos⟩)) with hh|hh
    · exact hn hh
    · exact disjoint_left.mp dis hx (parent_region L b hh)
  rw [Half,← eq]
  exact ha

lemma solo_out (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (hp : p < 287) (hq : q < 287)
    (hs : live L m ⊆ region L (link i p) ∪ region L (link i q))
    (bp : Half L m (region L (link i p))) {r : ℕ} (hr : r ∈ priv) (he : r ≠ atRow i e)
    (h1 : (R r ∩ slice i (light L m d)).card = 1) (h2 : Disjoint (R r) (R q))
    (h3 : 1 < (slice i (light L m d) ∩ R p).card) : False := by
  classical
  have inner := (light_in L m d).trans (supp_in L d)
  obtain ⟨hr',h5⟩ := private_iff.mp hr
  obtain ⟨hu,hv⟩ := sliced_one inner hr'
    (fun _ hh => (private_region h5 (mem_inter.mp hh).1).1) h1
  have sub : region L (link i r) ∩ live L m ⊆ region L (link i p) := by
    intro z hz'
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz'
    refine (mem_union.mp (hs hz2)).resolve_right fun hh => ?_
    obtain ⟨hi,hm⟩ := private_region h5 hz1
    exact disjoint_left.mp h2 hm ((tile_row (pos_in L m hz2) hi (parent_valid hq)).mp hh)
  obtain ⟨u,v,hu1,hv1,huv⟩ := one_lt_card_iff.mp h3
  obtain ⟨hu1,hu2⟩ := mem_inter.mp hu1
  obtain ⟨hv1,hv2⟩ := mem_inter.mp hv1
  have inP {w : ℕ} (hw : w ∈ slice i (light L m d)) (hw' : w ∈ R p) :
      (i,w) ∈ region L (link i p) :=
    (here (pos_in L m (light_live h hw)) (parent_valid hp)).mpr hw'
  by_cases hY : ∃ y ∈ diff L d, Half L m {y}
  · obtain ⟨y,hy,hY⟩ := hY
    have hyr : y ∈ region L (link i r) := by_contra fun hn =>
      no_bright h hz (light_size h hd) hu (outside he) hv hy hY hn
    have hyp := sub (mem_inter.mpr ⟨hyr,h.incl hy⟩)
    have key {w : ℕ} (hw : w ∈ slice i (light L m d)) (hw' : w ∈ R p) : (i,w) = y :=
      mem_singleton.mp (nested h (singleton_subset_iff.mpr hyp) (region_sub _ _) hY bp
        (light_live h hw) (inP hw hw'))
    exact huv (congrArg Prod.snd ((key hu1 hu2).trans (key hv1 hv2).symm))
  · push Not at hY
    have eq : diff L d = light L m d :=
      Subset.antisymm (fun z hz' => mem_filter.mpr ⟨hz',hY z hz'⟩) (light_in L m d)
    have br := clip h (iso_bal h hz hu (outside he) (by rw [eq]; exact hv))
    have key {w : ℕ} (hw : w ∈ slice i (light L m d)) (hw' : w ∈ R p) :
        w ∈ R r ∩ slice i (light L m d) := by
      have hh := nested h sub (region_sub _ _) br bp (light_live h hw) (inP hw hw')
      exact mem_inter.mpr ⟨(private_region h5 (mem_inter.mp hh).1).2,hw⟩
    have := card_le_card (insert_subset_iff.mpr
      ⟨key hu1 hu2,singleton_subset_iff.mpr (key hv1 hv2)⟩)
    rw [card_pair huv,h1] at this
    omega

end TLS09.J15
