import Conjectures.TriangleLogSaving.Jr16.Support
import Conjectures.TriangleLogSaving.Jr16.Boxes

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

variable {L : Layout} {e a b x y : Pos} {m d : Pos → ℝ}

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

lemma few_in_block (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) (i : ℕ) :
    (slice i (light L m d)).card ≤ 1 := by
  by_contra! hc
  let B := R (atRow i (tag a)) ∪ R (atRow i (tag b))
  let A := slice i (light L m d)
  have sub := projected_live hs i
  have inner := (light_in L m d).trans (supp_in L d)
  have inc : A ⊆ slice i (live L m) :=
    fun _ hx => (slice_mem (pos_in L m)).mpr
      (h.incl (light_in L m d ((slice_mem inner).mp hx)))
  have exposed (x : ℕ) (hx : x ∈ A) (r : ℕ) (hr : r ∈ priv) (he : R r ∩ B = {x}) :
      r = atRow i e := by
    obtain ⟨hk,h5⟩ := private_iff.mp hr
    have hx' := (slice_mem inner).mp hx
    have hm : x ∈ R r := (mem_inter.mp (show x ∈ R r ∩ B by rw [he]; simp)).1
    have eq : R r ∩ slice i (live L m) = {x} :=
      Subset.antisymm (he ▸ inter_subset_inter Subset.rfl sub)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,inc hx⟩))
    have hh : region L (link i r) ∩ live L m = {(i,x)} := by
      rw [sliced_inter (pos_in L m) hk
        (fun _ hu => (private_region h5 (mem_inter.mp hu).1).1),eq,image_singleton]
    have hv := col_in (inner hx') (mem_image_of_mem (link i) (row_col hk hm).2)
    have he' := expose_light h hz Subset.rfl _ hx' _ hv hh
    rw [← he',pull_row]
  obtain ⟨r,hr,he,s,ht,he',h1,h2,h3⟩ :=
    clash (tag_projection ha i) (tag_projection hb i) (inc.trans sub) hc (atRow i e) exposed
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

lemma no_many (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) : False := by
  have one := few_in_block h hz hd ha hb hs
  have sub := (light_in L m d).trans (supp_in L d)
  have eq {u v : Pos} (hu : u ∈ light L m d) (hv : v ∈ light L m d)
      (he : u.1 = v.1) : u = v := by
    apply Prod.ext he
    apply card_le_one.mp (one u.1)
    · exact (slice_mem sub).mpr hu
    · exact (slice_mem sub).mpr (by rwa [he])
  obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (light_size h hd)
  have separate {u v : Pos} (hu : u ∈ light L m d) (hn : v ≠ u) :
      ∃ r ∈ readers L, r ≠ e ∧ isPriv r.2 ∧ r.1 = u.1 ∧
        (region L r ∩ light L m d).card = 1 := by
    obtain ⟨r,hr,he,h5,_⟩ := other_private (sub hu) hn e
    have hm := (restricted_col (sub hu)).mp hr
    have heq := private_at h5 hm
    refine ⟨r,col_in (sub hu) hr,he,h5,heq,card_eq_one.mpr ⟨u,?_⟩⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,hu⟩))
    intro z hz'
    obtain ⟨hrz,hz'⟩ := mem_inter.mp hz'
    exact mem_singleton.mpr (eq hz' hu ((private_at h5 hrz).symm.trans heq))
  obtain ⟨r,hr,he,h5,hx',hc⟩ := separate hx hne.symm
  obtain ⟨s,ht,hf,h6,hy',hc'⟩ := separate hy hne
  refine light_clash h hz hd hr ht he hf hc hc' (disjoint_left.mpr ?_)
  intro z h1 h2
  have ex := private_at h5 (mem_inter.mp h1).1
  have ey := private_at h6 (mem_inter.mp h2).1
  exact hne (eq hx hy (hx'.symm.trans (ex.trans (ey.symm.trans hy'))))

end TLS09.J16
