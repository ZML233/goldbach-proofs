import Conjectures.TriangleLogSaving.Jr15.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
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

/- The case of a parent `e` through `x` that leaves only a row of size two. -/
lemma lost_case (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) (hl : z ∈ live L m) (hy' : z ≠ y)
    (he : e ∈ column x) (ha : a ∈ column x) (he1 : a ≠ e) (ho : z ∉ region L a)
    (hc : (region L a).card ≤ 2) : False := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  have hxa := (restricted_col hx).mp ha
  have hey : e ∉ column y := column_miss hx hy hs he
  have pair {b : Pos} (hb : b ∈ column y) (hp : z ∉ region L b) : touch L a b :=
    meet_from_support h hz hd hs hl ha he1 ho hb (fun hh => hey (hh ▸ hb)) hp
  have away {b : Pos} (hb : b ∈ column y) : x ∉ region L b :=
    fun hh => column_miss hy hx hs.symm hb (region_mem.mp hh).2
  have hyz := pos_in L m hl
  by_cases hw : ∃ w ∈ region L a, w ≠ x
  · obtain ⟨w,hw,hwx⟩ := hw
    have hwy : w ≠ y := fun hh => column_miss hx hy hs ha (hh ▸ (region_mem.mp hw).2)
    obtain ⟨b,hb,hb1,hb2⟩ := miss_both hy (region_sub _ _ hw) hyz hwy hy'
    obtain ⟨u,hu,hu'⟩ := touch_witness (pair hb hb2)
    have hcard : ((region L a).erase x).card ≤ 1 := by
      rw [card_erase_of_mem hxa]
      omega
    have hux : u ≠ x := by
      rintro rfl
      exact away hb hu'
    have huw : u = w := card_le_one.mp hcard u (mem_erase.mpr ⟨hux,hu⟩) w (mem_erase.mpr ⟨hwx,hw⟩)
    exact hb1 (huw ▸ hu')
  · push Not at hw
    obtain ⟨b,hb,hb1,hb2⟩ := miss_both hy hyz hyz hy' hy'
    obtain ⟨u,hu,hu'⟩ := touch_witness (pair hb hb2)
    exact away hb (hw u hu ▸ hu')

lemma no_shared_label (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) : False := by
  obtain ⟨z,hl,hx',hy'⟩ := find_third h x y
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  rcases usable hx (pos_in L m hl) hx' e with
    ⟨a,ha,he1,ho,b,hb,he2,hp,hab⟩|⟨he,a,ha,hn,-,ho,hc⟩
  swap
  · exact lost_case h hz hd hs hl hy' he ha hn ho hc
  rcases usable hy (pos_in L m hl) hy' e with
    ⟨c,hc,he3,hq,t,ht,he4,hr,hct⟩|⟨he,a,ha,hn,-,ho,hc⟩
  swap
  · rw [pair_comm] at hd
    exact lost_case h hz hd hs.symm hl hx' he ha hn ho hc
  have pair {p q : Pos} := meet_from_support (a := p) (b := q) h hz hd hs hl
  exact no_clique (col_in hx ha) (col_in hx hb) (col_in hy hc) (col_in hy ht)
    (touch_of_mem ((restricted_col hx).mp ha) ((restricted_col hx).mp hb))
    (pair ha he1 ho hc he3 hq) (pair ha he1 ho ht he4 hr)
    (pair hb he2 hp hc he3 hq) (pair hb he2 hp ht he4 hr)
    (touch_of_mem ((restricted_col hy).mp hc) ((restricted_col hy).mp ht))
    hab (labels_apart hx hy hs ha hc) (labels_apart hx hy hs ha ht)
    (labels_apart hx hy hs hb hc) (labels_apart hx hy hs hb ht) hct

end TLS09.J15
