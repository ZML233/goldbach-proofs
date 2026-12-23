import Conjectures.TriangleLogSaving.Jr15.PairAll
import Conjectures.TriangleLogSaving.Jr15.Separated

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (fits)

variable {L : Layout} {e : Pos} {m d : Pos → ℝ}
variable {i x y : ℕ}

lemma same_tile_pair (h : Scene L e m d) (hz : total L d = 0)
    (hd : diff L d = {(i,x),(i,y)})
    (pc : PairCert x y (atRow i e)) : False := by
  have loc : slice i (diff L d) = {x,y} := by
    ext z
    rw [slice_mem (supp_in L d),hd]
    simp
  have hs (r) (hr : Single x y (atRow i e) r) : Half L m (region L (link i r)) := by
    have h1 (z) (h : z ∈ region L (link i r) ∩ diff L d) : z.1 = i := by
      have := (mem_inter.mp h).2
      rw [hd,mem_insert,mem_singleton] at this
      rcases this with rfl|rfl <;> rfl
    obtain ⟨hv,hc⟩ := sliced_one (supp_in L d) hr.1 h1 (by rw [loc]; exact hr.2.2)
    exact iso_bal h hz hv (outside hr.2.1) hc
  obtain ⟨r,hr,h5,t,ht,h5',hdj⟩ := pc.localize
  have hgi : Disjoint (region L (link i r)) (region L (link i t)) :=
    disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp hdj (private_region h5 ha).2 (private_region h5' hb).2
  have hall := full h (region_sub L _) (region_sub L _) (hs r hr) (hs t ht) hgi
  have here_all (z : Pos) (hl : z ∈ live L m) : (i,z.2) = z := by
    refine Prod.ext ?_ rfl
    rcases mem_union.mp (hall hl) with h'|h'
    · exact (private_region h5 h').1.symm
    · exact (private_region h5' h').1.symm
  have row {z : Pos} (hl : z ∈ live L m) {u : ℕ} (hu : u ∈ I) :
      z ∈ region L (link i u) ↔ z.2 ∈ R u := by
    have hh := here (show (i,z.2) ∈ pts L by rw [here_all z hl]; exact pos_in L m hl) hu
    rw [here_all z hl] at hh
    exact hh
  obtain ⟨z,hl,hx',hy'⟩ := find_third h (i,x) (i,y)
  have fit (u) (hu : Single x y (atRow i e) u) (v) (hv : Single x y (atRow i e) v) :
      fits z.2 (R u) (R v) := by
    have hm := clip h (hs u hu)
    have hn := clip h (hs v hv)
    have h1 (w) (hw : w ∈ region L (link i u) ∩ live L m) : w.2 ∈ R u :=
      (row (mem_inter.mp hw).2 hu.1).mp (mem_inter.mp hw).1
    have h2 (w) (hw : w ∈ region L (link i v) ∩ live L m) : w.2 ∈ R v :=
      (row (mem_inter.mp hw).2 hv.1).mp (mem_inter.mp hw).1
    constructor
    · intro hd'
      have ho := disjoint_left.mpr fun w hw hw' =>
        disjoint_left.mp hd' (h1 w hw) (h2 w hw')
      rcases mem_union.mp (full h (clip_sub ..) (clip_sub ..) hm hn ho hl) with hu'|hv'
      · exact mem_union_left _ (h1 z hu')
      · exact mem_union_right _ (h2 z hv')
    · intro hsub
      by_cases hz' : z.2 ∈ R v
      · right
        have sub : region L (link i u) ∩ live L m ⊆ region L (link i v) ∩ live L m := by
          intro w hw
          have h' := (mem_inter.mp hw).2
          exact mem_inter.mpr ⟨(row h' hv.1).mpr (hsub (h1 w hw)),h'⟩
        exact h1 z (nested h sub (clip_sub ..) hm hn hl
          (mem_inter.mpr ⟨(row hl hv.1).mpr hz',hl⟩))
      · exact .inl hz'
  have hz' := pc.restrict z.2 (pt_mem (pos_in L m hl)) fit
  rw [mem_insert,mem_singleton] at hz'
  rcases hz' with ex|ey
  · exact hx' ((here_all z hl).symm.trans (Prod.ext rfl ex))
  · exact hy' ((here_all z hl).symm.trans (Prod.ext rfl ey))

lemma no_two (h : Scene L e m d) (hz : total L d = 0) (hd : (diff L d).card = 2) : False := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,hne,hd'⟩ := card_eq_two.mp hd
  by_cases eq : i = j
  · subst j
    by_cases hs : Disjoint (labels (i,x)) (labels (i,y))
    · exact no_shared_label h hz hd' hs
    obtain ⟨a,hx',hy'⟩ := not_disjoint_iff.mp hs
    have hx := supp_in L d (show (i,x) ∈ diff L d by simp [hd'])
    have hy := supp_in L d (show (i,y) ∈ diff L d by simp [hd'])
    have ha : atRow i a ∈ parents x := (at_label hx').1
    have hb : atRow i a ∈ parents y := (at_label hy').1
    have hn : x ≠ y := fun he => hne (Prod.ext rfl he)
    have hr := (col_row (pt_mem hx) (mem_filter.mp ha).1).2
    have ht := (col_row (pt_mem hy) (mem_filter.mp hb).1).2
    exact same_tile_pair h hz hd' (pair_support (mem_filter.mp ha).2 hr ht hn _)
  · exact different_tiles h hz hd' eq

end TLS09.J15
