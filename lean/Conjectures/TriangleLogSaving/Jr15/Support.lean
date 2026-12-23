import Conjectures.TriangleLogSaving.Jr15.Scene

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

variable {L : Layout} {e a b x y z : Pos} {m d : Pos → ℝ} {i r s : ℕ}

lemma outside (h : r ≠ atRow i e) : link i r ≠ e := by
  intro he
  exact h ((pull_row i r).symm.trans (congrArg (atRow i) he))

lemma restricted_col (hx : x ∈ pts L) : a ∈ column x ↔ x ∈ region L a :=
  ⟨fun h => region_mem.mpr ⟨hx,h⟩,fun h => (region_mem.mp h).2⟩

lemma private_at (ha : 5 ≤ a.2) (hx : x ∈ region L a) : a.1 = x.1 :=
  ((spare_iff ha).mp (locate hx).1).1

lemma other_private (hx : x ∈ pts L) (hz : z ≠ x) (e : Pos) :
    ∃ a ∈ column x, a ≠ e ∧ 5 ≤ a.2 ∧ z ∉ region L a := by
  obtain ⟨r,hr,h5,he,t,ht,h5',he',hinter⟩ := private_meet (pt_mem hx) (atRow x.1 e)
  by_cases h : z ∈ region L (link x.1 r)
  · refine ⟨link x.1 t,mem_image_of_mem _ ht,outside he',by rw [link_spare h5']; exact h5',?_⟩
    intro h'
    obtain ⟨eq,hm⟩ := private_region h5 h
    exact hz (Prod.ext eq (hinter _ hm (private_region h5' h').2))
  · exact ⟨link x.1 r,mem_image_of_mem _ hr,outside he,by rw [link_spare h5]; exact h5,h⟩

def slice (i : ℕ) (A : Finset Pos) := D.filter (fun x => (i,x) ∈ A)

lemma slice_mem {A : Finset Pos} (hA : A ⊆ pts L) {u : ℕ} :
    u ∈ slice i A ↔ (i,u) ∈ A := by
  rw [slice,mem_filter]
  exact ⟨And.right,fun h => ⟨pt_mem (hA h),h⟩⟩

lemma sliced_inter {A : Finset Pos} (hA : A ⊆ pts L) (hr : r ∈ I)
    (h : ∀ z ∈ region L (link i r) ∩ A, z.1 = i) :
    region L (link i r) ∩ A = (R r ∩ slice i A).image (fun x => (i,x)) := by
  ext z
  constructor
  · intro hz
    have ee : (i,z.2) = z := Prod.ext (h z hz).symm rfl
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    rw [← ee] at hz1 hz2
    exact mem_image.mpr ⟨z.2,mem_inter.mpr ⟨(here (hA hz2) hr).mp hz1,
      (slice_mem hA).mpr hz2⟩,ee⟩
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
    have hm := (slice_mem hA).mp hu2
    exact mem_inter.mpr ⟨(here (hA hm) hr).mpr hu1,hm⟩

lemma sliced_one {A : Finset Pos} (hA : A ⊆ pts L) (hr : r ∈ I)
    (h : ∀ z ∈ region L (link i r) ∩ A, z.1 = i)
    (hu : (R r ∩ slice i A).card = 1) :
    link i r ∈ readers L ∧ (region L (link i r) ∩ A).card = 1 := by
  have he : (region L (link i r) ∩ A).card = 1 := by
    rw [sliced_inter hA hr h,card_image_of_injOn]
    · exact hu
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have hp := card_pos.mp (show 0 < (region L (link i r) ∩ A).card by omega)
  obtain ⟨z,hz⟩ := hp
  exact ⟨col_in (hA (mem_inter.mp hz).2) (region_mem.mp (mem_inter.mp hz).1).2,he⟩

lemma projected_live (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) (i : ℕ) :
    slice i (live L m) ⊆ R (atRow i (tag a)) ∪ R (atRow i (tag b)) := by
  intro u hu
  have hp := hs ((slice_mem (pos_in L m)).mp hu)
  exact mem_union.mpr ((mem_union.mp hp).imp projection projection)

lemma vacancy_zero (h : Scene L e m d) {a : Pos} (ha : a ∈ readers L)
    (he : a ≠ e) (hn : ∀ z ∈ region L a, z ∉ live L m) : total L d = 0 := by
  have hd : (∑ z ∈ region L a, d z) = 0 := by
    refine sum_eq_zero fun z hz => by_contra fun hn' => ?_
    exact hn _ hz (h.incl (mem_filter.mpr ⟨region_sub L _ hz,hn'⟩))
  have hm : (∑ z ∈ region L a, m z) = 0 := by
    refine sum_eq_zero fun z hz => le_antisymm ?_ (h.nn z (region_sub L _ hz))
    exact le_of_not_gt fun hu => hn _ hz (mem_filter.mpr ⟨region_sub _ _ hz,hu⟩)
  by_contra hne
  have hc := h.bal a (mem_filter.mpr ⟨mem_erase.mpr ⟨he,ha⟩,by simp [score,hd,hne]⟩)
  rw [Half,hm] at hc
  linarith only [mass_pos h,hc]

lemma solitary (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (ha : a ∈ column x) (he : a ≠ e) (hn : a ∉ column y) : Half L m (region L a) := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  apply iso_bal h hz (col_in hx ha) he
  have hm := (restricted_col hx).mp ha
  have ho : y ∉ region L a := fun h' => hn (region_mem.mp h').2
  rw [hd,show region L a ∩ {x,y} = {x} from by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind,card_singleton]

lemma find_third (h : Scene L e m d) (x y : Pos) :
    ∃ z ∈ live L m, z ≠ x ∧ z ≠ y := by
  by_contra! hn
  have sub : live L m ⊆ ({x,y} : Finset Pos) := by
    intro z hz
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (hn z hz)
  have hc := h.size.trans ((card_le_card sub).trans (card_insert_le ..))
  rw [card_singleton] at hc
  omega

/- The row number of `e` in the tile of `x`, or an unused number. -/
lemma erased_row (x e : Pos) : ∃ f, (∀ r ∈ C x.2, r ≠ f → link x.1 r ≠ e) ∧
    (e ∈ column x ∨ f = 2962) := by
  by_cases h : e ∈ column x
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact ⟨r,fun t _ hn he => hn (link_inj _ he),.inl h⟩
  · exact ⟨2962,fun r hr _ he => h (he ▸ mem_image_of_mem _ hr),.inr rfl⟩

lemma not_here (hz : z ∈ pts L) (hr : r ∈ I) (h : z.1 = x.1) (hn : z.2 ∉ R r) :
    z ∉ region L (link x.1 r) := by
  rw [← h]
  exact fun hh => hn ((here (i := z.1) (x := z.2) hz hr).mp hh)

lemma not_there (h5 : 5 ≤ r) (h : z.1 ≠ x.1) : z ∉ region L (link x.1 r) :=
  fun hh => h (private_region h5 hh).1

lemma tops_apart {t : ℕ} (h : par r ≠ par t) (i : ℕ) : tag (link i r) ≠ tag (link i t) := by
  rw [link_parent,link_parent]
  exact fun he => h (link_inj i he)

lemma usable (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) (e : Pos) :
    (∃ a ∈ column x, a ≠ e ∧ z ∉ region L a ∧
      ∃ b ∈ column x, b ≠ e ∧ z ∉ region L b ∧ tag a ≠ tag b) ∨
    (e ∈ column x ∧ ∃ a ∈ column x, a ≠ e ∧ 5 ≤ a.2 ∧ z ∉ region L a ∧ (region L a).card ≤ 2) := by
  obtain ⟨f,hf,hf'⟩ := erased_row x e
  have hD := pt_mem hx
  by_cases ht : z.1 = x.1
  · have hn : z.2 ≠ x.2 := fun h => hne (Prod.ext ht h)
    rcases escape hD (pt_mem hz) hn f with ⟨r,hr,h1,h2,t,hs,h3,h4,h5⟩|⟨hm,r,hr,h5,h1,h2,h3⟩
    · exact .inl ⟨_,mem_image_of_mem _ hr,hf r hr h1,not_here hz (col_subset hD hr) ht h2,
        _,mem_image_of_mem _ hs,hf t hs h3,not_here hz (col_subset hD hs) ht h4,tops_apart h5 _⟩
    · refine .inr ⟨hf'.resolve_right ?_,_,mem_image_of_mem _ hr,hf r hr h1,by rwa [link_spare h5],
        not_here hz (col_subset hD hr) ht h2,?_⟩
      · rintro rfl
        have := mem_range.mp (col_subset hD hm)
        omega
      have sub : region L (link x.1 r) ⊆ (R r).image (fun y => (x.1,y)) := by
        intro w hw
        obtain ⟨h1,h2⟩ := private_region h5 hw
        exact mem_image.mpr ⟨w.2,h2,Prod.ext h1.symm rfl⟩
      exact (card_le_card sub).trans (card_image_le.trans h3)
  · obtain ⟨r,hr,h5,h1,t,hs,h6,h2,hi⟩ := private_meet hD f
    refine .inl ⟨_,mem_image_of_mem _ hr,hf r hr h1,not_there h5 ht,
      _,mem_image_of_mem _ hs,hf t hs h2,not_there h6 ht,tops_apart ?_ _⟩
    intro hp
    have single {i : ℕ} (hi : i ∈ C x.2) (h : ∀ y ∈ R i, y = x.2) : False := by
      have hxi := (col_row hD hi).2
      have he := block_even (col_subset hD hi) (x.2 / 6)
      rw [show (R i).filter (fun y => y / 6 = x.2 / 6) = {x.2} by
        ext y
        rw [mem_filter,mem_singleton]
        exact ⟨fun hy => h y hy.1,by rintro rfl; exact ⟨hxi,rfl⟩⟩,card_singleton] at he
      exact absurd he (by decide)
    rcases nested_rows hD hr hs hp with h|h
    · exact single hr fun y hy => hi y hy (h hy)
    · exact single hs fun y hy => hi y (h hy) hy

lemma miss_both (hx : x ∈ pts L) {w z : Pos} (hw : w ∈ pts L) (hz : z ∈ pts L)
    (h1 : w ≠ x) (h2 : z ≠ x) : ∃ a ∈ column x, w ∉ region L a ∧ z ∉ region L a := by
  have hD := pt_mem hx
  by_cases hw' : w.1 = x.1
  · by_cases hz' : z.1 = x.1
    · obtain ⟨r,hr,h3,h4⟩ := miss_two hD (fun h => h1 (Prod.ext hw' h)) (fun h => h2 (Prod.ext hz' h))
      exact ⟨_,mem_image_of_mem _ hr,not_here hw (col_subset hD hr) hw' h3,
        not_here hz (col_subset hD hr) hz' h4⟩
    · obtain ⟨a,ha,_,h5,h3⟩ := other_private hx h1 (0,2962)
      exact ⟨a,ha,h3,fun h => hz' ((private_at h5 h).symm.trans
        (private_at h5 ((restricted_col hx).mp ha)))⟩
  · obtain ⟨a,ha,_,h5,h3⟩ := other_private hx h2 (0,2962)
    exact ⟨a,ha,fun h => hw' ((private_at h5 h).symm.trans
      (private_at h5 ((restricted_col hx).mp ha))),h3⟩

end TLS09.J15
