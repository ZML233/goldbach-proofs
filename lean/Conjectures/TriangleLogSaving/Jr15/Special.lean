import Conjectures.TriangleLogSaving.Jr15.LightRecovery
import Conjectures.TriangleLogSaving.Jr15.Nook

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

/- The light sets that the finite check leaves open on a special pair. All light
points lie in one tile; every row of the block is balanced or has difference sum 0,
and these relations force a difference of a light point to vanish. -/

/- No light point outside tile `i`, once one of the two balanced parents is private to it
and both contain light points of tile `i`. -/
lemma one_tile (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (hp : p < 287) (hq : q < 287)
    (hs : live L m ⊆ region L (link i p) ∪ region L (link i q))
    (dis : Disjoint (region L (link i p)) (region L (link i q)))
    (bp : Half L m (region L (link i p))) (eq : diff L d = light L m d)
    (h5 : 5 ≤ p) {u : ℕ} (hu : (i,u) ∈ live L m) (huq : (i,u) ∈ region L (link i q))
    {v : Pos} (hv : v ∈ light L m d) : v.1 = i := by
  by_contra hne
  have inner := (light_in L m d).trans (supp_in L d)
  have hv' := inner hv
  have rq : link i q ∈ readers L := parent_reader (pt_block (pos_in L m hu)) hq
  have tq : tag (link i q) = link i q := by rw [link_parent,parent_fixed hq]
  have few := few_alone (i := v.1) h hz hd (p := atRow v.1 (link i q))
    (tq ▸ tag_projection rq v.1) (fun w hw => by
      have hl := (slice_mem (pos_in L m)).mp hw
      rcases mem_union.mp (hs hl) with hh|hh
      · exact absurd (private_region h5 hh).1 hne
      · exact projection hh)
  obtain ⟨r,hr,he,hr5,_⟩ := other_private hv' (z := (i,u)) (fun hh => hne (by rw [← hh])) e
  have hm := (restricted_col hv').mp hr
  have hr1 := private_at hr5 hm
  have one : (region L r ∩ diff L d).card = 1 := by
    refine card_eq_one.mpr ⟨v,?_⟩
    rw [eq]
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,hv⟩))
    intro z hz'
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz'
    have hz3 : z.1 = v.1 := (private_at hr5 hz1).symm.trans hr1
    refine mem_singleton.mpr (Prod.ext hz3 (card_le_one.mp few _ ?_ _ ?_))
    · exact (slice_mem inner).mpr (by rw [← hz3]; exact hz2)
    · exact (slice_mem inner).mpr hv
  have br := iso_bal h hz (col_in hv' hr) he one
  have dr : Disjoint (region L r) (region L (link i p)) := disjoint_left.mpr fun z h1 h2 =>
    hne (hr1.symm.trans ((private_at hr5 h1).trans (private_region h5 h2).1))
  rcases mem_union.mp (full h (region_sub _ _) (region_sub _ _) br bp dr hu) with hh|hh
  · exact hne (hr1.symm.trans (private_at hr5 hh))
  · exact disjoint_left.mp dis hh huq

lemma special_out (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (hp : p < 287) (hq : mate p < 287)
    (hs : live L m ⊆ region L (link i p) ∪ region L (link i (mate p)))
    (dis : Disjoint (region L (link i p)) (region L (link i (mate p))))
    (bp : Half L m (region L (link i p))) (bq : Half L m (region L (link i (mate p))))
    (sh : Shape (nook p) (slice i (light L m d))) : False := by
  classical
  have N := nook_facts hp hq (atRow i e)
  generalize mate p = q at *
  generalize nook p = j at *
  obtain ⟨s0,s3,s4,s5,s12,few⟩ := sh
  have inner := (light_in L m d).trans (supp_in L d)
  have lit {u : ℕ} (hu : u ∈ slice i (light L m d)) : (i,u) ∈ light L m d :=
    (slice_mem inner).mp hu
  have liv {u : ℕ} (hu : u ∈ slice i (light L m d)) : (i,u) ∈ live L m := light_live h hu
  have inP {u : ℕ} (hu : u ∈ slice i (light L m d)) (hu' : u ∈ R p) :
      (i,u) ∈ region L (link i p) := (here (pos_in L m (liv hu)) (parent_valid hp)).mpr hu'
  have inQ {u : ℕ} (hu : u ∈ slice i (light L m d)) (hu' : u ∈ R q) :
      (i,u) ∈ region L (link i q) := (here (pos_in L m (liv hu)) (parent_valid hq)).mpr hu'
  have ptP : ∃ u ∈ slice i (light L m d), u ∈ R p := by
    rcases s12 with hh|hh
    · exact ⟨_,hh,(N.inP _ (by omega)).mpr (.inl rfl)⟩
    · exact ⟨_,hh,(N.inP _ (by omega)).mpr (.inr rfl)⟩
  obtain ⟨c,hc,hcP⟩ := ptP
  have q0 : 6*j ∈ R q := (N.inQ _ (by omega)).mpr (.inl rfl)
  have q3 : 6*j+3 ∈ R q := (N.inQ _ (by omega)).mpr (by simp)
  have q4 : 6*j+4 ∈ R q := (N.inQ _ (by omega)).mpr (by simp)
  have q5 : 6*j+5 ∈ R q := (N.inQ _ (by omega)).mpr (by simp)
  -- no bright point
  have nb : ∀ y ∈ diff L d, ¬ Half L m {y} := by
    intro y hy hY
    have key {u r : ℕ} (hu : u ∈ slice i (light L m d)) (hr : (i,u) ∈ region L (link i r))
        (hyr : y ∈ region L (link i r)) (br : Half L m (region L (link i r))) : False := by
      have hh := mem_singleton.mp (nested h (singleton_subset_iff.mpr hyr) (region_sub _ _) hY br
        (liv hu) hr)
      exact (mem_filter.mp (lit hu)).2 (hh ▸ hY)
    rcases mem_union.mp (hs (h.incl hy)) with hh|hh
    · exact key hc (inP hc hcP) hh bp
    · exact key s0 (inQ s0 q0) hh bq
  have eq : diff L d = light L m d :=
    Subset.antisymm (fun z hz' => mem_filter.mpr ⟨hz',nb z hz'⟩) (light_in L m d)
  -- all differences lie in tile i
  have loc : ∀ v ∈ diff L d, v.1 = i := by
    intro v hv
    rw [eq] at hv
    rcases N.one with h5|h5
    · exact one_tile h hz hd hp hq hs dis bp eq h5 (liv s0) (inQ s0 q0) hv
    · exact one_tile h hz hd hq hp (by rw [union_comm]; exact hs) dis.symm bq eq h5
        (liv hc) (inP hc hcP) hv
  let T := slice i (light L m d)
  have hT : slice i (diff L d) = T := by rw [eq]
  have cover {u : ℕ} (hu : u ∈ T) : u ∈ R p ∪ R q :=
    mem_union.mpr ((mem_union.mp (hs (liv hu))).imp
      (here (pos_in L m (liv hu)) (parent_valid hp)).mp
      (here (pos_in L m (liv hu)) (parent_valid hq)).mp)
  let f : ℕ → ℝ := fun u => if u ∈ T then d (i,u) else 0
  have nz {u : ℕ} (hu : u ∈ T) : f u ≠ 0 := by
    change (if u ∈ T then d (i,u) else 0) ≠ 0
    rw [ite_eq_left hu]
    exact (mem_filter.mp (light_in L m d (lit hu))).2
  -- the difference sum of a row is the sum over its trace
  have rowsum {r : ℕ} (hr : r ∈ I) {F : Finset ℕ} (hF : ∀ u ∈ T, u ∈ R r ↔ u ∈ F) :
      ∑ z ∈ region L (link i r), d z = ∑ u ∈ F, f u := by
    rw [← restrict_sum (region_sub L _) (Subset.rfl : diff L d ⊆ diff L d),
      sliced_inter (supp_in L d) hr (fun z hz' => loc z (mem_inter.mp hz').2),hT,
      sum_image (fun _ _ _ _ hh => congrArg Prod.snd hh)]
    change _ = ∑ u ∈ F, if u ∈ T then d (i,u) else 0
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    rw [mem_inter,mem_filter]
    constructor
    · exact fun hh => ⟨(hF u hh.2).mp hh.1,hh.2⟩
    · exact fun hh => ⟨(hF u hh.2).mpr hh.1,hh.2⟩
  have tot {F : Finset ℕ} (hF : ∀ u ∈ T, u ∈ F) : ∑ u ∈ F, f u = 0 := by
    have himg : diff L d = T.image (fun u => (i,u)) := by
      ext z
      constructor
      · intro hz'
        have hh : (i,z.2) = z := Prod.ext (loc z hz').symm rfl
        refine mem_image.mpr ⟨z.2,?_,hh⟩
        rw [← hT]
        exact (slice_mem (supp_in L d)).mpr (by rw [hh]; exact hz')
      · intro hz'
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz'
        exact light_in L m d (lit hu)
    have h1 : ∑ z ∈ diff L d, d z = 0 := by
      rw [← hz,total,← restrict_sum Subset.rfl (Subset.rfl : diff L d ⊆ diff L d),
        inter_eq_right.mpr (supp_in L d)]
    rw [himg,sum_image (fun _ _ _ _ hh => congrArg Prod.snd hh)] at h1
    change (∑ u ∈ F, if u ∈ T then d (i,u) else 0) = 0
    rw [← sum_filter,← h1]
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    rw [mem_filter]
    exact ⟨And.right,fun hh => ⟨hF u hh,hh⟩⟩
  -- every row but the erased one is balanced or has difference sum 0
  have law {r : ℕ} (hr : r ∈ I) (he : r ≠ atRow i e) {F : Finset ℕ}
      (hF : ∀ u ∈ T, u ∈ R r ↔ u ∈ F) : Half L m (region L (link i r)) ∨ ∑ u ∈ F, f u = 0 := by
    by_cases h0 : ∑ u ∈ F, f u = 0
    · exact .inr h0
    left
    obtain ⟨u,huF,hu0⟩ := exists_ne_zero_of_sum_ne_zero h0
    have hu : u ∈ T := by_contra fun hn => hu0 (ite_eq_right hn)
    have hur := (hF u hu).mpr huF
    have hpt := pos_in L m (liv hu)
    refine h.bal _ (mem_filter.mpr ⟨mem_erase.mpr ⟨outside he,
      col_in hpt (mem_image_of_mem (link i) (row_col hr hur).2)⟩,?_⟩)
    rw [score,hz,rowsum hr hF,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero h0)
  -- two balanced rows without common live point cover the live points
  have pair {r t u : ℕ} (hr : r ∈ I) (ht : t ∈ I) (ir : 5 ≤ r ∨ 5 ≤ p ∧ 5 ≤ q)
      (dt : ∀ w ∈ R p ∪ R q, w ∈ R r → w ∉ R t) (hu : u ∈ T) (h1 : u ∉ R r) (h2 : u ∉ R t)
      (br : Half L m (region L (link i r))) (bt : Half L m (region L (link i t))) : False := by
    have dd : Disjoint (region L (link i r) ∩ live L m) (region L (link i t) ∩ live L m) := by
      refine disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨w1,wl⟩ := mem_inter.mp hw
      have w2 := (mem_inter.mp hw').1
      have wp := pos_in L m wl
      have hi : w.1 = i := by
        rcases ir with h5|h5
        · exact (private_region h5 w1).1
        · exact (mem_union.mp (hs wl)).elim (fun hh => (private_region h5.1 hh).1)
            (fun hh => (private_region h5.2 hh).1)
      have hB : w.2 ∈ R p ∪ R q := mem_union.mpr ((mem_union.mp (hs wl)).imp
        (tile_row wp hi (parent_valid hp)).mp (tile_row wp hi (parent_valid hq)).mp)
      exact dt _ hB ((tile_row wp hi hr).mp w1) ((tile_row wp hi ht).mp w2)
    have hpt := pos_in L m (liv hu)
    rcases mem_union.mp (full h (clip_sub ..) (clip_sub ..) (clip h br) (clip h bt) dd (liv hu))
      with hh|hh
    · exact h1 ((here hpt hr).mp (mem_inter.mp hh).1)
    · exact h2 ((here hpt ht).mp (mem_inter.mp hh).1)
  -- a row below q that misses a light point of q has difference sum 0
  have low {g u : ℕ} (hg : g ∈ I) (h5 : 5 ≤ g) (hgq : R g ⊆ R q) (he : g ≠ atRow i e)
      (hu : u ∈ T) (huq : u ∈ R q) (hug : u ∉ R g) {F : Finset ℕ}
      (hF : ∀ u ∈ T, u ∈ R g ↔ u ∈ F) : ∑ u ∈ F, f u = 0 := by
    refine (law hg he hF).resolve_left fun bg => hug ?_
    have sub : region L (link i g) ⊆ region L (link i q) := fun z hz' => by
      obtain ⟨h1,h2⟩ := private_region h5 hz'
      exact (tile_row (region_sub _ _ hz') h1 (parent_valid hq)).mpr (hgq h2)
    exact (here (pos_in L m (liv hu)) hg).mp
      (nested h sub (region_sub _ _) bg bq (liv hu) (inQ hu huq))
  obtain ⟨r1,e1,i1,j1,t1⟩ := N.e01
  obtain ⟨r2,e2,i2,j2,t2⟩ := N.e02
  obtain ⟨r3,e3,i3,j3,t3⟩ := N.e14
  obtain ⟨r4,e4,i4,j4,t4⟩ := N.e25
  obtain ⟨g,k,eg,ek,⟨ig,g5,gq,tg⟩,⟨ik,k5,kq,tk⟩,dgk⟩ := N.down
  have B3 : 6*j+3 ∈ R p ∪ R q := mem_union_right _ q3
  have B4 : 6*j+4 ∈ R p ∪ R q := mem_union_right _ q4
  have B5 : 6*j+5 ∈ R p ∪ R q := mem_union_right _ q5
  have two {r a b : ℕ} (hr : ∀ x ∈ R p ∪ R q, x ∈ R r ↔ x = a ∨ x = b) :
      ∀ u ∈ T, u ∈ R r ↔ u ∈ ({a,b} : Finset ℕ) := fun u hu => by
    rw [hr u (cover hu),mem_insert,mem_singleton]
  have s_pair {a b : ℕ} (hab : a ≠ b) : ∑ u ∈ ({a,b} : Finset ℕ), f u = f a + f b := sum_pair hab
  have l1 := law i1 e1 (two t1)
  have l2 := law i2 e2 (two t2)
  have l3 := law i3 e3 (two t3)
  have l4 := law i4 e4 (two t4)
  rw [s_pair (by omega)] at l1 l2 l3 l4
  by_cases ex : ∃ u ∈ T, u / 6 ≠ j
  · obtain ⟨u,hu,huj⟩ := ex
    have only : ∀ w ∈ T, w / 6 = j ∨ w = u := fun w hw =>
      (few w hw u hu).elim .inl fun hh => hh.elim (fun hh => absurd hh huj) .inr
    obtain ⟨w,iw,ew,w5,uw,wj⟩ := N.free u (cover hu) huj
    have bw : Half L m (region L (link i w)) := by
      refine (law iw ew (F := {u}) fun v hv => ?_).resolve_right ?_
      · rw [mem_singleton]
        refine ⟨fun hv' => (only v hv).resolve_left fun hh => wj v hh hv',?_⟩
        rintro rfl
        exact uw
      · rw [sum_singleton]
        exact nz hu
    have no {r a b : ℕ} (hr : r ∈ I) (t : ∀ x ∈ R p ∪ R q, x ∈ R r ↔ x = a ∨ x = b)
        (ha : a / 6 = j) (hb : b / 6 = j) (h3 : 6*j+3 ≠ a) (h4 : 6*j+3 ≠ b)
        (br : Half L m (region L (link i r))) : False :=
      pair iw hr (.inl w5) (fun v hv hv' hv'' => by
        rcases (t v hv).mp hv'' with rfl|rfl
        · exact wj _ ha hv'
        · exact wj _ hb hv') s3 (wj _ (by omega)) (fun hh => ((t _ B3).mp hh).elim h3 h4) bw br
    have m1 := l1.resolve_left (no i1 t1 (by omega) (by omega) (by omega) (by omega))
    have m2 := l2.resolve_left (no i2 t2 (by omega) (by omega) (by omega) (by omega))
    have m3 := l3.resolve_left (no i3 t3 (by omega) (by omega) (by omega) (by omega))
    have m4 := l4.resolve_left (no i4 t4 (by omega) (by omega) (by omega) (by omega))
    have ne' (c : ℕ) (hc : c / 6 = j) : c ≠ u := fun hh => huj (hh ▸ hc)
    have n0 := ne' (6*j) (by omega)
    have n1 := ne' (6*j+1) (by omega)
    have n2 := ne' (6*j+2) (by omega)
    have n3 := ne' (6*j+3) (by omega)
    have n4 := ne' (6*j+4) (by omega)
    have n5 := ne' (6*j+5) (by omega)
    have tt := tot (F := {6*j,6*j+1,6*j+2,6*j+3,6*j+4,6*j+5,u}) (fun v hv => by
      simp only [mem_insert,mem_singleton]
      rcases only v hv with hh|hh <;> omega)
    rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_pair n5] at tt
    -- sums of the two chains, with or without u
    have outc {c a b : ℕ} (hc : u ∉ R c) (t : ∀ x, x / 6 = j → (x ∈ R c ↔ x = a ∨ x = b))
        (ha : a / 6 = j) (hb : b / 6 = j) : ∀ v ∈ T, v ∈ R c ↔ v ∈ ({a,b} : Finset ℕ) := by
      intro v hv
      rw [mem_insert,mem_singleton]
      rcases only v hv with hh|rfl
      · exact t v hh
      · exact ⟨fun hh => absurd hh hc,by rintro (rfl|rfl); exacts [absurd ha huj,absurd hb huj]⟩
    have inc {c a b : ℕ} (hc : u ∈ R c) (t : ∀ x, x / 6 = j → (x ∈ R c ↔ x = a ∨ x = b))
        (ha : a / 6 = j) (hb : b / 6 = j) : ∀ v ∈ T, v ∈ R c ↔ v ∈ ({a,b,u} : Finset ℕ) := by
      intro v hv
      rw [mem_insert,mem_insert,mem_singleton]
      rcases only v hv with hh|rfl
      · rw [t v hh]
        have : v ≠ u := fun h' => huj (h' ▸ hh)
        exact ⟨fun h1 => h1.elim .inl fun h2 => .inr (.inl h2),
          fun h1 => h1.elim .inl fun h2 => h2.elim .inr fun h3 => absurd h3 this⟩
      · exact ⟨fun _ => .inr (.inr rfl),fun _ => hc⟩
    have mg : 6*j+4 ∉ R g := fun hh => by
      have := (tg _ (by omega)).mp hh
      omega
    have mk : 6*j ∉ R k := fun hh => by
      have := (tk _ (by omega)).mp hh
      omega
    have chains : f (6*j+4) + f (6*j+5) = 0 ∨
        (f (6*j+4) + f (6*j+5) + f u = 0 ∧ f (6*j) + f (6*j+3) = 0) := by
      by_cases huk : u ∈ R k
      · right
        have hug : u ∉ R g := fun hh => disjoint_left.mp dgk hh huk
        constructor
        · have := low ik k5 kq ek s0 q0 mk (inc huk tk (by omega) (by omega))
          rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),sum_pair n5] at this
          linarith
        · have := low ig g5 gq eg s4 q4 mg (outc hug tg (by omega) (by omega))
          rwa [s_pair (by omega)] at this
      · left
        have := low ik k5 kq ek s0 q0 mk (outc huk tk (by omega) (by omega))
        rwa [s_pair (by omega)] at this
    rcases nook_extra m1 m2 m3 m4 chains (by linarith) with hh|hh
    · exact nz s0 hh
    · exact nz hu hh
  · push Not at ex
    obtain ⟨r5,e5,i5,j5,t5⟩ := N.e34
    obtain ⟨r6,e6,i6,j6,t6⟩ := N.e35
    have two' {r a b : ℕ} (hr : ∀ x ∈ R q ∪ (block j).toFinset, x ∈ R r ↔ x = a ∨ x = b) :
        ∀ u ∈ T, u ∈ R r ↔ u ∈ ({a,b} : Finset ℕ) := fun u hu => by
      rw [hr u (mem_union_right _ (List.mem_toFinset.mpr (mem_block.mpr (ex u hu)))),
        mem_insert,mem_singleton]
    have l5 := law i5 e5 (two' t5)
    have l6 := law i6 e6 (two' t6)
    have two'' {c a b : ℕ} (t : ∀ x, x / 6 = j → (x ∈ R c ↔ x = a ∨ x = b)) :
        ∀ v ∈ T, v ∈ R c ↔ v ∈ ({a,b} : Finset ℕ) := fun v hv => by
      rw [t v (ex v hv),mem_insert,mem_singleton]
    have lg := low ig g5 gq eg s4 q4 (fun hh => by
      have := (tg _ (by omega)).mp hh
      omega) (two'' tg)
    have lk := low ik k5 kq ek s0 q0 (fun hh => by
      have := (tk _ (by omega)).mp hh
      omega) (two'' tk)
    rw [s_pair (by omega)] at l5 l6 lg lk
    have tt := tot (F := {6*j,6*j+1,6*j+2,6*j+3,6*j+4,6*j+5}) (fun v hv => by
      have := ex v hv
      simp only [mem_insert,mem_singleton]
      omega)
    rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_pair (by omega)] at tt
    have K {c : ℕ} (hc : c / 6 = j) : c ∈ R q ∪ (block j).toFinset :=
      mem_union_right _ (List.mem_toFinset.mpr (mem_block.mpr hc))
    -- two rows with traces {a,b}, {c,d} miss u
    have cross {r t a b c d u : ℕ} (hr : r ∈ I) (ht : t ∈ I) (ir : 5 ≤ r ∨ 5 ≤ p ∧ 5 ≤ q)
        (tr : ∀ x ∈ R p ∪ R q, x ∈ R r ↔ x = a ∨ x = b)
        (tt : ∀ x, x / 6 = j → x ∈ R p ∪ R q → (x ∈ R t ↔ x = c ∨ x = d))
        (ha : a / 6 = j) (hb : b / 6 = j) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d)
        (hu : u ∈ T) (u1 : u ≠ a) (u2 : u ≠ b) (u3 : u ≠ c) (u4 : u ≠ d)
        (br : Half L m (region L (link i r))) (bt : Half L m (region L (link i t))) : False := by
      refine pair hr ht ir (fun v hv hv' hv'' => ?_) hu
        (fun hh => ((tr u (cover hu)).mp hh).elim u1 u2)
        (fun hh => ((tt u (ex u hu) (cover hu)).mp hh).elim u3 u4) br bt
      rcases (tr v hv).mp hv' with rfl|rfl
      · exact ((tt _ ha hv).mp hv'').elim h1 h2
      · exact ((tt _ hb hv).mp hv'').elim h3 h4
    have weak {r a b : ℕ} (t : ∀ x ∈ R p ∪ R q, x ∈ R r ↔ x = a ∨ x = b) :
        ∀ x, x / 6 = j → x ∈ R p ∪ R q → (x ∈ R r ↔ x = a ∨ x = b) := fun x _ hx => t x hx
    have weak' {r a b : ℕ} (t : ∀ x ∈ R q ∪ (block j).toFinset, x ∈ R r ↔ x = a ∨ x = b) :
        ∀ x, x / 6 = j → x ∈ R p ∪ R q → (x ∈ R r ↔ x = a ∨ x = b) := fun x hx _ => t x (K hx)
    refine nz s0 (nook_zero l1 l2 l3 l4 l5 l6 lg lk (by linarith) ?_ ?_ ?_ ?_ ?_)
    · exact cross i1 i4 j1 t1 (weak t4) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) s3 (by omega) (by omega) (by omega) (by omega)
    · exact cross i2 i3 j2 t2 (weak t3) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) s3 (by omega) (by omega) (by omega) (by omega)
    · exact cross i3 i4 j3 t3 (weak t4) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) s3 (by omega) (by omega) (by omega) (by omega)
    · exact cross i1 i5 j1 t1 (weak' t5) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) s5 (by omega) (by omega) (by omega) (by omega)
    · exact cross i2 i6 j2 t2 (weak' t6) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) s4 (by omega) (by omega) (by omega) (by omega)

lemma few_in_block (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (ha : a ∈ readers L) (hb : b ∈ readers L) (ba : Half L m (region L a))
    (bb : Half L m (region L b)) (dis : Disjoint (region L a) (region L b)) (i : ℕ) :
    (slice i (light L m d)).card ≤ 1 := by
  have hs := full h (region_sub L a) (region_sub L b) ba bb dis
  have hs' := hs.trans (union_subset_union (parent_region L a) (parent_region L b))
  have hp := tag_projection ha i
  have hq := tag_projection hb i
  have away {c : Pos} (hc : tag c ≠ link i (atRow i (tag c))) {u : ℕ} :
      (i,u) ∉ region L (tag c) := fun hh => hc (locate hh).1
  by_cases h1 : tag a = link i (atRow i (tag a))
  swap
  · refine few_alone h hz hd hq fun u hu => ?_
    exact projection ((mem_union.mp (hs' ((slice_mem (pos_in L m)).mp hu))).resolve_left (away h1))
  by_cases h2 : tag b = link i (atRow i (tag b))
  swap
  · refine few_alone h hz hd hp fun u hu => ?_
    exact projection ((mem_union.mp (hs' ((slice_mem (pos_in L m)).mp hu))).resolve_right (away h2))
  by_contra! hc
  obtain ⟨dt,rest⟩ := verdict_at h hz hd hp hq (projected_live hs' i) hc
  have dt' := link_apart (L := L) (i := i) hp hq dt
  have hts := hs'
  have bp : Half L m (region L (tag a)) := half_up h hs (by rw [h1,h2]; exact dt') ba
  have bq : Half L m (region L (tag b)) := half_up h (by rw [union_comm]; exact hs)
    (by rw [h1,h2]; exact dt'.symm) bb
  rw [h1,h2] at hts
  rw [h1] at bp
  rw [h2] at bq
  generalize atRow i (tag a) = p at *
  generalize atRow i (tag b) = q at *
  rcases rest with ⟨r,hr,he,o,⟨h3,h4⟩|⟨h3,h4⟩⟩|⟨rfl,sh⟩|⟨rfl,sh⟩
  · exact solo_out h hz hd hp hq hts bp hr he o h3 h4
  · exact solo_out h hz hd hq hp (by rw [union_comm]; exact hts) bq hr he o h3 h4
  · exact special_out h hz hd hp hq hts dt' bp bq sh
  · exact special_out h hz hd hq hp (by rw [union_comm]; exact hts) dt'.symm bq bp sh

lemma no_many (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (ha : a ∈ readers L) (hb : b ∈ readers L) (ba : Half L m (region L a))
    (bb : Half L m (region L b)) (dis : Disjoint (region L a) (region L b)) : False := by
  have one := few_in_block h hz hd ha hb ba bb dis
  have sub := (light_in L m d).trans (supp_in L d)
  have eq {u v : Pos} (hu : u ∈ light L m d) (hv : v ∈ light L m d)
      (he : u.1 = v.1) : u = v := by
    apply Prod.ext he
    apply card_le_one.mp (one u.1)
    · exact (slice_mem sub).mpr hu
    · exact (slice_mem sub).mpr (by rwa [he])
  obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (light_size h hd)
  have separate {u v : Pos} (hu : u ∈ light L m d) (hn : v ≠ u) :
      ∃ r ∈ readers L, r ≠ e ∧ 5 ≤ r.2 ∧ r.1 = u.1 ∧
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

end TLS09.J15
