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

variable {L : Layout}
structure Family (L : Layout) (A : Finset Pos) : Prop where
  rows : A ⊆ readers L
  hits : ∀ i ∈ A, ∀ j ∈ A, touch L i j
  sep : Set.InjOn tag (A : Set Pos)

lemma Family.bound {A : Finset Pos} (h : Family L A) : A.card ≤ 3 := by
  by_contra! h'
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp h'
  have ne {i j : Pos} (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) : tag i ≠ tag j :=
    fun he => hn (h.sep hi hj he)
  exact no_clique (h.rows ha) (h.rows hb) (h.rows hc) (h.rows hd)
    (h.hits _ ha _ hb) (h.hits _ ha _ hc) (h.hits _ ha _ hd) (h.hits _ hb _ hc)
    (h.hits _ hb _ hd) (h.hits _ hc _ hd)
    (ne ha hb ab) (ne ha hc ac) (ne ha hd ad) (ne hb hc bc) (ne hb hd bd) (ne hc hd cd)

lemma Family.point {A : Finset Pos} (h : Family L A) (hc : A.card < 3) :
    ∃ x ∈ pts L, ∀ i ∈ A, x ∈ region L i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z|o|t
  · rw [card_eq_zero.mp z]
    exact ⟨(0,0),main_pt L.pos (by decide),by simp⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    obtain ⟨x,hx,_⟩ := touch_witness (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x,region_sub L i hx,by simpa [hi]⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp t
  obtain ⟨x,hi,hj⟩ := touch_witness (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x,region_sub L i hi,by simp [he,hi,hj]⟩

lemma Family.extend {A : Finset Pos} (h : Family L A) (hc : A.card < 3) :
    ∃ j ∉ A, Family L (insert j A) := by
  obtain ⟨x,hx,ha⟩ := h.point hc
  have bad : ¬ labels x ⊆ A.image tag := by
    intro hs
    have hh := (card_le_card hs).trans card_image_le
    rw [label_count hx] at hh
    omega
  obtain ⟨j,hj,hout⟩ := not_subset.mp bad
  have hm := label_col hj
  have he := label_eq hj
  have hh (i) (hi : i ∈ insert j A) : x ∈ region L i := by
    rcases mem_insert.mp hi with rfl|h'
    · exact region_mem.mpr ⟨hx,hm⟩
    · exact ha i h'
  have hn (i) (hi : i ∈ A) (eq : tag i = j) : False :=
    hout (mem_image.mpr ⟨i,hi,eq⟩)
  refine ⟨j,fun h => hn _ h he,insert_subset (col_in hx hm) h.rows,
    fun i hi k hk => touch_of_mem (hh _ hi) (hh _ hk),?_⟩
  intro i hi k hk heq
  rcases mem_insert.mp hi with rfl|ha <;> rcases mem_insert.mp hk with rfl|hb
  · rfl
  · exact (hn _ hb (heq.symm.trans he)).elim
  · exact (hn _ ha (heq.trans he)).elim
  · exact h.sep ha hb heq

lemma Family.fill {A : Finset Pos} (h : Family L A) :
    ∃ W, A ⊆ W ∧ Family L W ∧ W.card = 3 := by
  generalize he : 3-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases h.bound.eq_or_lt with hh|hh
    · exact ⟨A,Subset.rfl,h,hh⟩
    obtain ⟨j,hj,hf⟩ := h.extend hh
    obtain ⟨W,ha,hw,h3⟩ := ih (3-(insert j A).card)
      (by rw [card_insert_of_notMem hj];omega) hf rfl
    exact ⟨W,(subset_insert ..).trans ha,hw,h3⟩


lemma order_three {W : Finset Pos} (f : Pos → ℕ) (hinj : Set.InjOn f (W : Set Pos))
    (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, f i < f j ∧ f j < f k ∧ W = {i,j,k} := by
  let B := W.image f
  have hb : B.card = 3 := (card_image_of_injOn hinj).trans hc
  let g := B.orderEmbOfFin hb
  obtain ⟨i,hi,ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k,hk,ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : f i < f j := by rw [ei,ej];exact g.strictMono (by decide)
  have jk : f j < f k := by rw [ej,ek];exact g.strictMono (by decide)
  refine ⟨i,hi,j,hj,k,hk,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,hi,hj,hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc,(card_eq_three.mpr ⟨i,j,k,h1,h2,h3,rfl⟩)]

lemma Family.same_block {W : Finset Pos} (h : Family L W) (hc : W.card = 3) :
    ∃ i < L.K, ∀ a ∈ W, a = link i (atRow i a) := by
  obtain ⟨a,b,ha,hb,hn⟩ := one_lt_card_iff.mp (show 1 < W.card by omega)
  have hne : tag a ≠ tag b := fun he => hn (h.sep ha hb he)
  obtain ⟨t,ht,h5⟩ : ∃ t ∈ W, 5 ≤ t.2 := by
    rcases private_side (h.hits _ ha _ hb) hne with h'|h'
    · exact ⟨a,ha,h'⟩
    · exact ⟨b,hb,h'⟩
  obtain ⟨z,hz,_⟩ := touch_witness (h.hits t ht t ht)
  have hi := private_at h5 hz
  refine ⟨t.1,hi.symm ▸ pt_block (region_sub _ _ hz),?_⟩
  intro v hv
  obtain ⟨r,_,he⟩ := touch_at (h.hits _ ht _ hv) h5 rfl
  rw [he,pull_row]

structure Triangle (L : Layout) (W : Finset Pos) (i r s t : ℕ) : Prop where
  pos : i < L.K
  r_in : r ∈ I
  s_in : s ∈ I
  t_in : t ∈ I
  rs : par r < par s
  st : par s < par t
  hit_rs : ¬ Disjoint (R r) (R s)
  hit_st : ¬ Disjoint (R s) (R t)
  hit_rt : ¬ Disjoint (R r) (R t)
  eq : W = {link i r,link i s,link i t}

lemma Family.triangle {W : Finset Pos} (h : Family L W) (hc : W.card = 3) :
    ∃ i r s t, Triangle L W i r s t := by
  obtain ⟨i,hi,he⟩ := h.same_block hc
  let f := fun a => par (atRow i a)
  have ht (a) (ha : a ∈ W) : tag a = link i (f a) :=
    (congrArg tag (he a ha)).trans (link_parent ..)
  have hinj : Set.InjOn f (W : Set Pos) := fun a ha b hb eq =>
    h.sep ha hb ((ht a ha).trans ((congrArg (link i) eq).trans (ht b hb).symm))
  have meet' (a) (ha : a ∈ W) (b) (hb : b ∈ W) (hlt : f a < f b) :
      ¬ Disjoint (R (atRow i a)) (R (atRow i b)) := by
    have hne : tag a ≠ tag b := fun eq => hlt.ne (congrArg f (h.sep ha hb eq))
    obtain ⟨⟨j,x⟩,hx,hy⟩ := touch_witness (h.hits a ha b hb)
    have eq : j = i := by
      rcases private_side (h.hits _ ha _ hb) hne with h5|h5
      · exact (private_at h5 hx).symm.trans ((spare_iff h5).mp (he a ha)).1
      · exact (private_at h5 hy).symm.trans ((spare_iff h5).mp (he b hb)).1
    subst j
    exact not_disjoint_iff.mpr ⟨x,projection hx,projection hy⟩
  obtain ⟨a,ha,b,hb,c,hc',hab,hbc,hw⟩ := order_three f hinj hc
  exact ⟨i,atRow i a,atRow i b,atRow i c,hi,at_valid (h.rows ha) i,at_valid (h.rows hb) i,
    at_valid (h.rows hc') i,hab,hbc,meet' a ha b hb hab,meet' b hb c hc' hbc,
    meet' a ha c hc' (hab.trans hbc),by rw [← he a ha,← he b hb,← he c hc',hw]⟩

lemma link_le (i r : ℕ) : (link i r).2 ≤ r := by
  unfold link
  split_ifs <;> simp only [] <;> omega

lemma reader_small {a : Pos} (h : a ∈ readers L) : a.2 ∈ I := by
  obtain ⟨i,r,_,hr,_,rfl⟩ := reader_rep h
  exact mem_range.mpr ((link_le i r).trans_lt (mem_range.mp hr))

lemma rise_two {a : Pos} (h : a ∈ readers L) (ha : 287 ≤ a.2) : (rise a).2 < a.2 :=
  (link_le ..).trans_lt (up_lt (reader_small h) ha)

lemma tag_two {a : Pos} (h : a ∈ readers L) (ha : 287 ≤ a.2) : (tag a).2 < a.2 :=
  (tag_small h).trans_le ha

/- Among touching rows of one parent the last one is the smallest region. -/
lemma chain_from {p r : Pos} (hp : p ∈ readers L) (hr : r ∈ readers L) (h : touch L p r)
    (he : tag p = tag r) (hle : r.2 ≤ p.2) : r = p ∨ (287 ≤ p.2 ∧ (rise p = r ∨ tag p = r)) := by
  have up1 {x y : Pos} (hx : x ∈ readers L) (h : rise x = y) : x = y ∨ 287 ≤ x.2 := by
    by_cases hs : x.2 < 287
    · rw [rise_fixed hx hs] at h; exact .inl h
    · exact .inr (by omega)
  have up2 {x y : Pos} (hx : x ∈ readers L) (h : tag x = y) : x = y ∨ 287 ≤ x.2 := by
    by_cases hs : x.2 < 287
    · rw [tag_fixed hx hs] at h; exact .inl h
    · exact .inr (by omega)
  rcases h.chain he with h|h|h|h|h
  · exact .inl h.symm
  · rcases up1 hp h with h'|h'
    · exact .inl h'.symm
    · exact .inr ⟨h',.inl h⟩
  · rcases up2 hp h with h'|h'
    · exact .inl h'.symm
    · exact .inr ⟨h',.inr h⟩
  · rcases up1 hr h with h'|h'
    · exact .inl h'
    · have := rise_two hr h'
      rw [h] at this
      omega
  · rcases up2 hr h with h'|h'
    · exact .inl h'
    · have := tag_two hr h'
      rw [h] at this
      omega

def reps (A : Finset Pos) := A.filter fun i => ∀ j ∈ A, tag j = tag i → j.2 ≤ i.2

lemma rep_fam {A : Finset Pos} (sub : A ⊆ readers L)
    (pairs : ∀ i ∈ A, ∀ j ∈ A, touch L i j) : Family L (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub,fun i hi j hj => pairs i (h hi) j (h hj),?_⟩
  intro i hi j hj eq
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  have h1 := bi j aj eq.symm
  have h2 := bj i ai eq
  rcases chain_from (sub ai) (sub aj) (pairs i ai j aj) eq h1 with h|⟨h,h'|h'⟩
  · exact h.symm
  · have := rise_two (sub ai) h
    rw [h'] at this
    omega
  · have := tag_two (sub ai) h
    rw [h'] at this
    omega

lemma rep_exists {A : Finset Pos} {r : Pos} (hr : r ∈ A) : ∃ p ∈ reps A, tag p = tag r := by
  obtain ⟨p,hp,hm⟩ := exists_max_image (A.filter fun j => tag j = tag r) (fun j => j.2)
    ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact ⟨p,mem_filter.mpr ⟨h1,fun j hj he => hm j (mem_filter.mpr ⟨hj,he.trans h2⟩)⟩,h2⟩

end TLS09.J15
