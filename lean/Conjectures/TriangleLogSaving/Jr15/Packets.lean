import Conjectures.TriangleLogSaving.Jr15.Family
import Conjectures.TriangleLogSaving.Jr15.Uniform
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

noncomputable section
open scoped Classical

variable {L : Layout} {e i j k r p : Pos} {m d : Pos → ℝ}

/- The number of balanced rows directly above a balanced row. -/
def height (L : Layout) (m : Pos → ℝ) (p : Pos) : ℕ :=
  if 287 ≤ p.2 ∧ Half L m (region L p) ∧ Half L m (region L (rise p)) then
    (if 287 ≤ (rise p).2 ∧ Half L m (region L (tag p)) then 2 else 1) else 0

def pack (n : ℕ) (p : Pos) : Finset Pos := match n with
  | 0 => {p}
  | 1 => {p,rise p}
  | _ => {p,rise p,tag p}

def bundle (L : Layout) (m : Pos → ℝ) (p : Pos) := pack (height L m p) p
def bundles (L : Layout) (m : Pos → ℝ) (i j k : Pos) :=
  bundle L m i ∪ bundle L m j ∪ bundle L m k

lemma pack_mem (n : ℕ) (p : Pos) : p ∈ pack n p := by
  match n with
  | 0 => simp [pack]
  | 1 => simp [pack]
  | n+2 => simp [pack]

lemma pack_cases {n : ℕ} (h : r ∈ pack n p) :
    r = p ∨ (1 ≤ n ∧ r = rise p) ∨ (2 ≤ n ∧ r = tag p) := by
  match n with
  | 0 => exact .inl (mem_singleton.mp h)
  | 1 =>
    simp only [pack,mem_insert,mem_singleton] at h
    rcases h with h|h
    · exact .inl h
    · exact .inr (.inl ⟨le_rfl,h⟩)
  | n+2 =>
    simp only [pack,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact .inl h
    · exact .inr (.inl ⟨by omega,h⟩)
    · exact .inr (.inr ⟨by omega,h⟩)

lemma pack_card (n : ℕ) (p : Pos) : (pack n p).card ≤ 3 := by
  match n with
  | 0 => simp [pack]
  | 1 => exact (card_insert_le ..).trans (by simp)
  | n+2 => exact (card_insert_le ..).trans (by
      have := card_insert_le (rise p) ({tag p} : Finset Pos)
      rw [card_singleton] at this
      omega)

lemma pack_group {n : ℕ} (hp : p ∈ readers L) (hr : r ∈ pack n p) :
    r ∈ readers L ∧ tag r = tag p := by
  rcases pack_cases hr with rfl|⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨hp,rfl⟩
  · exact ⟨rise_valid hp,tag_rise hp⟩
  · exact ⟨tag_valid hp,tag_fixed (tag_valid hp) (tag_small hp)⟩

lemma bundle_sub (hp : p ∈ readers L) : bundle L m p ⊆ readers L := fun _ h => (pack_group hp h).1

lemma bundle_disj (hi : i ∈ readers L) (hj : j ∈ readers L) (hn : tag i ≠ tag j) :
    Disjoint (bundle L m i) (bundle L m j) :=
  disjoint_left.mpr fun _ ha hb =>
    hn ((pack_group hi ha).2.symm.trans (pack_group hj hb).2)

lemma height_one (h : 1 ≤ height L m p) :
    287 ≤ p.2 ∧ Half L m (region L p) ∧ Half L m (region L (rise p)) := by
  unfold height at h
  split at h
  · assumption
  · omega

lemma height_two (h : 2 ≤ height L m p) :
    287 ≤ (rise p).2 ∧ Half L m (region L (tag p)) := by
  unfold height at h
  split at h
  · split at h
    · assumption
    · omega
  · omega

lemma same_score (h : Scene L e m d) (hs : region L i ⊆ region L j)
    (hi : Half L m (region L i)) (hj : Half L m (region L j)) :
    score L d j = score L d i := by
  have eq : (∑ x ∈ region L i,d x) = ∑ x ∈ region L j,d x := by
    apply sum_subset hs
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨region_sub L _ hx,hh⟩)
    exact hn (nested h hs (region_sub L _) hi hj hl hx)
  rw [score,score,eq]

lemma between (h : Scene L e m d) {A B C : Finset Pos} (h1 : A ⊆ B) (h2 : B ⊆ C)
    (hc : C ⊆ pts L) (ha : Half L m A) (hb : Half L m C) : Half L m B := by
  have s1 : (∑ x ∈ A,m x) ≤ ∑ x ∈ B,m x :=
    sum_le_sum_of_subset_of_nonneg h1 (fun x hx _ => h.nn x (hc (h2 hx)))
  have s2 : (∑ x ∈ B,m x) ≤ ∑ x ∈ C,m x :=
    sum_le_sum_of_subset_of_nonneg h2 (fun x hx _ => h.nn x (hc hx))
  unfold Half at *
  linarith

lemma bundle_score (h : Scene L e m d) (hr : r ∈ bundle L m p) :
    score L d r = score L d p := by
  rcases pack_cases hr with rfl|⟨hn,rfl⟩|⟨hn,rfl⟩
  · rfl
  · obtain ⟨_,h1,h2⟩ := height_one hn
    exact same_score h (rise_region L p) h1 h2
  · obtain ⟨_,h1,_⟩ := height_one (show 1 ≤ height L m p by omega)
    exact same_score h (parent_region L p) h1 (height_two hn).2

lemma bundle_weight (h : Scene L e m d) (a : Pos) (f : Pos → ℝ) :
    ∑ t ∈ bundle L m a, f t * score L d t = (∑ t ∈ bundle L m a, f t) * score L d a := by
  rw [sum_mul]
  exact sum_congr rfl fun _ ht => by rw [bundle_score h ht]

lemma bundle_cover (h : Scene L e m d) (hp : p ∈ active L e d) (hr : r ∈ active L e d)
    (ht : touch L p r) (he : tag p = tag r) (hle : r.2 ≤ p.2) : r ∈ bundle L m p := by
  have hp' := act_in L e d hp
  have b1 := h.bal p hp
  have b2 := h.bal r hr
  rcases chain_from hp' (act_in L e d hr) ht he hle with rfl|⟨h1,h2|h2⟩
  · exact pack_mem _ _
  · subst h2
    have hh : 1 ≤ height L m p := by
      unfold height
      rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨h1,b1,b2⟩)]
      split <;> omega
    unfold bundle
    generalize height L m p = n at hh
    match n, hh with
    | 1, _ => simp [pack]
    | n+2, _ => simp [pack]
  · subst h2
    have b3 : Half L m (region L (rise p)) := by
      have sub := rise_region L (rise p)
      rw [rise_rise hp'] at sub
      exact between h (rise_region L p) sub (region_sub L _) b1 b2
    by_cases h3 : 287 ≤ (rise p).2
    · have hh : height L m p = 2 := by
        unfold height
        rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨h1,b1,b3⟩),
          ite_eq_left (show _ ∧ _ from ⟨h3,b2⟩)]
      unfold bundle
      rw [hh]
      simp [pack]
    · have hh : height L m p = 1 := by
        unfold height
        rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨h1,b1,b3⟩),
          ite_eq_right (fun hh => h3 hh.1)]
      have eq : rise p = tag p := by
        rw [← rise_rise hp']
        exact (rise_fixed (rise_valid hp') (by omega)).symm
      unfold bundle
      rw [hh,← eq]
      simp [pack]

lemma bundles_cover (h : Scene L e m d)
    (pairs : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j)
    (hs : reps (active L e d) ⊆ {i,j,k}) : active L e d ⊆ bundles L m i j k := by
  intro r hr
  obtain ⟨p,hp,ht⟩ := rep_exists hr
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have hm := bundle_cover h h1 hr (pairs p h1 r hr) ht (h2 r hr ht.symm)
  have hu := hs hp
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ hm)
  · exact mem_union_left _ (mem_union_right _ hm)
  · exact mem_union_right _ hm

lemma outside_bundles (he : e ∈ readers L)
    (h : active L e d ⊆ bundles L m i j k) :
    ∃ r ∈ readers L, r ∉ bundles L m i j k ∧
      ∀ a ∈ readers L, a ∉ bundles L m i j k → a ≠ r → score L d a = 0 := by
  let U := bundles L m i j k
  have size : U.card ≤ 9 :=
    (card_union_le ..).trans (add_le_add ((card_union_le ..).trans
      (add_le_add (pack_card ..) (pack_card ..))) (pack_card ..))
  have many : ¬ readers L ⊆ U := by
    intro hi
    have ht := (card_le_card hi).trans size
    rw [card_readers,card_pts] at ht
    have := L.pos
    omega
  have off (a) (ha : a ∈ readers L) (hn : a ∉ U) (hne : a ≠ e) : score L d a = 0 :=
    by_contra fun hz => hn (h (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,ha⟩,hz⟩))
  by_cases hp : e ∈ U
  · obtain ⟨r,hr,hn⟩ := not_subset.mp many
    exact ⟨r,hr,hn,fun a ha hu _ => off a ha hu (fun h' => hu (h'.symm ▸ hp))⟩
  exact ⟨e,he,hp,off⟩

lemma bundles_sum (h : Scene L e m d)
    (hi : i ∈ readers L) (hj : j ∈ readers L) (hk : k ∈ readers L)
    (ij : tag i ≠ tag j) (ik : tag i ≠ tag k) (jk : tag j ≠ tag k)
    (hr : r ∈ readers L) (hout : r ∉ bundles L m i j k)
    (off : ∀ a ∈ readers L, a ∉ bundles L m i j k → a ≠ r → score L d a = 0)
    (f : Pos → ℝ) :
    (∑ a ∈ bundle L m i, f a) * score L d i + (∑ a ∈ bundle L m j, f a) * score L d j +
      (∑ a ∈ bundle L m k, f a) * score L d k + f r * score L d r =
      ∑ a ∈ readers L, f a * score L d a := by
  have sub : bundles L m i j k ⊆ readers L :=
    union_subset (union_subset (bundle_sub hi) (bundle_sub hj)) (bundle_sub hk)
  have eq : (∑ a ∈ insert r (bundles L m i j k), f a * score L d a) =
      ∑ a ∈ readers L, f a * score L d a := by
    apply sum_subset (insert_subset hr sub)
    intro a ha hn
    rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun h' => hn (mem_insert.mpr (.inl h'))),
      mul_zero]
  have h₁ : Disjoint (bundle L m i) (bundle L m j) := bundle_disj hi hj ij
  have h₂ : Disjoint (bundle L m i ∪ bundle L m j) (bundle L m k) := disjoint_union_left.mpr
    ⟨bundle_disj hi hk ik,bundle_disj hj hk jk⟩
  rw [sum_insert hout,bundles,sum_union h₂,sum_union h₁] at eq
  rw [bundle_weight h,bundle_weight h,bundle_weight h,add_comm] at eq
  exact eq

lemma height_dep {i a : ℕ} (ha : a ∈ I) : height L m (link i a) ≤ dep a := by
  by_cases h0 : height L m (link i a) = 0
  · omega
  have h1 := (height_one (show 1 ≤ height L m (link i a) by omega)).1
  have ha' : 287 ≤ a := h1.trans (link_le i a)
  unfold dep
  rw [ite_eq_right (by omega)]
  by_cases h2 : 2 ≤ height L m (link i a)
  · have h3 := (height_two h2).1
    rw [link_rise] at h3
    have := h3.trans (link_le i _)
    rw [ite_eq_right (by omega)]
    unfold height
    split_ifs <;> omega
  · split <;> omega

lemma dep_one {a : ℕ} (h : 1 ≤ dep a) : 287 ≤ a := by
  unfold dep at h
  split_ifs at h <;> omega

lemma dep_two {a : ℕ} (h : 2 ≤ dep a) : 287 ≤ up a := by
  unfold dep at h
  split_ifs at h <;> omega

lemma pack_sum {i a n : ℕ} (ha : a ∈ I) (hn : n ≤ dep a) (f : Pos → ℝ) :
    ∑ r ∈ pack n (link i a), f r = match n with
      | 0 => f (link i a)
      | 1 => f (link i a) + f (link i (up a))
      | _ => f (link i a) + f (link i (up a)) + f (link i (par a)) := by
  match n with
  | 0 => simp [pack]
  | 1 =>
    have h1 := dep_one hn
    have h2 := up_lt ha h1
    have ne : link i a ≠ link i (up a) := fun h => by have := link_inj i h; omega
    simp only [pack,link_rise]
    rw [sum_insert (by simpa using ne),sum_singleton]
  | n+2 =>
    have hd : 2 ≤ dep a := by omega
    have h1 := dep_one (show 1 ≤ dep a by omega)
    have h2 := up_lt ha h1
    have h3 := dep_two hd
    have h4 := par_lt ha
    have ne : link i a ≠ link i (up a) := fun h => by have := link_inj i h; omega
    have ne1 : link i a ≠ link i (par a) := fun h => by have := link_inj i h; omega
    have ne2 : link i (up a) ≠ link i (par a) := fun h => by have := link_inj i h; omega
    simp only [pack,link_rise,link_parent]
    rw [sum_insert (by simp [ne,ne1]),sum_insert (by simpa using ne2),sum_singleton,add_assoc]

lemma pack_pot {i a n : ℕ} (ha : a ∈ I) (hn : n ≤ dep a) (l : Fin 4) :
    (∑ r ∈ pack n (link i a), pot r l) = shift (bv a n) (rate ^ i) l := by
  rw [pack_sum ha hn (fun r => pot r l)]
  match n with
  | 0 => simp only [pot_link,bv]
  | 1 =>
    simp only [pot_link,bv]
    by_cases h : l = 3 <;> simp [shift,h,add_mul]
  | n+2 =>
    simp only [pot_link,bv]
    by_cases h : l = 3 <;> simp [shift,h,add_mul]

lemma pack_count {i a n : ℕ} (ha : a ∈ I) (hn : n ≤ dep a) :
    (∑ r ∈ pack n (link i a), (countRow r.2 : ℝ)) = ↑(amount a n) := by
  rw [pack_sum ha hn (fun r => (countRow r.2 : ℝ))]
  match n with
  | 0 => simp only [count_link,amount]
  | 1 => simp only [count_link,amount,Int.cast_add]
  | n+2 => simp only [count_link,amount,Int.cast_add]

lemma pack_seg {i a n x : ℕ} (h : InSeg a n x) : link i x ∈ pack n (link i a) := by
  match n with
  | 0 =>
    rcases h with rfl|⟨h,_⟩|⟨h,_⟩
    · exact pack_mem _ _
    · omega
    · omega
  | 1 =>
    rcases h with rfl|⟨_,rfl⟩|⟨h,_⟩
    · exact pack_mem _ _
    · simp [pack,link_rise]
    · omega
  | n+2 =>
    rcases h with rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · exact pack_mem _ _
    · simp [pack,link_rise]
    · simp [pack,link_parent]

end

end TLS09.J15
