import Conjectures.TriangleLogSaving.Jr16.Family
import Conjectures.TriangleLogSaving.Jr16.Uniform

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

variable {L : Layout} {e i j k r : Pos} {m d : Pos → ℝ}

def paired (A : Finset Pos) (a : Pos) :=
  decide (a ∈ A ∧ 140 ≤ a.2 ∧ tag a ∈ A)

def packet (A : Finset Pos) (a : Pos) :=
  if paired A a then ({a,tag a} : Finset Pos) else {a}

def packets (A : Finset Pos) (i j k : Pos) :=
  packet A i ∪ packet A j ∪ packet A k

lemma packet_mem (A : Finset Pos) (a : Pos) : a ∈ packet A a := by
  unfold packet
  split <;> simp

lemma packet_sub {A : Finset Pos} (hi : i ∈ readers L) : packet A i ⊆ readers L := by
  unfold packet
  split <;> simp [insert_subset_iff,hi,tag_valid hi]

lemma packet_group {A : Finset Pos} (hi : i ∈ readers L) (hr : r ∈ packet A i) :
    tag r = tag i := by
  unfold packet at hr
  split at hr
  · rcases mem_insert.mp hr with rfl|h
    · rfl
    · rw [mem_singleton.mp h,tag_fixed (tag_valid hi) (tag_small hi)]
  · rw [mem_singleton.mp hr]

lemma packet_disj {A : Finset Pos} (hi : i ∈ readers L) (hj : j ∈ readers L)
    (hn : tag i ≠ tag j) : Disjoint (packet A i) (packet A j) :=
  disjoint_left.mpr fun _ ha hb => hn ((packet_group hi ha).symm.trans (packet_group hj hb))

lemma packet_cover {A : Finset Pos} (hs : A ⊆ readers L) (hr : r ∈ A) :
    ∃ a ∈ reps A, r ∈ packet A a := by
  by_cases h : r ∈ reps A
  · exact ⟨r,h,packet_mem A r⟩
  have bad : ¬ (140 ≤ r.2 ∨ ¬ ∃ j ∈ A, 140 ≤ j.2 ∧ tag j = tag r) :=
    fun e => h (mem_filter.mpr ⟨hr,e⟩)
  push Not at bad
  obtain ⟨lt,j,hj,lj,eq⟩ := bad
  rw [tag_fixed (hs hr) lt] at eq
  have hp : paired A j = true := decide_eq_true ⟨hj,lj,by rwa [eq]⟩
  exact ⟨j,mem_filter.mpr ⟨hj,.inl lj⟩,by simp [packet,hp,eq]⟩

lemma packets_cover {A : Finset Pos} (hs : A ⊆ readers L) (h : reps A ⊆ {i,j,k}) :
    A ⊆ packets A i j k := by
  intro r hr
  obtain ⟨a,ha,hr'⟩ := packet_cover hs hr
  have hu := h ha
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ hr')
  · exact mem_union_left _ (mem_union_right _ hr')
  · exact mem_union_right _ hr'

lemma packet_size (A : Finset Pos) (a : Pos) : (packet A a).card ≤ 2 := by
  unfold packet
  split
  · exact (card_insert_le ..).trans (by simp)
  · simp

lemma outside_packets (he : e ∈ readers L) (h :
    active L e d ⊆ packets (active L e d) i j k) :
    ∃ r ∈ readers L, r ∉ packets (active L e d) i j k ∧
      ∀ a ∈ readers L, a ∉ packets (active L e d) i j k → a ≠ r → score L d a = 0 := by
  let U := packets (active L e d) i j k
  have size : U.card ≤ 6 :=
    (card_union_le ..).trans (add_le_add ((card_union_le ..).trans
      (add_le_add (packet_size ..) (packet_size ..))) (packet_size ..))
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

lemma packet_constant (h : Scene L e m d) (hr : r ∈ packet (active L e d) i) :
    score L d r = score L d i := by
  unfold packet at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    exact tied h (h.bal i hi) (h.bal _ hl)
  · rw [mem_singleton.mp hr]

lemma packet_weight (h : Scene L e m d) (a : Pos) (f : Pos → ℝ) :
    ∑ t ∈ packet (active L e d) a, f t * score L d t =
      (∑ t ∈ packet (active L e d) a, f t) * score L d a := by
  rw [sum_mul]
  exact sum_congr rfl fun _ ht => by rw [packet_constant h ht]

lemma packets_sum (h : Scene L e m d)
    (hi : i ∈ readers L) (hj : j ∈ readers L) (hk : k ∈ readers L)
    (ij : tag i ≠ tag j) (ik : tag i ≠ tag k) (jk : tag j ≠ tag k)
    (hr : r ∈ readers L) (hout : r ∉ packets (active L e d) i j k)
    (off : ∀ a ∈ readers L, a ∉ packets (active L e d) i j k → a ≠ r → score L d a = 0)
    (f : Pos → ℝ) :
    let U := packet (active L e d)
    (∑ a ∈ U i, f a) * score L d i + (∑ a ∈ U j, f a) * score L d j +
      (∑ a ∈ U k, f a) * score L d k + f r * score L d r =
      ∑ a ∈ readers L, f a * score L d a := by
  let U := packet (active L e d)
  have sub : U i ∪ U j ∪ U k ⊆ readers L :=
    union_subset (union_subset (packet_sub hi) (packet_sub hj)) (packet_sub hk)
  have eq : (∑ a ∈ insert r (U i ∪ U j ∪ U k), f a * score L d a) =
      ∑ a ∈ readers L, f a * score L d a := by
    apply sum_subset (insert_subset hr sub)
    intro a ha hn
    rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun h' => hn (mem_insert.mpr (.inl h'))),
      mul_zero]
  have h₁ : Disjoint (U i) (U j) := packet_disj hi hj ij
  have h₂ : Disjoint (U i ∪ U j) (U k) := disjoint_union_left.mpr
    ⟨packet_disj hi hk ik,packet_disj hj hk jk⟩
  change r ∉ U i ∪ U j ∪ U k at hout
  rw [sum_insert hout,sum_union h₂,sum_union h₁] at eq
  unfold U at eq
  rw [packet_weight h,packet_weight h,packet_weight h,add_comm] at eq
  exact eq

lemma paired_high {A : Finset Pos} {i r : ℕ} (h : paired A (link i r) = true) :
    140 ≤ r := by
  have hh := (of_decide_eq_true h).2.1
  by_contra! hn
  exact (link_lt hn i).not_ge hh

lemma packet_pot (A : Finset Pos) (i : ℕ) {a : ℕ} (ha : a ∈ I) (l : Fin 4) :
    (∑ r ∈ packet A (link i a), pot r l) =
      shift (bv i a (paired A (link i a))) (rate ^ (i/2)) l := by
  unfold packet
  by_cases hu : paired A (link i a) = true
  · have hn : link i a ≠ tag (link i a) := by
      rw [link_parent]
      exact fun eq => (par_lt ha).not_ge ((link_inj i eq) ▸ paired_high hu)
    rw [ite_eq_left hu,sum_insert (by simpa using hn),sum_singleton,link_parent,pot_link,pot_link]
    by_cases h : l = 3 <;> simp [shift,bv,h,hu,add_mul]
  · simp [hu,bv,pot_link]

lemma packet_count (A : Finset Pos) (i : ℕ) {a : ℕ} (ha : a ∈ I) :
    (∑ r ∈ packet A (link i a), (countRow r.2 : ℝ)) =
      ↑(amount a (paired A (link i a))) := by
  unfold packet
  by_cases hu : paired A (link i a) = true
  · have hn : link i a ≠ tag (link i a) := by
      rw [link_parent]
      exact fun eq => (par_lt ha).not_ge ((link_inj i eq) ▸ paired_high hu)
    rw [ite_eq_left hu,sum_insert (by simpa using hn),sum_singleton,link_parent,count_link,count_link]
    simp [amount,hu]
  · simp [hu,amount,count_link]

lemma no_scores (h : Scene L e m d)
    (off : ∀ a ∈ readers L, a ∉ packets (active L e d) i j k → a ≠ r → score L d a = 0)
    (hz : score L d i = 0 ∧ score L d j = 0 ∧ score L d k = 0 ∧ score L d r = 0) :
    ∀ a ∈ readers L, score L d a = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := hz
  intro a ha
  by_cases hq : a ∈ packets (active L e d) i j k
  · rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hf|hf
      · exact (packet_constant h hf).trans h1
      · exact (packet_constant h hf).trans h2
    · exact (packet_constant h hu).trans h3
  rcases eq_or_ne a r with rfl|ne
  · exact h4
  · exact off _ ha hq ne

end TLS09.J16
