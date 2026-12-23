import Conjectures.TriangleLogSaving.Jr15.Chain

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

section
variable {A : Type} [AddCommMonoid A]

lemma sum_pts (L : Layout) (f : Pos → A) :
    (∑ z ∈ pts L, f z) = ∑ i ∈ range L.K, ∑ x ∈ fiber L i, f (i,x) := by
  rw [pts,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [fiber,sum_filter]

lemma sum_readers (L : Layout) (f : Pos → A) :
    (∑ a ∈ readers L, f a) = (∑ r ∈ range 4, f (0,r)) +
      ∑ i ∈ range L.K, ∑ r ∈ portion L i, f (link i r) := by
  have h : Set.InjOn (fun r : ℕ => ((0 : ℕ),r)) (range 4 : Set ℕ) :=
    fun _ _ _ _ he => congrArg Prod.snd he
  rw [readers,sum_union no_overlap,initial,sum_image h,sum_image wire_inj,
    pieces,sum_filter,sum_product]
  apply congrArg ((∑ r ∈ range 4, f (0,r)) + ·)
  apply sum_congr rfl
  intro i hi
  rw [portion,sum_filter]
  rfl

lemma fiber_parts (L : Layout) (i : ℕ) :
    fiber L i = range 2952 ∪ (if i < L.u then Ico 2952 2958 else ∅) := by
  ext x
  rw [fiber,mem_filter,accepts,D,mem_range]
  split_ifs <;> simp <;> omega

lemma portion_parts (L : Layout) (i : ℕ) :
    portion L i = Ico 4 2956 ∪ (if i < L.u then Ico 2956 2962 else ∅) := by
  ext x
  rw [portion,mem_filter,includes,mem_Ico]
  split_ifs <;> simp <;> omega

lemma sum_fiber (L : Layout) (i : ℕ) (f : ℕ → A) :
    (∑ x ∈ fiber L i, f x) = (∑ x ∈ range 2952, f x) +
      (if i < L.u then ∑ x ∈ Ico 2952 2958, f x else 0) := by
  rw [fiber_parts,sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp only [disjoint_left,mem_range,mem_Ico,notMem_empty] <;>
      intro x hx hy <;> omega

lemma sum_portion (L : Layout) (i : ℕ) (f : ℕ → A) :
    (∑ r ∈ portion L i, f r) = (∑ r ∈ Ico 4 2956, f r) +
      (if i < L.u then ∑ r ∈ Ico 2956 2962, f r else 0) := by
  rw [portion_parts,sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp only [disjoint_left,mem_Ico,notMem_empty] <;>
      intro x hx hy <;> omega

lemma sum_until {m K : ℕ} (h : m ≤ K) (f : ℕ → A) :
    (∑ i ∈ range K, if i < m then f i else 0) = ∑ i ∈ range m, f i := by
  rw [← sum_filter,show (range K).filter (fun i => i < m) = range m from by
    ext i; simp only [mem_filter,mem_range]; omega]

lemma pts_split (L : Layout) (f : Pos → A) :
    (∑ z ∈ pts L, f z) =
    (∑ i ∈ range L.K, ∑ x ∈ range 2952, f (i,x)) +
    (∑ i ∈ range L.u, ∑ x ∈ Ico 2952 2958, f (i,x)) := by
  rw [sum_pts]
  simp_rw [sum_fiber]
  rw [sum_add_distrib,sum_until L.hu]

lemma readers_split (L : Layout) (f : Pos → A) :
    (∑ a ∈ readers L, f a) =
    (∑ r ∈ range 4, f (0,r)) +
    (∑ i ∈ range L.K, ∑ r ∈ Ico 4 2956, f (link i r)) +
    (∑ i ∈ range L.u, ∑ r ∈ Ico 2956 2962, f (link i r)) := by
  rw [sum_readers]
  simp_rw [sum_portion]
  rw [sum_add_distrib,sum_until L.hu,← add_assoc]

lemma col_sum (z : Pos) (f : Pos → A) :
    ∑ a ∈ column z, f a = ∑ r ∈ C z.2, f (link z.1 r) :=
  sum_image (link_inj _).injOn

end

lemma card_pts (L : Layout) : (pts L).card = 2952*L.K + 6*L.u := by
  have h := pts_split L (fun _ => (1 : ℕ))
  simp only [sum_const,card_range,Nat.card_Ico,smul_eq_mul,mul_one] at h
  norm_num at h
  omega

lemma card_readers (L : Layout) : (readers L).card = (pts L).card + 4 := by
  have h := readers_split L (fun _ => (1 : ℕ))
  simp only [sum_const,card_range,Nat.card_Ico,smul_eq_mul,mul_one] at h
  rw [card_pts]
  norm_num at h
  omega

variable {L : Layout} {a : Pos}

lemma region_nonempty (ha : a ∈ readers L) : (region L a).Nonempty := by
  obtain ⟨i,r,hi,hr,hv,rfl⟩ := reader_rep ha
  obtain ⟨x,hx,hb⟩ := row_point hr
  have hm : (i,x) ∈ pts L := by
    refine point_iff.mpr ⟨hi,(row_col hr hx).1,?_⟩
    unfold includes at hv
    unfold accepts
    omega
  exact ⟨(i,x),(here hm hr).mpr hx⟩

end TLS09.J15
