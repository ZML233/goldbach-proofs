import Conjectures.TriangleLogSaving.Jr14.Chain

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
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
    fiber L i = range 1120 ∪ (if i < L.v then Ico 1120 1129 else ∅) := by
  ext x
  rw [fiber,mem_filter,accepts,D,mem_range]
  split_ifs <;> simp <;> omega

lemma portion_parts (L : Layout) (i : ℕ) :
    portion L i = Ico 4 1124 ∪ (if i < L.v then Ico 1124 1133 else ∅) := by
  ext x
  rw [portion,mem_filter,includes,mem_Ico]
  split_ifs <;> simp <;> omega

lemma sum_fiber (L : Layout) (i : ℕ) (f : ℕ → A) :
    (∑ x ∈ fiber L i, f x) = (∑ x ∈ range 1120, f x) +
      (if i < L.v then ∑ x ∈ Ico 1120 1129, f x else 0) := by
  rw [fiber_parts,sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp only [disjoint_left,mem_range,mem_Ico,notMem_empty] <;>
      intro x hx hy <;> omega

lemma sum_portion (L : Layout) (i : ℕ) (f : ℕ → A) :
    (∑ r ∈ portion L i, f r) = (∑ r ∈ Ico 4 1124, f r) +
      (if i < L.v then ∑ r ∈ Ico 1124 1133, f r else 0) := by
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
    (∑ i ∈ range L.K, ∑ x ∈ range 1120, f (i,x)) +
    (∑ i ∈ range L.v, ∑ x ∈ Ico 1120 1129, f (i,x)) := by
  rw [sum_pts]
  simp_rw [sum_fiber]
  rw [sum_add_distrib,sum_until L.hv]

lemma readers_split (L : Layout) (f : Pos → A) :
    (∑ a ∈ readers L, f a) =
    (∑ r ∈ range 4, f (0,r)) +
    (∑ i ∈ range L.K, ∑ r ∈ Ico 4 1124, f (link i r)) +
    (∑ i ∈ range L.v, ∑ r ∈ Ico 1124 1133, f (link i r)) := by
  rw [sum_readers]
  simp_rw [sum_portion]
  rw [sum_add_distrib,sum_until L.hv,← add_assoc]

lemma col_sum (z : Pos) (f : Pos → A) :
    ∑ a ∈ column z, f a = ∑ r ∈ C z.2, f (link z.1 r) :=
  sum_image (link_inj _).injOn

end

lemma card_pts (L : Layout) : (pts L).card = 1120*L.K + 9*L.v := by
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

end TLS14
