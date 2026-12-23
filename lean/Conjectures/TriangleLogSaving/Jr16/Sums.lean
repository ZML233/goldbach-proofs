import Conjectures.TriangleLogSaving.Jr16.Chain
import Conjectures.TriangleLogSaving.Je09.Geometry

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

def base (i : ℕ) := (range 1124).filter (owned i)

section
variable {A : Type} [AddCommMonoid A]

lemma sum_pts (L : Layout) (f : Pos → A) :
    (∑ z ∈ pts L, f z) = ∑ i ∈ range L.K, ∑ x ∈ fiber L i, f (i,x) := by
  rw [pts,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [fiber,sum_filter]

lemma sum_readers (L : Layout) (f : Pos → A) :
    (∑ a ∈ readers L, f a) = ∑ i ∈ range L.K, ∑ r ∈ portion L i, f (link i r) := by
  rw [readers,sum_image wire_inj,pieces,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [portion,sum_filter]
  rfl

lemma fiber_parts (L : Layout) (i : ℕ) :
    fiber L i = range 1120 ∪ (if i < L.u then Ico 1120 1126 else ∅) := by
  ext x
  rw [fiber,mem_filter,accepts,D,mem_range]
  split_ifs <;> simp <;> omega

lemma portion_parts (L : Layout) (i : ℕ) :
    portion L i = base i ∪ (if i < L.u then Ico 1124 1130 else ∅) := by
  ext x
  have hb (h : 1124 ≤ x) : owned i x := by
    right
    unfold inPort
    omega
  by_cases ho : owned i x
  · by_cases hu : i < L.u <;> simp [portion,base,includes,I,ho,hu] <;> omega
  · have hx : x < 1124 := lt_of_not_ge fun h => ho (hb h)
    by_cases hu : i < L.u <;> simp [portion,base,includes,I,ho,hu] <;> omega

lemma sum_fiber (L : Layout) (i : ℕ) (f : ℕ → A) :
    (∑ x ∈ fiber L i, f x) = (∑ x ∈ range 1120, f x) +
      (if i < L.u then ∑ x ∈ Ico 1120 1126, f x else 0) := by
  rw [fiber_parts,sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp only [disjoint_left,mem_range,mem_Ico,notMem_empty] <;>
      intro x hx hy <;> omega

lemma sum_portion (L : Layout) (i : ℕ) (f : ℕ → A) :
    (∑ r ∈ portion L i, f r) = (∑ r ∈ base i, f r) +
      (if i < L.u then ∑ r ∈ Ico 1124 1130, f r else 0) := by
  rw [portion_parts,sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp only [base,disjoint_left,mem_filter,mem_range,mem_Ico,notMem_empty] <;>
      intro x hx hy <;> omega

lemma sum_until {m K : ℕ} (h : m ≤ K) (f : ℕ → A) :
    (∑ i ∈ range K, if i < m then f i else 0) = ∑ i ∈ range m, f i := by
  rw [← sum_filter,show (range K).filter (fun i => i < m) = range m from by
    ext i; simp only [mem_filter,mem_range]; omega]

lemma pts_split (L : Layout) (f : Pos → A) :
    (∑ z ∈ pts L, f z) =
    (∑ i ∈ range L.K, ∑ x ∈ range 1120, f (i,x)) +
    (∑ i ∈ range L.u, ∑ x ∈ Ico 1120 1126, f (i,x)) := by
  rw [sum_pts]
  simp_rw [sum_fiber]
  rw [sum_add_distrib,sum_until L.hu]

lemma readers_split (L : Layout) (f : Pos → A) :
    (∑ a ∈ readers L, f a) =
    (∑ i ∈ range L.K, ∑ r ∈ base i, f (link i r)) +
    (∑ i ∈ range L.u, ∑ r ∈ Ico 1124 1130, f (link i r)) := by
  rw [sum_readers]
  simp_rw [sum_portion]
  rw [sum_add_distrib,sum_until L.hu]

lemma col_sum (z : Pos) (f : Pos → A) :
    ∑ a ∈ column z, f a = ∑ r ∈ C z.2, f (link z.1 r) :=
  sum_image (link_inj _).injOn

end

lemma owned_zero (n : ℕ) : (range n).filter (owned 0) = range n := by
  ext r
  simp [owned]

lemma owned_card (n : ℕ) (hn : 99 ≤ n) (i : ℕ) :
    ((range n).filter (owned (i+1))).card + 4 = n := by
  have hc := card_filter_add_card_filter_not (s := range n) (fun r => inPort (i+1) r)
  have hb : (range n).filter (owned (i+1)) = (range n).filter (fun r => ¬ inPort (i+1) r) := by
    ext r
    simp [owned]
  have hin : ((range n).filter (fun r => inPort (i+1) r)).card = 4 := by
    rcases Nat.mod_two_eq_zero_or_one (i+1) with h|h
    · rw [show (range n).filter (fun r => inPort (i+1) r) = range 4 from by
        ext r; simp [inPort,h]; omega]
      simp
    · rw [show (range n).filter (fun r => inPort (i+1) r) = {3,70,84,98} from by
        ext r; simp [inPort,h]; omega]
      rfl
  rw [hb]
  rw [card_range] at hc
  omega

lemma card_base_zero : (base 0).card = 1124 := by
  rw [base,owned_zero,card_range]

lemma card_base_succ (i : ℕ) : (base (i+1)).card = 1120 := by
  have := owned_card 1124 (by decide) i
  rw [base]
  omega

lemma sum_blocks {f : ℕ → ℕ} (K : ℕ) (hK : 0 < K) (h0 : f 0 = 1124)
    (h1 : ∀ i, f (i+1) = 1120) : (∑ i ∈ range K, f i) = 1120 * K + 4 := by
  obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by omega⟩
  rw [sum_range_succ',sum_congr rfl (fun i _ => h1 i),h0]
  simp
  ring

lemma card_pts (L : Layout) : (pts L).card = 1120*L.K + 6*L.u := by
  have h := pts_split L (fun _ => (1 : ℕ))
  simp only [sum_const,card_range,Nat.card_Ico,smul_eq_mul,mul_one] at h
  norm_num at h
  omega

lemma card_readers (L : Layout) : (readers L).card = (pts L).card + 4 := by
  have h := readers_split L (fun _ => (1 : ℕ))
  simp only [sum_const,card_range,Nat.card_Ico,smul_eq_mul,mul_one] at h
  have hb : (∑ i ∈ range L.K, (base i).card) = 1120 * L.K + 4 :=
    sum_blocks (f := fun i => (base i).card) L.K L.pos card_base_zero card_base_succ
  rw [hb] at h
  rw [card_pts]
  norm_num at h
  omega

noncomputable section

def total (L : Layout) (d : Pos → ℝ) := ∑ z ∈ pts L, d z
def score (L : Layout) (d : Pos → ℝ) (a : Pos) :=
  total L d - 2 * ∑ z ∈ region L a, d z

lemma weighted (L : Layout) (d f : Pos → ℝ) (g : ℝ)
    (h : ∀ z ∈ pts L, ∑ a ∈ column z, f a = g) :
    (∑ a ∈ readers L, f a * score L d a) =
      ((∑ a ∈ readers L, f a) - 2*g) * total L d := by
  have hu (z) (hz : z ∈ pts L) : (readers L).filter (fun a => a ∈ column z) = column z := by
    ext a
    rw [mem_filter]
    exact ⟨And.right,fun hc => ⟨col_in hz hc,hc⟩⟩
  have he : (∑ a ∈ readers L, f a * (∑ z ∈ region L a, d z)) = g * total L d := by
    simp only [region,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm,total,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [← sum_filter,hu z hz,← sum_mul,h z hz]
  simp only [score,mul_sub,sum_sub_distrib,← sum_mul]
  simp_rw [mul_left_comm (f _) 2]
  rw [← mul_sum,he,sub_mul,mul_assoc]

def countRow (r : ℕ) : ℤ := if r < 140 then 1 else 0

lemma count_link (i r : ℕ) : countRow (link i r).2 = countRow r := by
  by_cases h : r < 140
  · simp [countRow,h,link_lt h i]
  · rw [link_spare (show isPriv r by unfold isPriv; omega)]

lemma count_column {L : Layout} {z : Pos} (h : z ∈ pts L) :
    ∑ a ∈ column z, (countRow a.2 : ℝ) = 3 := by
  rw [col_sum]
  simp only [count_link]
  simp only [countRow,Int.cast_ite,Int.cast_one,Int.cast_zero]
  rw [← sum_filter]
  change (∑ _i ∈ parents z.2, (1 : ℝ)) = 3
  rw [sum_const,parent_three (pt_mem h)]
  norm_num

lemma count_base (i : ℕ) :
    (∑ r ∈ base i, (countRow r : ℝ)) = if i = 0 then 140 else 136 := by
  simp only [countRow,Int.cast_ite,Int.cast_one,Int.cast_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have e : (base i).filter (fun r => r < 140) = (range 140).filter (owned i) := by
    ext r
    simp only [base,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (by decide),h.2⟩,h.1⟩⟩
  rw [e]
  rcases Nat.eq_zero_or_pos i with h|h
  · subst i
    rw [owned_zero]
    simp
  · obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    have := owned_card 140 (by decide) k
    rw [ite_eq_right (by omega)]
    norm_cast
    omega

lemma count_total (L : Layout) :
    (∑ a ∈ readers L, (countRow a.2 : ℝ)) = 4 + 136 * (L.K : ℝ) := by
  rw [readers_split]
  simp only [count_link,count_base]
  have hx : ∀ i ∈ range L.u, (∑ r ∈ Ico 1124 1130, (countRow r : ℝ)) = 0 := by
    intro i _
    apply sum_eq_zero
    intro r hr
    simp [countRow,show ¬ r < 140 by have := (mem_Ico.mp hr).1; omega]
  rw [sum_congr rfl hx,sum_const_zero,add_zero]
  obtain ⟨k,hk⟩ : ∃ k, L.K = k+1 := ⟨L.K-1,by have := L.pos; omega⟩
  rw [hk,sum_range_succ']
  simp
  push_cast
  ring

lemma parent_equation (L : Layout) (d : Pos → ℝ) :
    (∑ a ∈ readers L, (countRow a.2 : ℝ) * score L d a) = (136*L.K-2) * total L d := by
  rw [weighted L d (fun a => (countRow a.2 : ℝ)) 3 (fun _ => count_column),count_total]
  ring

end

variable {L : Layout} {a b x : Pos} {i r t : ℕ}

lemma region_nonempty (ha : a ∈ readers L) : (region L a).Nonempty := by
  obtain ⟨i,r,hi,hr,hv,rfl⟩ := reader_rep ha
  obtain ⟨x,hx,hb⟩ := (row_info hr).2.1
  have hd := (row_col hr hx).1
  have he := ((row_info hr).1 x hx).2.2
  have hm : (i,x) ∈ pts L := by
    refine point_iff.mpr ⟨hi,hd,?_⟩
    unfold entry at he
    unfold includes at hv
    unfold accepts
    have := mem_range.mp hr
    omega
  exact ⟨(i,x),(here hm hr).mpr hx⟩

lemma region_inj (L : Layout) : Set.InjOn (region L) (readers L : Set Pos) := by
  intro a ha b hb he
  obtain ⟨⟨i,x⟩,hx⟩ := region_nonempty ha
  have hy : (i,x) ∈ region L b := he ▸ hx
  obtain ⟨ea,hr⟩ := locate hx
  obtain ⟨eb,ht⟩ := locate hy
  have hd := region_sub L a hx
  have eq : atRow i a = atRow i b := by
    apply distinguish (pt_mem hd) hr ht
    intro y h
    have hm : (i,y) ∈ pts L := by
      rcases h with h|⟨h1,h2,h3⟩
      · exact main_pt (pt_block hd) h
      have hv : accepts L i x := pt_ok hd
      refine point_iff.mpr ⟨pt_block hd,mem_range.mpr (by omega),?_⟩
      unfold accepts at hv ⊢
      omega
    have h1 := here hm (at_valid ha i)
    have h2 := here hm (at_valid hb i)
    rw [← ea,he] at h1
    rw [← eb] at h2
    exact h1.symm.trans h2
  exact ea.trans ((congrArg (link i) eq).trans eb.symm)

lemma local_even {A : Finset ℕ} (hs : A ⊆ D) (hr : r ∈ I)
    (h : Even ((R r) ∩ A).card) (i : ℕ) :
    Even (∑ x ∈ A, if link i r ∈ column (i,x) then 1 else (0 : ℕ)) := by
  have eq : A.filter (fun x => link i r ∈ column (i,x)) = R r ∩ A := by
    ext x
    rw [mem_filter,mem_inter]
    constructor
    · rintro ⟨hx,hc⟩
      obtain ⟨s,hs',he⟩ := mem_image.mp hc
      have e : s = r := link_inj i he
      subst s
      exact ⟨(col_row (hs hx) hs').2,hx⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨hx',mem_image_of_mem _ (row_col hr hx).2⟩
  rw [← sum_filter,eq]
  simpa using h

lemma even_link (hr : r ∈ I) (i : ℕ) (L : Layout) :
    Even (∑ x ∈ fiber L i, if link i r ∈ column (i,x) then 1 else (0 : ℕ)) := by
  rw [sum_fiber]
  apply Even.add
  · apply local_even (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega)) hr
    rw [Nat.even_iff,show R r ∩ range 1120 = (R r).filter (fun x => x < 1120)
      from by ext; simp]
    exact (row_info hr).2.2.2.1
  · split
    · apply local_even (fun x hx => mem_range.mpr (by have := mem_Ico.mp hx; omega)) hr
      rw [Nat.even_iff,show R r ∩ Ico 1120 1126 =
        (R r).filter (fun x => 1120 ≤ x ∧ x < 1126) from by ext; simp]
      exact (row_info hr).2.2.2.2
    · exact ⟨0,rfl⟩

lemma even_region (ha : a ∈ readers L) : Even (region L a).card := by
  let f (z : Pos) : ℕ := if a ∈ column z then 1 else 0
  have eq : (region L a).card = ∑ z ∈ pts L, f z := by
    unfold f
    rw [← sum_filter]
    simp [region]
  rw [eq,sum_pts]
  apply even_sum
  intro i hi
  by_cases h : a = link i (atRow i a)
  · have h' := even_link (at_valid ha i) i L
    rw [← h] at h'
    exact h'
  · suffices (∑ x ∈ fiber L i, f (i,x)) = 0 by rw [this]; exact ⟨0,rfl⟩
    apply sum_eq_zero
    intro x hx
    have ht : a ∉ column (i,x) := by
      intro h'
      obtain ⟨r,hr,he⟩ := mem_image.mp h'
      apply h
      change link i r = a at he
      rw [← he,pull_row]
    simp [f,ht]

end TLS09.J16
