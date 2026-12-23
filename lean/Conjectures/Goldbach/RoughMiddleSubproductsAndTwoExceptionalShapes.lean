import Mathlib
open Finset
namespace MiddleGap
variable {x : ℕ → ℝ} {S : Finset ℕ} {L : ℝ}

lemma pairMean (n : 2 ≤ S.card) (p : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j ≤ L) :
    2 * ∑ i ∈ S, x i ≤ S.card * L := by
  obtain ⟨i,hi,m⟩ := S.exists_max_image x (card_pos.mp (by omega))
  have a := sum_le_card_nsmul S x (x i) m
  have b := sum_le_card_nsmul (S.erase i) x (L-x i) (by
    intro j hj
    obtain ⟨d,u⟩ := mem_erase.mp hj
    linarith [p j u i hi d])
  rw [nsmul_eq_mul] at a
  rw [nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at b
  have g : (2 : ℝ) ≤ S.card := by exact_mod_cast n
  by_cases e : x i ≤ L/2
  · nlinarith [mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ S.card)]
  nlinarith [sum_erase_add S x hi,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (le_of_not_ge e))]

lemma pairMax (p : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j ≤ L)
    {i} (hi : i ∈ S) :
    (S.card - 2 : ℝ)* x i + ∑ j ∈ S, x j ≤ (S.card - 1 : ℝ)*L := by
  have b := sum_le_card_nsmul (S.erase i) x (L-x i) (by
    intro j hj
    obtain ⟨d,u⟩ := mem_erase.mp hj
    linarith [p j u i hi d])
  rw [nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at b
  linarith [sum_erase_add S x hi]

lemma pairMin (n : 3 ≤ S.card) (p : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j ≤ L)
    {i} (hi : i ∈ S) :
    2 * (∑ j ∈ S, x j) - (S.card - 1 : ℝ)*L ≤ 2*x i := by
  have b := pairMean (S:=S.erase i) (x:=x) (L:=L) (by rw [card_erase_of_mem hi];omega)
    (fun j hj k hk => p j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
  rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at b
  linarith [sum_erase_add S x hi]

lemma threeSmall (n : 7 ≤ S.card) (p : ∀ i ∈ S, 0 ≤ x i) (a : ∑ i ∈ S, x i = 1) :
    ∃ T ⊆ S, T.card = 3 ∧ ∑ i ∈ T, x i ≤ 3/7 := by
  obtain ⟨i,hi,e⟩ := S.exists_min_image x (card_pos.mp (by omega))
  obtain ⟨j,hj,f⟩ := (S.erase i).exists_min_image x
    (card_pos.mp (by rw [card_erase_of_mem hi];omega))
  obtain ⟨k,hk,g⟩ := ((S.erase i).erase j).exists_min_image x
    (card_pos.mp (by rw [card_erase_of_mem hj,card_erase_of_mem hi];omega))
  have b := card_nsmul_le_sum _ _ _ g
  have u : (5:ℝ) ≤ ((S.erase i).erase j).card := by
    exact_mod_cast (show 5 ≤ ((S.erase i).erase j).card by
      rw [card_erase_of_mem hj,card_erase_of_mem hi];omega)
  have aa := sum_erase_add S x hi
  have bb := sum_erase_add (S.erase i) x hj
  have jk := f k (mem_of_mem_erase hk)
  obtain ⟨kj,ki⟩ := mem_erase.mp hk
  obtain ⟨kn,ks⟩ := mem_erase.mp ki
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  refine ⟨{k,j,i},insert_subset ks (insert_subset js (singleton_subset_iff.mpr hi)),
    by simp [kj,kn,ji],?_⟩
  rw [nsmul_eq_mul] at b
  simp only [sum_insert (show k ∉ ({j,i}:Finset ℕ) by simp [kj,kn]),
    sum_insert (show j ∉ ({i}:Finset ℕ) by simp [ji]),sum_singleton]
  linarith [mul_le_mul_of_nonneg_right u (p k ks),e k ks]
end MiddleGap

open Finset MiddleGap in
theorem Conjectures.Goldbach.RoughMiddleSubproductsAndTwoExceptionalShapes : (by
  classical
  exact
    ∀ (S : Finset ℕ) (x : ℕ → ℝ) (δ : ℝ),
    5 ≤ S.card → (∀ i ∈ S, 1 / 8 ≤ x i) → (∑ i ∈ S, x i) = 1 →
    0 ≤ δ → δ ≤ 1 / 400 →
    let J := Set.Icc (1 / 6 - 5 * δ / 2) (1 / 6 + 2 * δ)
    (∃ U : Finset ℕ, U ⊆ S ∧ U.Nonempty ∧ U.card ≤ 3 ∧
      1 / 3 + δ < (∑ i ∈ U, x i) ∧ (∑ i ∈ U, x i) < 11 / 24 - δ) ∨
    (S.card = 6 ∧ ∀ i ∈ S, x i ∈ J) ∨
    (S.card = 5 ∧ ∃ j ∈ S, x j ∈ Set.Icc (1 / 3 - 2 * δ) (1 / 3 + δ) ∧
      ∀ i ∈ S, i ≠ j → x i ∈ J)) := by
  classical
  intro S x δ n lo sumx d0 d J
  by_cases ok : ∃ U : Finset ℕ, U ⊆ S ∧ U.Nonempty ∧ U.card ≤ 3 ∧
      1 / 3 + δ < (∑ i ∈ U, x i) ∧ (∑ i ∈ U, x i) < 11 / 24 - δ
  · exact Or.inl ok
  right
  have gap (U : Finset ℕ) (s : U ⊆ S) (p : U.Nonempty) (c : U.card ≤ 3)
      (h : 1/3 + δ < ∑ i ∈ U, x i) : 11/24 - δ ≤ ∑ i ∈ U, x i :=
    le_of_not_gt fun t => ok ⟨_,s,p,c,h,t⟩
  have floor (U : Finset ℕ) (s : U ⊆ S) : (U.card:ℝ)/8 ≤ ∑ i ∈ U, x i := by
    simpa [nsmul_eq_mul,div_eq_mul_inv] using
      card_nsmul_le_sum U x (1/8) (fun i hi => lo i (s hi))
  have triple (U : Finset ℕ) (s : U ⊆ S) (h : U.card = 3) :
      11/24 - δ ≤ ∑ i ∈ U, x i := by
    refine gap U s (card_pos.mp (by omega)) h.le ?_
    have b := floor U s
    rw [h] at b
    norm_num at b
    linarith
  have n6 : S.card ≤ 6 := by
    by_contra! h
    obtain ⟨T,t,c,u⟩ := threeSmall h (x:=x) (fun i hi => by linarith [lo i hi]) sumx
    linarith [triple T t c]
  have rest (U : Finset ℕ) (s : U ⊆ S) (c : U.card+4 ≤ S.card) :
      ∑ i ∈ U, x i ≤ 1/3 + δ := by
    have u := card_sdiff_of_subset s
    obtain ⟨T,t,h⟩ := exists_subset_card_eq (show 3 ≤ (S \ U).card by omega)
    have b := floor _ (show (S \ U) \ T ⊆ S from sdiff_subset.trans sdiff_subset)
    have q : (1:ℝ) ≤ ((S \ U) \ T).card := by
      exact_mod_cast (show 1 ≤ ((S \ U) \ T).card by rw [card_sdiff_of_subset t];omega)
    by_contra! hh
    have nu : U.Nonempty := by
      by_contra! z
      rw [z,sum_empty] at hh
      linarith
    linarith [gap U s nu (by omega) hh,sum_sdiff (f:=x) s,sum_sdiff (f:=x) t,triple T (t.trans sdiff_subset) h]
  by_cases c : S.card = 6
  · left
    refine ⟨c,?_⟩
    have t (i) (u : i ∈ S) (j) (v : j ∈ S) (ne : i ≠ j) : x i+x j ≤ 1/3 + δ := by
      simpa [ne] using rest {i,j} (insert_subset u (singleton_subset_iff.mpr v)) (by simp [ne,c])
    intro i hi
    have l := pairMin (by omega) t hi
    have r := pairMax t hi
    rw [sumx,c] at l r
    norm_num at l r
    exact ⟨by linarith,by linarith⟩
  right
  have sz : S.card = 5 := by omega
  obtain ⟨a,ha,m⟩ := S.exists_max_image x (card_pos.mp (by omega))
  have a1 := rest {a} (singleton_subset_iff.mpr ha) (by simp [sz])
  rw [sum_singleton] at a1
  have p (i) (hi : i ∈ S.erase a) (j) (hj : j ∈ S.erase a) (ne : i ≠ j) :
      x i+x j ≤ 1/3 + δ := by
    by_contra! gt
    obtain ⟨ia,u⟩ := mem_erase.mp hi
    obtain ⟨ja,v⟩ := mem_erase.mp hj
    have e := gap {i,j} (insert_subset u (singleton_subset_iff.mpr v))
      (by simp) (by simp [ne]) (by simpa [ne] using gt)
    simp [ne] at e
    have sub : ({i,j,a}:Finset ℕ) ⊆ S := insert_subset u
      (insert_subset v (singleton_subset_iff.mpr ha))
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S \ {i,j,a}).card by
      rw [card_sdiff_of_subset sub];simp [ne,ia,ja,sz])
    obtain ⟨ks,r⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton,not_or] at r
    have en := gap {k,a} (insert_subset ks (singleton_subset_iff.mpr ha))
      (by simp) (by simp [r.2.2]) (by simp [r.2.2]; linarith [lo k ks,m i u,m j v])
    have sub4 := insert_subset ks sub
    have top := floor _ (show S \ insert k {i,j,a} ⊆ S from sdiff_subset)
    rw [card_sdiff_of_subset sub4] at top
    have f := sum_sdiff (f:=x) sub4
    norm_num [ne,ia,ja,r.1,r.2.1,r.2.2,sz] at top f en
    linarith
  have k : (S.erase a).card = 4 := by rw [card_erase_of_mem ha,sz]
  have q := pairMean (by omega) p
  have f := sum_erase_add S x ha
  rw [k] at q
  norm_num at q
  refine ⟨sz,a,ha,⟨by linarith,a1⟩,?_⟩
  intro i hi ia
  have l := pairMin (by omega) p (mem_erase.mpr ⟨ia,hi⟩)
  have r := pairMax p (mem_erase.mpr ⟨ia,hi⟩)
  rw [k] at l r
  norm_num at l r
  exact ⟨by linarith,by linarith⟩
