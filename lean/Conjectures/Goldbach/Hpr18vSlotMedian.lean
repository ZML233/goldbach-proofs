import Mathlib

theorem Conjectures.Goldbach.Hpr18vSlotMedian : (by
  classical
  exact
    ∀ (I : Finset ℕ) (l r : ℕ → ℤ) (w : ℕ → ℕ), (∀ i ∈ I, l i ≤ r i) →
      let E := fun t : ℤ => ∑ i ∈ I, (w i : ℤ) * (max 0 (l i-t) + max 0 (t-r i))
      let C := fun p : ℤ → Prop =>
        (∑ i ∈ I.filter (fun i => p (l i)), w i) + (∑ i ∈ I.filter (fun i => p (r i)), w i)
      (∃ t, ∀ u, E t ≤ E u) ∧
        (∀ t, ((∀ u, E t ≤ E u) ↔
          (C (fun x => x < t) ≤ (∑ i ∈ I, w i) ∧ C (fun x => t < x) ≤ ∑ i ∈ I, w i))) ∧
        ∀ a b c : ℤ, a ≤ b → b ≤ c → E b ≤ max (E a) (E c)) := by
  classical
  intro I l r w hLR E C
  let d (a b t : ℤ) := max 0 (a-t) + max 0 (t-b)
  let plus (a b t : ℤ) : ℤ := 1 - (if t<a then 1 else 0) - (if t<b then 1 else 0)
  let minus (a b t : ℤ) : ℤ := (if a<t then 1 else 0) + (if b<t then 1 else 0) - 1
  let P (t : ℤ) := ∑ i ∈ I, (w i : ℤ)*plus (l i) (r i) t
  let M (t : ℤ) := ∑ i ∈ I, (w i : ℤ)*minus (l i) (r i) t
  let W : ℕ := ∑ i ∈ I, w i
  have cnt (p : ℤ → Prop) (f : ℕ → ℤ) :
      ((∑ i ∈ I.filter (fun i => p (f i)), w i : ℕ) : ℤ) =
        ∑ i ∈ I, (w i : ℤ)*(if p (f i) then 1 else 0) := by
    rw [Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p (f i) <;> simp [h]
  have valueP (t : ℤ) : P t = (W : ℤ) - (C (fun x => t<x) : ℤ) := by
    unfold C
    rw [Nat.cast_add, cnt (fun x => t<x) l, cnt (fun x => t<x) r]
    simp only [P, plus, W, Nat.cast_sum, mul_sub, mul_one, Finset.sum_sub_distrib, sub_sub, mul_add, Finset.sum_add_distrib]
    congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split_ifs <;> rfl
  have valueM (t : ℤ) : M t = (C (fun x => x<t) : ℤ) - (W : ℤ) := by
    unfold C
    rw [Nat.cast_add, cnt (fun x => x<t) l, cnt (fun x => x<t) r]
    simp only [M, minus, W, Nat.cast_sum, mul_sub, mul_add, mul_one,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split_ifs <;> rfl
  have supportP (a b t u : ℤ) : d a b t + (u-t)*plus a b t ≤ d a b u := by
    dsimp [d,plus]
    split_ifs <;> omega
  have supportM (a b t u : ℤ) : d a b t + (u-t)*minus a b t ≤ d a b u := by
    dsimp [d,minus]
    split_ifs <;> omega
  have next (a b t : ℤ) : d a b (t+1) = d a b t + plus a b t := by
    dsimp [d,plus]
    split_ifs <;> omega
  have prev (a b t : ℤ) : d a b (t-1) = d a b t - minus a b t := by
    dsimp [d,minus]
    split_ifs <;> omega
  have support (s : ℤ → ℤ → ℤ → ℤ)
      (h : ∀ a b t u, d a b t + (u-t)*s a b t ≤ d a b u) (t u : ℤ) :
      E t + (u-t)*(∑ i ∈ I, (w i : ℤ)*s (l i) (r i) t) ≤ E u := by
    change (∑ i ∈ I, (w i : ℤ)*d (l i) (r i) t) +
      (u-t)*(∑ i ∈ I, (w i : ℤ)*s (l i) (r i) t) ≤ ∑ i ∈ I, (w i : ℤ)*d (l i) (r i) u
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = (w i : ℤ)*(d (l i) (r i) t + (u-t)*s (l i) (r i) t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h (l i) (r i) t u) (Nat.cast_nonneg _)
  have eNext (t : ℤ) : E (t+1) = E t + P t := by
    change (∑ i ∈ I, (w i : ℤ)*d (l i) (r i) (t+1)) =
      (∑ i ∈ I, (w i : ℤ)*d (l i) (r i) t) + ∑ i ∈ I, (w i : ℤ)*plus (l i) (r i) t
    simp_rw [next,mul_add,Finset.sum_add_distrib]
  have ePrev (t : ℤ) : E (t-1) = E t - M t := by
    change (∑ i ∈ I, (w i : ℤ)*d (l i) (r i) (t-1)) =
      (∑ i ∈ I, (w i : ℤ)*d (l i) (r i) t) - ∑ i ∈ I, (w i : ℤ)*minus (l i) (r i) t
    simp_rw [prev,mul_sub,Finset.sum_sub_distrib]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hn : I.Nonempty
    · let A := (I.image l).min' (hn.image l)
      let Z := (I.image r).max' (hn.image r)
      have hA (i : ℕ) (hi : i ∈ I) : A ≤ l i := Finset.min'_le _ _ (Finset.mem_image_of_mem l hi)
      have hZ (i : ℕ) (hi : i ∈ I) : r i ≤ Z := Finset.le_max' _ _ (Finset.mem_image_of_mem r hi)
      have hAZ : A ≤ Z := by
        obtain ⟨i,hi⟩ := hn
        exact (hA i hi).trans ((hLR i hi).trans (hZ i hi))
      have hMinMem : A ∈ Finset.Icc A Z := Finset.mem_Icc.mpr ⟨le_rfl,hAZ⟩
      have hMaxMem : Z ∈ Finset.Icc A Z := Finset.mem_Icc.mpr ⟨hAZ,le_rfl⟩
      obtain ⟨t,_,hMin⟩ := Finset.exists_min_image (Finset.Icc A Z) E ⟨A,hMinMem⟩
      refine ⟨t, fun u => ?_⟩
      by_cases huA : u < A
      · refine (hMin A hMinMem).trans (Finset.sum_le_sum (fun i hi => ?_))
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h₁ := hA i hi
        have h₂ := hLR i hi
        omega
      · by_cases huZ : Z < u
        · refine (hMin Z hMaxMem).trans (Finset.sum_le_sum (fun i hi => ?_))
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have h₁ := hZ i hi
          have h₂ := hLR i hi
          omega
        · exact hMin u (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
      subst I
      exact ⟨0, fun u => by simp [E]⟩
  · intro t
    change (∀ u, E t ≤ E u) ↔ (C (fun x => x<t) ≤ W ∧ C (fun x => t<x) ≤ W)
    constructor
    · intro h
      have h₁ := h (t+1)
      have h₂ := h (t-1)
      rw [eNext,valueP] at h₁
      rw [ePrev,valueM] at h₂
      constructor <;> omega
    · rintro ⟨h₁,h₂⟩ u
      have hm : M t ≤ 0 := by rw [valueM]; omega
      have hp : 0 ≤ P t := by rw [valueP]; omega
      by_cases h : t ≤ u
      · have hs : E t + (u-t)*P t ≤ E u := support plus supportP t u
        have hn : 0 ≤ (u-t)*P t := mul_nonneg (by omega) hp
        linarith only [hs,hn]
      · have hs : E t + (u-t)*M t ≤ E u := support minus supportM t u
        have hn : 0 ≤ (u-t)*M t := mul_nonneg_of_nonpos_of_nonpos (by omega) hm
        linarith only [hs,hn]
  · intro a b c hab hbc
    by_cases hp : 0 ≤ P b
    · have hs : E b + (c-b)*P b ≤ E c := support plus supportP b c
      have hn : 0 ≤ (c-b)*P b := mul_nonneg (by omega) hp
      exact (show E b ≤ E c by linarith only [hs,hn]).trans (le_max_right _ _)
    · have hs : E b + (a-b)*P b ≤ E a := support plus supportP b a
      have hn : 0 ≤ (a-b)*P b := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact (show E b ≤ E a by linarith only [hs,hn]).trans (le_max_left _ _)
