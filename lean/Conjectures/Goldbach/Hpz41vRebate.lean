import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz41vRebate : (by
  classical
  exact
    ∀ (H I : Finset ℕ) (b u y P : ℕ → ℕ) (w : ℕ → ℚ),
      (∀ h ∈ H, 0 ≤ w h) → (∀ i ∈ I, P i ∈ I ∧ P i ≤ i) →
      let A := fun d t : ℕ => H.filter (fun h => d ∣ h ∧ t < y h)
      let W := fun S : Finset ℕ => ∑ h ∈ S, w h
      W (I.biUnion (fun i => A (b i) (u i))) +
        (∑ i ∈ I.filter (fun i => P i ≠ i),
          W (A (Nat.lcm (b i) (b (P i))) (max (u i) (u (P i))))) ≤
        ∑ i ∈ I, W (A (b i) (u i))) := by
  classical
  intro H I b u y P w hw hp A W
  let B := fun i => A (b i) (u i)
  let J := I.filter fun i => P i ≠ i
  let C := fun i => A (Nat.lcm (b i) (b (P i))) (max (u i) (u (P i)))
  have split (i) : C i = B i ∩ B (P i) := by
    ext h
    simp only [C,B,A,mem_filter,mem_inter,Nat.lcm_dvd_iff,max_lt_iff]
    tauto
  have expand (T : Finset ℕ) (F : ℕ → Finset ℕ) (hs : ∀ i, F i ⊆ H) :
      (∑ i ∈ T, W (F i)) = ∑ h ∈ H, ∑ i ∈ T, if h ∈ F i then w h else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    have he : (H.filter fun h => h ∈ F i) = F i := by
      ext h
      exact mem_filter.trans ⟨fun hm => hm.2,fun hm => ⟨hs i hm,hm⟩⟩
    rw [he]
  have hu : I.biUnion B ⊆ H := by
    intro h hh
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
    exact (mem_filter.mp hi).1
  have he : W (I.biUnion B) = ∑ h ∈ H, if h ∈ I.biUnion B then w h else 0 := by
    rw [← sum_filter]
    have hx : (H.filter fun h => h ∈ I.biUnion B) = I.biUnion B := by
      ext h
      exact mem_filter.trans ⟨fun hm => hm.2,fun hm => ⟨hu hm,hm⟩⟩
    rw [hx]
  change W (I.biUnion B) + (∑ i ∈ J, W (C i)) ≤ ∑ i ∈ I, W (B i)
  rw [he, expand J C (fun _ => filter_subset _ _), expand I B (fun _ => filter_subset _ _),
    ← sum_add_distrib]
  refine sum_le_sum fun h hh => ?_
  rw [← sum_filter,← sum_filter]
  let L := I.filter fun i => h ∈ B i
  let K := J.filter fun i => h ∈ C i
  have hkl : K ⊆ L := by
    intro i hi
    obtain ⟨hj,hc⟩ := mem_filter.mp hi
    rw [split] at hc
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_inter.mp hc).1⟩
  split_ifs with hm
  · obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hm
    have hl : L.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hb⟩⟩
    let m := L.min' hl
    have hml : m ∈ L := min'_mem _ _
    have hmk : m ∉ K := by
      intro hk
      obtain ⟨hj,hc⟩ := mem_filter.mp hk
      obtain ⟨hi',hne⟩ := mem_filter.mp hj
      rw [split] at hc
      have hpm : P m ∈ L := mem_filter.mpr ⟨(hp m hi').1,(mem_inter.mp hc).2⟩
      exact hne (le_antisymm (hp m hi').2 (min'_le L _ hpm))
    have hb' : insert m K ⊆ L := insert_subset hml hkl
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun _ => w h) hb' (fun _ _ _ => hw h hh)
    rw [sum_insert hmk] at hle
    exact hle
  · rw [zero_add]
    exact sum_le_sum_of_subset_of_nonneg hkl (fun _ _ _ => hw h hh)
