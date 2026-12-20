import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz63sQuota : by
  classical
  exact
    ∀ (n k : ℕ) (w : Fin n → ℝ),
      k ≤ n → (∀ i, 0 ≤ w i) →
      let F := fun t : ℝ => (k : ℝ) * t + ∑ i, max 0 (w i - t)
      ∃ (S : Finset (Fin n)) (t : ℝ), S.card = k ∧ 0 ≤ t ∧
        (∑ i ∈ S, w i) = F t ∧
        ∀ (A : Finset (Fin n)) (r : ℝ), A.card ≤ k → 0 ≤ r →
          (∑ i ∈ A, w i) ≤ F r := by
  classical
  intro n k w hk hw
  let F := fun t : ℝ => (k : ℝ) * t + ∑ i, max 0 (w i - t)
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  have hk' : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨S0,hS0sub,hS0card⟩ := Finset.exists_subset_card_eq hk'
  have hP : P.Nonempty := ⟨S0,Finset.mem_powersetCard.mpr ⟨hS0sub,hS0card⟩⟩
  obtain ⟨S,hSP,hmax⟩ := Finset.exists_max_image P (fun S => ∑ i ∈ S, w i) hP
  have hSc : S.card = k := (Finset.mem_powersetCard.mp hSP).2
  have horder : ∀ i ∈ S, ∀ j ∉ S, w j ≤ w i := by
    intro i hi j hj
    let U := insert j (S.erase i)
    have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hUc : U.card = k := by
      dsimp only [U]
      rw [Finset.card_insert_of_notMem hj',Finset.card_erase_of_mem hi,hSc]
      have hkpos : 0 < k := hSc ▸ (Finset.card_pos.mpr ⟨i,hi⟩)
      omega
    have hUP : U ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUc⟩
    have hle := hmax U hUP
    have hSi : (∑ x ∈ S,w x) = w i + ∑ x ∈ S.erase i,w x := by
      nth_rw 1 [← Finset.insert_erase hi]
      rw [Finset.sum_insert (by simp)]
    have hUj : (∑ x ∈ U,w x) = w j + ∑ x ∈ S.erase i,w x := by
      dsimp only [U]
      rw [Finset.sum_insert hj']
    rw [hUj,hSi] at hle
    linarith
  have htExists : ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ S, t ≤ w i) ∧ (∀ i ∉ S, w i ≤ t) := by
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S w hs
      exact ⟨w i,hw i,hmin,fun j hj => horder i hi j hj⟩
    · have hSempty := Finset.not_nonempty_iff_eq_empty.mp hs
      refine ⟨∑ i,w i,Finset.sum_nonneg (fun i _ => hw i),?_,?_⟩
      · intro i hi
        simp [hSempty] at hi
      · intro i hi
        exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
  obtain ⟨t,ht,hinside,houtside⟩ := htExists
  refine ⟨S,t,hSc,ht,?_,?_⟩
  · have hsum : (∑ i ∈ S,max 0 (w i-t)) = ∑ i,max 0 (w i-t) := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i hi hnot
      exact max_eq_left (sub_nonpos.mpr (houtside i hnot))
    calc
      (∑ i ∈ S,w i) = ∑ i ∈ S,(t+max 0 (w i-t)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [max_eq_right (sub_nonneg.mpr (hinside i hi))]
        ring
      _ = F t := by
        rw [Finset.sum_add_distrib,hsum]
        simp [F,hSc]
  · intro A r hAc hr
    have hc : (A.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hAc
    have hsum : (∑ i ∈ A,max 0 (w i-r)) ≤ ∑ i,max 0 (w i-r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => le_max_left _ _)
    calc
      (∑ i ∈ A,w i) ≤ ∑ i ∈ A,(r+max 0 (w i-r)) := by
        apply Finset.sum_le_sum
        intro i hi
        linarith [le_max_right 0 (w i-r)]
      _ = (A.card : ℝ)*r + ∑ i ∈ A,max 0 (w i-r) := by simp [Finset.sum_add_distrib]
      _ ≤ F r := add_le_add (mul_le_mul_of_nonneg_right hc hr) hsum
