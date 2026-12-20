import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open scoped BigOperators
theorem Conjectures.Goldbach.Hpo18sLossPrefix :
by
  classical
  exact
    ∀ (V : Finset ℕ) (w a : ℕ → ℕ) (b r : ℕ),
      let cost := fun S : Finset ℕ => ∑ i ∈ S, w i
      let score := fun S : Finset ℕ => ∑ i ∈ S, a i
      ∀ U ⊆ V, cost U ≤ b → r < score U →
      ∃ T ⊆ V, cost T ≤ cost U ∧ r < score T ∧ score T ≤ score U ∧
        ∀ i ∈ T, score (T.erase i) ≤ r ∧ score T ≤ r + a i ∧
          ∀ j ∈ V, a j = a i → (w j < w i ∨ (w j = w i ∧ j < i)) → j ∈ T
:= by
  classical
  intro V w a b r cost score U hUV hUb hUr
  let ok (T : Finset ℕ) := T ⊆ V ∧ cost T ≤ cost U ∧ r < score T
  have h₁ : ∃ n, ∃ T, ok T ∧ score T = n := ⟨score U,U,⟨hUV,le_rfl,hUr⟩,rfl⟩
  obtain ⟨S,hS,hs⟩ := Nat.find_spec h₁
  have h₂ : ∃ m, ∃ T, ok T ∧ score T = Nat.find h₁ ∧ cost T = m := ⟨cost S,S,hS,hs,rfl⟩
  obtain ⟨Q,hQ,hqs,hqc⟩ := Nat.find_spec h₂
  let idx (T : Finset ℕ) := ∑ i ∈ T, (i+1)
  have h₃ : ∃ m, ∃ T, ok T ∧ score T = Nat.find h₁ ∧ cost T = Nat.find h₂ ∧ idx T = m :=
    ⟨idx Q,Q,hQ,hqs,hqc,rfl⟩
  obtain ⟨T,hT,hts,htc,hti⟩ := Nat.find_spec h₃
  refine ⟨T,hT.1,hT.2.1,hT.2.2,hts ▸ Nat.find_min' h₁ ⟨U,⟨hUV,le_rfl,hUr⟩,rfl⟩,?_⟩
  intro i hi
  have hes : score (T.erase i) + a i = score T := Finset.sum_erase_add _ _ hi
  have hec : cost (T.erase i) + w i = cost T := Finset.sum_erase_add _ _ hi
  have hei : idx (T.erase i) + (i+1) = idx T := Finset.sum_erase_add _ _ hi
  have hEV : T.erase i ⊆ V := (Finset.erase_subset _ _).trans hT.1
  have hEr : score (T.erase i) ≤ r := by
    by_contra! hv
    have he : ok (T.erase i) := ⟨hEV,by have := hT.2.1; omega,hv⟩
    have hsm := Nat.find_min' h₁ ⟨T.erase i,he,rfl⟩
    have hse : score (T.erase i) = Nat.find h₁ := by omega
    have hcm := Nat.find_min' h₂ ⟨T.erase i,he,hse,rfl⟩
    have hce : cost (T.erase i) = Nat.find h₂ := by omega
    have him := Nat.find_min' h₃ ⟨T.erase i,he,hse,hce,rfl⟩
    omega
  refine ⟨hEr,by omega,?_⟩
  intro j hj hja hjw
  by_contra hnot
  have hje : j ∉ T.erase i := fun h => hnot (Finset.mem_of_mem_erase h)
  let B := insert j (T.erase i)
  have hbs : score B = score T := by
    change ∑ k ∈ insert j (T.erase i), a k = score T
    rw [Finset.sum_insert hje]
    change a j + score (T.erase i) = score T
    omega
  have hbc : cost B = w j + cost (T.erase i) := Finset.sum_insert hje
  have hbi : idx B = j+1+idx (T.erase i) := Finset.sum_insert hje
  have hcost : cost B ≤ cost T := by rcases hjw with h|⟨h,_⟩ <;> omega
  have hb : ok B := ⟨Finset.insert_subset hj hEV,hcost.trans hT.2.1,by rw [hbs]; exact hT.2.2⟩
  have hsb : score B = Nat.find h₁ := hbs.trans hts
  have hcm := Nat.find_min' h₂ ⟨B,hb,hsb,rfl⟩
  have hcb : cost B = Nat.find h₂ := by omega
  have him := Nat.find_min' h₃ ⟨B,hb,hsb,hcb,rfl⟩
  rcases hjw with h|⟨h,h'⟩ <;> omega
