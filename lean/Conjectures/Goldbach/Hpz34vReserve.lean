import Mathlib

theorem Conjectures.Goldbach.Hpz34vReserve : (by
  classical
  exact
    ∀ (M Q Y Z : Finset ℕ) (A : ℕ → Finset ℕ),
      Y ⊆ Q → (∀ i ∈ M, Disjoint (A i) Q) →
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i ∈ M, ((Y ∪ Z) ∩ A i).Nonempty) →
      (Z \ M.biUnion A).card + M.card ≤ Z.card) := by
  classical
  intro M Q Y Z A hYQ hAQ hdis hnon
  have hSnonempty (i : ℕ) (hi : i ∈ M) : (Z ∩ A i).Nonempty := by
    have h := hnon i hi
    rcases h with ⟨x, hx⟩
    have hxiA : x ∈ A i := (Finset.mem_inter.mp hx).2
    have hxYZ : x ∈ Y ∪ Z := (Finset.mem_inter.mp hx).1
    rw [Finset.mem_union] at hxYZ
    rcases hxYZ with hxY | hxZ
    · have hxQ : x ∈ Q := hYQ hxY
      exact False.elim ((Finset.disjoint_left.mp (hAQ i hi)) hxiA hxQ)
    · exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, hxiA⟩⟩
  have hpw : (↑M : Set ℕ).PairwiseDisjoint (fun i => Z ∩ A i) := by
    intro i hi j hj hij
    change Disjoint (Z ∩ A i) (Z ∩ A j)
    rw [Finset.disjoint_left]
    intro x hxSi hxSj
    have hxiA : x ∈ A i := (Finset.mem_inter.mp hxSi).2
    have hxjA : x ∈ A j := (Finset.mem_inter.mp hxSj).2
    exact (Finset.disjoint_left.mp (hdis i hi j hj hij)) hxiA hxjA
  have hcard_bi : (M.biUnion (fun i => Z ∩ A i)).card = ∑ i ∈ M, (Z ∩ A i).card :=
    Finset.card_biUnion hpw
  have hEq : M.biUnion (fun i => Z ∩ A i) = Z ∩ M.biUnion A := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro h
      rcases h with ⟨i, hi, hxZ, hxA⟩
      exact ⟨hxZ, ⟨i, hi, hxA⟩⟩
    · intro h
      rcases h with ⟨hxZ, i, hi, hxA⟩
      exact ⟨i, hi, hxZ, hxA⟩
  have hones : (∑ i ∈ M, (1 : ℕ)) = M.card := by simp
  have hsum_ge : M.card ≤ ∑ i ∈ M, (Z ∩ A i).card := by
    rw [← hones]
    apply Finset.sum_le_sum
    intro i hi
    have hpos : 0 < (Z ∩ A i).card := Finset.card_pos.mpr (hSnonempty i hi)
    omega
  have hbi_ge : M.card ≤ (Z ∩ M.biUnion A).card := by
    rw [← hEq, hcard_bi]
    exact hsum_ge
  have hdecomp : (Z \ M.biUnion A).card + (Z ∩ M.biUnion A).card = Z.card := by
    have hsub : Z ∩ M.biUnion A ⊆ Z := Finset.inter_subset_left
    have h := Finset.card_sdiff_add_card_eq_card hsub
    have hset : Z \ (Z ∩ M.biUnion A) = Z \ M.biUnion A := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · intro h
        exact ⟨h.1, fun hxB => h.2 ⟨h.1, hxB⟩⟩
      · intro h
        exact ⟨h.1, fun hz => h.2 hz.2⟩
    rwa [hset] at h
  omega
