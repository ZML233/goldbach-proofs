import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz41aPrice : (by
  classical
  exact
    ∀ (I : Finset ℕ) (l u : ℕ → ℕ) (w : ℕ → ℚ) (N : ℕ),
      (∀ i ∈ I, l i < u i ∧ u i ≤ N) →
      ∃ (S : Finset ℕ) (p : ℕ → ℚ), S ⊆ I ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i ≤ l j ∨ u j ≤ l i) ∧
        (∀ n < N, 0 ≤ p n) ∧
        (∀ i ∈ I, w i ≤ ∑ n ∈ Finset.Ico (l i) (u i), p n) ∧
        (∑ i ∈ S, w i) = ∑ n ∈ Finset.range N, p n) := by
  classical
  intro I l u w N h
  let ok := fun (t : ℕ) (S : Finset ℕ) =>
    (∀ i ∈ S, u i ≤ t) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i ≤ l j ∨ u j ≤ l i
  let F := fun t => I.powerset.filter (ok t)
  let W := fun S : Finset ℕ => ∑ i ∈ S, w i
  have hex (t : ℕ) : ∃ S ∈ F t, ∀ R ∈ F t, W R ≤ W S :=
    exists_max_image (F t) W ⟨∅, by simp [F,ok]⟩
  choose S hs hmax using hex
  have sub (t) : S t ⊆ I := mem_powerset.mp (mem_filter.mp (hs t)).1
  have prop (t) : ok t (S t) := (mem_filter.mp (hs t)).2
  let V := fun t => W (S t)
  have mono (t : ℕ) : V t ≤ V (t+1) := by
    apply hmax
    exact mem_filter.mpr ⟨mem_powerset.mpr (sub t),
      fun i hi => Nat.le_succ_of_le ((prop t).1 i hi),(prop t).2⟩
  have zero : V 0 = 0 := by
    have hem : S 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h₁ := (h i (sub 0 hi)).1
      have h₂ := (prop 0).1 i hi
      omega
    simp [V,W,hem]
  let p := fun t => V (t+1) - V t
  have tel (t) : ∑ n ∈ range t, p n = V t := by
    induction t with
    | zero => simp [zero]
    | succ t ih => rw [sum_range_succ,ih]; unfold p; ring
  refine ⟨S N,p,sub N,(prop N).2,fun n _ => sub_nonneg.mpr (mono n),?_,(tel N).symm⟩
  intro i hi
  have hlu := (h i hi).1
  have hn : i ∉ S (l i) := fun h' => hlu.not_ge ((prop (l i)).1 i h')
  have hgood : insert i (S (l i)) ∈ F (u i) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (sub _)),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hjs
      · exact le_rfl
      · exact ((prop _).1 j hjs).trans hlu.le
    · intro j hj k hk hne
      rcases mem_insert.mp hj with e | hj'
      · subst j
        exact Or.inr ((prop _).1 k ((mem_insert.mp hk).resolve_left (Ne.symm hne)))
      rcases mem_insert.mp hk with e | hk'
      · subst k
        exact Or.inl ((prop _).1 j hj')
      exact (prop _).2 j hj' k hk' hne
  have hm : (∑ j ∈ insert i (S (l i)), w j) ≤ V (u i) := hmax _ _ hgood
  rw [sum_insert hn] at hm
  rw [sum_Ico_eq_sub _ hlu.le,tel,tel]
  exact le_sub_iff_add_le.mpr hm
