import Mathlib

theorem Conjectures.Goldbach.Hpz33vExpose : (by
  classical
  exact
    ∀ (Q : Finset ℕ) (F : Finset (Finset ℕ)) (b : ℕ), (∀ P ∈ F, P ⊆ Q) →
      let ok := fun R : Finset (Finset ℕ) =>
        R ⊆ F ∧ ∀ D ⊆ Q, D.card ≤ b →
          (∃ P ∈ F, Disjoint P D) → ∃ P ∈ R, Disjoint P D
      ∃ R : Finset (Finset ℕ), ok R ∧
        (∀ S : Finset (Finset ℕ), ok S → R.card ≤ S.card) ∧
        ∃ w : Finset ℕ → Finset ℕ, ∀ P ∈ R, w P ⊆ Q ∧ (w P).card ≤ b ∧
          Disjoint P (w P) ∧ ∀ X ∈ R.erase P, (X ∩ w P).Nonempty) := by
  classical
  intro Q F b _ ok
  let V := F.powerset.filter ok
  have hm (S) (hs : ok S) : S ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hs⟩
  have hF : ok F := ⟨Finset.Subset.refl _, fun _ _ _ h => h⟩
  obtain ⟨R,hr,hmin⟩ := Finset.exists_min_image V Finset.card ⟨F,hm F hF⟩
  have ho : ok R := (Finset.mem_filter.mp hr).2
  refine ⟨R, ho, fun S h => hmin S (hm S h), ?_⟩
  have aux (P : Finset ℕ) (hp : P ∈ R) :
      ∃ D ⊆ Q, D.card ≤ b ∧ Disjoint P D ∧ ∀ X ∈ R.erase P, (X ∩ D).Nonempty := by
    have hn : ¬ ok (R.erase P) := by
      intro h
      exact (not_lt_of_ge (hmin _ (hm _ h))) (Finset.card_erase_lt_of_mem hp)
    have bad := mt (And.intro ((Finset.erase_subset P R).trans ho.1)) hn
    push Not at bad
    obtain ⟨D,hD,hc,hw,hno⟩ := bad
    obtain ⟨X,hX,hd⟩ := ho.2 D hD hc hw
    have eq : X = P := by
      by_contra h
      exact hno X (Finset.mem_erase.mpr ⟨h,hX⟩) hd
    refine ⟨D,hD,hc,eq ▸ hd,?_⟩
    intro Y hY
    by_contra h
    exact hno Y hY (Finset.disjoint_left.mpr fun z a b => h ⟨z,Finset.mem_inter.mpr ⟨a,b⟩⟩)
  choose! w hw using aux
  exact ⟨w,hw⟩
