import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz60aAtoms : (by
  classical
  exact
    ∀ (n : ℕ) (D : Finset ℕ) (X : Fin n → Finset ℕ),
      (∀ i, X i ⊆ D) →
      let H := fun S : Finset ℕ => ((Finset.univ.filter (fun i => X i = S)).card : ℤ)
      let C := fun T : Finset ℕ => ((Finset.univ.filter (fun i => T ⊆ X i)).card : ℤ)
      ∀ S ∈ D.powerset, H S =
        ∑ T ∈ D.powerset.filter (fun T => S ⊆ T), (-1 : ℤ)^(T.card - S.card) * C T) := by
  classical
  intro n D X hX
  dsimp only
  intro S hS
  have hSD : S ⊆ D := Finset.mem_powerset.mp hS
  let H : Finset ℕ → ℤ := fun S => ((Finset.univ.filter (fun i => X i = S)).card : ℤ)
  let C : Finset ℕ → ℤ := fun T => ((Finset.univ.filter (fun i => T ⊆ X i)).card : ℤ)
  change H S = ∑ T ∈ D.powerset.filter (fun T => S ⊆ T), (-1 : ℤ)^(T.card - S.card) * C T
  have hHs : H S = ∑ i : Fin n, (if X i = S then (1:ℤ) else 0) := by
    simp only [H]
    rw [Finset.card_filter (fun i => X i = S) Finset.univ]
    push_cast
    rfl
  have hCs : ∀ T : Finset ℕ, C T = ∑ i : Fin n, (if T ⊆ X i then (1:ℤ) else 0) := by
    intro T
    simp only [C]
    rw [Finset.card_filter (fun i => T ⊆ X i) Finset.univ]
    push_cast
    rfl
  have step : ∀ i : Fin n, (if X i = S then (1:ℤ) else 0)
      = ∑ T ∈ D.powerset.filter (fun T => S ⊆ T),
          ((-1:ℤ)^(T.card - S.card) * (if T ⊆ X i then 1 else 0)) := by
    intro i
    by_cases hsub : S ⊆ X i
    · have hXD : X i ⊆ D := hX i
      have hsf : (∑ T ∈ D.powerset.filter (fun T => S ⊆ T),
            ((-1:ℤ)^(T.card - S.card) * (if T ⊆ X i then 1 else 0)))
          = ∑ T ∈ (D.powerset.filter (fun T => S ⊆ T)).filter (fun T => T ⊆ X i),
              (-1:ℤ)^(T.card - S.card) := by
        have hpt : ∀ T : Finset ℕ, ((-1:ℤ)^(T.card - S.card) * (if T ⊆ X i then 1 else 0))
            = (if T ⊆ X i then (-1:ℤ)^(T.card - S.card) else 0) := by
          intro T; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun T _ => hpt T)]
        rw [← Finset.sum_filter]
      have hset : (D.powerset.filter (fun T => S ⊆ T)).filter (fun T => T ⊆ X i)
          = ((X i \ S).powerset).image (fun U => S ∪ U) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨⟨hTD, hST⟩, hTX⟩
          refine ⟨T \ S, ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_sdiff] at hx
            exact Finset.mem_sdiff.mpr ⟨hTX hx.1, hx.2⟩
          · ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (hx | ⟨hx, _⟩)
              · exact hST hx
              · exact hx
            · intro hx
              by_cases hxS : x ∈ S
              · exact Or.inl hxS
              · exact Or.inr ⟨hx, hxS⟩
        · rintro ⟨U, hU, rfl⟩
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hSD h
            · exact hXD (Finset.mem_sdiff.mp (hU h)).1
          · intro x hx
            exact Finset.mem_union.mpr (Or.inl hx)
          · intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hsub h
            · exact (Finset.mem_sdiff.mp (hU h)).1
      have hinj : Set.InjOn (fun U : Finset ℕ => S ∪ U)
          ((X i \ S).powerset : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 heq
        have h1 : U1 ⊆ X i \ S := Finset.mem_powerset.mp hU1
        have h2 : U2 ⊆ X i \ S := Finset.mem_powerset.mp hU2
        have heq' : S ∪ U1 = S ∪ U2 := heq
        ext x
        constructor
        · intro hx
          have hxnotS : x ∉ S := (Finset.mem_sdiff.mp (h1 hx)).2
          have hx2 : x ∈ S ∪ U2 := heq' ▸ (Finset.mem_union.mpr (Or.inr hx))
          rcases Finset.mem_union.mp hx2 with h | h
          · exact absurd h hxnotS
          · exact h
        · intro hx
          have hxnotS : x ∉ S := (Finset.mem_sdiff.mp (h2 hx)).2
          have hx1 : x ∈ S ∪ U1 := heq'.symm ▸ (Finset.mem_union.mpr (Or.inr hx))
          rcases Finset.mem_union.mp hx1 with h | h
          · exact absurd h hxnotS
          · exact h
      have hcard : ∀ U ∈ (X i \ S).powerset, (S ∪ U).card - S.card = U.card := by
        intro U hU
        have hU' : U ⊆ X i \ S := Finset.mem_powerset.mp hU
        have hdisj : Disjoint S U := by
          rw [Finset.disjoint_left]
          intro x hxS hxU
          exact (Finset.mem_sdiff.mp (hU' hxU)).2 hxS
        rw [Finset.card_union_of_disjoint hdisj]
        omega
      rw [hsf, hset, Finset.sum_image hinj]
      rw [Finset.sum_congr rfl (fun U hU => by rw [hcard U hU])]
      rw [Finset.sum_powerset_neg_one_pow_card]
      have hiff : X i \ S = ∅ ↔ X i = S := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        constructor
        · intro h; exact Finset.Subset.antisymm h hsub
        · intro h; rw [h]
      by_cases h : X i = S
      · have h2 : X i \ S = ∅ := by rw [h, Finset.sdiff_self]
        simp [h, h2]
      · have h2 : ¬ (X i ⊆ S) := fun h' => h (Finset.Subset.antisymm h' hsub)
        simp [h, h2]
    · have hzsum : (∑ T ∈ D.powerset.filter (fun T => S ⊆ T),
            ((-1:ℤ)^(T.card - S.card) * (if T ⊆ X i then 1 else 0))) = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
        have hnot : ¬ (T ⊆ X i) := fun hTX => hsub (Finset.Subset.trans hST hTX)
        simp [hnot]
      rw [hzsum]
      have hne : X i ≠ S := fun h => hsub (h ▸ Finset.Subset.refl S)
      simp [hne]
  rw [hHs]
  rw [Finset.sum_congr rfl (fun i _ => step i)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [hCs T, Finset.mul_sum]
