import Mathlib

theorem Conjectures.Goldbach.Hpw22sSeamKey : (by
  classical
  exact
    ∀ (B : Finset ℕ),
      let ok := fun (W : Finset (Finset ℕ)) (T : Finset ℕ) => ∀ A ∈ W, ¬ A ⊆ T
      let sig := fun (W : Finset (Finset ℕ)) (S : Finset ℕ) =>
        let U := (W.filter (fun A => A ∩ B ⊆ S)).image (fun A => A \ B)
        U.filter (fun A => ∀ D ∈ U, D ⊆ A → D = A)
      ∀ (L : Finset ℕ) (F : Finset (Finset ℕ)), Disjoint L B →
        (∀ A ∈ F, A ⊆ L ∪ B) →
        ∀ S ⊆ B, ∀ T ⊆ B,
          (sig F S = sig F T ↔ ∀ Y ⊆ L, (ok F (Y ∪ S) ↔ ok F (Y ∪ T)))) := by
  classical
  intro B ok sig L F hLB hF S hS T hT
  let U (P : Finset ℕ) := (F.filter (fun A => A∩B ⊆ P)).image (fun A => A \ B)
  have parts (A Y P : Finset ℕ) (hY : Y ⊆ L) (hP : P ⊆ B) :
      A ⊆ Y∪P ↔ A∩B ⊆ P ∧ A \ B ⊆ Y := by
    constructor
    · intro h
      constructor
      · intro x hx
        obtain ⟨hxA,hxB⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp (h hxA) with hxY | hxP
        · exact ((Finset.disjoint_left.mp hLB) (hY hxY) hxB).elim
        · exact hxP
      · intro x hx
        obtain ⟨hxA,hxB⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (h hxA) with hxY | hxP
        · exact hxY
        · exact (hxB (hP hxP)).elim
    · rintro ⟨hb,hy⟩ x hx
      by_cases h : x∈B
      · exact Finset.mem_union_right _ (hb (Finset.mem_inter.mpr ⟨hx,h⟩))
      · exact Finset.mem_union_left _ (hy (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have chooseMin (V Y : Finset ℕ) (G : Finset (Finset ℕ))
      (h : V ∈ G) (hVY : V ⊆ Y) :
      ∃ A ∈ G.filter (fun A => ∀ D ∈ G, D ⊆ A → D=A), A ⊆ Y := by
    let G' := G.filter (fun A => A ⊆ Y)
    have hn : G'.Nonempty := ⟨V,Finset.mem_filter.mpr ⟨h,hVY⟩⟩
    obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image G' Finset.card hn
    obtain ⟨hAG,hAY⟩ := Finset.mem_filter.mp hA
    refine ⟨A,Finset.mem_filter.mpr ⟨hAG,?_⟩,hAY⟩
    intro D hD hDA
    by_contra hne
    have hD' : D ∈ G' := Finset.mem_filter.mpr ⟨hD,hDA.trans hAY⟩
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hDA,hne⟩)
    exact (not_lt_of_ge (hmin D hD')) hlt
  have bad (P : Finset ℕ) (hP : P ⊆ B) (Y : Finset ℕ) (hY : Y ⊆ L) :
      (∃ A ∈ F, A ⊆ Y∪P) ↔ ∃ A ∈ sig F P, A ⊆ Y := by
    constructor
    · rintro ⟨A,hAF,hA⟩
      obtain ⟨hAB,hAY⟩ := (parts A Y P hY hP).mp hA
      have hU : A \ B ∈ U P := Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨hAF,hAB⟩,rfl⟩
      exact chooseMin (A \ B) Y (U P) hU hAY
    · rintro ⟨A,hAs,hAY⟩
      have hU : A ∈ U P := (Finset.mem_filter.mp hAs).1
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨hDF,hDB⟩ := Finset.mem_filter.mp hD
      exact ⟨D,hDF,(parts D Y P hY hP).mpr ⟨hDB,hAY⟩⟩
  have legal (P : Finset ℕ) (hP : P ⊆ B) (Y : Finset ℕ) (hY : Y ⊆ L) :
      ok F (Y∪P) ↔ ¬ ∃ A ∈ sig F P, A ⊆ Y := by
    constructor
    · intro h he
      obtain ⟨A,hAF,hA⟩ := (bad P hP Y hY).mpr he
      exact h A hAF hA
    · intro h A hAF hA
      exact h ((bad P hP Y hY).mp ⟨A,hAF,hA⟩)
  have inside (P A : Finset ℕ) (hA : A ∈ sig F P) : A ⊆ L := by
    have hU : A ∈ U P := (Finset.mem_filter.mp hA).1
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hU
    intro x hx
    obtain ⟨hxD,hxB⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hF D (Finset.mem_filter.mp hD).1 hxD) with h | h
    · exact h
    · exact (hxB h).elim
  constructor
  · intro h Y hY
    rw [legal S hS Y hY,legal T hT Y hY,h]
  · intro h
    have matchMin (P Q : Finset ℕ) (hP : P ⊆ B) (hQ : Q ⊆ B)
        (hPQ : ∀ Y ⊆ L, ok F (Y∪P) ↔ ok F (Y∪Q))
        (A : Finset ℕ) (hA : A ∈ sig F P) : ∃ D ∈ sig F Q, D ⊆ A := by
      by_contra hn
      have hAin := inside P A hA
      have hQok := (legal Q hQ A hAin).mpr hn
      have hPok := (hPQ A hAin).mpr hQok
      exact (legal P hP A hAin).mp hPok ⟨A,hA,fun _ h => h⟩
    have incl (P Q : Finset ℕ) (hP : P ⊆ B) (hQ : Q ⊆ B)
        (hPQ : ∀ Y ⊆ L, ok F (Y∪P) ↔ ok F (Y∪Q)) :
        sig F P ⊆ sig F Q := by
      intro A hA
      obtain ⟨D,hD,hDA⟩ := matchMin P Q hP hQ hPQ A hA
      obtain ⟨E,hE,hED⟩ := matchMin Q P hQ hP (fun Y hY => (hPQ Y hY).symm) D hD
      have hEU : E ∈ U P := (Finset.mem_filter.mp hE).1
      have hEq : E=A := (Finset.mem_filter.mp hA).2 E hEU (hED.trans hDA)
      have hAD : A ⊆ D := hEq ▸ hED
      have hDAeq : D=A := Finset.Subset.antisymm hDA hAD
      exact hDAeq ▸ hD
    exact Finset.Subset.antisymm (incl S T hS hT h) (incl T S hT hS (fun Y hY => (h Y hY).symm))
