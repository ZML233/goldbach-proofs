import Mathlib

theorem Conjectures.Goldbach.Hpn18sDoubleCore : (by
  classical
  exact
    ∀ (V : Finset ℕ) (E : ℕ → ℕ → Prop) (w : ℕ → ℕ),
    (∀ x ∈ V, ∀ y ∈ V, E x y → E y x) →
    let wt := fun S : Finset ℕ => ∑ i ∈ S, w i
    let ok := fun L R : Finset ℕ => L ⊆ V ∧ R ⊆ V ∧ ∀ x ∈ L, ∀ y ∈ R, ¬ E x y

    ∀ L R, ok L R → (∀ A B, ok A B → wt A + wt B ≤ wt L + wt R) →
    let K := (L \ R) ∪ (R \ L)
    ∀ S, ok S S →
      let W := (L ∩ R) ∪ (S ∩ K)
      ok W W ∧ wt S ≤ wt W) := by
  classical
  intro V E w hSym wt ok L R hLR hOpt K S hS W
  let U := L ∪ R
  let G := L ∩ R
  have hUV : U ⊆ V := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => hLR.1 h) (fun h => hLR.2.1 h)
  have hGV : G ⊆ V := fun x hx => hLR.1 (Finset.mem_inter.mp hx).1
  have hS₀ (x y : ℕ) (hx : x ∈ U) (hy : y ∈ G) : ¬ E x y := by
    obtain ⟨hyL,hyR⟩ := Finset.mem_inter.mp hy
    rcases Finset.mem_union.mp hx with hxL | hxR
    · exact hLR.2.2 x hxL y hyR
    · exact fun h => hLR.2.2 y hyL x hxR (hSym x (hLR.2.1 hxR) y (hLR.1 hyL) h)
  have hS₁ (x y : ℕ) (hx : x ∈ G) (hy : y ∈ U) : ¬ E x y :=
    fun h => hS₀ y x hy hx (hSym x (hGV hx) y (hUV hy) h)
  have hExchange : ok (U ∪ S) (G ∩ S) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => hUV h) (fun h => hS.1 h)
    · exact fun x hx => hGV (Finset.mem_inter.mp hx).1
    · intro x hx y hy
      obtain ⟨hyG,hyS⟩ := Finset.mem_inter.mp hy
      exact (Finset.mem_union.mp hx).elim
        (fun h => hS₀ x y h hyG) (fun h => hS.2.2 x h y hyS)
  have hW : W = G ∪ (U ∩ S) := by
    ext x
    simp [W, G, U, K]
    tauto
  have hWI : G ∩ (U ∩ S) = G ∩ S := by
    ext x
    simp [G,U]
    tauto
  have hWU : W ⊆ U := by
    rw [hW]
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
    · exact (Finset.mem_inter.mp h).1
  have hWW : ok W W := by
    refine ⟨hWU.trans hUV,hWU.trans hUV,?_⟩
    intro x hx y hy
    have hxU := hWU hx
    have hyU := hWU hy
    rw [hW] at hx hy
    rcases Finset.mem_union.mp hx with hxG | hxUS
    · exact hS₁ x y hxG hyU
    · rcases Finset.mem_union.mp hy with hyG | hyUS
      · exact hS₀ x y hxU hyG
      · exact hS.2.2 x (Finset.mem_inter.mp hxUS).2 y (Finset.mem_inter.mp hyUS).2
  have weight (A B : Finset ℕ) : wt (A∪B) + wt (A∩B) = wt A + wt B :=
    Finset.sum_union_inter
  have h₀ := hOpt (U∪S) (G∩S) hExchange
  have h₁ : wt U + wt G = wt L + wt R := weight L R
  have h₂ := weight U S
  have h₃ : wt W + wt (G∩S) = wt G + wt (U∩S) := by
    rw [hW, ← hWI]
    exact weight G (U∩S)
  exact ⟨hWW, by omega⟩
