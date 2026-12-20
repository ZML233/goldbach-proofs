import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz70aWindows : (by
  classical
  exact
    ∀ (n p r : ℕ) (A B : Option (Fin n) → Finset ℕ) (l h : Fin n → ℤ),
      (∀ i, l i ≤ h i) →
      let z := (p : ℤ) - r
      let ok := fun (C F : Option (Fin n) → Finset ℕ) (k : ℕ) =>
        (F none).card = k ∧ (∀ i, F i ⊆ C i) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))
      let cap := fun (C : Option (Fin n) → Finset ℕ) (k : ℕ) (u : Fin n → ℕ) =>
        ∀ S : Finset (Option (Fin n)), (∑ i ∈ S, i.elim k u) ≤ (S.biUnion C).card
      ((∃ F G, ok A F p ∧ ok B G r ∧ ∀ i,
        z - (F (some i)).card + (G (some i)).card ∈ Set.Icc (l i) (h i)) ↔
        cap A p (fun i => (z - h i).toNat) ∧ cap B r (fun i => (l i - z).toNat))) := by
  classical
  have hall (ι α : Type) [Fintype ι] [DecidableEq α] (A : ι → Finset α) (d : ι → ℕ)
      (cap : ∀ S : Finset ι, (∑ i ∈ S, d i) ≤ (S.biUnion A).card) :
      ∃ F : ι → Finset α, (∀ i, F i ⊆ A i ∧ (F i).card = d i) ∧
        ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    let B := fun x : Σ i, Fin (d i) => A x.1
    have h (S : Finset (Σ i, Fin (d i))) : S.card ≤ (S.biUnion B).card := by
      let T := S.image Sigma.fst
      have eq : T.biUnion A = S.biUnion B := by
        ext x
        simp [T,B]
      rw [← eq]
      apply le_trans _ (cap T)
      have sub : S ⊆ T.sigma (fun i => Finset.univ : ∀ i, Finset (Fin (d i))) :=
        fun x hx => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
      simpa [Finset.card_sigma] using Finset.card_le_card sub
    obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp h
    refine ⟨fun i => Finset.univ.image (fun j : Fin (d i) => f ⟨i,j⟩),?_,?_⟩
    · intro i
      constructor
      · intro x hx
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
        exact mem ⟨i,j⟩
      · rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin (d i) => f ⟨i,j⟩)
          from fun _ _ e => by simpa using inj e),Finset.card_univ,Fintype.card_fin]
    · intro i j ne
      apply Finset.disjoint_left.mpr
      intro x hi hj
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨s,_,e⟩ := Finset.mem_image.mp hj
      exact ne (congrArg Sigma.fst (inj e)).symm
  intro n p r A B l h lh z ok cap
  constructor
  · rintro ⟨F,G,f,g,e⟩
    have bound (C D : Option (Fin n) → Finset ℕ) (k) (u : Fin n → ℕ) (d : ok C D k)
        (le : ∀ i, u i ≤ (D (some i)).card) : cap C k u := by
      intro S
      have eq : (S.biUnion D).card = ∑ i ∈ S, (D i).card :=
        Finset.card_biUnion (fun i _ j _ ne => d.2.2 i j ne)
      have sub : S.biUnion D ⊆ S.biUnion C := by
        intro x hx
        obtain ⟨i,hi,m⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨i,hi,d.2.1 i m⟩
      apply le_trans _ (Finset.card_le_card sub)
      rw [eq]
      apply Finset.sum_le_sum
      rintro (_|i) _
      · exact d.1.ge
      · exact le i
    exact ⟨bound _ _ _ _ f (fun i => by have t := (e i).2;omega),
      bound _ _ _ _ g (fun i => by have t := (e i).1;omega)⟩
  · rintro ⟨f,g⟩
    obtain ⟨F,u,v⟩ := hall _ _ A (fun i => i.elim p (fun j => (z-h j).toNat)) f
    obtain ⟨G,s,t⟩ := hall _ _ B (fun i => i.elim r (fun j => (l j-z).toNat)) g
    refine ⟨F,G,⟨(u none).2,fun i => (u i).1,v⟩,⟨(s none).2,fun i => (s i).1,t⟩,?_⟩
    intro i
    rw [(u (some i)).2,(s (some i)).2]
    simp only [Option.elim,Set.mem_Icc]
    have := lh i
    omega
