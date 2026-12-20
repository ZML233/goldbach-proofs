import Mathlib
open Finset
theorem Conjectures.Goldbach.Hpw22sSeamChain : (by
  classical
  exact
    ∀ (B : Finset ℕ),
      let sig := fun (W : Finset (Finset ℕ)) (S : Finset ℕ) =>
        let U := (W.filter (fun A => A ∩ B ⊆ S)).image (fun A => A \ B)
        U.filter (fun A => ∀ D ∈ U, D ⊆ A → D = A)
      ∀ (F G : Finset (Finset ℕ)) (m : ℕ) (C : Fin m → Finset (Finset ℕ)),
        (∀ i, ∀ A ∈ C i, ∀ D ∈ C i, A ⊆ D ∨ D ⊆ A) →
        (∀ A ∈ F ∪ G, ∃ i, A ∩ B ∈ C i) →
        (B.powerset.image (fun S => (sig F S, sig G S))).card ≤
          ∏ i, ((C i).card + 1)) := by
  classical
  intro B sig F G m C chain cover
  let D := fun (S : Finset ℕ) i => (C i).filter fun A => A ⊆ S
  let f : Finset ℕ → ∀ i, Fin ((C i).card + 1) :=
    fun S i => ⟨(D S i).card,Nat.lt_succ_of_le (card_filter_le _ _)⟩
  have eq (S T : Finset ℕ) (h : f S = f T) (i : Fin m) : D S i = D T i := by
    have e : (D S i).card = (D T i).card := congrArg Fin.val (congrFun h i)
    by_cases sub : D S i ⊆ D T i
    · exact eq_of_subset_of_card_le sub e.ge
    obtain ⟨A,ha,no⟩ := not_subset.mp sub
    obtain ⟨a,b⟩ := mem_filter.mp ha
    refine (eq_of_subset_of_card_le (show D T i ⊆ D S i from ?_) e.le).symm
    intro W hw
    obtain ⟨c,d⟩ := mem_filter.mp hw
    rcases chain i A a W c with u|u
    · exact (no (mem_filter.mpr ⟨a,u.trans d⟩)).elim
    exact mem_filter.mpr ⟨c,u.trans b⟩
  have same (S T : Finset ℕ) (h : f S = f T) (W) (hw : W ⊆ F ∪ G) :
      sig W S = sig W T := by
    have a : W.filter (fun A => A ∩ B ⊆ S) = W.filter (fun A => A ∩ B ⊆ T) := by
      apply filter_congr
      intro A ha
      obtain ⟨i,hi⟩ := cover A (hw ha)
      have p : A ∩ B ∈ D S i ↔ A ∩ B ∈ D T i := by rw [eq S T h i]
      simpa [D,hi] using p
    unfold sig
    simp only [a]
  let Z := B.powerset.image (fun S => (sig F S, sig G S))
  have lift (z : ↥Z) : ∃ S, (sig F S,sig G S) = z.val := by
    obtain ⟨S,_,h⟩ := mem_image.mp z.property
    exact ⟨S,h⟩
  choose g hg using lift
  have inj : Function.Injective (fun z : ↥Z => f (g z)) := by
    intro v w hv
    apply Subtype.ext
    rw [← hg v,← hg w,same _ _ hv F subset_union_left,same _ _ hv G subset_union_right]
  have p := Fintype.card_le_of_injective _ inj
  simpa [Fintype.card_pi,Z] using p
