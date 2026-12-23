import Mathlib

theorem Conjectures.ZeroErrorCodes.TernaryFour : (by
  classical
  exact
    let dist : (n q : ℕ) → (Fin n → Fin q) → (Fin n → Fin q) → ℕ :=
      fun n q x y => (Finset.univ.filter (fun i => x i ≠ y i)).card
    let Covers : (n q : ℕ) → Finset (Fin n → Fin q) → Prop :=
      fun n q C => ∀ x : Fin n → Fin q, ∃ c ∈ C, dist n q x c ≤ 1
    ∃ C : Finset (Fin 4 → Fin 3), C.card = 9 ∧ Covers 4 3 C) := by
  intro dist Covers
  let C : Finset (Fin 4 → Fin 3) := {![0,0,0,0], ![0,1,1,2], ![0,2,2,1], ![1,0,1,1], ![1,1,2,0], ![1,2,0,2], ![2,0,2,2], ![2,1,0,1], ![2,2,1,0]}
  refine ⟨C, ?_, ?_⟩
  · unfold C
    decide +kernel
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  have hall : ∀ a b c d : Fin 3, ∃ y ∈ C, dist 4 3 ![a,b,c,d] y ≤ 1 := by
    unfold dist C
    decide +kernel
  rw [hx]
  exact hall _ _ _ _
