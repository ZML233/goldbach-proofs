import Mathlib

theorem Conjectures.CenterManuscripts.CosetSurvives : (
by
  classical
  exact ∀ (G : Type) [AddCommGroup G] (m : ℕ) (r : G) (B : Set G), (Set.range (fun x : G => m • x)).Infinite → B.Finite → {p : G | (∃ x, p = r + m • x) ∧ p ∉ B}.Infinite) := by
  classical
  intro G _ m r B hinf hB
  let S : Set G := Set.range (fun x : G => m • x)
  have hS : S.Infinite := hinf
  have hc : (fun p : G => r + p) '' S = {p : G | ∃ x, p = r + m • x} := by
    ext p; constructor
    · rintro ⟨q, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨m • x, ⟨x, rfl⟩, rfl⟩
  have hinj : Function.Injective (fun p : G => r + p) := fun a b h => by
    have := congrArg (fun z : G => z - r) h
    simpa using this
  have hci : ({p : G | ∃ x, p = r + m • x}).Infinite := by
    rw [← hc]
    exact hS.image hinj.injOn
  have hd : ({p : G | ∃ x, p = r + m • x} \ B).Infinite := hci.diff hB
  convert hd using 1
  ext p; simp [Set.mem_diff, and_comm]
