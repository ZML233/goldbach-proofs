import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonCube : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∃ S : Finset (Fin 3 → Fin 7), S.card = 33 ∧ Indep 7 3 S) := by
  intro near Indep
  let w : Fin 33 → Fin 3 → Fin 7 := ![
    ![0,0,3], ![0,1,6], ![0,3,1], ![0,5,2], ![0,6,5],
    ![1,0,1], ![1,3,5], ![1,5,0], ![2,0,6], ![2,1,4],
    ![2,2,0], ![2,2,2], ![2,4,3], ![2,5,5], ![2,6,3],
    ![3,3,5], ![3,4,1], ![3,6,1], ![4,0,6], ![4,1,2],
    ![4,2,0], ![4,3,3], ![4,5,4], ![4,5,6], ![5,0,4],
    ![5,2,5], ![5,4,1], ![5,6,2], ![6,1,1], ![6,2,3],
    ![6,4,4], ![6,4,6], ![6,6,0]]
  have sep : ∀ i j : Fin 33, i ≠ j → ∃ a : Fin 3, ¬near 7 (w i a) (w j a) := by
    unfold near w
    decide +kernel
  have hi : Function.Injective w := by
    intro i j h
    by_contra hn
    obtain ⟨a, ha⟩ := sep i j hn
    exact ha (Or.inl (congrFun h a))
  refine ⟨Finset.univ.image w, by rw [Finset.card_image_of_injective _ hi]; simp, ?_⟩
  intro x hx y hy h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact sep i j (fun he => h (congrArg w he))
