import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonSquare : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∃ S : Finset (Fin 2 → Fin 7), S.card = 10 ∧ Indep 7 2 S) := by
  intro near Indep
  let w : Fin 10 → Fin 2 → Fin 7 := ![
    ![0,0], ![0,2], ![1,4], ![2,0], ![2,2],
    ![3,4], ![4,1], ![4,6], ![5,3], ![6,5]]
  have sep : ∀ i j : Fin 10, i ≠ j → ∃ a : Fin 2, ¬near 7 (w i a) (w j a) := by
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
