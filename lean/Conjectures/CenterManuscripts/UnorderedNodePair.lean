import Mathlib

theorem Conjectures.CenterManuscripts.UnorderedNodePair : (by
  classical
  exact ∀ (Γ X Y : Type) [Group Γ] [MulAction Γ X] [MulAction Γ Y] (p : X → Y) (y : Y), (∀ g : Γ, ∀ x, p (g • x) = g • p x) → (∀ g : Γ, g • y = y) → ∀ g : Γ, Set.image (fun x => g • x) {x | p x = y} = {x | p x = y}) := by
  intro Γ X Y _ _ _ p y hp hy g
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change p w = y at hw
    change p (g • w) = y
    calc p (g • w) = g • p w := hp g w
      _ = g • y := by rw [hw]
      _ = y := hy g
  · intro hz
    change p z = y at hz
    refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
    change p (g⁻¹ • z) = y
    calc p (g⁻¹ • z) = g⁻¹ • p z := hp g⁻¹ z
      _ = g⁻¹ • y := by rw [hz]
      _ = y := hy g⁻¹
