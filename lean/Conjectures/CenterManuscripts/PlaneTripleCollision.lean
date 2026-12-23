import Mathlib

theorem Conjectures.CenterManuscripts.PlaneTripleCollision : (by
  classical
  exact ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] (Fin 3 → K)), Function.Surjective f → ∀ W : Submodule K (V × V), (∀ p, (p ∈ W ↔ (∀ i, f p.1 i = f p.1 0) ∧ (∀ i, f p.2 i = f p.2 0))) → Module.finrank K W + 4 = 2 * Module.finrank K V) := by
  classical
  intro K V _ _ _ _ f hf W hw
  let g : V →ₗ[K] (K × K) :=
    { toFun := fun x => (f x 1 - f x 0, f x 2 - f x 0)
      map_add' := by intros; simp [add_sub_add_comm]
      map_smul' := by intros; simp [mul_sub] }
  have sur : Function.Surjective g := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := hf ![0,a,b]
    exact ⟨x,by simp [g,hx]⟩
  have zer (x : V) : g x = 0 ↔ ∀ i, f x i = f x 0 := by
    simp only [g,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,sub_eq_zero]
    exact ⟨fun h i => by fin_cases i;exact rfl;exact h.1;exact h.2,
      fun h => ⟨h 1,h 2⟩⟩
  let F := g.prodMap g
  have hs : Function.Surjective F := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    exact ⟨(x,y),rfl⟩
  have hker : LinearMap.ker F = W := by
    ext p
    rw [LinearMap.mem_ker,hw]
    change (g p.1,g p.2) = 0 ↔ _
    rw [Prod.mk_eq_zero,zer,zer]
  have eq := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,hker] at eq
  simp only [finrank_top,Module.finrank_prod,Module.finrank_self] at eq
  omega
