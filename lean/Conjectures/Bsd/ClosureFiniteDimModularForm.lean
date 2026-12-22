import Mathlib

open scoped MatrixGroups UpperHalfPlane

theorem Conjectures.Bsd.ClosureFiniteDimModularForm : (
by classical exact ∀ (Γ : Subgroup (GL (Fin 2) ℝ)) [Subgroup.HasDetOne Γ] (k : ℤ) [Subgroup.IsArithmetic Γ], FiniteDimensional ℂ (ModularForm Γ k)
) := by
  intro Γ _ k _
  classical
  let ev : ℍ → (ModularForm 𝒮ℒ (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)) →ₗ[ℂ] ℂ) := fun z =>
    { toFun := fun f => f z
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  let Ker : Finset ℍ → Submodule ℂ (ModularForm 𝒮ℒ (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))) :=
    fun s => ⨅ z ∈ s, LinearMap.ker (ev z)
  have hmem : ∀ s f, f ∈ Ker s ↔ ∀ z ∈ s, f z = 0 := by
    intro s f
    simp [Ker, Submodule.mem_iInf, LinearMap.mem_ker, ev]
  have hne : ∃ d, ∃ s : Finset ℍ, Module.finrank ℂ (Ker s) = d := ⟨_, ∅, rfl⟩
  obtain ⟨s0, hs0⟩ := Nat.find_spec hne
  have hmin : ∀ s, Nat.find hne ≤ Module.finrank ℂ (Ker s) := fun s => Nat.find_min' hne ⟨s, rfl⟩
  have hK : ∀ f : ModularForm 𝒮ℒ (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)),
      (∀ z ∈ s0, f z = 0) → f = 0 := by
    intro f hf
    ext z
    have hle : Ker (insert z s0) ≤ Ker s0 := by
      intro g hg
      rw [hmem] at hg ⊢
      exact fun w hw => hg w (Finset.mem_insert_of_mem hw)
    have heq : Ker (insert z s0) = Ker s0 :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hs0]; exact hmin _)
    have : f ∈ Ker (insert z s0) := by rw [heq, hmem]; exact hf
    rw [hmem] at this
    simpa using this z (Finset.mem_insert_self z s0)
  let evΓ : ModularForm Γ k →ₗ[ℂ] (s0 → ℂ) :=
    { toFun := fun f z => f z
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
  refine FiniteDimensional.of_injective evΓ ((injective_iff_map_eq_zero evΓ).2 ?_)
  intro f hf
  have h1 : ∀ z ∈ s0, f z = 0 := fun z hz => congr_fun hf ⟨z, hz⟩
  have h2 : ∀ z ∈ s0, ModularForm.norm 𝒮ℒ f z = 0 := by
    intro z hz
    simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simp [h1 z hz]⟩
  have h3 := hK (ModularForm.norm 𝒮ℒ f) h2
  rw [ModularForm.norm_eq_zero_iff] at h3
  ext z
  exact congr_fun h3 z
