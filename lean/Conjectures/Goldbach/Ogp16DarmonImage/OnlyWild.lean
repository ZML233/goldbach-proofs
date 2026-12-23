import Conjectures.Goldbach.Ogp16DarmonImage.Tame

namespace Large
open Matrix
open scoped MatrixGroups

theorem only_wild {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (H : Subgroup (GL (Fin 2) k))
    (irr : ∀ J : Subgroup H, J.index ≤ 12 → ∀ V : AddSubgroup (Fin 2 → k),
      (∀ g : H, g ∈ J → ∀ v ∈ V, g.val.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (cent : ∀ J : Subgroup H, J.index ≤ 12 → ∀ g : H,
      (∀ h : H, h ∈ J → Commute g h) → ∃ a : k, ∀ v : Fin 2 → k, g.val.val *ᵥ v = a • v) :
    p ∣ Nat.card H := by
  by_contra order
  obtain ⟨J, idx, alt⟩ := tame H order
  have line : ∃ v : Fin 2 → k, v ≠ 0 ∧
      ∀ g : H, g ∈ J → ∃ a : k, g.val.val *ᵥ v = a • v := by
    rcases alt with hv | comm
    · exact hv
    · refine ⟨1, one_ne_zero, fun g hg ↦ ?_⟩
      obtain ⟨a, ha⟩ := cent J idx g (comm g hg)
      exact ⟨a, ha _⟩
  obtain ⟨v, hv, stable⟩ := line
  let V := Submodule.span k ({v} : Set (Fin 2 → k))
  have inv : ∀ g : H, g ∈ J → ∀ u ∈ V.toAddSubgroup, g.val.val *ᵥ u ∈ V.toAddSubgroup := by
    intro g hg u hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (show u ∈ V from hu)
    obtain ⟨a, ha⟩ := stable g hg
    change g.val.val *ᵥ (b • v) ∈ V
    rw [mulVec_smul, ha, ← mul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  rcases irr J idx V.toAddSubgroup inv with bot | top
  · have h : v ∈ V.toAddSubgroup := Submodule.subset_span (Set.mem_singleton v)
    exact hv (AddSubgroup.mem_bot.mp (bot ▸ h))
  · have ht : V = ⊤ := by
      apply eq_top_iff.mpr
      intro u _
      change u ∈ V.toAddSubgroup
      rw [top]
      exact AddSubgroup.mem_top u
    have dim : Module.finrank k V = 1 := finrank_span_singleton hv
    rw [ht, finrank_top] at dim
    simp at dim

end Large
