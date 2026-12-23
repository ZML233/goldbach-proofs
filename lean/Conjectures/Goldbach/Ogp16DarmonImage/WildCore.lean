import Conjectures.Goldbach.Ogp16DarmonImage.WildProjective
import Conjectures.Goldbach.Ogp16DarmonImage.WildGenerate
import Conjectures.Goldbach.Ogp16DarmonImage.WildNormal
import Conjectures.Goldbach.Ogp16DarmonImage.SubfieldExclusion

noncomputable section
namespace Large
open Matrix Wild
open scoped MatrixGroups Classical

/-- The wild case over arbitrary finite fields. A projective orbit of wild
points is a subline, and its field of definition controls the image. -/
theorem wild_core {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    {k : Type} [Field k] [Finite k] [CharP k p] (H : Subgroup (GL (Fin 2) k))
    (pd : p ∣ Nat.card H)
    (moves : ∀ v : Fin 2 → k, v ≠ 0 → ∃ g ∈ H, ¬∃ t : k, t • v = g.val *ᵥ v) :
    GeneralLinearGroup.det.ker ≤ H ∨
      ∃ F : Subfield k, F ≠ ⊤ ∧ ∃ C : GL (Fin 2) k,
        ∀ g ∈ H, ∃ t : k, t ≠ 0 ∧ ∀ i j, t * (C * g * C⁻¹).val i j ∈ F := by
  obtain ⟨C, h1, y, hy, hy0⟩ := Wild.normalize H pd moves
  let G := H.map (MulAut.conj C).toMonoidHom
  let Γ := G.map (action (AlgebraicClosure k))
  have hf : Finite Γ := by
    apply Finite.of_surjective
      (fun g : G => (⟨action (AlgebraicClosure k) g.val, g.val, g.property, rfl⟩ : Γ))
    rintro ⟨_,g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  have zero : 0 ∈ chartSet Γ := by
    refine ⟨⟨action (AlgebraicClosure k) y, y, hy, rfl⟩, ?_⟩
    have eq := act_chart (AlgebraicClosure k) y none
    rw [hy0] at eq
    change action (AlgebraicClosure k) y none = some 0
    simpa using eq
  have one : 1 ∈ U Γ := by
    refine ⟨shift 1,h1,?_⟩
    rw [act_shift, map_one]
    rfl
  obtain ⟨F,hF,hc⟩ := chart_field Γ hp (balanced_action G) (atInfinity_image G) zero one
  rcases field_branch (AlgebraicClosure k) G F (hc.trans hF.symm) hF with hu | hs
  · have full : GeneralLinearGroup.det.ker ≤ G := generate (fun t => lift_shift (hu t)) hy hy0
    left
    intro g hg
    have hc' : MulAut.conj C g ∈ GeneralLinearGroup.det.ker := by
      rw [MonoidHom.mem_ker, MulAut.conj_apply, map_mul, map_mul, map_inv,
        MonoidHom.mem_ker.mp hg, mul_one, mul_inv_cancel]
    obtain ⟨z,hz,he⟩ := full hc'
    exact (MulAut.conj C).injective he ▸ hz
  · obtain ⟨L,hL,hsub⟩ := hs
    exact Or.inr ⟨L,hL,C,fun g hg => hsub _ ⟨g,hg,rfl⟩⟩

/-- Exclude both invariant lines and proper subfield subgroups. -/
theorem wild {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (hp : 5 < p) (H : Subgroup (GL (Fin 2) k)) (order : p ∣ Nat.card H)
    (det : ∀ g : H, ∃ a : ZMod p, g.val.val.det = algebraMap (ZMod p) k a)
    (irr : ∀ J : Subgroup H, J.index ≤ 12 → ∀ V : AddSubgroup (Fin 2 → k),
      (∀ g : H, g ∈ J → ∀ v ∈ V, g.val.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    Matrix.GeneralLinearGroup.det.ker ≤ H := by
  apply (wild_core hp H order ?_).resolve_right (exclude_subfield H det irr)
  intro v hv
  by_contra h
  let V := Submodule.span k ({v} : Set (Fin 2 → k))
  have stable : ∀ g : H, g ∈ (⊤ : Subgroup H) → ∀ u ∈ V.toAddSubgroup,
      g.val.val *ᵥ u ∈ V.toAddSubgroup := by
    intro g _ u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show u ∈ V from hu)
    have line : ∃ t : k, t • v = g.val.val *ᵥ v := Classical.byContradiction fun no =>
      h ⟨g.val, g.property, no⟩
    obtain ⟨t,ht⟩ := line
    change g.val.val *ᵥ (a • v) ∈ V
    rw [mulVec_smul, ← ht, ← mul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rcases irr ⊤ (by simp) V.toAddSubgroup stable with bot | top
  · have mem : v ∈ V.toAddSubgroup := Submodule.subset_span (Set.mem_singleton v)
    exact hv (AddSubgroup.mem_bot.mp (bot ▸ mem))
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
end
