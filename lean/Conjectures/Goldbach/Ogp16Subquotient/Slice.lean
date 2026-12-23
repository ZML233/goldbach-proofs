import Conjectures.Goldbach.Ogp16Subquotient.SliceDescent

/- Adapted from New.Period.Main in lsernau/abc-lean, 6b1a33c.
   SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Anthropic, PBC
   The strictness conclusion uses the full stabilizer of the new point. -/
noncomputable section
namespace HermitianDatum
open Matrix Module Filter
open scoped Pointwise
variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y x : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}

theorem act_stab (γ : D.aut) {a} (ha : a ∈ D.stabilizer x) :
    γ • a ∈ D.stabilizer (γ • x) := by
  rw [mem_stabilizer_iff] at ha ⊢
  change ⁅γ.1.1.map (Int.cast : ℤ → ℝ) *ᵥ x,
    (Rat.cast : ℚ → ℝ) ∘ (γ.1.1.map (Int.cast : ℤ → ℚ) *ᵥ a)⁆ = 0
  rw [ratCast_comp_mulVec, map_intCast_map_ratCast,
    ← (isEndomorphism_of_mem_aut γ.2 ℝ).mulVec_lie, ha, mulVec_zero]

theorem act_central (γ : D.aut) (le : U ≤ (D.stabilizer x).centralizer) :
    γ • U ≤ (D.stabilizer (γ • x)).centralizer := by
  rintro _ ⟨a, ha, rfl⟩
  refine Submodule.mem_centralizer_iff'.mpr fun b hb ↦ ?_
  obtain ⟨b,rfl⟩ := MulAction.surjective γ b
  have h := act_stab γ⁻¹ hb
  rw [inv_smul_smul, inv_smul_smul] at h
  have zero := Submodule.mem_centralizer_iff'.mp (le ha) b h
  exact ((isEndomorphism_of_mem_aut γ.2 ℚ).mulVec_lie a b).symm.trans
    (by rw [zero, mulVec_zero])

theorem strict_of_cartan {H : Submodule ℚ (Fin n → ℚ)}
    (hx : x ∈ D.slice U y) (hy : y ∈ D.domain)
    (torus : D.IsTorusAt H x) (cartan : D.IsCartanIn U H)
    {z} (hz : z ∈ D.slice U y) (ne : z ≠ y) : ¬ U ≤ (D.stabilizer x).centralizer := by
  intro le
  have all : U ≤ H := by
    refine le_trans (b := U ⊓ H.centralizer) (le_inf le_rfl ?_) cartan.inf_centralizer.le
    intro a ha
    exact Submodule.mem_centralizer_iff'.2 fun b hb ↦
      Submodule.mem_centralizer_iff'.1 (le ha) b (torus.le_stabilizer hb)
  have fixes := all.trans torus.le_stabilizer
  have he : y = x := eq_of_mem_slice_of_le_stabilizer hx.1 fixes
    ⟨hy, by simpa using U.realSpan.neg_mem hx.2⟩
  subst x
  exact ne (eq_of_mem_slice_of_le_stabilizer hy fixes hz)

set_option maxHeartbeats 1200000 in
theorem step_slice (size : D.toLieLattice.SizeLE (σ.dim s))
    (covers : D.SiegelSetCovers T.Γ (σ s)) (hy : T.IsDefinedOver k y)
    (stable : D.IsNormalisedSubalgebra U y) (den : D.den U ≤ σ s)
    {z} (hz : z ∈ D.slice U y) (ne : z ≠ y) :
    ∃ x k₁, T.IsDefinedOver k₁ x ∧ finrank ℚ k₁ ≤ σ (s + 160) * finrank ℚ k ∧
      x ∈ D.slice U y ∧ ¬ U ≤ (D.stabilizer x).centralizer := by
  obtain ⟨γ, hγ, reduced⟩ := covers hy.mem
  have small : (γ • U).SpanSizeLE (σ (s + 30)) :=
    stable.spanSizeLE_smul γ size.dim_le reduced den
  have st := stable.smul γ
  have sy := hy.act ⟨γ,hγ⟩
  have raised : D.toLieLattice.SizeLE (σ.dim (s + 30)) := size.mono (σ.dim_mono (by omega))
  obtain ⟨x, hx, -, C, torus, maximal, cs⟩ := st.exists_isTorusAt raised.sizeIn small
  let R := pairAlgebra (γ • U) ((γ • U).normalizer ⊓ C.centralizer)
  have hR : D.IsIsolatedInFiber D R (γ • y) x := torus.isIsolatedInFiber st hx maximal
  have rs : (D.prod D).den R ≤ σ (s + 126) :=
    den_pairAlgebra_le (size.mono (σ.dim_mono (by omega))) (small.mono (σ.mono (by omega))) cs
  have rc : D.SiegelSetCovers T.Γ (σ (s + 126)) := covers.mono (σ.mono (by omega))
  obtain ⟨k₁, -, defined, deg⟩ := hR.exists_isDefinedOver rc rs rc
    (σ.le_dim_of_level_le (σ.add_le_dim size.dim_le size.dim_le) (by omega)) sy hy.ζ_mem
  rw [slice_smul] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  have out := defined.act (⟨γ,hγ⟩ : T.Γ)⁻¹
  change T.IsDefinedOver k₁ (γ⁻¹ • γ • x) at out
  rw [inv_smul_smul] at out
  refine ⟨x,k₁,out,deg,hx,fun le ↦ ?_⟩
  apply strict_of_cartan (U := γ • U) (x := γ • x) (y := γ • y) (z := γ • z) ?_
    sy.mem torus maximal ?_ ((MulAction.injective γ).ne ne) (act_central γ le)
  · exact (slice_smul (U := U) (y := y) γ).symm ▸ (show γ • x ∈ γ • D.slice U y from ⟨x,hx,rfl⟩)
  · exact (slice_smul (U := U) (y := y) γ).symm ▸ (show γ • z ∈ γ • D.slice U y from ⟨z,hz,rfl⟩)

end HermitianDatum
end
