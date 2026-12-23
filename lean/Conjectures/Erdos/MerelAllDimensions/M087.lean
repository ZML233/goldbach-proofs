import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M085
import Conjectures.Erdos.MerelAllDimensions.M086

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.Slice.Direction
section
open Matrix Submodule
section Direction
variable {ι : Type*} {S : Set (ι → ℝ)} {U : Submodule ℚ (ι → ℚ)} {x y : ι → ℝ}
variable (S) in
noncomputable def rationalDirection : Submodule ℚ (ι → ℚ) :=
  sInf {U | ∀ x ∈ S, ∀ y ∈ S, x - y ∈ U.realSpan}
theorem rationalDirection_le (sub_mem : ∀ x ∈ S, x - y ∈ U.realSpan) : rationalDirection S ≤ U :=
  sInf_le fun x hx z hz => by simpa using U.realSpan.sub_mem (sub_mem x hx) (sub_mem z hz)
theorem sub_mem_realSpan_rationalDirection [Fintype ι] (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ (rationalDirection S).realSpan :=
  Submodule.mem_piBaseChange_sInf.2 fun _ hU => hU x hx y hy
theorem rationalDirection_le_iff [Fintype ι] :
    rationalDirection S ≤ U ↔ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ U.realSpan :=
  ⟨fun le _ hx _ hy ↦ piBaseChange_mono le (sub_mem_realSpan_rationalDirection hx hy), (sInf_le ·)⟩
theorem rationalDirection_mono {S'} (subset : S ⊆ S') :
    rationalDirection S ≤ rationalDirection S' :=
  sInf_le_sInf fun _ hU _ hx _ hy ↦ hU _ (subset hx) _ (subset hy)
theorem rationalDirection_image {κ : Type*} [Fintype ι] [Fintype κ] (α : Matrix κ ι ℚ) :
    rationalDirection ((α.map (↑)).mulVec '' S) = (rationalDirection S).map α.mulVecLin :=
  eq_of_forall_ge_iff fun U ↦ by
    simp [rationalDirection_le_iff, map_le_iff_le_comap, realSpan_comap, mulVec_sub]
theorem rationalDirection_le_comap {κ : Type*} [Fintype ι] [Fintype κ] {S' : Set (κ → ℝ)}
    {α : Matrix κ ι ℚ} (maps : S.MapsTo (α.map (↑)).mulVec S') :
    rationalDirection S ≤ (rationalDirection S').comap α.mulVecLin :=
  map_le_iff_le_comap.1 <|
    (rationalDirection_image α).ge.trans (rationalDirection_mono maps.image_subset)
end Direction
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {x y b : Fin n → ℝ}
  {a : Fin n → ℚ} {S : Set (Fin n → ℝ)}
theorem mem_normalizer_rationalDirection
    (tangent : ∀ x ∈ S, ⁅(Rat.castHom ℝ) ∘ a, x⁆ ∈ (rationalDirection S).realSpan) :
    a ∈ (rationalDirection S).normalizer :=
  have le : rationalDirection S ≤ (rationalDirection S).comap (D.ad ℚ a).mulVecLin :=
    rationalDirection_le (y := 0) <| by
      simpa only [realSpan_comap, ← Rat.coe_castHom, D.map_ad, sub_zero] using! tangent
  le
theorem rationalDirection_le_of_subset_slice (subset : S ⊆ D.slice U y) : rationalDirection S ≤ U :=
  rationalDirection_le fun _ hz => (subset hz).2
theorem subset_slice_rationalDirection (subset : S ⊆ D.domain) (hy : y ∈ S) :
    S ⊆ D.slice (rationalDirection S) y :=
  fun _ hx => ⟨subset hx, sub_mem_realSpan_rationalDirection hx hy⟩
theorem slice_rationalDirection_slice (hy : y ∈ D.domain) :
    D.slice (rationalDirection (D.slice U y)) y = D.slice U y :=
  (slice_mono (rationalDirection_le_of_subset_slice subset_rfl)).antisymm
    (subset_slice_rationalDirection (Set.sep_subset ..) (self_mem_slice hy))
theorem IsNormalisedSubalgebra.lie_mem_rationalDirection (hU : D.IsNormalisedSubalgebra U y)
    (hb : b ∈ U.realSpan) (hx : x ∈ D.slice U y) :
    ⁅b, x⁆ ∈ (rationalDirection (D.slice U y)).realSpan := by
  have curve (t : ℝ) : D.innerAut ℝ (t • b) *ᵥ x ∈ D.slice U y :=
    (slice_eq_of_mem hx).le ((hU.of_mem_slice hx).innerAut_mulVec_mem_slice (smul_mem _ t hb))
  simpa [D.innerAut_zero] using (isClosed_of_finiteDimensional _).mem_of_tendsto
    (D.hasDerivAt_innerAut_smul_mulVec b x 0).tendsto_slope
    (.of_forall fun t ↦ smul_mem _ _ (sub_mem_realSpan_rationalDirection (curve t) (curve 0)))
theorem IsNormalisedSubalgebra.bracket (hU : D.IsNormalisedSubalgebra U y) :
    D.IsNormalisedSubalgebra ⁅U, U⁆ y :=
  hU.of_isIdeal hU.isSubalgebra.isIdeal_lie
theorem IsNormalisedSubalgebra.isSemisimpleSubalgebra_bracket (hU : D.IsNormalisedSubalgebra U y) :
    D.IsSemisimpleSubalgebra ⁅U, U⁆ :=
  (LieLattice.reductive_of_nondegenerateOn hU.isSubalgebra hU.nondegenerateOn_killing).1
theorem IsNormalisedSubalgebra.slice_bracket (hU : D.IsNormalisedSubalgebra U y) :
    D.slice ⁅U, U⁆ y = D.slice U y := by
  have acts : U.normalizer ≤ U.transporter ⁅U, U⁆ := hU.normalizer_eq_sup_centralizer.trans_le
    (sup_le (lie_le_iff.1 le_rfl) (transporter_mono le_rfl bot_le))
  have tangent : ∀ b ∈ U.realSpan, ⁅y, b⁆ ∈ ⁅U, U⁆.realSpan :=
    fun _ ↦ D.lie_mem_of_mem_piBaseChange acts hU.mem_realSpan_normalizer
  exact (slice_mono (lie_le_iff.2 hU.isSubalgebra)).antisymm
    (hU.slice_subset_of_lie_mem hU.bracket tangent)
variable (D U y) in
structure IsSliceDirection : Prop extends D.IsNormalisedSubalgebra U y where
  rationalDirection_eq : rationalDirection (D.slice U y) = U
theorem isSliceDirection_rationalDirection (subset : S ⊆ D.domain) (hy : y ∈ S)
    (tangent : ∀ b ∈ (rationalDirection S).realSpan, ∀ x ∈ S,
      ⁅b, x⁆ ∈ (rationalDirection S).realSpan) :
    D.IsSliceDirection (rationalDirection S) y where
  mem := subset hy
  isSubalgebra _ ha :=
    mem_normalizer_rationalDirection (tangent _ (algebraMap_comp_mem_piBaseChange_iff.2 ha))
  ad_mem b hb := lie_mem_comm.1 (tangent b hb y hy)
  rationalDirection_eq := (rationalDirection_le_of_subset_slice subset_rfl).antisymm
    (rationalDirection_mono (subset_slice_rationalDirection subset hy))
theorem IsNormalisedSubalgebra.isSliceDirection (hU : D.IsNormalisedSubalgebra U y) :
    D.IsSliceDirection (rationalDirection (D.slice U y)) y :=
  isSliceDirection_rationalDirection (Set.sep_subset ..) (self_mem_slice hU.mem) fun _ hb _ ↦
    hU.lie_mem_rationalDirection
      (piBaseChange_mono (rationalDirection_le_of_subset_slice subset_rfl) hb)
theorem IsSliceDirection.isSemisimpleSubalgebra (hU : D.IsSliceDirection U y) :
    D.IsSemisimpleSubalgebra U := by
  refine ⟨le_antisymm (Submodule.lie_le_iff.2 hU.isSubalgebra) ?_, hU.nondegenerateOn_killing⟩
  exact hU.rationalDirection_eq.ge.trans (rationalDirection_le_of_subset_slice hU.slice_bracket.ge)
theorem IsNormalisedSubalgebra.rationalDirection_sup_stabilizer_inf
    (hU : D.IsNormalisedSubalgebra U y) :
    rationalDirection (D.slice U y) ⊔ D.stabilizer y ⊓ U = U := by
  rw [← sup_inf_assoc_of_le _ (rationalDirection_le_of_subset_slice subset_rfl), inf_eq_right]
  exact fun a ha ↦ hU.isSliceDirection.mem_sup_stabilizer <|
    hU.lie_mem_rationalDirection (algebraMap_comp_mem_piBaseChange_iff.2 ha)
      (self_mem_slice hU.mem)
theorem isNormalisedSubalgebra_mumfordTateAlgebra (hy : y ∈ D.domain) :
    D.IsNormalisedSubalgebra (D.mumfordTateAlgebra y) y :=
  isNormalisedSubalgebra_of_mem_realSpan hy isSubalgebra_mumfordTateAlgebra
    mem_realSpan_mumfordTateAlgebra
theorem IsNormalisedSubalgebra.mumfordTateAlgebra_normalizes_complexSpan
    (hU : D.IsNormalisedSubalgebra U y) :
    (D.mumfordTateAlgebra y).complexSpan ≤ U.complexSpan.normalizer := fun _ ha _ ↦
  D.lie_mem_of_mem_piBaseChange (fun _ ha ↦ hU.mumfordTateAlgebra_le_normalizer ha) ha
theorem eq_of_mem_slice_of_le_stabilizer (hy : y ∈ D.domain) (le : U ≤ D.stabilizer y) {x}
    (hx : x ∈ D.slice U y) : x = y :=
  eq_of_lie_eq_lie hx.1 hy hy (by simpa using lie_eq_zero_of_le_stabilizer le hx.2)
theorem IsNormalisedSubalgebra.slice_normalizer (hU : D.IsNormalisedSubalgebra U y)
    (mem : y ∈ U.realSpan) : D.slice U.normalizer y = D.slice U y := by
  refine Set.Subset.antisymm ?_ (slice_mono hU.le_normalizer)
  exact hU.normalizer.slice_subset_of_lie_mem hU fun _ hb ↦
    lie_mem_comm.1 (D.transporter_piBaseChange.ge hb y mem)
theorem slice_normalizer_mumfordTateAlgebra (hy : y ∈ D.domain) :
    D.slice (D.mumfordTateAlgebra y).normalizer y = D.slice (D.mumfordTateAlgebra y) y :=
  (isNormalisedSubalgebra_mumfordTateAlgebra hy).slice_normalizer mem_realSpan_mumfordTateAlgebra
end HermitianDatum
end

-- Lib.Hermitian.Datum.Image
section
open Matrix
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℝ}
section Morphism
variable {n' : ℕ} {D' : HermitianDatum n'} {α : Matrix (Fin n') (Fin n) ℚ}
theorem mumfordTateAlgebra_le_comap_of_mem (hU : U.IsSubalgebra) (mem : y ∈ U.realSpan)
    (hom : ∀ a ∈ U, ∀ b ∈ U, α *ᵥ ⁅a, b⁆ = ⁅α *ᵥ a, α *ᵥ b⁆) :
    D.mumfordTateAlgebra y ≤ (D'.mumfordTateAlgebra (α.map (↑) *ᵥ y)).comap α.mulVecLin := by
  let V := U ⊓ (D'.mumfordTateAlgebra (α.map (↑) *ᵥ y)).comap α.mulVecLin
  have subalgebra : V.IsSubalgebra := fun a ha b hb ↦
    ⟨hU a ha.1 b hb.1,
      by simpa [← hom a ha.1 b hb.1] using isSubalgebra_mumfordTateAlgebra _ ha.2 _ hb.2⟩
  refine (mumfordTateAlgebra_le subalgebra ?_).trans inf_le_right
  exact Submodule.piBaseChange_inf.ge
    ⟨mem, Submodule.mem_piBaseChange_comap_iff.2 mem_realSpan_mumfordTateAlgebra⟩
theorem mumfordTateAlgebra_mulVec (hα : D.IsHom D'.toLieLattice α) (y : Fin n → ℝ) :
    D'.mumfordTateAlgebra (α.map (↑) *ᵥ y) = (D.mumfordTateAlgebra y).map α.mulVecLin := by
  refine le_antisymm
    (mumfordTateAlgebra_le (hα.isSubalgebra_map isSubalgebra_mumfordTateAlgebra) ?_)
    (Submodule.map_le_iff_le_comap.2 <|
      mumfordTateAlgebra_le_comap_of_mem Submodule.isSubalgebra_top
      (by simp) fun a _ b _ ↦ hα.mulVec_lie a b)
  rw [Submodule.realSpan_map]
  exact Submodule.mem_map_of_mem mem_realSpan_mumfordTateAlgebra
namespace IsMorphism
variable (hα : D.IsMorphism D' (α.map (↑)))
include hα
theorem isHom_rat : D.IsHom D'.toLieLattice α :=
  .of_map (f := Rat.castHom ℝ) hα.isHom Rat.cast_injective
theorem isNormalisedSubalgebra_map (hU : D.IsNormalisedSubalgebra U y) :
    D'.IsNormalisedSubalgebra (U.map α.mulVecLin) (α.map (↑) *ᵥ y) where
  mem := hα.mapsTo hU.mem
  isSubalgebra := hα.isHom_rat.isSubalgebra_map hU.isSubalgebra
  ad_mem := by
    rw [Submodule.realSpan_map]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⁅y, x⁆, hU.ad_mem x hx, hα.isHom.mulVec_lie y x⟩
theorem image_slice (hU : D.IsNormalisedSubalgebra U y) :
    (α.map ((↑) : ℚ → ℝ)).mulVec '' D.slice U y =
      D'.slice (U.map α.mulVecLin) (α.map (↑) *ᵥ y) := by
  apply subset_antisymm
  · rintro _ ⟨x, ⟨hx, sub_mem⟩, rfl⟩
    exact ⟨hα.mapsTo hx, (U.realSpan_map α).ge ⟨x - y, sub_mem, map_sub _ x y⟩⟩
  · intro x' hx'
    obtain ⟨b, ⟨hb, -⟩, rfl⟩ :=
      (hα.isNormalisedSubalgebra_map hU).mem_slice_iff_exists_innerAut.mp hx'
    obtain ⟨Z, hZ, rfl⟩ := (U.realSpan_map α).le hb
    exact ⟨_, hU.innerAut_mulVec_mem_slice hZ, hα.isHom.mulVec_innerAut_mulVec Z y⟩
end IsMorphism
theorem IsSliceDirection.map (hU : D.IsSliceDirection U y) (hα : D.IsMorphism D' (α.map (↑))) :
    D'.IsSliceDirection (U.map α.mulVecLin) (α.map (↑) *ᵥ y) :=
  ⟨hα.isNormalisedSubalgebra_map hU.1, by
    rw [← hα.image_slice hU.1, rationalDirection_image, hU.rationalDirection_eq]⟩
end Morphism
section Aut
variable {γ : GL (Fin n) ℤ}
theorem isUnit_map_intCast (γ : GL (Fin n) ℤ) (R : Type*) [Ring R] :
    IsUnit (γ.1.map ((↑) : ℤ → R)) :=
  γ.isUnit.map (Int.castRingHom R).mapMatrix
theorem isMorphism_of_mem_aut (hγ : γ ∈ D.aut) :
    D.IsMorphism D ((γ.1.map ((↑) : ℤ → ℚ)).map (↑)) :=
  IsRealAut.toIsMorphism (by rwa [map_intCast_map_ratCast, ← mem_aut_iff])
theorem finrank_smul : Module.finrank ℚ ↥(γ • U) = Module.finrank ℚ U :=
  (DistribMulAction.toLinearEquiv ℚ _ γ).finrank_map_eq U
theorem smul_mem_realSpan_smul_iff : γ • x ∈ (γ • U).realSpan ↔ x ∈ U.realSpan := by
  simp only [int_smul_eq_map, Submodule.realSpan_map, Submodule.mem_map, mulVecLin_apply,
    map_intCast_map_ratCast, ← int_smul_def, smul_left_cancel_iff, exists_eq_right]
theorem IsNormalisedSubalgebra.smul (hU : D.IsNormalisedSubalgebra U y) (γ : D.aut) :
    D.IsNormalisedSubalgebra (γ • U) (γ • y) := by
  simpa only [map_intCast_map_ratCast] using!
    (isMorphism_of_mem_aut γ.2).isNormalisedSubalgebra_map hU
theorem slice_smul (γ : D.aut) : D.slice (γ • U) (γ • y) = γ • D.slice U y := by
  ext x
  obtain ⟨x, rfl⟩ : ∃ z, γ • z = x := MulAction.surjective γ x
  rw [Set.smul_mem_smul_set_iff]
  exact and_congr (act_mem_domain_iff γ) (by rw [← smul_sub]; exact smul_mem_realSpan_smul_iff)
theorem mumfordTateAlgebra_act (γ : D.aut) :
    D.mumfordTateAlgebra (γ • y) = γ • D.mumfordTateAlgebra y := by
  simpa only [map_intCast_map_ratCast] using!
    mumfordTateAlgebra_mulVec (isEndomorphism_of_mem_aut γ.2 ℚ) y
end Aut
end HermitianDatum
end

-- Lib.Hermitian.Datum.Product
section
open Matrix
noncomputable section
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
  {x : Fin n → ℝ} {x' : Fin n' → ℝ}
theorem HermitianDatum.isMorphism_fst :
    (D.prod D').IsMorphism D (((1 : Matrix _ _ ℚ).submatrix (Fin.castAdd n') id).map (↑)) := by
  refine (LieLattice.isHom_iff_mulVec.2 ?_).isMorphism base_mem_domain ?_ <;>
    simp only [map_submatrix_one_mulVec, Function.comp_def]
  ·
    simp [Fin.forall_append, LieLattice.append_lie_append]
  ·
    have hb : (D.prod D').base = Fin.append D.base D'.base := rfl
    simp [hb, base_mem_domain]
theorem HermitianDatum.isMorphism_snd :
    (D.prod D').IsMorphism D' (((1 : Matrix _ _ ℚ).submatrix (Fin.natAdd n) id).map (↑)) := by
  refine (LieLattice.isHom_iff_mulVec.2 ?_).isMorphism base_mem_domain ?_ <;>
    simp only [map_submatrix_one_mulVec, Function.comp_def]
  ·
    simp [Fin.forall_append, LieLattice.append_lie_append]
  ·
    have hb : (D.prod D').base = Fin.append D.base D'.base := rfl
    simp [hb, base_mem_domain]
theorem HermitianDatum.append_mem_domain_prod :
    Fin.append x x' ∈ (D.prod D').domain ↔ x ∈ D.domain ∧ x' ∈ D'.domain := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · simpa [map_submatrix_one_mulVec, Function.comp_def] using
      And.intro (isMorphism_fst.mapsTo hp) (isMorphism_snd.mapsTo hp)
  · have connected : IsPreconnected (D.domain ×ˢ D'.domain) :=
      isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn
    refine (connected.image _ (Fin.continuous_append n n').continuousOn).subset_connectedComponentIn
      ⟨(_, _), ⟨base_mem_domain, base_mem_domain⟩, rfl⟩ ?_ ⟨(x, x'), hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact LieLattice.append_mem_periodPoints (mem_periodPoints hq.1) (mem_periodPoints hq.2)
theorem HermitianDatum.domain_prod : (D.prod D').domain = Set.image2 Fin.append D.domain D'.domain := by
  simp [Set.ext_iff, Fin.forall_append, append_mem_domain_prod, Fin.append_inj]
theorem HermitianDatum.mem_domain_prod {p : Fin (n + n') → ℝ} : p ∈ (D.prod D').domain ↔
    p ∘ Fin.castAdd n' ∈ D.domain ∧ p ∘ Fin.natAdd n ∈ D'.domain := by
  simp only [← append_mem_domain_prod, Function.comp_def, Fin.append_castAdd_natAdd]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin (n + n') → ℝ} {s : Set E}
theorem ChartedSet.IsHolomorphicMap.fst (hβ : (D.prod D').IsHolomorphicMap β s) :
    D.IsHolomorphicMap (fun z => β z ∘ Fin.castAdd n') s := by
  simpa only [Function.comp_def, map_submatrix_one_mulVec] using hβ.mulVec isMorphism_fst
theorem ChartedSet.IsHolomorphicMap.snd (hβ : (D.prod D').IsHolomorphicMap β s) :
    D'.IsHolomorphicMap (fun z => β z ∘ Fin.natAdd n) s := by
  simpa only [Function.comp_def, map_submatrix_one_mulVec] using hβ.mulVec isMorphism_snd
theorem ChartedSet.IsHolomorphicMap.append {β : E → Fin n → ℝ} {β' : E → Fin n' → ℝ}
    (hβ : D.IsHolomorphicMap β s) (hβ' : D'.IsHolomorphicMap β' s) :
    (D.prod D').IsHolomorphicMap (fun z ↦ Fin.append (β z) (β' z)) s := by
  set γ := fun z ↦ Fin.append (β z) (β' z)
  have near (z) (hz : z ∈ s) : ∀ᶠ w in nhds z, γ w ∈ (D.prod D').domain :=
    ((hβ.eventually_mem z hz).and (hβ'.eventually_mem z hz)).mono fun _ ↦ append_mem_domain_prod.2
  let Z := (D.prod D').harishChandraCoord (D.prod D').base ∘ γ
  have part {m} {F : HermitianDatum m} {π} (hπ : (D.prod D').IsMorphism F π)
      (holomorphic : F.IsHolomorphicMap (π *ᵥ γ ·) s) :
      AnalyticOnNhd ℂ (π.map (↑) *ᵥ Z ·) s := fun z hz ↦
    (analyticOnNhd_harishChandraCoord_comp (hπ.mapsTo base_mem_domain) holomorphic z hz).congr <|
      (near z hz).mono fun _ ↦ (hπ.harishChandraCoord_mulVec · base_mem_domain)
  have left := part isMorphism_fst (by simpa [γ, map_submatrix_one_mulVec, Function.comp_def])
  have right := part isMorphism_snd (by simpa [γ, map_submatrix_one_mulVec, Function.comp_def])
  have analytic : ∀ i, AnalyticOnNhd ℂ (Z · i) s := by
    simpa [analyticOnNhd_pi_iff, Fin.forall_fin_add, ← submatrix_map, one_submatrix_mulVec] using
      And.intro left right
  exact (D.prod D').periodDomain.isHolomorphicMap_of_analyticOnNhd base_mem_domain near
    (analyticOnNhd_pi_iff.2 analytic)
end
variable {a : ℕ} {G : (Fin (n + n') → ℝ) → ℂ}
theorem Fin.norm_append (x : Fin n → ℝ) (x' : Fin n' → ℝ) :
    ‖Fin.append x x'‖ = max ‖x‖ ‖x'‖ :=
  (Fin.appendIsometry n n').isometry.norm_map_of_map_zero (Fin.append_eq_zero_iff.2 ⟨rfl, rfl⟩)
    (x, x')
theorem HermitianDatum.exists_norm_comp_append_le (hG : G ∈ (D.prod D').growthLE a) :
    ∃ C : ℝ, ∀ x ∈ D.domain, ∀ x' ∈ D'.domain,
      ‖G (Fin.append x x')‖ ≤ C * (1 + ‖x‖) ^ a * (1 + ‖x'‖) ^ a := by
  obtain ⟨C, hC, le⟩ := exists_nonneg_norm_le_of_mem_growthLE hG
  refine ⟨C, fun x hx x' hx' ↦ ?_⟩
  have norm_le : ‖Fin.append x x'‖ ≤ ‖x‖ + ‖x'‖ := by simp [Fin.norm_append]
  grw [le _ (append_mem_domain_prod.2 ⟨hx, hx'⟩), norm_le, mul_assoc, ← mul_pow]
  gcongr
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg x')]
theorem HermitianDatum.comp_append_mem_growthLE (hG : G ∈ (D.prod D').growthLE a) (hx : x ∈ D.domain) :
    G ∘ Fin.append x ∈ D'.growthLE a :=
  have ⟨_, le⟩ := exists_norm_comp_append_le hG
  mem_growthLE_of_le
    ⟨fun hβ ↦ hG.1.analyticOnNhd_comp (.append (isHolomorphicMap_const hx) hβ)⟩ _ (le x hx)
theorem LieLattice.SizeLE.prod {L : LieLattice n} {L' : LieLattice n'} {g : ℕ}
    (hL : L.SizeLE g) (hL' : L'.SizeLE g) : (L.prod L').SizeLE (2 * g) where
  dim_le := by linarith only [hL.dim_le, hL'.dim_le]
  natAbs_le := by
    grw [← Nat.le_mul_of_pos_left g two_pos]
    have hc : (L.prod L').c = Fin.append (fun i ↦ directSum finSumFinEquiv (L.c i, 0))
        (fun i ↦ directSum finSumFinEquiv (0, L'.c i)) := rfl
    simp [Fin.forall_fin_add, hc, directSum_apply, hL.natAbs_le, hL'.natAbs_le]
theorem HermitianDatum.SizeLE.prod {g : ℕ} (hD : D.SizeLE g) (hD' : D'.SizeLE g) :
    (D.prod D').SizeLE (2 * g) where
  toSizeLE := hD.toSizeLE.prod hD'.toSizeLE
  norm_base_le := by
    grw [← Nat.le_mul_of_pos_left g two_pos]
    exact (Fin.norm_append ..).trans_le (max_le hD.norm_base_le hD'.norm_base_le)
end
end
end

-- Lib.Hermitian.ArithmeticGroup.FreeAction
section
open Matrix Topology
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {γ : D.aut} {M : ℕ}
instance instMulActionSubtypeGeneralLinearGroupFinIntMemSubgroupAutElemForallRealDomain :
    MulAction D.aut D.domain :=
  SubMulAction.mulAction ⟨D.domain, fun γ _ => act_mem_domain γ⟩
theorem eq_one_of_act_eq (hM : 3 ≤ M) (hγ : γ ∈ D.congruenceSubgroup M) (hy : y ∈ D.domain)
    (fixed : γ • y = y) : γ = 1 := by
  refine Subtype.ext <| Units.ext <|
    (posDef_hodgeForm hy).eq_one_of_isometry_of_map_eq_one hM hγ ?_
  simpa only [fixed] using! transpose_mul_hodgeForm_act_mul (y := y) γ
theorem finiteIndex_congruenceSubgroup (hM : 0 < M) : (D.congruenceSubgroup M).FiniteIndex :=
  have := NeZero.of_pos hM
  inferInstance
theorem index_congruenceSubgroup_le_pow (hM : 0 < M) :
    (D.congruenceSubgroup M).index ≤ M ^ n ^ 2 :=
  (MonoidHom.index_congruenceSubgroup_mem_Icc hM).2.trans_eq (by simp)
variable {Γ : Subgroup D.aut} {τ : GrowthScale} {s : ℕ} (dim_le : n ≤ τ.dim s)
  (hM : M ∈ Set.Ioc 0 (τ s))
include dim_le hM
theorem index_congruenceSubgroup_le : (D.congruenceSubgroup M).index ≤ τ (s + 2) := by
  refine (index_congruenceSubgroup_le_pow hM.1).trans ?_
  rw [sq, pow_mul]
  (focus have := (hM.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
theorem index_inf_congruenceSubgroup_le (hΓ : Γ.index ≤ τ s) :
    (Γ ⊓ D.congruenceSubgroup M).index ≤ τ (s + 3) :=
  have := D.index_congruenceSubgroup_le dim_le hM
  Subgroup.index_inf_le.trans (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
end HermitianDatum
end
end

-- Lib.Hermitian.BoundedDomain.Rotation
section
open Matrix Complex Set
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {f : (Fin n → ℝ) → ℂ}
variable (D) in
structure GeneratesRotations (δ : Matrix (Fin n) (Fin n) ℝ) : Prop extends D.IsRealAut δ where
  mulVec_base : δ *ᵥ D.base = D.base
  mem_closure (t : ℝ) : D.rotation t D.base ∈ closure (range fun i : ℕ ↦ δ ^ i)
theorem Chart.coord_rotation (c : D.Chart) (t : ℝ) (hy : y ∈ D.domain) :
    c.coord (D.rotation t D.base *ᵥ y) = exp (t * I) • c.coord y := c.injective <| by
  have aut := D.isRealAut_rotation t D.base
  have fixes : D.rotation t D.base *ᵥ D.base = D.base := D.innerAut_mulVec_of_commute (by simp)
  have linear := aut.harishChandraCoord_mulVec hy base_mem_domain
  rw [fixes] at linear
  rw [mulVec_smul, c.basis_mulVec_harishChandraCoord (aut.mapsTo hy), linear,
    ← c.basis_mulVec_harishChandraCoord hy, rotation_mulVec (c.basis_mulVec_mem _)]
theorem Chart.act_rotation (c : D.Chart) (t : ℝ) {z} (hz : z ∈ c.target) :
    c.act (D.rotation t D.base) z = exp (t * I) • z := by
  rw [Chart.act, c.coord_rotation t (c.point_mem hz), c.coord_point hz]
theorem IsHolomorphic.integral_rotation (hf : D.IsHolomorphic f) (k : ℕ) (hy : y ∈ D.domain) :
    ∫ t in 0..2 * Real.pi, exp (t * I) ^ k * f (D.rotation t D.base *ᵥ y) =
      (2 * Real.pi) • (0 ^ k * f D.base) := by
  let c := D.fixedChart
  have disc : MapsTo (· • c.coord y) (Metric.closedBall (0 : ℂ) 1) c.target := fun a ha ↦ by
    grw [c.mem_target_iff, map_smul_eq_mul, mem_closedBall_zero_iff.1 ha, one_mul,
      ← c.mem_target_iff]
    exact c.coord_mem hy
  have circle (t : ℝ) : c.point (exp (t * I) • c.coord y) = D.rotation t D.base *ᵥ y := by
    rw [← c.coord_rotation t hy, c.point_coord ((isRealAut_rotation ..).mapsTo hy)]
  let F (a : ℂ) := a ^ k * f (c.point (a • c.coord y))
  have holomorphic : DifferentiableOn ℂ F (Metric.closedBall 0 1) :=
    (differentiableOn_pow k).mul
      ((c.isHolomorphic_iff.1 hf).differentiableOn.comp (by fun_prop) disc)
  have mean : Real.circleAverage F 0 1 = F 0 :=
    (holomorphic.diffContOnCl_ball (by simp)).circleAverage
  rw [Real.circleAverage, inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at mean
  simpa [circleMap, F, circle] using mean
end HermitianDatum
end

-- Lib.LFunction.Dedekind.Zeros
section
open Complex Filter LSeries Module Topology
namespace NumberField
variable (F : Type*) [Field F] [NumberField F] {s : ℂ}
noncomputable def entireZeta : ℂ → ℂ :=
  dslope (fun s : ℂ => dedekindXi F s * (dedekindGammaFactor F s)⁻¹) 0
def RiemannHypothesis : Prop := ∀ s : ℂ, dedekindXi F s = 0 → s.re = 1 / 2
theorem differentiable_entireZeta : Differentiable ℂ (entireZeta F) :=
  ((differentiable_dedekindXi F).mul (differentiable_inv_dedekindGammaFactor F)).dslope 0
theorem entireZeta_eq_div (hs : s ≠ 0) :
    entireZeta F s = dedekindXi F s / (s * dedekindGammaFactor F s) := by
  simp [entireZeta, dslope_of_ne _ hs, slope_def_field, dedekindGammaFactor_zero, field]
variable {F} in
theorem dedekindXi_eq_zero_iff (hs : 0 < s.re) : dedekindXi F s = 0 ↔ entireZeta F s = 0 := by
  simp [entireZeta_eq_div, dedekindGammaFactor_ne_zero_of_re_pos F hs, ne_zero_of_re_pos hs]
theorem entireZeta_eq_sub_one_mul_dedekindZeta (hs : 1 < s.re) :
    entireZeta F s = (s - 1) * dedekindZeta F s := by
  have pos := one_pos.trans hs
  rw [entireZeta_eq_div F (ne_zero_of_re_pos pos), dedekindXi_eq F hs]
  field [ne_zero_of_re_pos pos, dedekindGammaFactor_ne_zero_of_re_pos F pos]
theorem entireZeta_eq_mul_exp (s : ℂ) (hs : 1 < s.re) :
    entireZeta F s = (s - 1) ^ 1 * ofLogDeriv (vonMangoldt F ·) s := by
  rw [entireZeta_eq_sub_one_mul_dedekindZeta F hs, dedekindZeta_eq_ofLogDeriv_vonMangoldt F hs,
    pow_one]
theorem entireZeta_one_ne_zero : entireZeta F 1 ≠ 0 := by
  have continuous : ContinuousWithinAt (fun x : ℝ => entireZeta F x) (Set.Ioi 1) 1 :=
    ((differentiable_entireZeta F).continuous.comp continuous_ofReal).continuousWithinAt
  have residue : entireZeta F 1 = dedekindZeta_residue F := tendsto_nhds_unique_of_eventuallyEq
    continuous (tendsto_sub_one_mul_dedekindZeta_nhdsGT F) <| eventually_nhdsWithin_of_forall
      fun x => entireZeta_eq_sub_one_mul_dedekindZeta F (s := x)
  simpa [residue] using dedekindZeta_residue_ne_zero F
theorem entireZeta_ne_zero (hs : 1 ≤ s.re) : entireZeta F s ≠ 0 := fun zero => by
  obtain lt | eq := hs.lt_or_eq
  · simp [entireZeta_eq_mul_exp F s lt, sub_one_ne_zero_of_one_lt_re lt] at zero
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 + t * I := ⟨s.im, by simp [Complex.ext_iff, ← eq]⟩
  let f := entireZeta F
  let g := dslope f (1 + t * I)
  have hf : Continuous f := (differentiable_entireZeta F).continuous
  have hg : Continuous g := ((differentiable_entireZeta F).dslope _).continuous
  have bound (x : ℝ) (hx : 1 < x) : ‖(x + t * I - 1) ^ 4 * (x + 2 * t * I - 1)‖ ≤
      ‖(x - 1) * f x ^ 3 * g (x + t * I) ^ 4 * f (x + 2 * t * I)‖ := by
    let L := ofLogDeriv (vonMangoldt F ·)
    have value (z : ℂ) (hz : z.re = x) : f z = (z - 1) * L z := by
      simpa using entireZeta_eq_mul_exp F z (hx.trans_eq hz.symm)
    have slope : (x - 1) * g (x + t * I) = (x + t * I - 1) * L (x + t * I) := by
      simpa [f, zero, ← value] using sub_smul_dslope f (1 + t * I) (x + t * I)
    calc _ ≤ _ * ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ :=
          le_mul_of_one_le_right (norm_nonneg _) <| one_le_norm_ofLogDeriv_mul
            (isBigO_vonMangoldt F) (vonMangoldt_nonneg F) hx t
      _ = _ := by
          rw [← norm_mul, value x rfl, value (x + 2 * t * I) (by simp)]
          grind
  have limit := le_on_closure (s := Set.Ioi 1) bound (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := 1) (by simp)
  obtain rfl : t = 0 := by simpa [-norm_mul, -Complex.norm_mul] using limit
  exact entireZeta_one_ne_zero F (by simpa using zero)
open scoped ComplexOrder in
theorem norm_dedekindZeta_le {x : ℝ} (hx : 1 < x) (le : x ≤ s.re) :
    ‖dedekindZeta F s‖ ≤ ‖dedekindZeta F x‖ := by
  have at_s : HasSum _ (dedekindZeta F s) :=
    (lSeriesSummable_dedekindZeta F (hx.trans_le le)).LSeriesHasSum
  have at_x : HasSum _ (dedekindZeta F x) := (lSeriesSummable_dedekindZeta F hx).LSeriesHasSum
  refine (at_s.norm_le_of_bounded (hasSum_re at_x) fun n => ?_).trans (re_le_norm _)
  exact (norm_term_le_of_re_le_re _ (s := x) le n).trans_eq
    (re_eq_norm.2 (term_nonneg (by positivity) x)).symm
theorem norm_dedekindXi_four_le {C : ℝ}
    (gamma : ‖dedekindGammaFactor F 4‖ ≤ C * ‖dedekindGammaFactor F 2‖) :
    ‖dedekindXi F 4‖ ≤ 6 * C * ‖dedekindXi F 2‖ :=
  calc _ = 12 * (‖dedekindGammaFactor F 4‖ * ‖dedekindZeta F 4‖) := by norm_num [dedekindXi_eq]
    _ ≤ 12 * (C * ‖dedekindGammaFactor F 2‖ * ‖dedekindZeta F (2 : ℝ)‖) := by
        grw [norm_dedekindZeta_le F one_lt_two (by norm_num), gamma]
    _ = _ := by
        norm_num [dedekindXi_eq]
        ring
theorem entireZeta_rat_ne_zero_of_mem_closedBall (hs : s ∈ Metric.closedBall (1 / 2 + 1) 1) :
    entireZeta ℚ s ≠ 0 := by
  let ξ := dedekindXi ℚ
  have right : 1 / 2 + 1 - s.re ≤ 1 := by
    simpa using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hs)
  have near : ‖s - 1‖ ≤ 2 := by
    grw [norm_sub_le_norm_sub_add_norm_sub s (1 / 2 + 1), mem_closedBall_iff_norm.1 hs]
    norm_num
  have pos : 0 < ‖ξ 1‖ := by simpa [ξ, dedekindXi_eq_zero_iff] using entireZeta_one_ne_zero ℚ
  have gamma : ‖dedekindGammaFactor ℚ 4‖ ≤ 1 / 3 * ‖dedekindGammaFactor ℚ 2‖ :=
    calc _ = 1 / Real.pi * ‖dedekindGammaFactor ℚ 2‖ := by
          simp [dedekindGammaFactor, sqrtDiscrPow, ← two_add_two_eq_four, Gammaℝ_add_two,
            abs_of_pos Real.pi_pos, field]
      _ ≤ _ := by grw [← Real.pi_gt_three]
  have growth : ‖ξ 4‖ ≤ 6 * (1 / 3) * ‖ξ 2‖ := norm_dedekindXi_four_le ℚ gamma
  have at_two : ‖ξ 2‖ - ‖ξ 1‖ ≤ (1 + 1) * 1 / 12 * (‖ξ 4‖ - ‖ξ 1‖) :=
    (norm_sub_norm_le ..).trans (norm_dedekindXi_sub_le ℚ (by norm_num) (by norm_num))
  have at_four : ‖ξ 4‖ ≤ 5 / 2 * ‖ξ 1‖ := by linarith [growth, at_two]
  have close : ‖ξ s - ξ 1‖ < ‖ξ 1‖ :=
    calc _ ≤ (2 + 1) * 2 / 12 * (‖ξ 4‖ - ‖ξ 1‖) := norm_dedekindXi_sub_le ℚ near (by norm_num)
      _ < _ := by linarith [at_four, pos]
  rw [Ne, ← dedekindXi_eq_zero_iff (by linarith)]
  exact fun zero => by simp [ξ, zero] at close
theorem norm_dedekindXi_le (hs : ‖s - 1‖ ≤ 3) : ‖dedekindXi F s‖ ≤ ‖dedekindXi F 4‖ := by
  linarith [norm_dedekindXi_sub_le F hs le_rfl, norm_sub_norm_le (dedekindXi F s) (dedekindXi F 1)]
variable {F} in
open Metric in
theorem RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le (hF : RiemannHypothesis F)
    (k : ℕ) :
    ‖iteratedDeriv k (logDeriv (entireZeta F)) 2‖ ≤ k.factorial *
      (384 * Real.log (6 * (|(discr F : ℝ)| * 200 ^ finrank ℚ F))) / (5 / 4) ^ k := by
  set C := |(discr F : ℝ)| * 200 ^ finrank ℚ F
  let U := ball (2 : ℂ) (3 / 2)
  let η := dedekindXi F / entireZeta F
  have one_le : 1 ≤ C := one_le_mul_of_one_le_of_one_le (mod_cast Int.one_le_abs (discr_ne_zero F))
    (one_le_pow₀ (by norm_num))
  have strip (z : ℂ) (hz : z ∈ U) : z.re ∈ Set.Ioo (1 / 2) 4 := by
    have close : |z.re - 2| < 3 / 2 := by
      simpa using (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
    constructor <;> linarith [abs_lt.1 close]
  have ξ_ne (z) (hz : z ∈ U) : dedekindXi F z ≠ 0 := mt (hF z) (strip z hz).1.ne'
  have zeta_ne (z) (hz : z ∈ U) : entireZeta F z ≠ 0 :=
    (dedekindXi_eq_zero_iff (one_half_pos.trans (strip z hz).1)).not.1 (ξ_ne z hz)
  have η_eq (z) (hz : z ∈ U) : η z = z * dedekindGammaFactor F z := by
    simp [η, entireZeta_eq_div F (ne_zero_of_re_pos (one_half_pos.trans (strip z hz).1)),
      div_div_cancel₀, ξ_ne z hz]
  have ξ_le (z) (hz : z ∈ U) : ‖dedekindXi F z‖ ≤ 6 * C * ‖dedekindXi F 2‖ :=
    calc _ ≤ ‖dedekindXi F 4‖ := norm_dedekindXi_le F <| by
          grw [norm_sub_le_norm_sub_add_norm_sub z 2, mem_ball_iff_norm.1 hz]
          norm_num
      _ ≤ _ := norm_dedekindXi_four_le F (norm_dedekindGammaFactor_le F (by norm_num))
  have η_le (z) (hz : z ∈ U) : ‖η z‖ ≤ 6 * C * ‖η 2‖ :=
    calc _ ≤ 12 * (C * ‖dedekindGammaFactor F 2‖) := η_eq z hz ▸
          norm_mul_le_of_le (by linarith [norm_lt_of_mem_ball hz, Complex.norm_two])
            (norm_dedekindGammaFactor_le F (Set.Ioo_subset_Icc_self (strip z hz)))
      _ = _ := by
          rw [η_eq 2 (by simp [U]), norm_mul, Complex.norm_two]
          ring
  calc _ ≤ k.factorial * (16 * Real.log (6 * C) * (3 / 2) / (3 / 2 - 5 / 4) ^ 2) / (5 / 4) ^ k :=
        norm_iteratedDeriv_logDeriv_le (by linarith) (by norm_num)
          (differentiable_dedekindXi F).differentiableOn (differentiable_entireZeta F).differentiableOn
          ξ_ne zeta_ne ξ_le η_le k
    _ = _ := by ring
end NumberField
end


-- Lib.Elimination.Root.PrimitiveElement
section
open Set IntermediateField
section
namespace Size
end Size
open Size
variable {K : Type*} [Field K] {σ : GrowthScale} {s : ℕ}
theorem Field.exists_basis_mem_graded {k F ι : Type*} [CommRing k] [Algebra k K]
    [Field F] [CharZero F] [Algebra F K] [FiniteDimensional F K] [Fintype ι] {x : ι → K}
    (Ψ : ℕ → Submodule k K) [SetLike.GradedMonoid Ψ] (top : adjoin F (range x) = ⊤)
    (mem : ∀ i, x i ∈ Ψ 1) :
    ∃ b : Module.Basis (Fin (Module.finrank F K)) F K, ∀ i : Fin _, b i ∈ Ψ i := by
  obtain ⟨c, -, primitive⟩ := exists_primitive_element_coeff_le_finrank top
  let v := PowerBasis.ofAdjoinSimpleEqTop (.of_finite ..) primitive
  have linear : v.gen ∈ Ψ 1 := by simpa [v] using sum_mem fun i _ ↦ nsmul_mem (mem i) (c i)
  rw [v.finrank]
  exact ⟨v.basis, fun i ↦ by simpa using SetLike.pow_mem_graded i linear⟩
theorem Size.sum_natCast_mul_mem_smallPolyRoots {ι : Type*} [Fintype ι] {S : Set K} {y : ι → K}
    {c : ι → ℕ} (card : Fintype.card ι ≤ σ.dim s) (hy : ∀ i, y i ∈ smallPolyRoots (σ s) S)
    (c_le : ∀ i, c i ≤ σ (s + 1)) : ∑ i, c i * y i ∈ smallPolyRoots (σ (s + 14)) S :=
  have form : ∑ i, c i * y i ∈ smallPolyValues (σ (s + 3)) (S ∪ range y) := by (focus open Size in ((with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply natCast_mem_smallPolyValues); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; refine mem_smallPolyValues_of_mem ?_; simp [*]))
  have roots (i) : y i ∈ smallPolyRoots (σ (s + 4)) S := by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  mem_smallPolyRoots_trans_range (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (mem_smallPolyRoots_of_mem_smallPolyValues form) roots
theorem Size.image_union_range {k ι : Type*} [Field k] [Algebra k K] {E : IntermediateField k K}
    {S : Set k} {u : ι → E} : algebraMap E K '' (algebraMap k E '' S ∪ range u) =
      algebraMap k K '' S ∪ range (algebraMap E K ∘ u) := by
  simp [image_union, image_image, range_comp]
theorem Size.union_subset_range_algebraMap_adjoin {k : Type*} [Field k] [Algebra k K] {S : Set k}
    {T : Set K} :
    algebraMap k K '' S ∪ T ⊆ range (algebraMap (adjoin k T) K) :=
  union_subset (image_subset_iff.2 fun c _ ↦ ⟨algebraMap k _ c, rfl⟩) fun x hx ↦
    ⟨⟨x, subset_adjoin _ _ hx⟩, rfl⟩
theorem Size.exists_primitive_element_mem_smallPolyRoots {k : Type*} [Field k] [CharZero k] [Algebra k K]
    {S : Set k} {W B : Set K} (finite : W.Finite) (few : W.ncard ≤ σ.dim s)
    (root : W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ B)) :
    ∃ θ ∈ Submodule.span k W, θ ∈ smallPolyRoots (σ (s + 14)) (algebraMap k K '' S ∪ B) ∧
      adjoin k W ≤ adjoin k (insert θ B) := by
  obtain ⟨n, card, x, rfl⟩ := finite.exists_le_range_eq few le_rfl
  rw [← Fintype.card_fin n] at card
  have small : ∀ i, x i ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ B) := range_subset_iff.1 root
  obtain ⟨_, degree⟩ := finrank_adjoin_range_le union_subset_range_algebraMap_adjoin card small
  obtain ⟨c, le, primitive⟩ :=
    exists_primitive_element_coeff_le_finrank (k := adjoin k B) (x := x) rfl
  set θ := ∑ i, c i * x i
  have linear : θ ∈ Submodule.span k (range x) :=
    (Submodule.mem_span_range_iff_exists_fun k).2 ⟨(c ·), by simp [θ, Algebra.smul_def]⟩
  have generates : adjoin k (insert θ B) = adjoin k (B ∪ range x) := by
    rw [← union_singleton, ← adjoin_adjoin_left, primitive, adjoin_adjoin_left]
  exact ⟨θ, linear, sum_natCast_mul_mem_smallPolyRoots card small (le · |>.trans degree),
    (adjoin.mono _ _ _ subset_union_right).trans generates.ge⟩
open MvPolynomial FunctionField
variable {k τ ι : Type*} [Field k] [Algebra k K] {S : Set k} {b : τ → K} {a : K}
theorem Size.traceDual_mem_smallPolyRoots {F : Type*} [Field F] [CharZero F] [Algebra F K]
    [FiniteDimensional F K] [Fintype ι] [DecidableEq ι] {G : Set K}
    (hG : G ⊆ range (algebraMap F K)) (hσ : σ.Absorbs id) (card : Fintype.card ι ≤ σ s)
    {v : Module.Basis ι F K}
    (hv : ∀ i, v i ∈ smallPolyValues (σ s) (smallPolyRoots (σ s) G)) (i : ι) :
    v.traceDual i ∈ smallPolyRoots (σ (s + 19)) G := by
  let Ω := AlgebraicClosure F
  let φ : K →ₐ[F] Ω := IsAlgClosed.lift
  have columns : LinearIndependent Ω fun (ψ : K →ₐ[F] Ω) j ↦ ψ (v j) := by
    simpa [Function.comp_def] using!
      (linearIndependent_algHom_toLinearMap F K Ω).map' _ (v.constr Ω).symm.ker
  have agree (ψ : K →ₐ[F] Ω) : ψ '' G = φ '' G := image_congr fun _ mem ↦ by
    obtain ⟨c, rfl⟩ := hG mem
    simp
  have entries (ψ : K →ₐ[F] Ω) (j) :
      ψ (v j) ∈ smallPolyValues (σ s) (smallPolyRoots (σ s) (φ '' G)) :=
    map_mem_smallPolyValues ψ (fun _ ↦ map_mem_smallPolyRoots ψ.injective (agree ψ).le) (hv j)
  have system (j) : ∑ ψ : K →ₐ[F] Ω, ψ (v.traceDual i) * ψ (v j) = if j = i then 1 else 0 := by
    simp [← map_mul, ← trace_eq_sum_embeddings]
  have root : φ (v.traceDual i) ∈ smallPolyRoots (σ (s + 5)) (smallPolyRoots (σ s) (φ '' G)) :=
    mem_smallPolyRoots_of_linearIndependent (by rwa [AlgHom.card, Module.finrank_eq_card_basis v])
      columns entries (x := (· (v.traceDual i)))
      (by simp [system, ite_mem, zero_mem_smallPolyValues, one_mem_smallPolyValues]) φ
  exact (map_mem_smallPolyRoots_iff φ.injective).1
    (mem_smallPolyRoots_of_subset_smallPolyRoots hσ root le_rfl)
variable [CharZero k]
section Generators
variable [Fintype ι] {y : ι → K} (top : adjoin k (range y) = ⊤) (card : Fintype.card ι ≤ σ.dim s)
  (hy : ∀ i, y i ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range b))
  (free : AlgebraicIndependent k b)
include top card hy
omit [CharZero k] in
theorem Size.finrank_le_of_adjoin_eq_top : FiniteDimensional (adjoin k (range b)) K ∧
    Module.finrank (adjoin k (range b)) K ≤ σ (s + 1) := by
  obtain ⟨finite, degree⟩ := finrank_adjoin_range_le union_subset_range_algebraMap_adjoin card hy
  rw [adjoin_eq_top_of_adjoin_eq_top k top] at finite degree
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, by simpa using degree⟩
include free in
omit hy [CharZero k] in
theorem Size.card_le_dim_of_adjoin_eq_top [Fintype τ] : Fintype.card τ ≤ σ.dim s := by
  grw [← free.pointDim_eq_card, pointDim_le_of_mem_adjoin (x := y) fun _ ↦ top.ge mem_top,
    pointDim_le_fintypeCard, card]
include free in
theorem Size.finrank_polesLE_le_of_mem_smallPolyRoots [Fintype τ] (m : ℕ) :
    Module.Finite k (polesLE k y m) ∧
      Module.finrank k (polesLE k y m) ≤ σ (s + 16) * (m + 1) ^ Fintype.card τ := by
  let F := adjoin k (range b)
  obtain ⟨_, degree : Module.finrank F K ≤ σ (s + 1)⟩ := finrank_le_of_adjoin_eq_top top card hy
  obtain ⟨v, low⟩ := Field.exists_basis_mem_graded (F := F) (polesLE k y)
    (adjoin_eq_top_of_adjoin_eq_top k top) self_mem_polesLE
  have poles (i) : v i ∈ polesLE k y (σ (s + 1)) := polesLE_mono (i.2.le.trans degree) (low i)
  obtain ⟨g, -, ne, g_mem, clears : ∀ i, g * y i ∈ polesLE k b (σ (s + 1))⟩ :=
    exists_mul_mem_polesLE_of_mem_smallPolyRoots (d := σ (s + 1)) hy (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  obtain ⟨finite, finrank_le⟩ := finrank_polesLE_le
    (isTranscendenceBasis_of_mem_smallPolyRoots free top (range_subset_iff.2 hy))
    (Units.mk0 g ne ^ σ (s + 1) • v)
    (fun i ↦ pow_mul_mem_polesLE g_mem clears (poles i)) ne g_mem clears m
  have few : Fintype.card τ ≤ σ.dim s := card_le_dim_of_adjoin_eq_top top card free
  have constant :
      Module.finrank F K * (σ (s + 1) + σ (s + 1) * σ (s + 1) + 1) ^ Fintype.card τ ≤
        σ (s + 16) := by
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact ⟨finite, finrank_le.trans (Nat.mul_le_mul_right _ constant)⟩
include free in
theorem Size.exists_mul_mem_smallPolyValues_of_mem_span [Fintype τ] (hσ : σ.Absorbs id)
    (subset : range b ⊆ range y) {Φ : Finset K} (few : Φ.card ≤ σ (s + 6))
    (hΦ : ↑Φ ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range b)) :
    ∃ g ∈ smallPolyValues (σ (s + 34)) (algebraMap k K '' S ∪ range b), g ≠ 0 ∧
      ∀ f, (∀ O : ValuationSubring K, O.IsOver k → f ∈ Submodule.span O Φ) →
        g * f ∈ smallPolyValues (σ (s + 38)) (algebraMap k K '' univ ∪ range y) := by
  set G := algebraMap k K '' S ∪ range b
  obtain ⟨_, finrank_le⟩ := finrank_le_of_adjoin_eq_top top card hy
  obtain ⟨c, le, primitive⟩ := exists_primitive_element_coeff_le_finrank
    (k := adjoin k (range b)) (adjoin_eq_top_of_adjoin_eq_top k top)
  let θ := PowerBasis.ofAdjoinSimpleEqTop (.of_finite ..) primitive
  have c_le (i) : c i ≤ σ (s + 1) := by grw [le, finrank_top', finrank_le]
  have degree : θ.dim ≤ σ (s + 1) := θ.finrank.ge.trans finrank_le
  let v := θ.basis
  let w := v.traceDual
  have small (i) : v i ∈ smallPolyValues (σ (s + 4)) (range y) := by
    simpa [v, θ] using by (focus have := (i.2.le.trans degree); open Size in ((try unfold smallPolysOver at *); (with_reducible apply pow_mem_smallPolyValues); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply natCast_mem_smallPolyValues); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have dual : ∀ i, w i ∈ smallPolyRoots (σ (s + 23)) G := traceDual_mem_smallPolyRoots
    union_subset_range_algebraMap_adjoin hσ (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    fun i ↦ smallPolyValues_mono le_rfl (by (focus open Size in ((with_reducible refine Set.range_subset_iff.2 ?_); (with_reducible intro _); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (small i)
  have products (p : Φ × _) : p.1 * w p.2 ∈ smallPolyRoots (σ (s + 33)) G := by (focus have := (hΦ p.1.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨g, g_small, ne, -, clears⟩ :=
    exists_mul_mem_polesLE_of_mem_smallPolyRoots (d := σ (s + 34)) products (by (focus (with_reducible apply GrowthScale.mul_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  refine ⟨g, g_small, ne, fun f bound ↦ ?_⟩
  have poles (i) : g * f * w i ∈ polesLE k b (σ (s + 34)) := by
    intro O hO γ hγ cancels
    obtain ⟨_, c, a, rfl⟩ := Submodule.mem_span_set'.1 (bound O hO)
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]
    exact sum_mem fun j _ ↦ mul_mem (c j).2 (clears (a j, i) O hO γ hγ cancels)
  have coordinates (i) :
      ↑(v.repr (g * f) i) ∈ smallPolyValues (σ (s + 36)) (algebraMap k K '' univ ∪ range b) := by
    obtain ⟨T, low : T.totalDegree ≤ σ (s + 34), trace⟩ :=
      (isTranscendenceBasis_of_mem_smallPolyRoots free top
        (range_subset_iff.2 hy)).exists_aeval_eq_trace
        (poles i)
    have T_small : T ∈ smallPolysOver (σ (s + 36)) univ τ :=
      mem_smallPolysOver_univ (by (focus have := (card_le_dim_of_adjoin_eq_top top card free); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) low
    rw [← v.traceDual_traceDual, w.traceDual_repr_apply]
    exact mem_smallPolyValues_iff_exists_aeval.2 ⟨T, T_small, trace⟩
  rw [← v.sum_repr (g * f)]
  exact sum_mem_smallPolyValues (by (focus apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) fun i _ ↦ mul_mem_smallPolyValues (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))) (by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind)))
end Generators
theorem Size.IsSmallFamily.mem_smallFractions {Y : Set K} {t : ℕ}
    (h : IsSmallFamily σ s S (insert a Y)) (hσ : σ.Absorbs id) (ha : a ∈ adjoin k Y)
    (le : s + 90 ≤ t := by omega) :
    a ∈ smallFractions (σ (s + 62)) (algebraMap k K '' smallPolyRoots (σ t) S ∪ Y) := by
  obtain ⟨n, card : n ≤ σ.dim s, x, rfl⟩ :=
    h.finite.exists_le_range_eq h.ncard_le (subset_insert ..)
  let E := adjoin k (range x)
  let y (i) : E := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  lift a to E using ha
  have family : IsSmallFamily σ (s + 10) S (insert a (range y)) :=
    .of_image E.val (by rwa [image_insert_eq, ← range_comp])
  have top : adjoin k (range y) = ⊤ := adjoin_range_coord_eq_top k x
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top
  obtain ⟨T, subset, basis⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have := ((finite_range y).subset subset).fintype
  let b : T → E := (↑)
  replace subset : range b ⊆ range y := by simpa [b]
  have members : range b ⊆ insert a (range y) := subset.trans (subset_insert ..)
  have root (w) (hw : w ∈ insert a (range y)) :
      w ∈ smallPolyRoots (σ (s + 20)) (algebraMap k E '' S ∪ range b) :=
    family.mem_smallPolyRoots_of_isAlgebraic members hw (basis.isAlgebraic_field.isAlgebraic w)
  obtain ⟨g, g_small, ne, clears⟩ := exists_mul_mem_smallPolyValues_of_mem_span (Φ := {a}) top
    (card := by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (hy := fun i ↦ root _ (.inr ⟨i, rfl⟩)) basis.1 hσ subset
    (few := σ.one_le _) (hΦ := by simpa using root a (.inl rfl))
  have denominator : g ∈ smallPolyValues (σ (s + 54)) (algebraMap k E '' S ∪ insert a (range y)) :=
    smallPolyValues_mono le_rfl (by gcongr) g_small
  have degree : g * a ∈ smallPolyValues (σ (s + 58)) (algebraMap k E '' univ ∪ range y) :=
    clears a fun _ _ ↦ Submodule.subset_span (by simp)
  have numerator : g * a ∈
      smallPolyValues (σ (s + 62)) (algebraMap k E '' smallPolyRoots (σ t) S ∪ range y) :=
    family.mem_smallPolyValues_smallPolyRoots hσ (subset_insert ..) (by (focus have := (denominator); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; refine mem_smallPolyValues_of_mem ?_; simp [*]))) degree
  have constants : S ⊆ smallPolyRoots (σ t) S := by (focus open Size in ((try unfold smallPolysOver at *); intro _ _; refine mem_smallPolyRoots_of_mem ?_; assumption))
  exact map_mem_smallFractions (algebraMap E K) (mapsTo_iff_image_subset.2 image_union_range.le)
    ⟨_, numerator, g, smallPolyValues_mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by gcongr) g_small, ne.isUnit, rfl⟩
end
end

-- Lib.Chevalley.Group.Bruhat
section
open Matrix IsLocalRing
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R k : Type} [CommRing R] [Field k] {ν ρ : Fin H.rank → ℤ}
  {Λ : AddSubgroup (Fin H.rank → ℤ)} {z : Fin n → R}
theorem mulVec_indicator_of_graded {M : Matrix (Fin n) (Fin n) R}
    (graded : ∀ i j, H.wt i - H.wt j ∉ Λ → M i j = 0) :
    M *ᵥ {j | H.wt j ∈ Λ}.indicator z = {i | H.wt i ∈ Λ}.indicator (M *ᵥ z) :=
  mulVec_indicator _ (fun i j ne ↦ by
    simpa using add_mem_cancel_left (y := H.wt j) (not_imp_comm.1 (graded i j) ne)) z
theorem indicator_sub_mem_nilradical (meets : z - H.coweight R ν ∈ H.nilradical R ρ ⊤) :
    {i | H.wt i ∈ Λ}.indicator z - H.coweight R ν ∈ H.nilradical R ρ Λ := by
  intro i hi
  by_cases mem : H.wt i ∈ Λ
  · simpa [mem] using meets i (by simpa [mem] using hi)
  · simp [mem, coweight_apply_eq_zero (ne_of_mem_of_not_mem Λ.zero_mem mem).symm]
theorem IsLargeCharacteristic.exists_bruhat_of_mulVec_sub_mem_nilradical [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (hν : H.IsRegular ν) {g : GL (Fin n) R}
    (hg : g ∈ H.gradedAut R Λ) (hz : z ∈ H.weightSpace R {α | 0 ≤ α ⬝ᵥ ν})
    (meets : g.1 *ᵥ z - H.coweight R 1 ∈ H.nilradical R ρ ⊤) :
    ∃ u ∈ H.unipotentRadical R ρ Λ, ∃ s w, H.Induces s w ∧
    ∃ u' ∈ H.unipotentRadical R ν Λ, g = u * s * u' := by
  obtain ⟨u, hu, u_eq⟩ := hR.exists_mulVec_coweight_one_eq (indicator_sub_mem_nilradical meets)
  have regular (i : Fin n) := hR.isUnit_degree_one (i := i)
  set h := H.coweight R 1
  let k := g⁻¹ * u
  have aut : k ∈ H.autGroup R := (mul_mem (inv_mem hg) (unipotentRadical_le_gradedAut hu)).1
  have part : k.1 *ᵥ h = {j | H.wt j ∈ Λ}.indicator z := by
    rw [Units.val_mul, ← mulVec_mulVec, u_eq, add_sub_cancel, ← mulVec_indicator_of_graded hg.2,
      mulVec_mulVec, g.inv_mul, one_mulVec]
  have borel : k.1 *ᵥ h ∈ H.weightSpace R {α | α ∈ Λ ∧ 0 ≤ α ⬝ᵥ ν} :=
    part ▸ fun i hi ↦ Set.indicator_apply_eq_zero.2 fun mem ↦ hz i (hi ⟨mem, ·⟩)
  have bracket : ⁅h, k.1 *ᵥ h⁆ ∈ H.nilradical R ν Λ := fun i hi ↦ by
    rw [coweight_lie_apply]
    by_cases zero : H.wt i = 0
    · simp [degree, zero]
    · exact mul_eq_zero_of_right _ (borel i fun mem ↦ hi ⟨mem.1, mem.2.lt_of_ne' (hν i zero)⟩)
  let M := (H.nilradical R ν Λ).comap k.1.mulVecLin
  have lie_mem (y) : ⁅h, y⁆ ∈ M ↔ ⁅k.1 *ᵥ y, k.1 *ᵥ h⁆ ∈ H.nilradical R ν Λ := by
    simp [M, aut.mulVec_lie, Submodule.lie_mem_comm]
  obtain ⟨x, x_eq : k.1 *ᵥ x = h⟩ := mulVec_surjective_iff_isUnit.2 k.isUnit h
  obtain ⟨m, hm : m ∈ M, toral : x + m ∈ H.weightSpace R {0}⟩ := exists_add_mem_cartan regular
    (fun y hy ↦ (lie_mem y).2 (lie_mem_nilradical hy borel)) ((lie_mem x).2 (by rwa [x_eq]))
  obtain ⟨u', hu', moves : u'.1 *ᵥ h = h + k.1 *ᵥ m⟩ := hR.exists_mulVec_coweight_one_eq hm
  have central (x) (commute : ⁅h, x⁆ = 0) : x ∈ H.weightSpace R {0} :=
    mem_weightSpace_zero_of_lie_eq_zero regular commute
  obtain ⟨w, induces : H.Induces (u'⁻¹ * k) w⟩ := hR.exists_induces_of_mulVec_eq
    (mul_mem (inv_mem (unipotentRadical_le_gradedAut hu').1) aut) toral central
    (by rw [Units.val_mul, ← mulVec_mulVec, mulVec_add, x_eq, ← moves, mulVec_mulVec, u'.inv_mul,
      one_mulVec])
  exact ⟨u, hu, _, _, induces.inv, u'⁻¹, inv_mem hu', by simp [k, mul_assoc]⟩
theorem IsLargeCharacteristic.killingPerp_nilradical_le (hR : H.IsLargeCharacteristic R) :
    H.killingPerp (H.nilradical R ν ⊤) ≤ H.weightSpace R {α | 0 ≤ α ⬝ᵥ ν} :=
  fun _ perp ↦ hR.killing_mulVec_mem_weightSpace_iff.1 fun i pos ↦ by
    simpa using H.mem_killingPerp.1 perp _
      (single_mem_nilradical (i := i) trivial (by simpa [degree] using pos) 1)
theorem IsRegular.isRoot_charpoly_ad (hν : H.IsRegular ν)
    (hz : z ∈ H.weightSpace R {α | 0 ≤ α ⬝ᵥ ν}) (i : Fin n) :
    (H.ad R z).charpoly.IsRoot (H.ad R z i i) := by
  have triangular (i j) (ne : i ≠ j) (le : H.degree ν i ≤ H.degree ν j) : H.ad R z i j = 0 := by
    refine ad_apply_eq_zero fun k occurs ↦ hz k fun nonneg : 0 ≤ H.degree ν k ↦ ?_
    have zero : H.degree ν k = 0 := by
      linarith [degree_add_degree (ν := ν) (H.wt_eq_add k j i occurs)]
    obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff k).1 (by_contra (hν k · zero))
    simp [H.c_ω, ne] at occurs
  rw [charpoly_eq_prod_of_raises_degree _ triangular, Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
theorem IsLargeCharacteristic.killing_coweight_mem (hR : H.IsLargeCharacteristic R)
    (hρ : H.IsRegular ρ) (perp : z ∈ H.killingPerp (H.nilradical R ρ ⊤))
    {I : AddSubgroup R} (eigenvalue : ∀ c, (H.ad R z).charpoly.IsRoot c → c ∈ I) :
    H.coweight R ν ⬝ᵥ H.killing R *ᵥ z ∈ I := by
  have diagonal (i) : H.ad R z i i ∈ I :=
    eigenvalue _ (hρ.isRoot_charpoly_ad (hR.killingPerp_nilradical_le perp) i)
  rw [H.dotProduct_killing_mulVec_eq_trace, ad_coweight]
  exact sum_mem fun i _ ↦ by simpa using zsmul_mem (diagonal i) (H.degree ν i)
theorem IsLargeCharacteristic.exists_orthogonal_of_isNilpotent (hk : H.IsLargeCharacteristic k)
    (hρ : H.IsRegular ρ) {V : Submodule k (Fin n → k)}
    (nilpotent : ∀ v ∈ V, IsNilpotent (H.ad k v)) :
    ∃ y ∈ H.killingPerp V, y - H.coweight k 1 ∈ H.nilradical k ρ ⊤ := by
  have dual := H.killingPerp_killingPerp hk.isUnit_killing
  have mem : H.coweight k 1 ∈ H.nilradical k ρ ⊤ ⊔ H.killingPerp V := by
    refine (dual _).le (H.mem_killingPerp.2 fun z hz ↦ ?_)
    have inside : z ∈ V := (dual V).le (H.killingPerp_antitone le_sup_right hz)
    have zero (c) (root : (H.ad k z).charpoly.IsRoot c) : c = 0 := by
      simp_all [charpoly_eq_X_pow_of_isNilpotent (nilpotent z inside)]
    rw [H.killing_comm]
    exact hk.killing_coweight_mem hρ (H.killingPerp_antitone le_sup_left hz) (I := ⊥) zero
  obtain ⟨x, hx, y, hy, sum⟩ := Submodule.mem_sup.1 mem
  exact ⟨y, hy, by simpa [← sum]⟩
theorem IsLargeCharacteristic.exists_bruhat (hk : H.IsLargeCharacteristic k) (hρ : H.IsRegular ρ)
    (hν : H.IsRegular ν) {g : GL (Fin n) k} (hg : g ∈ H.gradedAut k Λ) :
    ∃ u ∈ H.unipotentRadical k ρ Λ, ∃ s w, H.Induces s w ∧
    ∃ u' ∈ H.unipotentRadical k ν Λ, g = u * s * u' := by
  have nilpotent : ∀ v ∈ (H.nilradical k ν ⊤).map g.1.mulVecLin, IsNilpotent (H.ad k v) := by
    rintro _ ⟨v, hv, rfl⟩
    exact (H.isNilpotent_ad_mulVec_iff hg.1).2 ⟨n, ad_pow_eq_zero_of_mem_nilradical hv⟩
  obtain ⟨y, orthogonal, meets⟩ := hk.exists_orthogonal_of_isNilpotent hρ nilpotent
  obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
  have perp : z ∈ H.killingPerp (H.nilradical k ν ⊤) := H.mem_killingPerp.2 fun v hv ↦ by
    rw [← hg.1.mulVec_dotProduct_killing _ _ g.isUnit]
    exact H.mem_killingPerp.1 orthogonal _ ⟨v, hv, rfl⟩
  exact hk.exists_bruhat_of_mulVec_sub_mem_nilradical hν hg
    (hk.killingPerp_nilradical_le perp) meets
theorem IsLargeCharacteristic.exists_mapsFiltration (hR : H.IsLargeCharacteristic R) {π : R →+* k}
    (onto : Function.Surjective π) (hρ : H.IsRegular ρ) (ν) {g : GL (Fin n) R}
    (hg : g ∈ H.gradedAut R Λ) :
    ∃ u ∈ H.unipotentRadical R ρ Λ, ∃ c η, g = u * c ∧ H.MapsFiltration ν η (c.map π) := by
  obtain ⟨τ, hτ, side : H.SameSide τ ν⟩ := H.exists_isRegular_sameSide ν
  obtain ⟨u₀, hu₀, s, w, hs : H.Induces s w, u', hu', eq : g.map π = u₀ * s * u'⟩ :=
    (hR.map π).exists_bruhat hρ hτ (map_mem_gradedAut π hg)
  obtain ⟨u, hu, rfl⟩ := hR.unipotentRadical_le_map onto hu₀
  refine ⟨u, hu, u⁻¹ * g, w ν, by simp, ?_⟩
  simpa [eq, mul_assoc] using (hs.mapsFiltration ν).mul (unipotentRadical_le_parabolic side hu').2
theorem MapsFiltration.exists_mulVec_sub_mem_nilradical [IsLocalRing R] {g : GL (Fin n) R} {η}
    (maps : H.MapsFiltration (-ν) η (g.map (residue R))) (h : Fin n → R) :
    ∃ z ∈ H.weightSpace R {α | 0 ≤ α ⬝ᵥ ν}, g.1 *ᵥ z - h ∈ H.nilradical R η ⊤ := by
  let N := of fun i j ↦ if H.degree ν j < 0 ∧ H.degree η i ≤ 0 then 0 else g.1 i j
  have close (i j) : (N - g.1) i j ∈ maximalIdeal R := by
    by_cases block : H.degree ν j < 0 ∧ H.degree η i ≤ 0
    · simpa [N, block] using (residue_eq_zero_iff _).1 (maps i j (by grind [degree_neg]))
    · simp [N, block]
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2
    (isUnit_of_sub_mem (ringJacobson_eq_maximalIdeal R).ge close) h
  let z (j) := if H.degree ν j < 0 then 0 else y j
  refine ⟨z, fun j neg ↦ ite_eq_left (not_le.1 neg), fun i hi ↦ ?_⟩
  have lower : H.degree η i ≤ 0 := by simpa [degree] using hi
  simp [mulVec, dotProduct, z, N, lower]
theorem IsLargeCharacteristic.exists_mul_normalizes_torus [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) {g : GL (Fin n) R} (hg : g ∈ H.gradedAut R Λ) :
    ∃ e ∈ H.elementaryGroup (H.weightSpace R Λ), ∃ w, H.Induces (e * g) w := by
  obtain ⟨a, ha, c, η, rfl, maps⟩ :=
    hR.exists_mapsFiltration residue_surjective isRegular_one (-1) hg
  obtain ⟨z, hz, meets⟩ := maps.exists_mulVec_sub_mem_nilradical (H.coweight R 1)
  obtain ⟨v, hv, s, w, hs : H.Induces s w, u, hu, rfl⟩ :=
    hR.exists_bruhat_of_mulVec_sub_mem_nilradical isRegular_one
      ((mul_mem_cancel_left (unipotentRadical_le_gradedAut ha)).1 hg) hz meets
  set g := a * (v * s * u) with g_eq
  have le {ν} := unipotentRadical_le_elementaryGroup (H := H) (R := R) (ν := ν) (Λ := Λ)
  have elementary : g * u * g⁻¹ * a * v ∈ H.elementaryGroup (H.weightSpace R Λ) :=
    mul_mem (mul_mem (conj_mem_elementaryGroup_of_mem_gradedAut hg (le hu)) (le ha)) (le hv)
  exact ⟨_, inv_mem elementary, w, by simpa [g_eq, mul_assoc]⟩
end ChevalleyLattice
end

-- Lib.Chevalley.RootSys.ReflectionGroup
section
open Matrix
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {M : Type} [Monoid M] {σ : Fin n → M} {i j : Fin n}
  {a : Fin H.rank} {w : H.weylGroup} {η : Fin H.rank → ℤ} {N : Set (Fin H.rank → ℤ)}
variable (H N) in
abbrev vanishingRoots : Set (Fin n) := {i | ∀ ν ∈ N, H.degree ν i = 0}
variable (H N η) in
abbrev rootsOfDegreeOne : Set (Fin n) := {j ∈ H.vanishingRoots N | H.degree η j = 1}
@[simp] theorem reflection_reflection (ν) : ((reflection H i)) (((reflection H i)) ν) = ν := ((reflection H i)).1.left_inv ν
@[simp] theorem reflection_oppositeRoot : (reflection H (H.oppositeRoot i)) = (reflection H i) :=
  Subtype.ext <| LinearEquiv.ext fun ν ↦ by simp [reflection_apply, coroot_oppositeRoot]
theorem reflection_smul_mul (w : H.weylGroup) (i) : (reflection H (w • i)) * w = w * (reflection H i) :=
  Subtype.ext <| LinearEquiv.ext fun ν ↦ by simp [reflection_apply, -zsmul_eq_mul]
theorem wt_ne_zero_of_degree_eq_one (one : H.degree η i = 1) : H.wt i ≠ 0 :=
  wt_ne_zero_of_degree_ne_zero (one.trans_ne one_ne_zero)
theorem apply_eq_self_of_mem (hw : w ∈ (reflectionGroup H (vanishingRoots H N))) {ν} (hν : ν ∈ N) : w ν = ν :=
  apply_eq_self_of_degree_eq_zero hw fun _ ↦ (· ν hν)
theorem reflection_induction_insert {P : H.weylGroup → Prop} (hη : η ∈ H.minuscule) (hw : w ∈ (reflectionGroup H (vanishingRoots H N)))
    (base : ∀ g ∈ (reflectionGroup H (vanishingRoots H (insert η N))), P g)
    (mul : ∀ w ∈ (reflectionGroup H (vanishingRoots H N)), ∀ j ∈ H.rootsOfDegreeOne η N, P w → P ((reflection H j) * w)) : P w := by
  suffices ∀ g ∈ (reflectionGroup H (vanishingRoots H (insert η N))), P (g * w) by simpa using this 1 (one_mem _)
  refine reflection_induction
    (P := fun u => ∀ g ∈ H.reflectionGroup (H.vanishingRoots (insert η N)), P (g * u))
    hw (by simpa only [mul_one] using base) ?_
  rintro w hw i hi - ih g hg
  wlog nonneg : 0 ≤ H.degree η i generalizing i
  · simpa using this (H.oppositeRoot i) (by simpa) (by
      rw [degree_oppositeRoot]
      exact neg_nonneg.mpr (le_of_not_ge nonneg))
  rw [← mul_assoc]
  obtain zero | one : H.degree η i = 0 ∨ H.degree η i = 1 := by grind [le_of_abs_le (hη i)]
  · exact ih _ (mul_mem hg (reflection_mem (by simpa [zero])))
  have value (ν) (hν : ν ∈ insert η N) : H.degree ν (g • i) = H.degree ν i := by
    rw [← degree_apply_smul g ν i, apply_eq_self_of_mem hg hν]
  have mem : g • i ∈ H.rootsOfDegreeOne η N :=
    ⟨fun ν hν ↦ (value ν (.inr hν)).trans (hi ν hν), (value η (.inl rfl)).trans one⟩
  have le : (reflectionGroup H (vanishingRoots H (insert η N))) ≤ (reflectionGroup H (vanishingRoots H N)) := reflectionGroup_mono fun _ zero ν hν ↦ zero ν (.inr hν)
  rw [← reflection_smul_mul, mul_assoc]
  exact mul _ (mul_mem (le hg) hw) _ mem (ih g hg)
theorem degree_one_reflection_smul_pos (pos : 0 < H.degree 1 i) (ne : i ≠ H.simpleRoot a) :
    0 < H.degree 1 ((reflection H (H.simpleRoot a)) • i) := by
  set j := (reflection H (H.simpleRoot a)) • i
  refine not_le.1 fun nonpos ↦ ne ?_
  have zero (b) (hb : b ≠ a) : H.wt i b = 0 := by
    have same : H.wt j b = H.wt i b := by
      simpa [degree, hb.symm] using degree_reflection_smul (H.simpleRoot a) i (Pi.single b 1)
    grind [H.wt_mem_uIcc_degree_one i b, H.wt_mem_uIcc_degree_one j b, Set.mem_uIcc]
  obtain ⟨c, multiple⟩ : ∃ c, H.wt i = Pi.single a c := ⟨_, Function.eq_update_iff.2 ⟨rfl, zero⟩⟩
  have value (ν) : H.degree ν i = c * H.degree ν (H.simpleRoot a) := by simp [degree, multiple]
  have le := le_of_abs_le (H.abs_degree_coroot_le_three (H.simpleRoot a) i)
  rw [value, degree_coroot_self (by simp)] at le
  obtain rfl : c = 1 := by
    simp [value] at pos
    omega
  exact H.eq_of_wt_eq _ _ (by simpa) (by simp [multiple])
variable (w) in
def chamberDist : ℕ := (H.form (w 1 - 1) (w 1 - 1)).toNat
theorem chamberDist_lt (pos : 0 < H.degree 1 i) (neg : H.degree (w 1) i < 0) :
    chamberDist ((reflection H i) * w) < chamberDist w := by
  have higher : H.form (w 1) 1 < H.form (((reflection H i) * w) 1) 1 := form_lt_form_reflection pos neg
  have nonneg := H.form_self_nonneg (((reflection H i) * w) 1 - 1)
  simp only [chamberDist, form_sub_self, form_map_map] at nonneg ⊢
  omega
variable (σ) in
noncomputable def word (w : H.weylGroup) : M :=
  if h : ∃ a, w 1 a < 0 then
    σ (H.simpleRoot h.choose) * word ((reflection H (H.simpleRoot h.choose)) * w) else 1
termination_by chamberDist w
decreasing_by exact chamberDist_lt (by simp) (by simpa using h.choose_spec)
variable (H σ) in
structure IsReflectionFamily : Prop where
  mul_self : ∀ i, σ i * σ i = 1
  conj : ∀ i {j}, H.wt j ≠ 0 → σ ((reflection H i) • j) * σ i = σ i * σ j
theorem isReflectionFamily_reflection : H.IsReflectionFamily H.reflection :=
  ⟨fun _ ↦ mul_inv_cancel _, fun i j _ ↦ reflection_smul_mul ((reflection H i)) j⟩
namespace IsReflectionFamily
variable (family : H.IsReflectionFamily σ)
include family
theorem apply_oppositeRoot (root : H.wt i ≠ 0) : σ (H.oppositeRoot i) = σ i := by
  have opposite : (reflection H i) • i = H.oppositeRoot i :=
    smul_eq_iff.2 ⟨by simp [degree_reflection_self], root.elim⟩
  simpa [opposite, mul_assoc, family.mul_self] using (have eqStep1 := family.conj i root; congr(($eqStep1) * σ i))
theorem word_mul (root : H.wt i ≠ 0) : word σ ((reflection H i) * w) = σ i * word σ w := by
  wlog pos : 0 < H.degree 1 i generalizing i
  · simpa [family.apply_oppositeRoot root] using
      this (i := H.oppositeRoot i) (by simpa) (by
        rw [degree_oppositeRoot]
        exact neg_pos.mpr ((isRegular_one i root).lt_of_le (not_lt.mp pos)))
  clear root
  obtain ⟨N, lt, lt'⟩ : ∃ N, chamberDist w < N ∧ chamberDist ((reflection H i) * w) < N :=
    ⟨chamberDist w + chamberDist ((reflection H i) * w) + 1, by omega⟩
  induction N generalizing i w with | zero => omega | succ N ih => ?_
  have root : H.wt i ≠ 0 := wt_ne_zero_of_degree_ne_zero pos.ne'
  wlog neg : H.degree (w 1) i < 0 generalizing w
  ·
    have regular : H.degree (w 1) i ≠ 0 := isRegular_apply_one w i root
    have cancel : (reflection H i) * ((reflection H i) * w) = w := inv_mul_cancel_left ..
    have neg' : H.degree (((reflection H i) * w) 1) i < 0 := by
      simpa [degree_reflection_self] using regular.lt_of_le' (not_lt.1 neg)
    rw [← cancel, this lt' (by rwa [cancel]) neg', cancel, ← mul_assoc, family.mul_self, one_mul]
  have simple : ∃ a, w 1 a < 0 := by
    by_contra! dominant
    exact neg.not_ge <| dotProduct_nonneg_of_nonneg
      (fun a ↦ ((Set.uIcc_of_le pos.le).le (H.wt_mem_uIcc_degree_one i a)).1) dominant
  rw [word.eq_1 (w := w), dite_eq_left simple]
  have low := simple.choose_spec
  set a := H.simpleRoot simple.choose
  obtain rfl | ne := eq_or_ne i a
  · rw [← mul_assoc, family.mul_self, one_mul]
  let k := (reflection H a) • i
  have pos_a : 0 < H.degree 1 a := by simp [a]
  have pos_k : 0 < H.degree 1 k := degree_one_reflection_smul_pos pos ne
  have swap : (reflection H k) * ((reflection H a) * w) = (reflection H a) * ((reflection H i) * w) := by
    rw [← mul_assoc, reflection_smul_mul, mul_assoc]
  have first : chamberDist ((reflection H a) * w) < chamberDist w := chamberDist_lt pos_a (by simpa [a])
  have second : chamberDist ((reflection H i) * w) < chamberDist w := chamberDist_lt pos neg
  have third : chamberDist ((reflection H k) * ((reflection H a) * w)) < chamberDist ((reflection H a) * w) :=
    chamberDist_lt pos_k (by simpa [k])
  calc word σ ((reflection H i) * w) = σ a * word σ ((reflection H a) * ((reflection H i) * w)) := by
        rw [ih pos_a (by omega) (by grind), ← mul_assoc, family.mul_self, one_mul]
    _ = σ a * (σ k * word σ ((reflection H a) * w)) := by rw [← swap, ih pos_k (by omega) (by omega)]
    _ = σ i * (σ a * word σ ((reflection H a) * w)) := by
        have back : (reflection H a) • k = i := inv_smul_smul ((reflection H a)) i
        rw [← mul_assoc, ← family.conj a (by simpa [k]), back, mul_assoc]
theorem exists_monoidHom : ∃ ρ : H.weylGroup →* M, ∀ i, H.wt i ≠ 0 → ρ ((reflection H i)) = σ i := by
  have one : word σ (1 : H.weylGroup) = 1 := by simp [word]
  have map_mul (u w : H.weylGroup) : word σ (u * w) = word σ u * word σ w :=
    reflection_induction (P := fun g => word σ (g * w) = word σ g * word σ w)
      (mem_reflectionGroup_univ u) (by simp [one]) fun u _ i _ root ih ↦ by
      simp [mul_assoc, family.word_mul root, ih]
  exact ⟨⟨⟨_, one⟩, map_mul⟩, fun i root ↦ by simpa [one] using family.word_mul (w := 1) root⟩
end IsReflectionFamily
theorem eq_of_sameSide {u : H.weylGroup} (side : H.SameSide (u 1) (w 1)) : u = w := by
  have product (g) : word H.reflection g = g :=
    reflection_induction (P := fun v => word H.reflection v = v)
      (mem_reflectionGroup_univ g) (by rw [word]; simp) fun g _ i _ root ih ↦ by
      rw [isReflectionFamily_reflection.word_mul root, ih]
  obtain ⟨g, rfl : u * g = w⟩ := mul_left_surjective u w
  have dominant (a) : 0 ≤ g 1 a := by simpa using side (u • H.simpleRoot a)
  rw [← product g, word, dite_eq_right (by simpa using dominant), mul_one]
variable (H) in
theorem exists_stabilizer_le_reflectionGroup (z : (Fin H.rank → ℤ) →+ ℚ) :
    ∃ κ, ∀ w : H.weylGroup, z (w κ) = z κ → w ∈ H.reflectionGroup {i | z (H.coroot i) = 0} := by
  obtain ⟨u, largest⟩ := Finite.exists_max fun u : H.weylGroup ↦ z (u 1)
  have sign (v : H.weylGroup) (same : z (v 1) = z (u 1)) (i) :
      0 ≤ H.degree (v 1) i * z (H.coroot i) := by
    simpa [reflection_apply, same, ← zsmul_eq_mul] using largest ((reflection H i) * v)
  refine ⟨u 1, fun w same ↦ ?_⟩
  obtain ⟨v, hv, near⟩ :=
    H.exists_mem_reflectionGroup_sameSide (w (u 1)) (u 1) {i | z (H.coroot i) = 0}
  have fixes : z ((v * w * u) 1) = z (u 1) :=
    reflection_induction (P := fun g => z (g (w (u 1))) = z (u 1))
      hv same fun v _ i (zero : _ = _) _ ih ↦ by
      simpa [reflection_apply, zero, -zsmul_eq_mul] using ih
  have side : H.SameSide (u 1) ((v * w * u) 1) := fun i _ pos ↦ not_lt.1 fun neg ↦ by
    have nonneg : 0 ≤ z (H.coroot i) := nonneg_of_mul_nonneg_right (sign u rfl i) (mod_cast pos)
    have nonpos : z (H.coroot i) ≤ 0 := nonpos_of_mul_nonneg_right (sign _ fixes i) (mod_cast neg)
    exact neg.not_ge (near i (nonpos.antisymm nonneg) pos)
  obtain rfl : v = w⁻¹ := by simpa [mul_eq_one_iff_eq_inv] using eq_of_sameSide side
  simpa using hv
variable (H N) in
theorem exists_stabilizer_le_of_apply_eq (y : (Fin H.rank → ℤ) →+ ℂ) : ∃ κ, ∀ w : H.weylGroup,
    (∀ ν ∈ N, w ν = ν) → y (w κ) = y κ → w ∈ H.reflectionGroup {i ∈ (vanishingRoots H) N | y (H.coroot i) = 0} := by
  let Y : (Fin H.rank → ℤ) →+ (N → ℂ) × ℂ := .prod
    (AddMonoidHom.pi fun ν ↦ (Int.castAddHom ℂ).comp (H.form.flip ν).toAddMonoidHom) y
  obtain ⟨f, generic⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun i : {i // Y (H.coroot i) ≠ 0} ↦ Y (H.coroot i)) (·.2)
  obtain ⟨κ, stabilizer⟩ := H.exists_stabilizer_le_reflectionGroup (f.toAddMonoidHom.comp Y)
  refine ⟨κ, fun w fixes same ↦ ?_⟩
  have pairing (ν : N) : H.form (w κ) ν = H.form κ ν := by rw [← form_map_map w κ, fixes ν ν.2]
  have keeps : Y (w κ) = Y κ := by simp [Y, AddMonoidHom.pi, pairing, same]
  refine reflectionGroup_mono (fun i zero ↦ ?_) (stabilizer w (congrArg f keeps))
  replace zero : Y (H.coroot i) = 0 := by_contra (generic ⟨i, ·⟩ zero)
  simpa [Y, funext_iff, form_coroot_eq_zero_iff] using zero
theorem mem_reflectionGroup_of_apply_eq (fixes : w η = η) :
    w ∈ H.reflectionGroup (H.wt ⁻¹' AddSubgroup.perp η) := by
  obtain ⟨κ, stabilizer⟩ := H.exists_stabilizer_le_of_apply_eq {η} 0
  simpa using! stabilizer w (by simpa) rfl
theorem mem_reflectionGroup_singleton {y : (Fin H.rank → ℤ) →+ ℂ} (root : H.wt i ≠ 0)
    (zero : y (H.coroot i) = 0) (ne : y (H.coroot j) ≠ 0) (hw : w ∈ H.reflectionGroup {i, j})
    (fixes : y (w 1) = y 1) : w ∈ H.reflectionGroup {i} := by
  obtain ⟨a, b, eq⟩ : ∃ a b : ℤ, w 1 = 1 - a • H.coroot i - b • H.coroot j := by
    simpa [Set.image_pair, AddSubgroup.mem_closure_pair, sub_sub, eq_sub_iff_add_eq, add_comm,
      -zsmul_eq_mul] using neg_mem (apply_sub_mem_closure hw 1)
  obtain rfl : b = 0 := by simpa [eq, zero, ne, -zsmul_eq_mul] using fixes
  rw [zero_smul, sub_zero] at eq
  have norm : a = 0 ∨ H.degree 1 i = a := by
    have expand := H.form_sub_smul_coroot 1 a i
    rw [← eq, form_map_map, eq_comm] at expand
    simpa [sub_eq_zero, (form_coroot_pos root).ne'] using expand
  obtain ⟨u, hu, same⟩ : ∃ u ∈ H.reflectionGroup {i}, w 1 = u 1 := by
    obtain zero | height := norm
    · exact ⟨1, one_mem _, by simp [eq, zero]⟩
    · exact ⟨(reflection H i), reflection_mem rfl, by rwa [← height] at eq⟩
  have equal : w = u := eq_of_sameSide fun _ _ pos ↦ by simpa [same] using pos.le
  exact equal ▸ hu
end ChevalleyLattice
end
