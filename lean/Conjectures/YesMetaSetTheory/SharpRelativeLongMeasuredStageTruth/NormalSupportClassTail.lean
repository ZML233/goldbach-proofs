import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassDiagonal

/-! # 正规测度大集在长支撑末商中包含原种子 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- Each support index has an actual seed in the image of the given measure-one set.
    The seed cannot lie below its index. -/
theoremₛ nm_class_image_large_seed_l {ω κ ℓ U H Y : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (above : M.mem ω κ)
    (oℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U) (large : M.mem H U)
    (image : Nm_class_image_d C ω κ ℓ U H Y) :
    ∀ i, M.mem i ℓ → ∃ x, M.mem x Y ∧ ¬ M.mem x i := by
  obtain_dep ⟨A, row⟩ := image
  have κA := A.elementary.1.1.input_mem_of_pairMember A.critical_row
  have HA := A.elementary.1.1.input_mem_of_pairMember row
  obtain_dep ⟨_, _, _, _, T, _, terms, edge, eqv, quotient, encoded, _, _, _, bij, iso⟩ := A.stage
  have atom a b x y (ax : Rd_entry_d a x A.collapse) (by₀ : Rd_entry_d b y A.collapse) :
      Rd_entry_d a b T ↔ M.mem x y :=
    (iso.relation_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw encoded A.target_model.1 ax by₀).trans
      ⟨fun h => ((A.target_model.2 x y).mp h).2.2,
        fun h => (A.target_model.2 x y).mpr
          ⟨bij.1.1.output_mem_of_pairMember ax, bij.1.1.output_mem_of_pairMember by₀, h⟩⟩
  obtain_dep ⟨table, rows, seed, increasing⟩ := nm_seed_table_l (ZFC.models_zf_l C) hw oκ above oℓ
    A.space A.functionSpace (A.source_transitive_l κ κA) A.equalRows measure.ultra.1.2.1
    terms edge eqv quotient bij.1.1 atom
  obtain_dep ⟨u, term, constant⟩ := nm_ground_term_l (ZFC.models_zf_l C) (ℓ := ℓ) hw A.functionSpace HA
  have uY := (A.ground H u Y HA term constant).mp row
  have noDrop := nm_no_drop_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) oℓ rows increasing
  intro i hi
  obtain_dep ⟨x, _, ix⟩ := rows.2.2 i hi
  obtain_dep ⟨_, t, valid, point, a, ta, ax⟩ := (seed i x).mp ix
  obtain_dep ⟨f, s, j, ts, ji⟩ := point.1
  obtain_dep ⟨g, v, uv, const, _⟩ := constant
  have member : Nm_edge_d (ZFC.models_zf_l C) H t u := by
    refine ⟨f, s, g, v, ts, uv, ?_⟩
    intro p place cover _ b d tb ud
    obtain_dep ⟨c, ic⟩ := cover j i ji
    obtain_dep ⟨_, fp⟩ := place.1
    have cH := fp.output_mem_of_pairMember ic
    have dH : d = H := by
      obtain_dep ⟨g₁, v₁, z, uv₁, zd, _⟩ := ud
      obtain_dep ⟨g₂, v₂, _, uv₂, inG, _, _, _⟩ := term
      have fn := (A.functionSpace g).mp ((kpair_injective_l M uv₂ uv).1 ▸ inG)
      have value : Rd_entry_d z d g := (kpair_injective_l M uv₁ uv).1 ▸ zd
      exact fn.1.2 z d H value (const z (fn.input_mem_of_pairMember value))
    exact (point.2.2 p c b ic tb).symm ▸ dH.symm ▸ cH
  exact ⟨x, A.mem_of_edge_l hw ⟨a, ta, ax⟩ uY ⟨H, large, member⟩, noDrop i x ix⟩

end YesMetaZFC.SetTheory.LargeCardinal
