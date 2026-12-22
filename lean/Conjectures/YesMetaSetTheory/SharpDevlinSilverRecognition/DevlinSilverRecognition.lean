import Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness.DevlinDefGeneratedWitness
import Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness.DevlinFullLRealUniqueness
import Conjectures.YesMetaSetTheory.SharpDevlinOriginalCondensationNotConstructible.DevlinNonconstructibility
import Conjectures.YesMetaSetTheory.SharpDevlinSilverRecognition.DevlinSilverRigidity

/-! # Devlin 凝聚锐锋码、实际 Def 层与 Silver 不可分辨类 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ₀ κ₁ : M.Domain}
variable {source₀ : Sharp_remarkable_source_m ZC ω κ₀} {source₁ : Sharp_remarkable_source_m ZC ω κ₁}

/-- Two original cofinal condensations have the same nonconstructible real. Their
    full L Silver enumerations and successor maps coincide, and the original
    graphs on each uncountable Def layer are literally the same sets. The stage
    realizes the identical pure formula real on that common club. -/
theoremₛ sharp_devlin_silver_recognition_l (left : (Sharp_remarkable_l_shift_m ZC source₀)) (right : (Sharp_remarkable_l_shift_m ZC source₁))
    (wf : WellFounded M.mem) :
    source₀.real = source₁.real ∧ ¬ L_d source₀.real ∧
    left.generator = right.generator ∧ left.map = right.map ∧ left.critical = right.critical ∧
    ∀ a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}),
      let A := left.stages a
      let B := right.stages a
      A.U = B.U ∧ A.generator_graph = B.generator_graph ∧ A.generator_range = B.generator_range ∧
      A.graph = B.graph ∧
      Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l source₀.B) ω a.val A.U ∧
      Ideal.Oc_club_d a.val A.generator_range ∧
      ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A.generator_range ω ∧
      ∃ c R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c A.U R ∧ M.mem source₀.B A.U ∧
        Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c A.U source₀.B source₀.B A.generator_range ∧
        Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A.U R A.generator_range source₀.real ∧
        Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B.U R B.generator_range source₁.real ∧
        ∀ real, Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A.U R A.generator_range real → ¬ L_d real := by
  have sameReal := sharp_devlin_cofinal_real_unique_l ZC source₀ source₁ left right wf
  have outside := source₀.pure_real_not_constructible_l wf
  have sameGenerators := sharp_devlin_generator_eq_of_same_real_l left right wf sameReal
  have sameMap : left.map = right.map :=
    (left.successor_unique_l wf right.elementary (fun i j step => by
      simpa only [sameGenerators] using right.successor i j step)).symm
  have sameCritical : left.critical = right.critical := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) left.critical_ordinal right.critical_ordinal with eq | lt | gt
    · exact Subtype.ext eq
    · have fixed := right.critical_fixed left.critical lt
      have moved := left.critical_move
      rw [sameMap, fixed] at moved
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ moved).elim
    · have fixed := left.critical_fixed right.critical gt
      have moved := right.critical_move
      rw [← sameMap, fixed] at moved
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ moved).elim
  refine ⟨sameReal, outside, sameGenerators, sameMap, sameCritical, ?_⟩
  intro a
  let A := left.stages a
  let B := right.stages a
  have sameLayer : A.U = B.U := jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) A.layer B.layer
  have classRows (i x : M.Domain) : left.generator_relation i x ↔ right.generator_relation i x := by
    change (∃ oi : M.IsOrdinal i, (left.generator ⟨i, oi⟩).val = x) ↔
      (∃ oi : M.IsOrdinal i, (right.generator ⟨i, oi⟩).val = x)
    rw [sameGenerators]
  have sameGraph : A.generator_graph = B.generator_graph :=
    A.generator_graph_normal.1.1.1.2.1.1.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1
      B.generator_graph_normal.1.1.1.2.1.1 (fun i x =>
        (left.generator_graph_read_l a i x).trans
          ((and_congr Iff.rfl (classRows i x)).trans (right.generator_graph_read_l a i x).symm))
  have rangeOnB : M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A.generator_range B.generator_graph := sameGraph ▸ A.generator_graph_range
  have sameRange := rangeOnB.eq (ZFC.models_zf_l ZC).1 B.generator_graph_range
  have shiftRows (x y : M.Domain) : Rd_entry_d x y A.graph ↔ Rd_entry_d x y B.graph := by
    constructor
    · intro edge
      have hx := A.graph_fn.input_mem_of_pairMember edge
      let v : A.model.Domain := ⟨x, hx⟩
      let w : B.model.Domain := ⟨x, sameLayer ▸ hx⟩
      have same : A.into_l v = B.into_l w := Subtype.ext rfl
      exact (right.graph_read a w y).mpr (by
        rw [← sameMap, ← same]
        exact (left.graph_read a v y).mp edge)
    · intro edge
      have hx := B.graph_fn.input_mem_of_pairMember edge
      let v : A.model.Domain := ⟨x, sameLayer.symm ▸ hx⟩
      let w : B.model.Domain := ⟨x, hx⟩
      have same : A.into_l v = B.into_l w := Subtype.ext rfl
      exact (left.graph_read a v y).mpr (by
        rw [sameMap, same]
        exact (right.graph_read a w y).mp edge)
  have sameShift : A.graph = B.graph := A.graph_fn.1.1.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1 B.graph_fn.1.1 shiftRows
  obtain_dep ⟨defLayer, _, _, club, uncountable, _, _, _, _, c, R, mem, point, ind, code⟩ :=
    sharp_devlin_def_witness_of_full_l_l wf left a
  have rightCode : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B.U R B.generator_range source₁.real := by
    simpa only [← sameLayer, ← sameRange, ← sameReal] using code
  refine ⟨sameLayer, sameGraph, sameRange, sameShift, defLayer, club, uncountable,
    c, R, mem, point, ind, code, rightCode, ?_⟩
  intro real candidate hreal
  have sameCode := Sharp_pure_real_d.unique_l (ZFC.models_zf_l ZC) code candidate
  exact outside (sameCode.symm ▸ hreal)

end YesMetaZFC.SetTheory.InnerModel
