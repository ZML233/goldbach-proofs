import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Card.BoundedComparison
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefInternalInduction
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.SetPredicateDef
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # Devlin V.4.3 原 Def 图的最小移动点 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 模型内的自然数归纳只要求待固定的自然数属于原图定义域。
    在高度为 ω 的传递源层，ω 的成员已经足够启动归纳。 -/
private theoremₛ devlin_natural_fixed_in_source_l
    {ω A B cA RA cB RB j : M.Domain}
    (hw : M.IsOmega ω) (trA : M.TransitiveSet A) (trB : M.TransitiveSet B)
    (srcA : Smem_d (kp_pair_l (ZF.modelsKP Z)) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP Z)) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cA cB A B j) :
    ∀ n, M.mem n ω → M.mem n A → Rd_entry_d n n j := by
  let φ : UnarySchema 2 := ⟨closedₛ .imp (.mem .newest (.bound 2))
    (rd_entry0_m .newest .newest (.bound 1))⟩
  let ρ : Env M 2 := ⟨Fin.cases j (fun _ => A), fun _ => A⟩
  have read n : φ.denote ρ n ↔ M.mem n A → Rd_entry_d n n j := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1] <;> rfl
  have all : ∀ n, M.mem n ω → φ.denote ρ n := by
    apply hw.induction (fun n => φ.denote ρ n) (ZF.separation_exists_d Z φ ρ ω)
    · intro z empty
      apply (read z).mpr
      intro zA
      obtain_dep ⟨z', _, row⟩ := elem.1.1.2.2 z zA
      have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trA trB srcA srcB elem (n := 1)
        (Formula.forallMem .newest .falsum) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
        (.forallMem _ .falsum) ⟨fun _ => z, fun _ => z⟩ ⟨fun _ => z', fun _ => z'⟩ (fun _ => row)
      simp only [Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff] at transfer
      have same := Z.1.eq_of_same_members z' z (fun x => iff_of_false (transfer.mp empty x) (empty x))
      exact same ▸ row
    · intro n _ ih m next
      apply (read m).mpr
      intro mA
      have fixedPredecessor := (read n).mp ih (trA m mA n next.predecessor_mem)
      obtain_dep ⟨m', _, row⟩ := elem.1.1.2.2 m mA
      have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trA trB srcA srcB elem (n := 2)
        (KP.succ0_m .newest (.bound 1)) (by simp -implicitDefEqProofs)
        (KP.succ0_delta_l ..) ⟨Fin.cases m (fun _ => n), fun _ => n⟩
        ⟨Fin.cases m' (fun _ => n), fun _ => n⟩ (Fin.cases row (fun _ => fixedPredecessor))
      simp only [KP.succ0_sat_l Z.1] at transfer
      exact Structure.SuccessorOf.eq Z.1 (transfer.mp next) next ▸ row
  exact fun n nω => (read n).mp (all n nω)

/-- 取原图在给定小移动序数以下的最小非对角行。它严格上移，
    下方每个序数逐点固定，并有原超幂取迹所需的小基数界。 -/
theoremₛ sharp_devlin_def_stage_least_critical_l
    {ω α A B E cA RA cB RB j τ τ' κ : M.Domain}
    (hw : M.IsOmega ω)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP Z)) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP Z)) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cA cB A B j)
    (card : M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) κ α) (below : M.mem τ κ)
    (row : Rd_entry_d τ τ' j) (moved : τ' ≠ τ) :
    ∃ γ γ' ν, M.IsOrdinal γ ∧ M.MemberSubset γ τ ∧ M.mem γ κ ∧ M.mem ν κ ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) γ ν ∧
      ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) α ν ∧
      Rd_entry_d γ γ' j ∧ M.mem γ γ' ∧ ∀ i, M.mem i γ → Rd_entry_d i i j := by
  have trA := jpdef_value_trans_induction_l Z lp_set_membership_schema
    (lp_set_membership_env_l E) hw source
  have oτ := card.1.1.mem below
  have τA := elem.1.1.input_mem_of_pairMember row
  have notFixed (same : Rd_entry_d τ τ j) : False := moved (elem.1.1.1.2 τ τ τ' same row).symm
  have τNotFinite (τw : M.mem τ ω) : False :=
    notFixed (devlin_natural_fixed_in_source_l Z hw trA trB srcA srcB elem τ τw τA)
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have wκ : M.mem ω κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ow card.1.1 with same | lt | gt
    · exact (τNotFinite (same.symm ▸ below)).elim
    · exact lt
    · exact (τNotFinite (ow.transitive κ gt τ below)).elim
  let φ : UnarySchema 1 := ⟨closedₛ .neg (rd_entry0_m .newest .newest (.bound 1))⟩
  let ρ : Env M 1 := ⟨fun _ => j, fun _ => j⟩
  have read x : φ.denote ρ x ↔ ¬ Rd_entry_d x x j := by
    simp only [φ, schema_eval, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨γ, og, moves, least⟩ := ZF.ordinal_min_l Z φ ρ oτ ((read τ).mpr notFixed)
  have fixed i (iγ : M.mem i γ) : Rd_entry_d i i j :=
    Classical.byContradiction fun no => least i iγ ((read i).mpr no)
  have γτ : M.MemberSubset γ τ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) og oτ with same | lt | gt
    · exact fun x hx => same ▸ hx
    · exact oτ.transitive γ lt
    · exact (notFixed (fixed τ gt)).elim
  have γA := KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP Z) og oτ γτ trA τA
  have γκ := ordinal_down_l (ZF.modelsKP Z) og card.1.1 γτ below
  obtain_dep ⟨γ', _, criticalRow⟩ := elem.1.1.2.2 γ γA
  have oγ' := elem.ordinal_l Z hw trA trB srcA srcB criticalRow og
  have γγ' : M.mem γ γ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) og oγ' with same | lt | gt
    · exact ((read γ).mp moves (same.symm ▸ criticalRow)).elim
    · exact lt
    · have forward := elem.ordinal_le_l Z hw trA trB srcA srcB criticalRow og
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ' (forward γ' gt)).elim
  obtain_dep ⟨ν, νκ, inf, small, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z card.1.1 wκ γκ γκ
  have thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) α ν := by
    intro bound
    obtain ⟨f, fn⟩ := card.2
    obtain ⟨g, gn⟩ := bound
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card.1 νκ (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) fn.1 gn)
  exact ⟨γ, γ', ν, og, γτ, γκ, νκ, inf, small, thin, criticalRow, γγ', fixed⟩

end YesMetaZFC.SetTheory.InnerModel
