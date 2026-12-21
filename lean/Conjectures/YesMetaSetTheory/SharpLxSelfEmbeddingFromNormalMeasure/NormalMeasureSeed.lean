import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerDiagonal
import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.CofinalTarget

/-! # 正规测度与传递种子的相对构造并类 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 实际传递闭包及其全部成员仍属于包含原集合的极限秩段。 -/
theoremₛ sharp_seed_tc_rank_l (Z : M.Models ZF) {δ V X S : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) (limit : M.IsLimitOrdinal δ)
    (xV : M.mem X V) (tc : Tc_d X S) :
    M.mem S V ∧ M.MemberSubset S V := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨β, W, βδ, low, xW⟩ := (ZF.v_limit_mem_l I Z rank limit.2.2 X).mp xV
  have sub : M.MemberSubset S W := tc.2.2 W (v_transitive_l I low) xW
  have sV : M.mem S V := (ZF.v_unfold_l I Z rank S).mpr ⟨β, W, βδ, low, sub⟩
  exact ⟨sV, v_transitive_l I rank S sV⟩

theoremₛ sharp_measure_limit_l (Z : M.Models ZF) {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : Nm_measure_d κ U) : M.IsLimitOrdinal κ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have cardinal := ed_cardinal_l I Z hκ measure.ultra measure.nonprincipal measure.complete
  have measurable : Measurable_d I κ :=
    ⟨cardinal, ω, U, hw, wκ, measure.ultra, measure.nonprincipal, measure.complete⟩
  exact (Measurable_d.regular_l I Z measurable).isLimitOrdinal

variable (hZFC : M.Models ZFC)

/-- 对临界秩段内的 X，构造实际传递种子并将同一个正规超幂嵌入限制到全 L(X)。 -/
theoremₛ sharp_lx_normal_measure_l {ω κ U V X : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : Nm_measure_d κ U) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V) (xV : M.mem X V) :
    ∃ S, ∃ tc : Tc_d X S,
      let L := la_model_l S (ZF.models_kpi_l (ZFC.models_zf_l hZFC))
      let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) measure.ultra.1 (ZFC.models_zf_l hZFC)
      let a : L.Domain := ⟨κ, la_ordinal_l S (ZF.models_kpi_l (ZFC.models_zf_l hZFC)) tc.1 hκ⟩
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : L.Domain → L.Domain),
        Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ r, Q.mem r q ∧ i r = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        Pe_d (M := L) (N := L) e ∧ (∀ x, (e x).val = i (f x.val)) ∧ M.mem κ (e a).val ∧
        ∀ x : L.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x := by
  let W := ZFC.models_zf_l (nu_models_zfc_l hZFC measure.ultra)
  obtain ⟨S, tc⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) X
  have limit := sharp_measure_limit_l (ZFC.models_zf_l hZFC) hw wκ hκ measure
  obtain ⟨sV, sub⟩ := sharp_seed_tc_rank_l (ZFC.models_zf_l hZFC) rank limit xV tc
  obtain ⟨i, f, ef, inj, full, cofinal, fixed, moved⟩ :=
    nu_normal_collapsed_diagonal_l hZFC measure.ultra hw wκ hκ measure.nonprincipal measure.complete measure.normal rank
  have nontrivial : ∃ α, M.IsOrdinal α ∧ i (f α) ≠ α := by
    refine ⟨κ, hκ, fun same => ?_⟩
    have self : M.mem κ κ := Eq.mp (congrArg (M.mem κ) same) moved
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) κ self
  obtain ⟨e, ee, graph, _, _, _⟩ :=
    sharp_lx_background_self_l (ZFC.models_zf_l hZFC) W f ef i inj full cofinal tc.1 (fixed S sV) nontrivial
  refine ⟨S, tc, i, f, e, ef, inj, full, cofinal, ee, graph, ?_, ?_⟩
  · let a : (la_model_l S (ZF.models_kpi_l (ZFC.models_zf_l hZFC))).Domain := ⟨κ, la_ordinal_l S (ZF.models_kpi_l (ZFC.models_zf_l hZFC)) tc.1 hκ⟩
    change M.mem κ (e a).val
    rw [graph a]
    exact moved
  · intro x hx
    have xRank : M.mem x.val V := hx.elim (fun eq => eq.symm ▸ sV)
      (fun h => h.elim (fun mem => sub x.val mem) (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank))
    exact Subtype.ext ((graph x).trans (fixed x.val xRank))

end YesMetaZFC.SetTheory.InnerModel.Relative
