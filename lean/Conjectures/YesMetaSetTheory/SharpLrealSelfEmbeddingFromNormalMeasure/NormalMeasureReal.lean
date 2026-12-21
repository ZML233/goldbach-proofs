import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalMeasureSeed
import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.RealCofinalTarget

/-! # 正规测度与整个规范 L(ℝ) -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 实际 Baire 空间、其传递闭包和闭包的全部成员都在给定极限层中。 -/
theoremₛ sharp_lr_seed_rank_l (Z : M.Models ZF) {ω B S δ V : M.Domain}
    (seed : Lr_seed_d Z ω B S) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V)
    (limit : M.IsLimitOrdinal δ) (wδ : M.mem ω δ) :
    M.mem B V ∧ M.mem S V ∧ M.MemberSubset S V := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  have bV := ZF.v_function_space_mem_l I Z rank limit wV (fun _ h => h) seed.1.2
  exact ⟨bV, sharp_seed_tc_rank_l Z rank limit bV seed.2⟩

variable (hZFC : M.Models ZFC)

/-- 构造原模型的全部实数种子并固定它。同一超幂复合图在全 L(ℝ) 上初等，
    逐点固定原实数，且临界点恰为 κ。 -/
theoremₛ sharp_lr_normal_measure_l {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U) :
    let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) measure.ultra.1 (ZFC.models_zf_l hZFC)
    let a : ((lr_model_l (ZFC.models_zf_l hZFC))).Domain := ⟨κ, lr_ordinal_l (ZFC.models_zf_l hZFC) hκ⟩
    ∃ B S, Lr_seed_d (ZFC.models_zf_l hZFC) ω B S ∧
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : ((lr_model_l (ZFC.models_zf_l hZFC))).Domain → ((lr_model_l (ZFC.models_zf_l hZFC))).Domain),
        Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ r, Q.mem r q ∧ i r = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e ∧ (∀ x, (e x).val = i (f x.val)) ∧ M.mem κ (e a).val ∧
        (∀ x : ((lr_model_l (ZFC.models_zf_l hZFC))).Domain, M.mem x.val B → e x = x) ∧
        ∀ x : ((lr_model_l (ZFC.models_zf_l hZFC))).Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x := by
  let W := ZFC.models_zf_l (nu_models_zfc_l hZFC measure.ultra)
  obtain ⟨w, B, S, seed⟩ := lr_seed_exists_l (ZFC.models_zf_l hZFC)
  have same : w = ω := seed.1.1.eq_l (ZFC.models_zf_l hZFC).1 hw
  subst w
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hκ
  have limit := sharp_measure_limit_l (ZFC.models_zf_l hZFC) hw wκ hκ measure
  obtain ⟨_, sV, sub⟩ := sharp_lr_seed_rank_l (ZFC.models_zf_l hZFC) seed rank limit wκ
  obtain ⟨i, f, ef, inj, full, cofinal, fixed, moved⟩ :=
    nu_normal_collapsed_diagonal_l hZFC measure.ultra hw wκ hκ measure.nonprincipal measure.complete measure.normal rank
  have nontrivial : ∃ α, M.IsOrdinal α ∧ i (f α) ≠ α := by
    refine ⟨κ, hκ, fun eq => ?_⟩
    have self : M.mem κ κ := Eq.mp (congrArg (M.mem κ) eq) moved
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) κ self
  obtain ⟨e, ee, graph, realFixed, _, _, _⟩ :=
    sharp_lr_background_self_l (ZFC.models_zf_l hZFC) W f ef i inj full cofinal seed (fixed S sV)
      (fun x hx => fixed x (sub x hx)) nontrivial
  refine ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, ee, graph, ?_, realFixed, ?_⟩
  · let a : ((lr_model_l (ZFC.models_zf_l hZFC))).Domain := ⟨κ, lr_ordinal_l (ZFC.models_zf_l hZFC) hκ⟩
    change M.mem κ (e a).val
    rw [graph a]
    exact moved
  · intro x hx
    have xRank : M.mem x.val V := hx.elim (fun eq => eq.symm ▸ sV)
      (fun h => h.elim (fun mem => sub x.val mem) (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank))
    exact Subtype.ext ((graph x).trans (fixed x.val xRank))

end YesMetaZFC.SetTheory.InnerModel.Relative
