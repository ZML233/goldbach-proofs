import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeHigher
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinUncountableReadback

/-! # 原 γ 型 ω₁ 谓词上的 Devlin 读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 将 V.4.2 的原类型假设应用于同一 `κ`，并用实际递归顶行构造该层中的
    不可数不可分辨元。由混合壳移动读出 remarkable 条件及同一码的 Jensen 实现。 -/
theoremₛ sharp_devlin_type_readback_l (ZC : M.Models ZFC) {ω κ θ : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (first : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω)
    (layer : Jh_value_d κ C)
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val κ →
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x.val → e x = x)
    (typed : Sharp_gamma_type_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val θ κ) :
    let Z := ZFC.models_zf_l ZC
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ c R B E H D T J Δ,
      Smem_d I c C R ∧ M.MemberSubset H C ∧ M.mem B C ∧ (∀ x, ¬ M.mem x B) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      ¬ M.CardinalLessOrEqual I H ω ∧ Mc_indiscernible_d I ω c C B B H ∧
      Bp_set_d I ω c C B B H J Δ ∧ Sharp_pure_real_d I ω C R H D ∧
      SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) ∧
      SharpRemarkable_d I ω T (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) ∧
      ∀ α, M.IsOrdinal α → M.MemberSubset ω α →
        ∃ qM : Bl_model_m (Bp_atom_d I ω B α T Δ),
          Sharp_em_diagram_d Z (real := D) qM ∧ ∃ b V, J_d b V ∧
          ∃ nv : Nonempty {x // M.mem x V}, ∃ j : qM.model.Domain → (rt_model_l V nv).Domain,
            (Function.Injective j ∧ Function.Surjective j) ∧
            (∀ x y, qM.model.mem x y ↔ (rt_model_l V nv).mem (j x) (j y)) ∧
            ∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l V nv).Domain),
              Sharp_formula_truth_d Z ω D φ.formula ↔
                (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => j (qM.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
                  Env (rt_model_l V nv) φ.arity) φ.formula := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨τ, χ, U, F, W, _, _, ord, root, history, top, point⟩ :=
    sharp_gamma_type_frame_l I Z typed
  exact sharp_devlin_uncountable_readback_l ZC hw wf first layer γ critical e elem moved
    fixedLower fixedZero history ord root top point

end YesMetaZFC.SetTheory.InnerModel
