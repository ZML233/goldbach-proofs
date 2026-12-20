import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Hereditary

/-! # Stacking mice，Lemma 5.1 的小模型目标

由弱紧致嵌入的同一张实际图搬运理论及遗传层。基数估计使用源模型自身的
幂集和单射。目标模型中的证书因此覆盖其新增子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenSourceHeight
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section TargetFormula
variable (K : M.Models KP)

/-- Claim 3 使用的序数、遗传层和幂集界。嵌入两边分别使用本模型的基数计算。 -/
set_predicate Stacking_target_inputs_d / stacking_target_inputs_m (ω κ θ H) in M using (kp_pair_l K), K.1 :=
  ⟪Sc_inaccessible_check_d(ω,κ) ∧ κ ∈ θ ∧ Formula.satisfies_isRegularCardinal_iff(θ) ∧
    H_d(θ,H) ∧ ∃ P μ, Formula.satisfies_isPowerSet_iff(P,κ) ∧ μ ∈ θ ∧
      Formula.satisfies_cardinalLessOrEqual_iff(P,μ)⟫

end TargetFormula

variable (Z : M.Models ZF) {ω X Y c d R S π : M.Domain}
variable (nx : Nonempty {x // M.mem x X}) (ny : Nonempty {x // M.mem x Y})

private theoremₛ stacking_target_formula_l
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) {n}
    (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env ((rt_model_l (M := M) X nx)) n) (τ : Env ((rt_model_l (M := M) Y ny)) n)
    (images : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val π) :
    Formula.satisfies ρ φ ↔ Formula.satisfies τ φ :=
  (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nx φ ρ).trans
    ((smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 dst.1 map φ cl ⟨ρ.bound,ρ.free⟩ ⟨τ.bound,τ.free⟩ images).trans
      (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) dst ny φ τ).symm)

/-- 同一初等图逐句传输源模型的理论，也适用于有限片段。 -/
theoremₛ stacking_kunen_target_models_l
    (hw : M.IsOmega ω) (trY : M.TransitiveSet Y) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) {theory : Theory} (facts : ((rt_model_l (M := M) X nx)).Models theory) :
    ((rt_model_l (M := M) Y ny)).Models theory := by
  refine ⟨rt_model_ext_l Z.1 trY ny, fun sentence member => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro g
  refine nx.elim fun x => ?_
  let f : FreeVarId → ((rt_model_l (M := M) X nx)).Domain := fun _ => x
  exact (stacking_target_formula_l Z nx ny hw src dst map sentence.formula sentence.freeClosed
    ⟨Fin.elim0,f⟩ ⟨Fin.elim0,g⟩ (fun i => i.elim0)).mp
      ((Structure.satisfiesSentence_iff _ sentence).mp (facts.2 sentence member) f)

/-- 沿 π 同时识别 γ、θ 的像和对应的遗传层。公式里的幂集及基数见证
    都是目标中的集合。 -/
theoremₛ stacking_kunen_target_inputs_l
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (kx : ((rt_model_l (M := M) X nx)).Models KP) (ky : ((rt_model_l (M := M) Y ny)).Models KP)
    {w a θ H : ((rt_model_l (M := M) X nx)).Domain} {w' γ Θ T : ((rt_model_l (M := M) Y ny)).Domain}
    (wImage : Rd_entry_d w.val w'.val π) (critImage : Rd_entry_d a.val γ.val π)
    (sizeImage : Rd_entry_d θ.val Θ.val π) (shellImage : Rd_entry_d H.val T.val π)
    (facts : Stacking_target_inputs_d kx w a θ H) : Stacking_target_inputs_d ky w' γ Θ T := by
  let ρ : Env ((rt_model_l (M := M) X nx)) 4 := ⟨fun i => [w,a,θ,H].get i,fun _ => w⟩
  let τ : Env ((rt_model_l (M := M) Y ny)) 4 := ⟨fun i => [w',γ,Θ,T].get i,fun _ => w'⟩
  let φ : Formula 1 4 := stacking_target_inputs_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : φ.FreeClosed := stacking_target_inputs_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have images : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val π :=
    Fin.cases wImage (Fin.cases critImage (Fin.cases sizeImage (Fin.cases shellImage (fun i => i.elim0))))
  have source : Formula.satisfies ρ φ :=
    (stacking_target_inputs_sat_l kx ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr facts
  exact (stacking_target_inputs_sat_l ky τ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((stacking_target_formula_l Z nx ny hw src dst map φ cl ρ τ images).mp source)

/-- 先把目标中的 ω 序列读到背景。源小模型的短序列闭性把同一张图收回，
    再用源内的 P 闭性将该图放入 P。 -/
theoremₛ stacking_kunen_target_omega_closed_l
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (kx : ((rt_model_l (M := M) X nx)).Models KP) (ky : ((rt_model_l (M := M) Y ny)).Models KP)
    {w a P : ((rt_model_l (M := M) X nx)).Domain} {w' P' : ((rt_model_l (M := M) Y ny)).Domain} (wEq : w'.val = w.val) (pEq : P'.val = P.val)
    (below : ((rt_model_l (M := M) X nx)).mem w a)
    (closedX : ∀ δ f, M.mem δ a.val → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ X → M.mem f X)
    (closedP : ∀ f, ((rt_model_l (M := M) X nx)).IsSetFunctionFromTo (kp_pair_l kx) f w P → ((rt_model_l (M := M) X nx)).mem f P) :
    ∀ f, ((rt_model_l (M := M) Y ny)).IsSetFunctionFromTo (kp_pair_l ky) f w' P' → ((rt_model_l (M := M) Y ny)).mem f P' := by
  intro f ff
  have raw := (rt_fn_l trY ny Z.1 w' P' f).mp (fn0_of_function_l ky ff)
  have fn : Fn0_d w.val P.val f.val := wEq ▸ pEq ▸ raw
  have inX := fn.mono_target_l (trX P.val P.property)
  let g : ((rt_model_l (M := M) X nx)).Domain := ⟨f.val,closedX w.val f.val below (fn0_function_l (ZF.modelsKP Z) inX)⟩
  have gFn := (rt_fn_l trX nx Z.1 w P g).mpr fn
  have gP := closedP g (fn0_function_l kx gFn)
  exact show M.mem f.val P'.val from pEq.symm ▸ gP

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenSourceHeight
