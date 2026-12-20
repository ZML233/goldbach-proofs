import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.ClosedHull
import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.ShortHullStages
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.WeakCompactTarget
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # Stacking mice · 由实际种子构造短序列闭的传递小壳

内部 κ 长连续表给每个短序列的所有取值提供共同阶段。随后用真实
Mostowski 坍塌生成 P 和 χ，并在同一个模型内证明 P 的闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_short_hull_hit_d / stacking_short_hull_hit_m (g F a i) in M :=
  ⟪∃ x X, Rd_entry_d(a,x,g) ∧ Rd_entry_d(i,X,F) ∧ x ∈ X⟫

variable (C : M.Models ZFC)

/-- 短序列的每个值在某阶段出现。用对象模型的正则性把这些阶段统一
    装入一个小于 κ 的前段，再由下一阶段收集该实际函数图。 -/
private theoremₛ stacking_kunen_short_hull_sequence_l
    {κ c U R ω F Q step X δ g : M.Domain}
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F κ Q)
    (mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F) (union : Cc_union_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F X)
    (next : ∀ i j A B, M.SuccessorOf j i → Rd_entry_d i A F → Rd_entry_d j B F → Rd_entry_d A B step)
    (advance : ∀ A B, Rd_entry_d A B step →
      Stacking_short_hull_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R A B)
    (stageSmall : ∀ i A, Rd_entry_d i A F → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A κ)
    (short : M.mem δ κ) (gf : Fn0_d δ X g) : M.mem g X := by
  let φ : BinarySchema 2 := {
    code := closedₛ stacking_short_hull_hit_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => g),fun _ => X⟩
  have sat a i : φ.denote ρ a i ↔ Stacking_short_hull_hit_d g F a i :=
    readₛ stacking_short_hull_hit_sat_l (ZFC.models_zf_l C).1 ..
  obtain_dep ⟨q,qf,qread⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φ ρ (X := δ) (Y := κ) (by
    intro a ha
    obtain_dep ⟨x,hx,ax⟩ := gf.2.1 a ha
    obtain_dep ⟨i,A,iA,xA⟩ := (union x).mp hx
    exact ⟨i,ff.input_mem_of_pairMember iA,(sat a i).mpr ⟨x,A,ax,iA,xA⟩⟩)
  have refl : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ δ := ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h)
  obtain_dep ⟨i,hi,bound⟩ := ZF.ord_range_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regular short refl qf
  obtain_dep ⟨A,_,iA⟩ := ff.2.2 i hi
  have ga : Fn0_d δ A g := gf.retarget_l (by
    intro a x ax
    obtain_dep ⟨j,ji,aj⟩ := bound.2.2 a (gf.bound_l ax).1
    obtain_dep ⟨y,B,ay,jB,yB⟩ := (sat a j).mp (qread a j aj)
    have eq := gf.2.2 a (gf.bound_l ax).1 y (gf.bound_l ay).2 x (gf.bound_l ax).2 ay ax
    exact eq ▸ mono j i B A ji jB iA y yB)
  obtainₛ j,succ := ⟪succₛ(i)⟫
  obtain_dep ⟨B,_,jB⟩ := ff.2.2 j (mc_succ_mem_l (ZFC.models_zf_l C) regular.isLimitOrdinal hi succ)
  have action := advance A B (next i j A B succ iA jB)
  rcases action with good | bad
  · exact (union g).mpr ⟨j,B,jB,good.2.1 g ⟨δ,short,ga⟩⟩
  · exact (bad.1 (stageSmall i A iA)).elim

/-- 实际种子 A 与 κ 的所有坐标进入同一个 κ 小初等子结构。
    短序列闭性由模型内 κ 步构造证明。 -/
theoremₛ stacking_kunen_short_hull_exists_l
    {ω κ U c R A : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c U R) (aU : M.MemberSubset A U) (kU : M.MemberSubset κ U)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A κ)
    (ambient : ∀ δ f, M.mem δ κ → Fn0_d δ U f → M.mem f U) :
    ∃ X d S, Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d U R X S ∧ Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d ∧
      M.MemberSubset A X ∧ M.MemberSubset κ X ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X κ ∧
      ∀ δ f, M.mem δ κ → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f δ X → M.mem f X := by
  let ord := regular.isCardinal.1
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ :=
    ⟨regular.isCardinal,ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ord.transitive ω above)⟩
  obtainₛ W,un := ⟪A ∪ κ⟫
  have ws := ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw infinite small
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h)) un
  have wu : M.MemberSubset W U := fun x hx => ((un x).mp hx).elim (aU x) (kU x)
  obtain_dep ⟨A₀,d₀,S₀,sub₀,seed,asize,elem₀⟩ := selem_hull_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw infinite model wu ws
  obtainₛ Q,power := ⟪𝒫(U)⟫
  obtain_dep ⟨step,stepFn,spec⟩ :=
    stacking_kunen_short_hull_operator_l C hw above regular strong model power ambient
  obtain_dep ⟨F,ff,first,next,limit⟩ :=
    mc_continuous_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ord power ((power A₀).mpr sub₀.subset) stepFn
  have state i X (iX : Rd_entry_d i X F) :=
    stacking_kunen_short_hull_stages_l C hw above regular model asize ⟨d₀,S₀,sub₀,elem₀⟩
      ff first next limit spec i (ff.input_mem_of_pairMember iX) X iX
  have mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F := fun i j X Y ij iX jY => (state j Y jY).2 i ij X iX
  obtainₛ D,range := ⟪ranₛ(F)⟫
  obtainₛ X,unX := ⟪⋃D⟫
  have union : Cc_union_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F X := fun x => (unX x).trans
    ⟨fun ⟨Y,yD,xy⟩ => ((range Y).mp yD).imp fun i iY => ⟨Y,iY,xy⟩,
      fun ⟨i,Y,iY,xy⟩ => ⟨Y,(range Y).mpr ⟨i,iY⟩,xy⟩⟩
  obtain_dep ⟨size,d,S,sub,elem⟩ := stacking_kunen_short_hull_union_l C hw infinite model ord
    (fun _ h => h) ⟨ω,above⟩ ff mono union (fun i Y iY => (state i Y iY).1)
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  have oA := first o empty (ord.transitive ω above o ow)
  have seedX : M.MemberSubset W X := fun x hx => (union x).mpr ⟨o,A₀,oA,seed x hx⟩
  refine ⟨X,d,S,sub,elem,fun x hx => seedX x ((un x).mpr (.inl hx)),
    fun x hx => seedX x ((un x).mpr (.inr hx)),size,?_⟩
  intro δ f hδ fn
  exact stacking_kunen_short_hull_sequence_l C regular ff mono union next spec
    (fun i Y iY => (state i Y iY).1.1) hδ (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) fn)

/-- 在源模型的实际 Hθ 内生成覆盖栈的 χ。大小界和短序列闭性由
    同一次构造得到，可在 Claim 3 中对 ω 序列专门化。 -/
theoremₛ stacking_kunen_inner_hull_l
    {ω κ θ H Stack : M.Domain}
    (hw : M.IsOmega ω) (facts : YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree.Stacking_target_inputs_d (ZF.modelsKP (ZFC.models_zf_l C)) ω κ θ H)
    (trStack : M.TransitiveSet Stack) (smallStack : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Stack κ) :
    ∃ P χ e T c R, M.TransitiveSet P ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e P T ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c H R ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω e c P H χ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) P κ ∧
      (∀ x, M.mem x Stack → ∃ a, Rd_entry_d a x χ) ∧
      (∀ i, M.mem i κ → Rd_entry_d i i χ) ∧
      ∀ δ f, M.mem δ κ → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f δ P → M.mem f P := by
  obtain_dep ⟨⟨above,regular,strong⟩,kθ,regularθ,hH,_⟩ := facts
  let ordθ := regularθ.isCardinal.1
  have wθ := ordθ.transitive κ kθ ω above
  have ordinalH {δ : M.Domain} (dθ : M.mem δ θ) : M.mem δ H :=
    ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regularθ.isLimitOrdinal hH dθ
  obtain_dep ⟨c,R,model,rel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) (X := H) ⟨ω,ordinalH wθ⟩
  have stackH : M.MemberSubset Stack H := fun x hx =>
    (hH x).mpr (ZF.hmem_of_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) trStack hx kθ smallStack)
  have kH : M.MemberSubset κ H := fun δ hδ => ordinalH (ordθ.transitive κ kθ δ hδ)
  have ambient δ f (hδ : M.mem δ κ) (fn : Fn0_d δ H f) : M.mem f H :=
    ZFC.h_function_l C hw regularθ wθ hH (kH δ hδ) (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) fn)
  obtain_dep ⟨X,d,S,sub,elem,incl,kX,size,closed⟩ :=
    stacking_kunen_short_hull_exists_l C hw above regular strong model stackH kH smallStack ambient
  let target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c H R := ⟨model,rel⟩
  obtain_dep ⟨P,F,χ,e,T,trP,collapse,src,map,equiv,reverse,range,fixed,closedP⟩ :=
    stacking_kunen_closed_hull_collapse_l (ZFC.models_zf_l C) hw regular.isCardinal.1 (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hH)
      target sub elem kX size closed
  exact ⟨P,χ,e,T,c,R,trP,src,target,map,equiv,fun x hx => (range x).mp (incl x hx),fixed,closedP⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
