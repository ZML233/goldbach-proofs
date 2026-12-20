import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.HereditaryPowerBound
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.CertificationAssembly
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.NativeCertificationMap

/-! # Stacking mice，Lemma 5.1 Claim 3 的目标模型认证

将背景中的复合图读入 N。沿弱紧嵌入搬运栈的注入界，在 N 中构造
认证和算子图，并逐边识别原 π 产生的扩张子。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {X Y : M.Domain}
variable (trY : M.TransitiveSet Y) (ny : Nonempty {x // M.mem x Y})
variable (CN : ((rt_model_l (M := M) Y ny)).Models ZFC)

include trY in
/-- 由 Claim 3 的实际复合图得到 (rt_model_l (M := M) Y ny) 内部的坍塌证书。证书中的扩张子
    以 Stack 中的 κ 子集为定义域，以原 π 的像截到 cutoff 为函数值。 -/
private theoremₛ stacking_kunen_certified_in_target_from_available_l
    {ω θ P T k κ γ cutoff Stack E : ((rt_model_l (M := M) Y ny)).Domain}
    {π c d p t R S Rₚ Rₜ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω.val) (wP : ((rt_model_l (M := M) Y ny)).mem ω P)
    (trX : M.TransitiveSet X) (trP : M.TransitiveSet P.val) (trT : M.TransitiveSet T.val)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (πmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val c d X Y π)
    (pCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P.val Rₚ) (tCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T.val Rₜ)
    (kmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val p t P.val T.val k.val)
    (κγ : Rd_entry_d κ.val γ.val π) (κS : ((rt_model_l (M := M) Y ny)).mem κ Stack)
    (stackX : M.mem Stack.val X) (trStack : M.TransitiveSet Stack.val)
    (small : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Stack.val κ.val)
    (agree : ∀ x, M.mem x Stack.val → ∀ y, Rd_entry_d x y k.val ↔ Rd_entry_d x y π)
    (stackP : ((rt_model_l (M := M) Y ny)).MemberSubset Stack P) (eStack : ((rt_model_l (M := M) Y ny)).mem E Stack)
    (lim : ((rt_model_l (M := M) Y ny)).IsLimitOrdinal θ) (wθ : ((rt_model_l (M := M) Y ny)).mem ω θ) (γθ : ((rt_model_l (M := M) Y ny)).mem γ θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) θ T) (above : ((rt_model_l (M := M) Y ny)).mem ω γ)
    (regular : ((rt_model_l (M := M) Y ny)).IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) γ) (strong : ((rt_model_l (M := M) Y ny)).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) γ)
    (length : cutoff = γ ∨ ((rt_model_l (M := M) Y ny)).mem cutoff γ)
    (hereditaryTarget : ∃ χ H, ((rt_model_l (M := M) Y ny)).mem χ θ ∧ ((rt_model_l (M := M) Y ny)).mem χ T ∧ ((rt_model_l (M := M) Y ny)).mem H T ∧
      ((rt_model_l (M := M) Y ny)).IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) χ γ ∧ H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) χ H)
    (closed : ∀ f, ((rt_model_l (M := M) Y ny)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) f ω P → ((rt_model_l (M := M) Y ny)).mem f P) :
    ∃ F : ((rt_model_l (M := M) Y ny)).Domain, Stacking_collapse_cert_d (ZFC.models_zf_l CN) ω κ γ cutoff Stack E F ∧
      ∀ x z : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x z F ↔ ((rt_model_l (M := M) Y ny)).mem x Stack ∧ ((rt_model_l (M := M) Y ny)).MemberSubset x κ ∧
        ∃ y : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x.val y.val π ∧
          ∀ a, ((rt_model_l (M := M) Y ny)).mem a z ↔ ((rt_model_l (M := M) Y ny)).mem a y ∧ ((rt_model_l (M := M) Y ny)).mem a cutoff := by
  let K := ZF.modelsKP (ZFC.models_zf_l CN)
  let entries := rt_entry_l trY ny Z.1
  have wn := rt_omega_l trY ny Z.1 ω hw
  have nWell : WellFounded ((rt_model_l (M := M) Y ny)).mem := InvImage.wf Subtype.val wf
  obtain_dep ⟨Q,f,qY,fY,trQ,fInj,images⟩ :=
    stacking_kunen_small_image_l Z hw trX trY src dst πmap κγ stackX trStack small agree
  let U : ((rt_model_l (M := M) Y ny)).Domain := ⟨Q,qY⟩
  let g : ((rt_model_l (M := M) Y ny)).Domain := ⟨f,fY⟩
  have gFn : Fn0_d U γ g := (rt_fn_l trY ny Z.1 U γ g).mpr
    (fn0_of_function_l (ZF.modelsKP Z) fInj.1)
  have qSize : ((rt_model_l (M := M) Y ny)).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) U γ :=
    ⟨g,fn0_function_l K gFn,fun a b y ay byy => Subtype.ext
      (fInj.2 a.val b.val y.val ((entries a y g).mp ay) ((entries b y g).mp byy))⟩
  have trPₙ : ((rt_model_l (M := M) Y ny)).TransitiveSet P := fun a ha b hb => trP a.val ha b.val hb
  have trQₙ : ((rt_model_l (M := M) Y ny)).TransitiveSet U := fun a ha b hb => trQ a.val ha b.val hb
  obtain_dep ⟨a,B,b,D,left,right,map⟩ :=
    stacking_kunen_native_elementary_l trY ny Z wf (ZFC.models_zf_l CN) hw trP trT pCode tCode kmap
  have edge : Rd_entry_d κ γ k := (entries κ γ k).mpr ((agree κ.val κS γ.val).mpr κγ)
  obtain_dep ⟨F,cert,spec⟩ :=
    stacking_kunen_collapse_cert_from_available_target_l CN nWell wn wP lim wθ γθ hT trPₙ left right map edge
      above regular strong length hereditaryTarget closed stackP eStack trQₙ qSize
      (fun x hx y xy => images x.val hx y.val ((entries x y k).mp xy))
  refine ⟨F,cert,fun x z => (spec x z).trans ?_⟩
  constructor
  · rintro ⟨hx,hκ,y,xy,hz⟩
    exact ⟨hx,hκ,y,(agree x.val hx y.val).mp ((entries x y k).mp xy),hz⟩
  · rintro ⟨hx,hκ,y,xy,hz⟩
    exact ⟨hx,hκ,y,(entries x y k).mpr ((agree x.val hx y.val).mpr xy),hz⟩

include trY in
/-- 由给定秩界得到 (rt_model_l (M := M) Y ny) 中的坍塌证书及其每条 π 派生行。 -/
theoremₛ stacking_kunen_certified_in_target_l
    {ω θ P T k κ γ cutoff Stack E : ((rt_model_l (M := M) Y ny)).Domain}
    {π c d p t R S Rₚ Rₜ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω.val) (wP : ((rt_model_l (M := M) Y ny)).mem ω P)
    (trX : M.TransitiveSet X) (trP : M.TransitiveSet P.val) (trT : M.TransitiveSet T.val)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (πmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val c d X Y π)
    (pCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P.val Rₚ) (tCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T.val Rₜ)
    (kmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val p t P.val T.val k.val)
    (κγ : Rd_entry_d κ.val γ.val π) (κS : ((rt_model_l (M := M) Y ny)).mem κ Stack)
    (stackX : M.mem Stack.val X) (trStack : M.TransitiveSet Stack.val)
    (small : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Stack.val κ.val)
    (agree : ∀ x, M.mem x Stack.val → ∀ y, Rd_entry_d x y k.val ↔ Rd_entry_d x y π)
    (stackP : ((rt_model_l (M := M) Y ny)).MemberSubset Stack P) (eStack : ((rt_model_l (M := M) Y ny)).mem E Stack)
    (lim : ((rt_model_l (M := M) Y ny)).IsLimitOrdinal θ) (wθ : ((rt_model_l (M := M) Y ny)).mem ω θ) (γθ : ((rt_model_l (M := M) Y ny)).mem γ θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) θ T) (above : ((rt_model_l (M := M) Y ny)).mem ω γ)
    (regular : ((rt_model_l (M := M) Y ny)).IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) γ) (strong : ((rt_model_l (M := M) Y ny)).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) γ)
    (length : cutoff = γ ∨ ((rt_model_l (M := M) Y ny)).mem cutoff γ)
    (rankBound : ∀ χ, ((rt_model_l (M := M) Y ny)).IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) χ γ →
      ∃ V μ, V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) χ V ∧ ((rt_model_l (M := M) Y ny)).mem μ θ ∧ ((rt_model_l (M := M) Y ny)).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) V μ)
    (closed : ∀ f, ((rt_model_l (M := M) Y ny)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) f ω P → ((rt_model_l (M := M) Y ny)).mem f P) :
    ∃ F : ((rt_model_l (M := M) Y ny)).Domain, Stacking_collapse_cert_d (ZFC.models_zf_l CN) ω κ γ cutoff Stack E F ∧
      ∀ x z : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x z F ↔ ((rt_model_l (M := M) Y ny)).mem x Stack ∧ ((rt_model_l (M := M) Y ny)).MemberSubset x κ ∧
        ∃ y : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x.val y.val π ∧
          ∀ a, ((rt_model_l (M := M) Y ny)).mem a z ↔ ((rt_model_l (M := M) Y ny)).mem a y ∧ ((rt_model_l (M := M) Y ny)).mem a cutoff := by
  exact stacking_kunen_certified_in_target_from_available_l Z trY ny CN wf hw wP trX trP trT
    src dst πmap pCode tCode kmap κγ κS stackX trStack small agree stackP eStack lim wθ γθ hT
    above regular strong length
    (stacking_kunen_hereditary_target_l (ZFC.models_zf_l CN) lim hT rankBound) closed

include trY in
/-- 从 2^γ < θ 在 Hθ 中构造认证所需的 H_{γ⁺}，并取得 (rt_model_l (M := M) Y ny) 内部的坍塌证书。 -/
theoremₛ stacking_kunen_certified_in_target_power_l
    {ω θ P T k κ γ cutoff Stack E : ((rt_model_l (M := M) Y ny)).Domain}
    {π c d p t R S Rₚ Rₜ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω.val) (wP : ((rt_model_l (M := M) Y ny)).mem ω P)
    (trX : M.TransitiveSet X) (trP : M.TransitiveSet P.val) (trT : M.TransitiveSet T.val)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (πmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val c d X Y π)
    (pCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P.val Rₚ) (tCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T.val Rₜ)
    (kmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val p t P.val T.val k.val)
    (κγ : Rd_entry_d κ.val γ.val π) (κS : ((rt_model_l (M := M) Y ny)).mem κ Stack)
    (stackX : M.mem Stack.val X) (trStack : M.TransitiveSet Stack.val)
    (small : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Stack.val κ.val)
    (agree : ∀ x, M.mem x Stack.val → ∀ y, Rd_entry_d x y k.val ↔ Rd_entry_d x y π)
    (stackP : ((rt_model_l (M := M) Y ny)).MemberSubset Stack P) (eStack : ((rt_model_l (M := M) Y ny)).mem E Stack)
    (lim : ((rt_model_l (M := M) Y ny)).IsLimitOrdinal θ) (wθ : ((rt_model_l (M := M) Y ny)).mem ω θ) (γθ : ((rt_model_l (M := M) Y ny)).mem γ θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) θ T) (above : ((rt_model_l (M := M) Y ny)).mem ω γ)
    (regular : ((rt_model_l (M := M) Y ny)).IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) γ) (strong : ((rt_model_l (M := M) Y ny)).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) γ)
    (length : cutoff = γ ∨ ((rt_model_l (M := M) Y ny)).mem cutoff γ)
    (powerBound : ∃ P₀ μ, ((rt_model_l (M := M) Y ny)).IsPowerSetOf P₀ γ ∧ ((rt_model_l (M := M) Y ny)).mem μ θ ∧
      ((rt_model_l (M := M) Y ny)).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) P₀ μ)
    (closed : ∀ f, ((rt_model_l (M := M) Y ny)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) f ω P → ((rt_model_l (M := M) Y ny)).mem f P) :
    ∃ F : ((rt_model_l (M := M) Y ny)).Domain, Stacking_collapse_cert_d (ZFC.models_zf_l CN) ω κ γ cutoff Stack E F ∧
      ∀ x z : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x z F ↔ ((rt_model_l (M := M) Y ny)).mem x Stack ∧ ((rt_model_l (M := M) Y ny)).MemberSubset x κ ∧
        ∃ y : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x.val y.val π ∧
          ∀ a, ((rt_model_l (M := M) Y ny)).mem a z ↔ ((rt_model_l (M := M) Y ny)).mem a y ∧ ((rt_model_l (M := M) Y ny)).mem a cutoff := by
  have wn := rt_omega_l trY ny Z.1 ω hw
  have inf : ((rt_model_l (M := M) Y ny)).IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) ω γ :=
    ⟨strong.1,ZF.exists_inclusionInjection (ZFC.models_zf_l CN) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (strong.1.1.transitive ω above)⟩
  have hereditary := stacking_kunen_hereditary_target_power_l CN wn inf lim hT powerBound
  exact stacking_kunen_certified_in_target_from_available_l Z trY ny CN wf hw wP trX trP trT
    src dst πmap pCode tCode kmap κγ κS stackX trStack small agree stackP eStack lim wθ γθ hT
    above regular strong length hereditary closed

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
