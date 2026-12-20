import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.CriticalTrace
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.CollapseWitness
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.CertificationTarget
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.WeakCompactTarget

/-! # Stacking mice，Lemma 5.1 的断言 2 与 3

从弱紧致小模型嵌入和源模型中的 χ 出发构造 π 的限制、认证嵌入及
目标模型中的扩张子幂集算子。使用原栈的实际载体及其小基数见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {X Y : M.Domain}
variable (nx : Nonempty {x // M.mem x X}) (ny : Nonempty {x // M.mem x Y})

private theoremₛ stacking_read_transitive_l {D : M.Domain}
    (tr : M.TransitiveSet D) (nd : Nonempty {x // M.mem x D})
    (A : (rt_model_l D nd).Domain) (hA : (rt_model_l D nd).TransitiveSet A) :
    M.TransitiveSet A.val := by
  intro x xA y yx
  have xD := tr A.val A.property x xA
  exact hA ⟨x,xD⟩ xA ⟨y,tr x xD y yx⟩ yx

private theoremₛ stacking_read_injection_l {D : M.Domain}
    (tr : M.TransitiveSet D) (nd : Nonempty {x // M.mem x D})
    (K : (rt_model_l D nd).Models KP) {f A B : (rt_model_l D nd).Domain}
    (h : (rt_model_l D nd).IsSetInjectionFromTo (kp_pair_l K) f A B) :
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val A.val B.val := by
  have raw := (rt_fn_l tr nd Z.1 A B f).mp (fn0_of_function_l K h.1)
  refine ⟨fn0_function_l (ZF.modelsKP Z) raw,fun x y z xz yz => ?_⟩
  let x' : (rt_model_l D nd).Domain := ⟨x,tr A.val A.property x (raw.bound_l xz).1⟩
  let y' : (rt_model_l D nd).Domain := ⟨y,tr A.val A.property y (raw.bound_l yz).1⟩
  let z' : (rt_model_l D nd).Domain := ⟨z,tr B.val B.property z (raw.bound_l xz).2⟩
  exact congrArg Subtype.val (h.2 x' y' z' ((rt_entry_l tr nd Z.1 x' z' f).mpr xz)
    ((rt_entry_l tr nd Z.1 y' z' f).mpr yz))

variable (CA : ((rt_model_l (M := M) X nx)).Models ZFC)

/-- 在目标内构造长度 γ 的完整幂集算子认证。
    栈和 κ 的内部枚举经限制图的实际坍塌保留。 -/
theoremₛ stacking_kunen_claim_three_l
    {w κ θ H P χ Stack : ((rt_model_l (M := M) X nx)).Domain} {E γ c d p q R S Rₚ Rₕ π : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega w.val)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) w.val c d X Y π)
    (shift : Rd_entry_d κ.val γ π) (moved : M.mem κ.val γ)
    (fixed : ∀ a, M.mem a κ.val → Rd_entry_d a a π)
    (facts : Stacking_target_inputs_d (ZF.modelsKP (ZFC.models_zf_l CA)) w κ θ H)
    (trP : M.TransitiveSet P.val) (trStack : M.TransitiveSet Stack.val)
    (pCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P.val Rₚ) (hCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) q H.val Rₕ)
    (χmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) w.val p q P.val H.val χ.val)
    (covers : ∀ x, M.mem x Stack.val → ∃ z, Rd_entry_d z x χ.val)
    (κStack : M.mem κ.val Stack.val) (eStack : M.mem E Stack.val)
    (smallP : ∃ f : ((rt_model_l (M := M) X nx)).Domain, ((rt_model_l (M := M) X nx)).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) f P κ)
    (smallStack : ∃ f : ((rt_model_l (M := M) X nx)).Domain, ((rt_model_l (M := M) X nx)).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) f Stack κ)
    (closedX : ∀ δ f, M.mem δ κ.val → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ X → M.mem f X)
    (closedP : ∀ f, ((rt_model_l (M := M) X nx)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) f w P → ((rt_model_l (M := M) X nx)).mem f P) :
    ∃ (CB : ((rt_model_l (M := M) Y ny)).Models ZFC) (ω κ₀ γ₀ Stack₀ E₀ F : ((rt_model_l (M := M) Y ny)).Domain),
      ω.val = w.val ∧ κ₀.val = κ.val ∧ γ₀.val = γ ∧ Stack₀.val = Stack.val ∧ E₀.val = E ∧
      Stacking_collapse_cert_d (ZFC.models_zf_l CB) ω κ₀ γ₀ γ₀ Stack₀ E₀ F ∧
      ∀ x z : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x z F ↔ ((rt_model_l (M := M) Y ny)).mem x Stack₀ ∧ ((rt_model_l (M := M) Y ny)).MemberSubset x κ₀ ∧
        ∃ y : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x.val y.val π ∧
          ∀ a, ((rt_model_l (M := M) Y ny)).mem a z ↔ ((rt_model_l (M := M) Y ny)).mem a y ∧ ((rt_model_l (M := M) Y ny)).mem a γ₀ := by
  let CB := stacking_kunen_target_models_l Z nx ny hw trY src dst map CA
  let ZB := ZFC.models_zf_l CB
  let KB := ZF.modelsKP ZB
  let IB := kp_pair_l KB
  have below : ((rt_model_l (M := M) X nx)).mem w κ := facts.1.1
  have wEdge := fixed w.val below
  let ω : ((rt_model_l (M := M) Y ny)).Domain := ⟨w.val,map.1.1.output_mem_of_pairMember wEdge⟩
  let γ₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨γ,map.1.1.output_mem_of_pairMember shift⟩
  let κ₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨κ.val,trY γ γ₀.property κ.val moved⟩
  obtain_dep ⟨Θ,θY,θImage⟩ := map.1.1.2.2 θ.val θ.property
  obtain_dep ⟨T,tY,hImage⟩ := map.1.1.2.2 H.val H.property
  obtain_dep ⟨P',_,pImage⟩ := map.1.1.2.2 P.val P.property
  obtain_dep ⟨χ',_,χImage⟩ := map.1.1.2.2 χ.val χ.property
  obtain_dep ⟨S',_,sImage⟩ := map.1.1.2.2 Stack.val Stack.property
  let θ₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨Θ,θY⟩
  let T₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨T,tY⟩
  have transported : Stacking_target_inputs_d KB ω γ₀ θ₀ T₀ :=
    stacking_kunen_target_inputs_l Z nx ny hw src dst map (ZF.modelsKP (ZFC.models_zf_l CA)) KB wEdge shift θImage hImage facts
  obtain_dep ⟨⟨above,regular,strong⟩,γθ,regθ,hered,power⟩ := transported
  have isH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) θ H := facts.2.2.2.1
  have trH := stacking_read_transitive_l trX nx H (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) (ZFC.models_zf_l CA) isH)
  have trT := stacking_read_transitive_l trY ny T₀ (ZF.h_transitive_l IB ZB hered)
  have γT : ((rt_model_l (M := M) Y ny)).mem γ₀ T₀ := ZF.h_ordinal_l IB ZB regθ.isLimitOrdinal hered γθ
  obtain_dep ⟨t,Rₜ,tModel,tMem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := T) ⟨γ,γT⟩
  have tCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T Rₜ := ⟨tModel,tMem⟩
  obtain_dep ⟨pY,h,hY,hFn,restrict⟩ :=
    stacking_kunen_restriction_l Z hw trX trY src dst map ny nx (ZF.modelsKP (ZFC.models_zf_l CA)) KB (ZF.separates_l ZB)
      κ.property P.property shift moved pImage fixed trP smallP
  obtain_dep ⟨sY,_⟩ :=
    stacking_kunen_restriction_l Z hw trX trY src dst map ny nx (ZF.modelsKP (ZFC.models_zf_l CA)) KB (ZF.separates_l ZB)
      κ.property Stack.property shift moved sImage fixed trStack smallStack
  let P₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨P.val,pY⟩
  let S₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨Stack.val,sY⟩
  let E₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨E,trY Stack.val sY E eStack⟩
  obtain_dep ⟨k,kY,kMap,_,stackP,agree⟩ := stacking_kunen_certifying_graph_l Z wf hw trX trY
    src dst map trP trStack trH trT pCode hCode tCode χmap covers pImage hImage χImage
    pY hY hFn restrict ny KB
  let k₀ : ((rt_model_l (M := M) Y ny)).Domain := ⟨k,kY⟩
  have wP : ((rt_model_l (M := M) Y ny)).mem ω P₀ := trP κ.val (stackP κ.val κStack) w.val below
  have wθ : ((rt_model_l (M := M) Y ny)).mem ω θ₀ := regθ.isCardinal.1.transitive γ₀ γθ ω above
  have closed := stacking_kunen_target_omega_closed_l Z nx ny trX trY (ZF.modelsKP (ZFC.models_zf_l CA)) KB
    (w := w) (a := κ) (P := P) (w' := ω) (P' := P₀) rfl rfl below closedX closedP
  have small : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Stack.val κ.val := by
    obtain_dep ⟨f,fInj⟩ := smallStack
    exact ⟨f.val,f.property,stacking_read_injection_l Z trX nx (ZF.modelsKP (ZFC.models_zf_l CA)) fInj⟩
  obtain_dep ⟨F,cert,rows⟩ := stacking_kunen_certified_in_target_power_l Z trY ny CB wf hw wP trX trP trT
    src dst map pCode tCode kMap (κ := κ₀) (γ := γ₀) (Stack := S₀) (E := E₀)
    (k := k₀) (cutoff := γ₀) shift κStack Stack.property trStack small agree
    (fun x hx => stackP x.val hx) eStack
    regθ.isLimitOrdinal wθ γθ hered above regular strong (.inl rfl) power closed
  exact ⟨CB,ω,κ₀,γ₀,S₀,E₀,F,rfl,rfl,rfl,rfl,rfl,cert,rows⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
