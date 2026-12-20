import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.ShortHull
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.WeakCompactCertification
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.StandardEmbedding

/-! # Stacking mice · 从源内实际小壳到 Claim 3

在传递源内构造 P 和 χ，沿同一函数图将 χ 的原语言初等性读到背景。
背景良基性使这张图保存背景的全部内部公式码。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X : M.Domain}
variable (nx : Nonempty {x // M.mem x X}) (trX : M.TransitiveSet X)

private noncomputable def stacking_inner_point_l {P : ((rt_model_l (M := M) X nx)).Domain}
    (ni : Nonempty {x : ((rt_model_l (M := M) X nx)).Domain // ((rt_model_l (M := M) X nx)).mem x P})
    (no : Nonempty {x : M.Domain // M.mem x P.val})
    (a : (rt_model_l P.val no).Domain) : (rt_model_l (M := (rt_model_l (M := M) X nx)) P ni).Domain :=
  ⟨⟨a.val,trX P.val P.property a.val a.property⟩,a.property⟩

private theoremₛ stacking_inner_formula_l {P : ((rt_model_l (M := M) X nx)).Domain}
    (ni : Nonempty {x : ((rt_model_l (M := M) X nx)).Domain // ((rt_model_l (M := M) X nx)).mem x P})
    (no : Nonempty {x : M.Domain // M.mem x P.val})
    {n} (φ : Formula 1 n) (ρ : Env (rt_model_l P.val no) n) :
    Formula.satisfies ρ φ ↔
      Formula.satisfies (image_env_l (stacking_inner_point_l nx trX ni no) ρ) φ := by
  let e := stacking_inner_point_l nx trX ni no
  have onto : Function.Surjective e := fun a =>
    ⟨⟨a.val.val,a.property⟩,Subtype.ext (Subtype.ext rfl)⟩
  exact formula_image_l e onto (fun _ _ => Iff.rfl) φ ρ

include trX in
private theoremₛ stacking_ambient_transitive_l
    {P : ((rt_model_l (M := M) X nx)).Domain} (tp : ((rt_model_l (M := M) X nx)).TransitiveSet P) : M.TransitiveSet P.val := by
  intro a ap b ba
  have aX := trX P.val P.property a ap
  exact tp ⟨a,aX⟩ ap ⟨b,trX a aX b ba⟩ ba

variable (Z : M.Models ZF) (ZX : ((rt_model_l (M := M) X nx)).Models ZF)

include trX in
private theoremₛ stacking_ambient_hull_map_l
    {w P H χ p q R S : ((rt_model_l (M := M) X nx)).Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega w.val)
    (tp : M.TransitiveSet P.val) (th : M.TransitiveSet H.val)
    (src : Smem_d (kp_pair_l (ZF.modelsKP ZX)) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP ZX)) q H S) (map : Smap_d (kp_pair_l (ZF.modelsKP ZX)) w p q P H χ) :
    ∃ a b Rp Rh, Smem_d (kp_pair_l (ZF.modelsKP Z)) a P.val Rp ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b H.val Rh ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) w.val a b P.val H.val χ.val := by
  let K := ZF.modelsKP Z
  let KX := ZF.modelsKP ZX
  have wn := rt_omega_l trX nx Z.1 w hw
  have standard : Omega_std_d w.val := fun k hk => std_of_acc_l K hw (wf.apply k) hk
  have graph := (rt_fn_l trX nx Z.1 P H χ).mp (fn0_of_function_l KX map.1.1)
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) χ.val P.val H.val := by
    refine ⟨fn0_function_l K graph,?_⟩
    intro a b y ay by'
    let a' : ((rt_model_l (M := M) X nx)).Domain := ⟨a,trX P.val P.property a (graph.bound_l ay).1⟩
    let b' : ((rt_model_l (M := M) X nx)).Domain := ⟨b,trX P.val P.property b (graph.bound_l by').1⟩
    let y' : ((rt_model_l (M := M) X nx)).Domain := ⟨y,trX H.val H.property y (graph.bound_l ay).2⟩
    exact congrArg Subtype.val (map.1.2 a' b' y' ((rt_entry_l trX nx Z.1 a' y' χ).mpr ay)
      ((rt_entry_l trX nx Z.1 b' y' χ).mpr by'))
  obtain ⟨a,ha⟩ := src.1.2.1
  obtain ⟨b,hb⟩ := dst.1.2.1
  let niP : Nonempty {x : ((rt_model_l (M := M) X nx)).Domain // ((rt_model_l (M := M) X nx)).mem x P} := ⟨⟨a,ha⟩⟩
  let niH : Nonempty {x : ((rt_model_l (M := M) X nx)).Domain // ((rt_model_l (M := M) X nx)).mem x H} := ⟨⟨b,hb⟩⟩
  let noP : Nonempty {x : M.Domain // M.mem x P.val} := ⟨⟨a.val,ha⟩⟩
  let noH : Nonempty {x : M.Domain // M.mem x H.val} := ⟨⟨b.val,hb⟩⟩
  obtain_dep ⟨a',Rp,aModel,aRel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := P.val) ⟨a.val,ha⟩
  obtain_dep ⟨b',Rh,bModel,bRel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := H.val) ⟨b.val,hb⟩
  let source : Smem_d (kp_pair_l (ZF.modelsKP Z)) a' P.val Rp := ⟨aModel,aRel⟩
  let target : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' H.val Rh := ⟨bModel,bRel⟩
  refine ⟨a',b',Rp,Rh,source,target,?_⟩
  apply YesMetaZFC.SetTheory.Internal.StackingKunenClaimThree.smap_of_standard_elementary_l Z hw standard source target tp th
    (nc := noP) (nx := noH) inj
  intro n φ cl ρ τ values
  let α := image_env_l (stacking_inner_point_l nx trX niP noP) ρ
  let β := image_env_l (stacking_inner_point_l nx trX niH noH) τ
  have transported := smap_source_l (kp_pair_l (ZF.modelsKP ZX)) ZX wn src.1 dst.1 map φ cl
    ⟨α.bound,α.free⟩ ⟨β.bound,β.free⟩
    (fun i => (rt_entry_l trX nx Z.1 (α.bound i).val (β.bound i).val χ).mpr (values i))
  exact (stacking_inner_formula_l nx trX niP noP φ ρ).trans
    (((smem_formula_l (kp_pair_l (ZF.modelsKP ZX)) src niP φ α).trans transported).trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP ZX)) dst niH φ β).symm.trans (stacking_inner_formula_l nx trX niH noH φ τ).symm))

variable {Y : M.Domain} (ny : Nonempty {x // M.mem x Y})
variable (CA : ((rt_model_l (M := M) X nx)).Models ZFC)

include trX in
/-- 在既定弱紧致嵌入 π 的源中，从原栈构造 P 和 χ，并按 Claim 3
    在目标中得到由 π 派生的完整幂集算子。 -/
theoremₛ stacking_kunen_claim_three_from_hull_l
    {w κ θ H Stack : ((rt_model_l (M := M) X nx)).Domain} {E γ c d R S π : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega w.val) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) w.val c d X Y π)
    (shift : Rd_entry_d κ.val γ π) (moved : M.mem κ.val γ)
    (fixed : ∀ a, M.mem a κ.val → Rd_entry_d a a π)
    (facts : YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree.Stacking_target_inputs_d (ZF.modelsKP (ZFC.models_zf_l CA)) w κ θ H)
    (trStack : M.TransitiveSet Stack.val)
    (κStack : M.mem κ.val Stack.val) (eStack : M.mem E Stack.val)
    (smallStack : ((rt_model_l (M := M) X nx)).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) Stack κ)
    (closedX : ∀ δ f, M.mem δ κ.val → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ X → M.mem f X) :
    ∃ (CB : ((rt_model_l (M := M) Y ny)).Models ZFC) (ω κ₀ γ₀ Stack₀ E₀ F : ((rt_model_l (M := M) Y ny)).Domain),
      ω.val = w.val ∧ κ₀.val = κ.val ∧ γ₀.val = γ ∧ Stack₀.val = Stack.val ∧ E₀.val = E ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree.Stacking_collapse_cert_d (ZFC.models_zf_l CB) ω κ₀ γ₀ γ₀ Stack₀ E₀ F ∧
      ∀ x z : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x z F ↔ ((rt_model_l (M := M) Y ny)).mem x Stack₀ ∧ ((rt_model_l (M := M) Y ny)).MemberSubset x κ₀ ∧
        ∃ y : ((rt_model_l (M := M) Y ny)).Domain, Rd_entry_d x.val y.val π ∧
          ∀ a, ((rt_model_l (M := M) Y ny)).mem a z ↔ ((rt_model_l (M := M) Y ny)).mem a y ∧ ((rt_model_l (M := M) Y ny)).mem a γ₀ := by
  let ZA := ZFC.models_zf_l CA
  have wn := rt_omega_l trX nx Z.1 w hw
  have trS : ((rt_model_l (M := M) X nx)).TransitiveSet Stack := fun x hx y hy => trStack x.val hx y.val hy
  obtain_dep ⟨P,χ,p,Rp,h,Rh,tp,pCode,hCode,χmap,equiv,covers,_,pc⟩ :=
    stacking_kunen_inner_hull_l CA wn facts trS smallStack
  have trP := stacking_ambient_transitive_l nx trX tp
  have trH := stacking_ambient_transitive_l nx trX (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) ZA facts.2.2.2.1)
  obtain_dep ⟨p',h',Rp',Rh',fromP,intoH,raw⟩ :=
    stacking_ambient_hull_map_l nx trX Z ZA wf hw trP trH pCode hCode χmap
  have coversRaw : ∀ x, M.mem x Stack.val → ∃ z, Rd_entry_d z x χ.val := by
    intro x hx
    let a : ((rt_model_l (M := M) X nx)).Domain := ⟨x,trX Stack.val Stack.property x hx⟩
    obtain ⟨z,za⟩ := covers a hx
    exact ⟨z.val,(rt_entry_l trX nx Z.1 z a χ).mp za⟩
  have smallP : ((rt_model_l (M := M) X nx)).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) P κ :=
    equiv.elim fun f hf => ⟨f,hf.1⟩
  have closedP : ∀ f, ((rt_model_l (M := M) X nx)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) f w P → ((rt_model_l (M := M) X nx)).mem f P :=
    fun f ff => pc w f facts.1.1 ff
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree.stacking_kunen_claim_three_l Z nx ny CA wf hw trX trY src dst map shift moved fixed
    facts trP trStack fromP intoH raw coversRaw κStack eStack smallP smallStack closedX closedP

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
