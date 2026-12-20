import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.StandardEmbedding
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # Stacking mice，Lemma 5.1 Claim 3 的内部初等性

当 k、P 和 T 都属于传递目标 N 时，把背景中已证的 P → T 初等性
转为 N 中同一张实际图的全部内部公式码初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {Y : M.Domain}
variable (trY : M.TransitiveSet Y) (ny : Nonempty {x // M.mem x Y})

private noncomputable def stacking_nested_point_l {A : ((rt_model_l (M := M) Y ny)).Domain}
    (na : Nonempty {x : ((rt_model_l (M := M) Y ny)).Domain // ((rt_model_l (M := M) Y ny)).mem x A})
    (nA : Nonempty {x : M.Domain // M.mem x A.val})
    (x : (rt_model_l (M := (rt_model_l (M := M) Y ny)) A na).Domain) : (rt_model_l (M := M) A.val nA).Domain :=
  ⟨x.val.val, x.property⟩

include trY in
private theoremₛ stacking_nested_truth_l {A : ((rt_model_l (M := M) Y ny)).Domain}
    (na : Nonempty {x : ((rt_model_l (M := M) Y ny)).Domain // ((rt_model_l (M := M) Y ny)).mem x A})
    (nA : Nonempty {x : M.Domain // M.mem x A.val})
    {n} (φ : Formula 1 n) (ρ : Env (rt_model_l (M := (rt_model_l (M := M) Y ny)) A na) n) :
    Formula.satisfies ρ φ ↔
      Formula.satisfies (image_env_l (stacking_nested_point_l ny na nA) ρ) φ := by
  let e := stacking_nested_point_l ny na nA
  have onto : Function.Surjective e := fun x =>
    ⟨⟨⟨x.val, trY A.val A.property x.val x.property⟩, x.property⟩,
      Subtype.ext rfl⟩
  exact formula_image_l e onto (fun _ _ => Iff.rfl) φ ρ

include trY in
/-- 由相对载体的同一隶属和良基背景的标准程序，得到 (rt_model_l (M := M) Y ny) 内部的初等图。
    返回的两套结构码均由 (rt_model_l (M := M) Y ny) 内的构造产生。 -/
theoremₛ stacking_kunen_native_elementary_l (Z : M.Models ZF)
    (wf : WellFounded M.mem) (ZN : ((rt_model_l (M := M) Y ny)).Models ZF)
    {ω P T k : ((rt_model_l (M := M) Y ny)).Domain} {p t R S : M.Domain}
    (hw : M.IsOmega ω.val)
    (trP : M.TransitiveSet P.val) (trT : M.TransitiveSet T.val)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P.val R)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T.val S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω.val p t P.val T.val k.val) :
    ∃ a B b D, Smem_d (kp_pair_l (ZF.modelsKP ZN)) a P B ∧
      Smem_d (kp_pair_l (ZF.modelsKP ZN)) b T D ∧
      Smap_d (kp_pair_l (ZF.modelsKP ZN)) ω a b P T k := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let K := ZF.modelsKP ZN
  let J := kp_pair_l K
  have nw := rt_omega_l trY ny Z.1 ω hw
  have well : WellFounded ((rt_model_l (M := M) Y ny)).mem := InvImage.wf Subtype.val wf
  have std : Omega_std_d ω := fun n hn => std_of_acc_l K nw (well.apply n) hn
  have transP : ((rt_model_l (M := M) Y ny)).TransitiveSet P := fun a ha b hb => trP a.val ha b.val hb
  have transT : ((rt_model_l (M := M) Y ny)).TransitiveSet T := fun a ha b hb => trT a.val ha b.val hb
  have io := rt_entry_l trY ny Z.1
  have fn := (rt_fn_l trY ny Z.1 P T k).mpr (fn0_of_function_l (ZF.modelsKP Z) map.1.1)
  have inj : (rt_model_l (M := M) Y ny).IsSetInjectionFromTo J k P T :=
    ⟨fn0_function_l K fn, fun x y z hx hy => Subtype.ext
      (map.1.2 x.val y.val z.val ((io x z k).mp hx) ((io y z k).mp hy))⟩
  obtain ⟨x, hx⟩ := src.1.2.1
  obtain ⟨y, hy⟩ := dst.1.2.1
  let px : ((rt_model_l (M := M) Y ny)).Domain := ⟨x, trY P.val P.property x hx⟩
  let ty : ((rt_model_l (M := M) Y ny)).Domain := ⟨y, trY T.val T.property y hy⟩
  let np : Nonempty {x : ((rt_model_l (M := M) Y ny)).Domain // ((rt_model_l (M := M) Y ny)).mem x P} := ⟨⟨px, hx⟩⟩
  let nt : Nonempty {x : ((rt_model_l (M := M) Y ny)).Domain // ((rt_model_l (M := M) Y ny)).mem x T} := ⟨⟨ty, hy⟩⟩
  let pNonempty : Nonempty {x : M.Domain // M.mem x P.val} := ⟨⟨x, hx⟩⟩
  let tNonempty : Nonempty {x : M.Domain // M.mem x T.val} := ⟨⟨y, hy⟩⟩
  obtain_dep ⟨a, B, asrc, bmem⟩ := smdl_membership_l J ZN (X := P) ⟨px, hx⟩
  obtain_dep ⟨b, D, adst, dmem⟩ := smdl_membership_l J ZN (X := T) ⟨ty, hy⟩
  let srcN : Smem_d J a P B := ⟨asrc, bmem⟩
  let dstN : Smem_d J b T D := ⟨adst, dmem⟩
  refine ⟨a, B, b, D, srcN, dstN, ?_⟩
  apply YesMetaZFC.SetTheory.Internal.StackingKunenClaimThree.smap_of_standard_elementary_l ZN nw std srcN dstN transP transT
    (nc := np) (nx := nt) inj
  intro n φ closed ρ τ values
  let α := image_env_l (stacking_nested_point_l ny np pNonempty) ρ
  let β := image_env_l (stacking_nested_point_l ny nt tNonempty) τ
  have transported := smap_source_l I Z hw src.1 dst.1 map φ closed
    ⟨α.bound, α.free⟩ ⟨β.bound, β.free⟩
    (fun i => (io (ρ.bound i).val (τ.bound i).val k).mp (values i))
  exact (stacking_nested_truth_l trY ny np pNonempty φ ρ).trans
    ((smem_formula_l I src pNonempty φ α).trans
      (transported.trans ((smem_formula_l I dst tNonempty φ β).symm.trans
        (stacking_nested_truth_l trY ny nt tNonempty φ τ).symm)))

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
