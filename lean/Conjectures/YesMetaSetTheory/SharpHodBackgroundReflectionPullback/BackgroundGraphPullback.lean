import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.BackgroundRankReflection
import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.GraphParameterReflection
import YesMetaZFC.Model.SetTheory.ProjectReflection

/-! # 背景反射秩段的回拉

若较大模型的实际反射截段在初等嵌入的像中，则源中对应集合提供图参数反射。
可数初等壳可在选取反射截段之后构造，使指定图和截段同时属于像。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Definitional.Project.FirstOrderSemantics Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theorem background_member_image_l {e : M.Domain → N.Domain} (elem : Pe_d e)
    (x y : M.Domain) : M.mem x y ↔ N.mem (e x) (e y) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  have closed : φ.FreeClosed := ⟨rfl, rfl⟩
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ closed ρ).trans
      (Formula.satisfies_mem_iff (image_env_l e ρ) .newest (.bound 1)))

/-- 反射截段在初等映射的像中时，沿原图的像回拉源模型需要的参数反射。 -/
theorem hod_background_graph_pullback_l {e : M.Domain → N.Domain} (elem : Pe_d e)
    {W G : M.Domain} (gW : N.mem (e G) (e W)) (trans' : N.TransitiveSet (e W))
    (ne' : Nonempty {x : N.Domain // N.mem x (e W)})
    (reflect : Pe_d (M := rt_model_l (e W) ne') (N := N) Subtype.val) :
    M.TransitiveSet W ∧ M.mem G W ∧
      ∃ ne : Nonempty {x : M.Domain // M.mem x W}, HodGraphParameterReflects_d ne G := by
  let ρ : Env M 1 := ⟨fun _ => W, fun _ => W⟩
  let φ : Formula 1 1 := Formula.isTransitive .newest
  have tr : M.TransitiveSet W ↔ N.TransitiveSet (e W) :=
    (Formula.satisfies_isTransitive_iff ρ .newest).symm.trans
      ((elem φ (Formula.isTransitive_freeClosed .newest rfl) ρ).trans
        (Formula.satisfies_isTransitive_iff (image_env_l e ρ) .newest))
  have trans := tr.mpr trans'
  have hg := (background_member_image_l elem G W).mpr gW
  let ne : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨G, hg⟩⟩
  exact ⟨trans, hg, ne, HodGraphParameterReflects_d.of_elementary_image_l
    trans ne e elem trans' ne' reflect⟩

/-- 先在背景中选择同一个含图的反射秩段，再构造含这两个对象的可数良基初等壳。 -/
theorem hod_background_countable_graph_reflection_l (Z : M.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M) (G : M.Domain) :
    ∃ δ W, V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
      ∃ S : Structure.{u}, S.Models ZF ∧ WellFounded S.mem ∧
        (∃ enumerate : Nat → S.Domain, Function.Surjective enumerate) ∧
        ¬ HodCountableOrdBound_d S ∧
        ∃ e : S.Domain → M.Domain, Pe_d e ∧
          ∃ U g : S.Domain, e U = W ∧ e g = G ∧ S.TransitiveSet U ∧ S.mem g U ∧
            ∃ ne : Nonempty {x : S.Domain // S.mem x U}, HodGraphParameterReflects_d ne g := by
  obtain ⟨δ, W, rank, limit, gW, ne, reflect⟩ := hod_background_rank_reflection_l Z wf bounded G
  let params : Fin 2 → M.Domain := Fin.cases G (fun _ => W)
  obtain ⟨A, elemA, inside, extS, enumerate, surj⟩ := countable_parameters_l M Z.1 params
  let S := reduct A.structure_m
  let e (x : S.Domain) : M.Domain := x.val
  have ZS : S.Models ZF := (submodel_models_l A elemA Z.1 ZF).mpr Z
  have elem : Pe_d (M := S) (N := M) e := by
    intro n φ closed ρ
    exact submodel_formula_l A elemA Z.1 extS φ closed ρ
  have wfS : WellFounded S.mem :=
    Subrelation.wf
      (fun {x y} h => (background_member_image_l elem x y).mp h) (InvImage.wf e wf)
  have noBound : ¬ HodCountableOrdBound_d S := hod_no_countable_ordinal_bound_l ZS enumerate surj
  let U : S.Domain := ⟨W, inside 1⟩
  let g : S.Domain := ⟨G, inside 0⟩
  have transW : M.TransitiveSet (e U) := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank
  have reflectW : Pe_d (M := rt_model_l (e U) ne) (N := M) Subtype.val := reflect
  obtain ⟨transU, gU, neU, reflectU⟩ :=
    hod_background_graph_pullback_l elem (W := U) (G := g) gW transW ne reflectW
  exact ⟨δ, W, rank, limit, gW, S, ZS, wfS, ⟨enumerate, surj⟩, noBound,
    e, elem, U, g, rfl, rfl, transU, gU, neU, reflectU⟩

end YesMetaZFC.SetTheory.InnerModel
