import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefDelta
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.FamilyBound

/-! # 带谓词 Def 层的有限 rudimentary 界

四次 Def 后继容纳运算输出的成员，下一后继按统一的有界成员公式取得输出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

private theoremₛ jpdef_rud_step_l {ω U V a b c y : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U)
    (next : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U V)
    (ha : M.mem a U) (hb : M.mem b U) (hc : M.mem c U)
    (covered : M.MemberSubset y U) {g : Rd_sym} (value : Rd_fun_d g a b c y) : M.mem y V := by
  obtain_dep ⟨T, trace, step⟩ := next
  let ne : Nonempty {x : M.Domain // M.mem x U} := ⟨⟨a, ha⟩⟩
  let η : Env (rt_model_l U ne) 3 :=
    ⟨Fin.cases ⟨a, ha⟩ (Fin.cases ⟨b, hb⟩ (fun _ => ⟨c, hc⟩)), fun _ => ⟨a, ha⟩⟩
  let f : Formula 1 4 := rd_member_m g (.bound 1) (.bound 2) (.bound 3) .newest
  refine jpdef_delta_mem_l Z ne hw tr (fun x hx => ((trace x).mp hx).1) step f
    (rd_member_closed_l g _ _ _ _ rfl rfl rfl rfl) (rd_member_delta_l g _ _ _ _) η ?_
  intro x
  have test : Formula.satisfies ((image_env_l (N := M) Subtype.val η).push x) f ↔
      Rd_mem_d g a b c x :=
    rd_member_sat_l (ZF.modelsKP Z) ((image_env_l (N := M) Subtype.val η).push x)
      g (.bound 1) (.bound 2) (.bound 3) .newest
  exact ⟨fun hx => ⟨covered x hx, test.mpr ((value x).mp hx)⟩,
    fun ⟨_, hit⟩ => (value x).mpr (test.mp hit)⟩

private theoremₛ jpdef_pair_step_l {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (old : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    ∃ b V, M.IsOrdinal b ∧ M.SuccessorOf b a ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V ∧
      Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U V ∧ Rd_pair_step_d U V := by
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨V, new⟩ := jpdef_value_exists_l Z P ρ ω ob
  have next := jpdef_value_successor_zf_l Z P ρ hw succ old new
  have incl := jpdef_value_mono_l Z P ρ (ob.transitive a succ.predecessor_mem) old new
  refine ⟨b, V, ob, succ, new, next, incl, fun x y z hx hy hz => ?_⟩
  have covered : M.MemberSubset z U :=
    fun t ht => by
      rcases (hz t).mp ht with rfl | rfl
      · exact hx
      · exact hy
  exact jpdef_rud_step_l Z P ρ hw (jpdef_value_trans_induction_l Z P ρ hw old) next hx hy hx
    covered (g := .pair) hz

/-- 同一 Def 层中的实参所生成的全部有限基运算值，以及原层本身，
    属于恰好五次序数后继处的实际 Def 层。 -/
theoremₛ jpdef_rud_five_successors_zf_l {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (old : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    ∃ a₁ a₂ a₃ a₄ b V,
      M.SuccessorOf a₁ a ∧ M.SuccessorOf a₂ a₁ ∧ M.SuccessorOf a₃ a₂ ∧
      M.SuccessorOf a₄ a₃ ∧ M.SuccessorOf b a₄ ∧ M.IsOrdinal b ∧
      Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V ∧ M.mem U V ∧
      ∀ g x y z t, M.mem x U → M.mem y U → M.mem z U → Rd_fun_d g x y z t → M.mem t V := by
  obtain_dep ⟨a₁, U₁, o₁, succ₁, h₁, next₁, pair₁⟩ := jpdef_pair_step_l Z P ρ hw oa old
  obtain_dep ⟨a₂, U₂, o₂, succ₂, h₂, _, pair₂⟩ := jpdef_pair_step_l Z P ρ hw o₁ h₁
  obtain_dep ⟨a₃, U₃, o₃, succ₃, h₃, _, pair₃⟩ := jpdef_pair_step_l Z P ρ hw o₂ h₂
  obtain_dep ⟨a₄, U₄, o₄, succ₄, h₄, _, pair₄⟩ := jpdef_pair_step_l Z P ρ hw o₃ h₃
  obtain_dep ⟨b, V, ob, succ₅, hV, next, pair₅⟩ := jpdef_pair_step_l Z P ρ hw o₄ h₄
  have tr := jpdef_value_trans_induction_l Z P ρ hw old
  have enlarge : M.MemberSubset U₁ U₄ :=
    fun t ht => pair₄.1 t (pair₃.1 t (pair₂.1 t ht))
  have fiber (x y w : M.Domain) (hx : M.mem x U) (hy : M.mem y U)
      (v : Rd_fiber_d x y w) : M.mem w U₄ := by
    have covered : M.MemberSubset w U :=
      fun t ht => (rd_entry_transitive_l tr hx ((v t).mp ht)).1
    exact enlarge w (jpdef_rud_step_l Z P ρ hw tr next₁ hx hy hx covered (g := .fiber) v)
  have memberBound := rd_output_bound_l tr pair₁ pair₂ pair₃ pair₄ (fun _ h => h) fiber
  have self : M.mem U U₁ := by
    obtain_dep ⟨T, trace, step⟩ := next₁
    exact (jpdef_transitive_l Z hw tr (fun x hx => ((trace x).mp hx).1) step).2.2.1
  exact ⟨a₁, a₂, a₃, a₄, b, V, succ₁, succ₂, succ₃, succ₄, succ₅, ob, hV,
    pair₅.1 U (enlarge U self), fun g x y z t hx hy hz val =>
    jpdef_rud_step_l Z P ρ hw (jpdef_value_trans_induction_l Z P ρ hw h₄) next
      (enlarge x (pair₁.1 x hx)) (enlarge y (pair₁.1 y hy)) (enlarge z (pair₁.1 z hz))
      (fun w wh => memberBound g x y z w hx hy hz ((val w).mp wh)) val⟩

end YesMetaZFC.SetTheory.InnerModel
