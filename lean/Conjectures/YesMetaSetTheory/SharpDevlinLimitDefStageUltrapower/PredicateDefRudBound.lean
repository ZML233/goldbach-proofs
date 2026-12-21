import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefRudFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Closure

/-! # 有限 Def 高度的 rud 扩张与极限层闭性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 整个有限基一步扩张集合属于原 Def 索引的第六个后继层。
    输入可以是原层本身或其一个元素。 -/
theoremₛ jpdef_rud_expansion_six_successors_l {ω a U W S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (old : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U)
    (hW : W = U ∨ M.mem W U) (hS : Rd_step_d W S) :
    ∃ a₁ a₂ a₃ a₄ a₅ b V,
      M.SuccessorOf a₁ a ∧ M.SuccessorOf a₂ a₁ ∧ M.SuccessorOf a₃ a₂ ∧
      M.SuccessorOf a₄ a₃ ∧ M.SuccessorOf a₅ a₄ ∧ M.SuccessorOf b a₅ ∧
      M.IsOrdinal b ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V ∧ M.mem S V := by
  obtain_dep ⟨a₁, a₂, a₃, a₄, a₅, H, succ₁, succ₂, succ₃, succ₄, succ₅, o₅, hH, UH, output⟩ :=
    jpdef_rud_five_successors_zf_l Z P ρ hw oa old
  obtain_dep ⟨b, ob, succ₆⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) o₅
  obtain ⟨V, hV⟩ := jpdef_value_exists_l Z P ρ ω ob
  obtain_dep ⟨T, trace, step⟩ := jpdef_value_successor_zf_l Z P ρ hw succ₆ hH hV
  have tr := jpdef_value_trans_induction_l Z P ρ hw hH
  have trU := jpdef_value_trans_induction_l Z P ρ hw old
  have WH : M.mem W H := hW.elim (fun eq => eq.symm ▸ UH) (tr U UH W)
  have WU : M.MemberSubset W U :=
    hW.elim (fun eq => eq.symm ▸ (show M.MemberSubset U U from fun _ h => h)) (trU W)
  have covered : M.MemberSubset S H := by
    intro t ht
    rcases (hS t).mp ht with ht | ⟨g, x, y, z, hx, hy, hz, value⟩
    · exact tr W WH t ht
    · exact output g x y z t (WU x hx) (WU y hy) (WU z hz) value
  let ne : Nonempty {x : M.Domain // M.mem x H} := ⟨⟨W, WH⟩⟩
  let η : Env (rt_model_l H ne) 1 := ⟨fun _ => ⟨W, WH⟩, fun _ => ⟨W, WH⟩⟩
  let f : Formula 1 2 := .disj (.mem .newest (.bound 1)) (rd_value_m (.bound 1) .newest)
  have closed : f.FreeClosed := ⟨⟨rfl, rfl⟩, rd_value_m_freeClosed _ _ rfl rfl⟩
  have delta : f.IsDelta0 := .disj (.mem _ _) (rd_value_delta_l _ _)
  refine ⟨a₁, a₂, a₃, a₄, a₅, b, V, succ₁, succ₂, succ₃, succ₄, succ₅, succ₆, ob, hV, ?_⟩
  refine jpdef_delta_mem_l Z ne hw tr (fun x hx => ((trace x).mp hx).1) step f closed delta η ?_
  intro t
  have read : Formula.satisfies ((image_env_l (N := M) Subtype.val η).push t) f ↔
      M.mem t W ∨ Rd_value_d W t := by
    simp only [f, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
      rd_value_sat_l (ZF.modelsKP Z)] <;> rfl
  exact ⟨fun ht => ⟨covered t ht, read.mpr ((hS t).mp ht)⟩,
    fun ⟨_, ht⟩ => (hS t).mpr (read.mp ht)⟩

include Z in
private theoremₛ jpdef_rud_successor_below_l {α i j : M.Domain}
    (lim : M.IsLimitOrdinal α) (hi : M.mem i α) (hs : M.SuccessorOf j i) : M.mem j α := by
  obtain ⟨c, hc, ic⟩ := lim.2.2 i hi
  refine ordinal_down_l (ZF.modelsKP Z) (KP.successor_isOrdinal (ZF.modelsKP Z) (lim.1.mem hi) hs)
    lim.1 ?_ hc
  intro x xj
  rcases (hs x).mp xj with xi | eq
  · exact (lim.1.mem hc).transitive i ic x xi
  · exact (Z.1.eq_of_same_members x i eq).symm ▸ ic

/-- 任意实际极限 Def 层对 Jensen 有限基的全部运算闭合。 -/
theoremₛ jpdef_value_limit_rud_closed_l {ω α A : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (layer : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω α A) : Rd_closed_d A := by
  have combine {a b U V : M.Domain}
      (ha : M.mem a α) (hb : M.mem b α)
      (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hV : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V) :
      ∃ c W, M.mem c α ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω c W ∧
        M.MemberSubset U W ∧ M.MemberSubset V W := by
    have oa := lim.1.mem ha
    have ob := lim.1.mem hb
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with eq | ab | ba
    · subst b
      exact ⟨a, U, ha, hU, fun _ h => h, jpdef_value_mono_l Z P ρ (fun _ h => h) hV hU⟩
    · exact ⟨b, V, hb, hV, jpdef_value_mono_l Z P ρ (ob.transitive a ab) hU hV, fun _ h => h⟩
    · exact ⟨a, U, ha, hU, fun _ h => h, jpdef_value_mono_l Z P ρ (oa.transitive b ba) hV hU⟩
  intro g x y z hx hy hz t value
  obtain_dep ⟨i, iα, X, hX, hxX⟩ := (jpdef_value_limit_l Z P ρ lim layer x).mp hx
  obtain_dep ⟨j, jα, Y, hY, hyY⟩ := (jpdef_value_limit_l Z P ρ lim layer y).mp hy
  obtain_dep ⟨k, kα, D, hD, hzD⟩ := (jpdef_value_limit_l Z P ρ lim layer z).mp hz
  obtain_dep ⟨m, C, mα, hC, XC, YC⟩ := combine iα jα hX hY
  obtain_dep ⟨a, U, aα, hU, CU, DU⟩ := combine mα kα hC hD
  obtain_dep ⟨_, _, _, _, b, V, succ₁, succ₂, succ₃, succ₄, succ₅, _, hV, _, output⟩ :=
    jpdef_rud_five_successors_zf_l Z P ρ hw (lim.1.mem aα) hU
  have inside {i j : M.Domain} (hi : M.mem i α) (hs : M.SuccessorOf j i) : M.mem j α :=
    jpdef_rud_successor_below_l Z lim hi hs
  have bα := inside (inside (inside (inside (inside aα succ₁) succ₂) succ₃) succ₄) succ₅
  have tV := output g x y z t (CU x (XC x hxX)) (CU y (YC y hyY)) (DU z hzD) value
  exact (jpdef_value_limit_l Z P ρ lim layer t).mpr ⟨b, bα, V, hV, tV⟩

/-- 极限 Def 层包含任一已有源集合的整个有限基一步扩张。 -/
theoremₛ jpdef_value_limit_rud_expansion_l {ω α A W S : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (layer : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω α A) (hW : M.mem W A)
    (step : Rd_step_d W S) : M.mem S A := by
  obtain_dep ⟨a, aα, U, hU, hWU⟩ := (jpdef_value_limit_l Z P ρ lim layer W).mp hW
  obtain_dep ⟨_, _, _, _, _, b, V, succ₁, succ₂, succ₃, succ₄, succ₅, succ₆, _, hV, hS⟩ :=
    jpdef_rud_expansion_six_successors_l Z P ρ hw (lim.1.mem aα) hU (Or.inr hWU) step
  have inside {i j : M.Domain} (hi : M.mem i α) (hs : M.SuccessorOf j i) : M.mem j α :=
    jpdef_rud_successor_below_l Z lim hi hs
  have a₅α := inside (inside (inside (inside (inside aα succ₁) succ₂) succ₃) succ₄) succ₅
  exact (jpdef_value_limit_l Z P ρ lim layer S).mpr ⟨b, inside a₅α succ₆, V, hV, hS⟩

end YesMetaZFC.SetTheory.InnerModel
