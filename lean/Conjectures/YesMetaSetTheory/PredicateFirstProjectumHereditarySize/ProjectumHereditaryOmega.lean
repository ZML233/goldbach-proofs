import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumHereditaryPrefix
import YesMetaZFC.SetTheory.Hereditary

/-! # 高度为 ω 时的第一投影遗传大小

背景模型内部的小传递集及其成员都进入任一非空 rud 闭集。应用这一事实，
把原 Jensen 层中遗传有限性精确刻画为归约初段的成员关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 非空 rud 闭集包含背景模型中每个内部有限的传递集。 -/
theoremₛ rd_transitive_finite_mem_l (Z : M.Models ZF) {ω B b T}
    (hw : M.IsOmega ω) (closed : Rd_closed_d B) (bB : M.mem b B)
    (trans : M.TransitiveSet T) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω T) :
    M.mem T B := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let η : Env M 2 := ⟨Fin.cases T (fun _ => B), fun _ => b⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)) }
  have sat x : φ.denote η x ↔ (M.mem x T → M.mem x B) := by
    simp only [φ, schema_read, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff]
    rfl
  have all := ZF.mem_ind_l M Z I φ η (by
    intro x ih
    apply (sat x).mpr
    intro xT
    have sub := trans x xT
    exact rd_finite_mem_l Z hw closed bB (ZF.finite_subset_l I Z fin sub)
      (fun y yx => (sat y).mp (ih y yx) (sub y yx)))
  exact rd_finite_mem_l Z hw closed bB fin (fun x xT => (sat x).mp (all x) xT)

/-- Zeman 1.2.3(b) 在第一投影为 ω 时的形式。传递闭包和编号图都属于原层。 -/
theoremₛ Ra_r1_d.hereditary_omega_iff_l (Z : M.Models ZF) {ω A α c C R p β B Q d S x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ω)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ω p β B Q d S)
    (pC : M.mem p C) :
    M.mem x B ↔ ∃ T ξ f, M.mem T C ∧ Tc_d x T ∧ M.mem ξ ω ∧ M.mem f C ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f T ξ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have cl := (ja_value_closed_l K h.index.1 h.level).1
  have tr := ja_value_trans_l K h.level
  obtain_dep ⟨e, _, ew⟩ := hw.1.1
  have eB := ((h.height e).mp ew).1
  constructor
  · intro xB
    obtain_dep ⟨U, ξ, f, _, uTr, xU, ξw, _, inj⟩ :=
      h.hereditary_enclosure_l Z hw oa hC hs hρ acc pC xB
    obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I Z x
    have finU : Finite_d I ω U := ⟨ξ, ξw, f, inj⟩
    have finT := ZF.finite_subset_l I Z finU (tc.2.2 U uTr xU)
    have tB := rd_transitive_finite_mem_l Z hw cl eB tc.1 finT
    obtain_dep ⟨ζ, g, ζw, gB, ginj⟩ := h.set_small_l Z hw oa hC hs hρ acc pC tB
    exact ⟨T, ζ, g, h.initial T tB, tc, ζw, h.initial g gB, ginj⟩
  · rintro ⟨T, ξ, f, _, tc, ξw, _, inj⟩
    have finT : Finite_d I ω T := ⟨ξ, ξw, f, inj⟩
    exact tr T (rd_transitive_finite_mem_l Z hw cl eB tc.1 finT) x tc.2.1

end YesMetaZFC.SetTheory.InnerModel
