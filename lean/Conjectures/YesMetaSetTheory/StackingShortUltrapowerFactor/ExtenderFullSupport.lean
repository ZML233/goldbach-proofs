import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFactorGraph

/-! # 全长支撑的坍塌与恒等因子

两次呈示读取同一代表域和同一关系。坍塌的递归唯一性给出
传递像及求值图的一致，因子图因此逐点取恒等值。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

namespace Dj_real_d

theoremₛ same_support_collapse_l (Z : M.Models ZF)
    {κ X lam α Y j A G V F T H : M.Domain}
    (left : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F)
    (right : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G T H) :
    V = T ∧ F = H := by
  obtain_dep ⟨D, R, leftPairs, leftEdges, leftCollapse⟩ := left.raw
  obtain_dep ⟨E, S, rightPairs, rightEdges, rightCollapse⟩ := right.raw
  have same := Z.1.eq_of_same_members E D fun p => (rightPairs p).trans (leftPairs p).symm
  subst E
  have edge (a b : M.Domain) : Rd_entry_d a b R ↔ Rd_entry_d a b S :=
    (leftEdges a b).trans (rightEdges a b).symm
  have other : Wc_map_d D R T H :=
    ⟨rightCollapse.transitive, rightCollapse.function, rightCollapse.onto, fun a ha x hx ax y hy =>
      (rightCollapse.equation a ha x hx ax y hy).trans
        (exists_congr fun b => and_congr_right fun _ => and_congr (edge b a).symm Iff.rfl)⟩
  exact ⟨leftCollapse.unique_l Z other, leftCollapse.graph_unique_l Z other⟩

/-- 全长支撑的实际因子是双射，并在两边逐代表对应。 -/
theoremₛ full_support_factor_l (Z : M.Models ZF)
    {κ X lam Y j A G V F T H : M.Domain}
    (left : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G V F)
    (right : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G T H) :
    V = T ∧ F = H ∧ ∃ e, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T ∧
      (∀ x y, Rd_entry_d x y e ↔ Je_common_value_d lam G F H x y) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x T ∧ x = y) := by
  obtain ⟨carrier, values⟩ := left.same_support_collapse_l Z right
  refine ⟨carrier, values, ?_⟩
  subst V F
  let k := ZF.modelsKP Z
  obtain ⟨e, ee, idRead⟩ := fn0_identity_l k T
  refine ⟨e, ⟨⟨fn0_function_l k ee, ?_⟩, ?_⟩, ?_, idRead⟩
  · intro x y w xw yw
    exact ((idRead x w).mp xw).2.trans ((idRead y w).mp yw).2.symm
  · exact fun x hx => ⟨x, hx, (idRead x x).mpr ⟨hx, rfl⟩⟩
  · intro x y
    refine (idRead x y).trans ⟨?_, ?_⟩
    · rintro ⟨hx, rfl⟩
      obtain_dep ⟨a, ax⟩ := right.onto_l Z hx
      exact ⟨a.fn, a.member, a.pt, a.index, ax, ax⟩
    · rintro ⟨f, fg, ξ, ξlam, fx, fy⟩
      let a : Dj_term_m G lam := ⟨f, ξ, fg, ξlam⟩
      have hx := right.bound_l Z (x := a) fx
      obtain_dep ⟨_, _, _, _, collapse⟩ := right.raw
      obtain ⟨p, tag, px⟩ := fx
      obtain ⟨q, tag', qy⟩ := fy
      have same := kpair_unique_l M Z.1 tag tag'
      subst q
      exact ⟨hx, (fn0_function_l k collapse.function).1.2 p x y px qy⟩

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
