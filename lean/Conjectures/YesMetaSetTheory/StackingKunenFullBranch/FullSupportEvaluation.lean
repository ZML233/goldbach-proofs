import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportTransport
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderMatrix

/-! # 原栈函数和全长坐标的实际求值

N 的分离取得属于原栈、值域也在原栈的全部代表函数。
替代沿 N 内的 π 限制图收集每个代表和每枚坐标的实际求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

/-- 在 N 中从全函数空间分离原 Jensen 栈内的代表，继承原层的选择与分离。 -/
theoremₛ stacking_jensen_representatives_l {κ a E A C : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A) (κA : M.mem κ A) :
    ∃ G, Dj_stock_d κ C G (fun f => M.mem f A) := by
  obtainₛ U, space := ⟪κ ⟶ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ G, inside := ⟪f ∈ U | f ∈ A⟫
  exact ⟨G, ⟨⟨κA, fun _ h => ja_separation_l Z oa lev h,
    fun _ h => ja_uniform_l Z oa lev κA h⟩, fun f =>
      (inside f).trans (and_congr ((space f).trans
        ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩) Iff.rfl)⟩⟩

/-- 求值图的每条边都经过原栈上的同一限制图。代表域是实际的 G × λ。 -/
theoremₛ stacking_full_evaluation_graph_l {κ lam A B j G : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A)) :
    ∃ D V, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D G lam ∧ Fn0_d D B V ∧
      ∀ p x, Rd_entry_d p x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M p f ξ ∧
        ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g := by
  obtainₛ D, prod := ⟪G ×ₖ lam⟫
  obtainₛ V, fn, spec := ⟪p ∈ D ↦ x ∈ B | ∃ f ∈ G, ∃ ξ ∈ lam, kpair0_sat_l(p,f,ξ) ∧
    ∃ g, rd_entry0_sat_l(f,g,j) ∧ rd_entry0_sat_l(ξ,x,g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨f, fG, ξ, ξlam, tag⟩ := (prod p).mp hp
    obtain ⟨ff, fA⟩ := (pool.read f).mp fG
    obtain_dep ⟨g, _, fg⟩ := map.inject.1.2.2 f fA
    obtain_dep ⟨x, _, ξx⟩ := (map.function_image_l Z fg ff).2.1 ξ ξlam
    exact ⟨x, f, fG, ξ, ξlam, tag, g, fg, ξx⟩
  case unique =>
    intro p _ x y hx hy
    obtain_dep ⟨f, fG, ξ, _, tag, g, fg, ξx⟩ := hx
    obtain_dep ⟨f', _, ξ', _, tag', g', fg', ξy⟩ := hy
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    have same := map.inject.1.1.2 f g g' fg fg'
    subst g'
    exact (fn0_function_l (ZF.modelsKP Z) (map.function_image_l Z fg ((pool.read f).mp fG).1)).1.2 ξ x y ξx ξy
  case bound =>
    rintro p x _ ⟨f, fG, ξ, _, _, g, fg, ξx⟩
    exact ((map.function_image_l Z fg ((pool.read f).mp fG).1).bound_l ξx).2
  exact ⟨D, V, prod, fn0_of_function_l (ZF.modelsKP Z) fn, fun p x => (spec p x).trans
    ⟨And.right, fun ⟨f, fG, ξ, ξlam, tag, g, fg, ξx⟩ =>
      ⟨(prod p).mpr ⟨f, fG, ξ, ξlam, tag⟩, f, fG, ξ, ξlam, tag, g, fg, ξx⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
