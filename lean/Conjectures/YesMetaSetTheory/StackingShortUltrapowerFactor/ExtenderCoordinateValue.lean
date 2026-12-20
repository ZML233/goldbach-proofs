import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderOrdinals

/-! # 常值临界序数在坍塌中的值

恒等代表列出支撑中的序数。每个这样的序数都在常值 κ 的坍塌值内，
而常值 κ 的坍塌值的每个成员都有恒等代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

namespace Dj_real_d
variable (Z : M.Models ZF)
variable {κ X lam δ Y j A G T F H f : M.Domain}
variable (s : Dj_real_d (ZF.modelsKP Z) κ X lam δ Y j A G T F)
variable (hg : M.mem H G) (idH : ∀ i a, Rd_entry_d i a H → i = a)
variable (fg : M.mem f G) (cf : Rs_const_d κ κ f)
variable (coords : ∀ i, M.mem i δ → Dj_realize_d F H i i)

include s hg idH fg cf coords in
private theoremₛ coordinate_mem_constant_l {η u : M.Domain}
    (ηδ : M.mem η δ) (fu : Dj_realize_d F f η u) :
    M.MemberSubset δ u := by
  intro ξ ξδ
  let x : Dj_term_m G δ := ⟨H, ξ, hg, ξδ⟩
  let y : Dj_term_m G δ := ⟨f, ξ, fg, ξδ⟩
  obtain_dep ⟨v, _, fv⟩ := s.value_l Z y
  have left : Dj_cval_d κ δ G F κ v := ⟨f, fg, cf, ξ, ξδ, fv⟩
  have right : Dj_cval_d κ δ G F κ u := ⟨f, fg, cf, η, ηδ, fu⟩
  have same := (s.constant_iff_l Z left right).mpr rfl
  have yu : y.value F u := same ▸ fv
  have compare := s.simultaneous_l Z (x := x) (y := y) ξδ rfl rfl (s.member _ _ hg fg)
  obtain_dep ⟨i, ik, read⟩ := s.realize_l Z (s.principal_l Z (s.sub _ ξδ)) compare
  obtain_dep ⟨a, _, ia⟩ := (s.functions _ hg).2.1 i ik
  exact (s.member_l Z (x := x) (y := y) (coords ξ ξδ) yu).mpr
    ((read a κ ia (cf i ik)).mp (idH i a ia ▸ ik))

include s hg idH fg cf coords in
/-- 在非空封闭支撑上，常值 κ 的实际坍塌值正好是支撑序数。 -/
theoremₛ constant_critical_value_l {P : M.Domain → Prop} {Q η u : M.Domain}
    (pool : Dj_stock_d κ A G P)
    (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (close : Dj_closed_d lam j δ) (ηδ : M.mem η δ) (fu : Dj_realize_d F f η u) :
    u = δ := by
  let k := ZF.modelsKP Z
  let y : Dj_term_m G δ := ⟨f, η, fg, ηδ⟩
  have lower := s.coordinate_mem_constant_l Z hg idH fg cf coords ηδ fu
  refine Z.1.eq_of_same_members u δ fun w => ⟨?_, lower w⟩
  intro wu
  have ut := s.bound_l Z (x := y) fu
  obtain_dep ⟨x, xw⟩ := s.onto_l Z (s.trans_l Z u ut w wu)
  obtain_dep ⟨ξ, ξδ, hw⟩ := s.ordinal_rep_l Z pool sq cq full close hg idH xw (y := y) fu wu (by
    intro _ a i b _ ib ab
    have fn := s.functions _ fg
    have bκ := (fn0_function_l k fn).1.2 i b κ ib (cf i (fn.bound_l ib).1)
    exact bκ ▸ ab)
  let r : Dj_term_m G δ := ⟨H, ξ, hg, ξδ⟩
  have eq : w = ξ := (s.eq_l Z (x := r) (y := r) hw (coords ξ ξδ)).mpr (s.refl_l Z r)
  exact eq.symm ▸ ξδ

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
