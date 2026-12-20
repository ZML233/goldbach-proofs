import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportRepresentativeLaws
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportPrincipalTrace
import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators

/-! # Stacking Lemma 5.1 等号分支的全长生成元

用来自原栈的同一代表族实际构造 N 内的全长坍塌。以这张坍塌图
实例化生成元定理，坐标和原栈函数由同一求值关系读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际 π 限制与认证算子构造全长超幂。全长常值图在被测域上
    复原认证算子，同一张求值坍塌图给出共尾生成元集合。 -/
theoremₛ stacking_full_support_generators_from_restriction_l
    {ω κ lam A B j a E Full : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j) (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (hw : M.IsOmega ω) (κlim : M.IsLimitOrdinal κ) (ωlam : M.mem ω lam) (κlam : M.mem κ lam)
    (limit : M.IsLimitOrdinal lam) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) lam)
    (rows : ∀ x y, Rd_entry_d x y Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ z, Rd_entry_d x z j ∧ ∀ t, M.mem t y ↔ M.mem t z ∧ M.mem t lam) :
    ∃ G D V R T F p H, Dj_stock_d κ A G (fun f => M.mem f A) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D G lam ∧ Fn0_d D B V ∧
      (∀ t x, Rd_entry_d t x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M t f ξ ∧
        ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g) ∧
      (∀ t u, Rd_entry_d t u R ↔ M.mem t D ∧ M.mem u D ∧ Dj_ext_edge_d κ j t u) ∧
      Wc_map_d D R T F ∧
      Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F ∧
      (∀ p q x y, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R ↔ M.mem x y)) ∧
      Dj_principal_d κ lam A G T F p ∧ Rd_entry_d κ lam p ∧
      (∀ x y, Rd_entry_d x y Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y p) ∧
      M.IsCofinalSubset H lam ∧ ∀ η, M.mem η H ↔ M.mem η lam ∧ (η = κ ∨ M.mem κ η) ∧
        ¬ ∃ ξ, M.mem ξ η ∧ ∃ f, M.mem f G ∧ Dj_realize_d F f ξ η := by
  have frame := map.frame_l Z oa lev
  have κA := map.inject.1.input_mem_of_pairMember map.move
  have trans := ja_value_trans_l (ZF.models_kpi_l Z) lev
  obtain_dep ⟨G,pool⟩ := stacking_jensen_representatives_l Z (C := A) oa lev κA
  obtain_dep ⟨Q,qA,sq⟩ := ja_prod_l (ZF.modelsKP Z) frame.closed κA κA
  obtain_dep ⟨l,r,lA,rA,lf,rf,hit⟩ := ja_coordinates_l Z hw oa lev κlim κA
  have joint : Dj_directed_d κ lam j := by
    intro ξ η ξlam ηlam
    exact frame.combine_l Z lA rA lf rf hit ξlam ηlam
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  let eqφ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let memφ : Delta0BinarySchema 0 := { code := closedₛ .mem (.bound 1) .newest, delta0 := deltaₛ .mem .. }
  have eqRead : eqφ.denote ρ = Eq :=
    funext fun x => funext fun y => propext (readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  have memRead : memφ.denote ρ = M.mem :=
    funext fun x => funext fun y => propext (readₛ Formula.satisfies_mem_iff ..)
  have equal f g (fG : M.mem f G) (gG : M.mem g G) : Dj_matrix_in_d κ A (Dj_apply_d f g Eq) :=
    eqRead ▸ stacking_jensen_representative_matrix_l Z oa lev pool sq qA fG gG eqφ ρ
  have member f g (fG : M.mem f G) (gG : M.mem g G) : Dj_matrix_in_d κ A (Dj_apply_d f g M.mem) :=
    memRead ▸ stacking_jensen_representative_matrix_l Z oa lev pool sq qA fG gG memφ ρ
  obtain_dep ⟨D, V, R, T, F, prod, eval, evalRead, edges, read, collapse⟩ :=
    stacking_full_support_collapse_l Z map frame pool member
  have ext : Dj_ext_d (ZF.modelsKP Z) κ A lam lam B j A G :=
    ⟨frame, fun _ h => h, ⟨κ, κlam⟩, joint, fun f h => ((pool.read f).mp h).1, equal, member⟩
  have real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F :=
    ⟨ext, stacking_jensen_representative_project_l Z oa lev pool,
      stacking_jensen_representative_distinguish_l Z oa lev pool, ⟨D, R, prod, edges, collapse⟩⟩
  obtain_dep ⟨p,main,moved,trace⟩ :=
    stacking_full_support_principal_trace_l Z map limit.1 pool trans real eval collapse read evalRead rows
  obtain_dep ⟨H, cofinal, hgen⟩ := stacking_full_support_generators_l Z real hw κlim.1 ωlam κlam
    limit strong pool sq qA (fun _ _ rA => rA) (trans κ κA) (fun _ fA _ => fA)
  exact ⟨G, D, V, R, T, F, p, H, pool, prod, eval, evalRead, edges,
    collapse, real, read, main, moved, trace, cofinal, hgen⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
