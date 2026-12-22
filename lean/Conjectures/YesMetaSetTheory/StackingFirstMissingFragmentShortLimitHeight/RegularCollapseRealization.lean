import Conjectures.YesMetaSetTheory.StackingFullSupportDelta0Los.FullSupportLos
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportFactor
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportFactorCoordinates
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportRepresentativeLaws
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoordinates

/-! # 正则等高分支的原全长实现

在原源栈中取得实际代表与矩阵。用原逆坍塌限制的求值关系形成全长
坍塌，常值像沿因子回到原限制图。该构造只在临界像处使用序数性。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原 Jensen 源层上实现长扩张子，并逐边读回原被测图和到栈像的因子。 -/
theoremₛ stacking_regular_realize_full_collapse_l
    {ω κ γ A B j a E Full : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ γ A B j)
    (hw : M.IsOmega ω) (κlim : M.IsLimitOrdinal κ)
    (oγ : M.IsOrdinal γ) (κγ : M.mem κ γ)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ j)
    (rows : ∀ x y, Rd_entry_d x y Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ z, Rd_entry_d x z j ∧ ∀ t, M.mem t y ↔ M.mem t z ∧ M.mem t γ) :
    ∃ G Q T F q h,
      Dj_stock_d κ A G (fun f => M.mem f A) ∧ M.mem Q A ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ ∧
      Dj_choice_d κ A G ∧ Dj_real_d (ZF.modelsKP Z) κ A γ γ B j A G T F ∧ Dj_principal_d κ γ A G T F q ∧
      Rd_entry_d κ γ q ∧
      (∀ x y, Rd_entry_d x y Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y q) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h T B ∧
      (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) h) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
      It_comp_d q h j ∧ (∀ ξ, M.mem ξ γ → Rd_entry_d ξ ξ h) ∧ Rd_entry_d γ γ h := by
  have frame := map.frame_l Z oa lev
  have κA := map.inject.1.input_mem_of_pairMember map.move
  have trans := ja_value_trans_l (ZF.models_kpi_l Z) lev
  obtain_dep ⟨G, pool⟩ := stacking_jensen_representatives_l Z (C := A) oa lev κA
  obtain_dep ⟨Q, qA, sq⟩ := ja_prod_l (ZF.modelsKP Z) frame.closed κA κA
  obtain_dep ⟨l, r, lA, rA, lf, rf, hit⟩ := ja_coordinates_l Z hw oa lev κlim κA
  have joint : Dj_directed_d κ γ j := by
    intro ξ η ξγ ηγ
    exact frame.combine_l Z lA rA lf rf hit ξγ ηγ
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  let eqφ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let memφ : Delta0BinarySchema 0 := {
    code := closedₛ .mem (.bound 1) .newest
    delta0 := deltaₛ .mem .. }
  have eqRead : eqφ.denote ρ = Eq :=
    funext fun x => funext fun y => propext (readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  have memRead : memφ.denote ρ = M.mem :=
    funext fun x => funext fun y => propext (readₛ Formula.satisfies_mem_iff ..)
  have equal f g (fG : M.mem f G) (gG : M.mem g G) : Dj_matrix_in_d κ A (Dj_apply_d f g Eq) :=
    eqRead ▸ stacking_jensen_representative_matrix_l Z oa lev pool sq qA fG gG eqφ ρ
  have member f g (fG : M.mem f G) (gG : M.mem g G) : Dj_matrix_in_d κ A (Dj_apply_d f g M.mem) :=
    memRead ▸ stacking_jensen_representative_matrix_l Z oa lev pool sq qA fG gG memφ ρ
  obtain_dep ⟨D, U, R, T, F, prod, fn, eval, edges, read, collapse⟩ :=
    stacking_full_support_collapse_l Z map frame pool member
  have ext : Dj_ext_d (ZF.modelsKP Z) κ A γ γ B j A G :=
    ⟨frame, fun _ h => h, ⟨κ, κγ⟩, joint, fun f h => ((pool.read f).mp h).1, equal, member⟩
  have real : Dj_real_d (ZF.modelsKP Z) κ A γ γ B j A G T F :=
    ⟨ext, stacking_jensen_representative_project_l Z oa lev pool,
      stacking_jensen_representative_distinguish_l Z oa lev pool, ⟨D, R, prod, edges, collapse⟩⟩
  obtain_dep ⟨q, main, moved, trace⟩ :=
    stacking_full_support_principal_trace_l Z map oγ pool trans real fn collapse read eval rows
  obtain_dep ⟨h, hinj, hre, _⟩ := stacking_full_support_factor_l Z map fn real collapse eval edges read
  have elementary {n : Nat} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
      (ρ σ : Env M n) (related : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) h) :
      Formula.satisfies ρ φ ↔ Formula.satisfies σ φ :=
    (stacking_full_support_elementary_l Z map oa lev pool real collapse main hinj hre eval).2
      (φ := φ) hd hc ρ σ related
  obtain_dep ⟨triangle, fixedγ, fixγ, _, _⟩ := stacking_full_support_factor_coordinates_l Z map oγ κγ
    trans pool fn collapse read eval main moved fixed hinj.1 hre
  exact ⟨G, Q, T, F, q, h, pool, qA, sq, stacking_jensen_representative_choice_l Z oa lev pool,
    real, main, moved, trace, hinj, elementary, triangle, fixedγ, fixγ⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
