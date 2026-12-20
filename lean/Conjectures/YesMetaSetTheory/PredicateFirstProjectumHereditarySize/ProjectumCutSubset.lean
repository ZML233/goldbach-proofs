import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumCardinalCut
import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumHereditaryPrefix

/-! # 原层基数截点处的小集和编号

在第一个不能单射到 θ 的宏层高度处，原层的有界子集下降。把原层的小编号图
视为一个有界子集，就在截点层内取得同一张图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 属于原层的有界子集进入基数截点层。 -/
theoremₛ Ra_cardinal_cut_d.bounded_subset_mem_l (Z : M.Models ZF) {ω A α C b L θ μ W D}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α) (lim : M.IsLimitOrdinal b)
    (ba : M.mem b α) (lev : Ja_value_d A b L) (height : Ra_height_d μ L)
    (cut : Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ)
    (wL : M.mem W L) (dC : M.mem D C) (sub : M.MemberSubset D W) : M.mem D L := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have lc := ja_value_mono_l K (oa.transitive b ba) lev hC
  have μL : M.MemberSubset μ L := fun i hi => ((height i).mp hi).1
  have θC := lc θ (μL θ cut.baseMem)
  obtain_dep ⟨ξ,f,ξμ,fL,inj⟩ := ja_limit_set_small_l Z hw lim lev height wL
  have ξL := μL ξ ξμ
  have noSmall (J : M.Domain) (jC : M.mem J C) (j : M.IsSetInjectionFromTo I J μ ξ) : False := by
    obtain_dep ⟨G,gC,g⟩ := cut.small ξ ξμ
    obtain_dep ⟨F,fC,f⟩ := ja_comp_inj_l Z oa hC cut.inside (lc ξ ξL) θC jC gC j g
    exact cut.large F fC f
  exact ja_bounded_subset_of_ordinal_descent_l Z oa hC lim.1 lev lc ξL wL fL inj dC sub
    (fun U uC uξ => ra_acceptable_initial_subset_l Z oa hC acc ba lev
      (cut.limit.1.mem ξμ) ξL cut.inside μL noSmall uC uξ)

/-- 截点层中的任意集合有同层的 θ 编号。 -/
theoremₛ Ra_cardinal_cut_d.set_number_l (Z : M.Models ZF) {ω A α C b L θ μ W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α) (lim : M.IsLimitOrdinal b)
    (ba : M.mem b α) (lev : Ja_value_d A b L) (height : Ra_height_d μ L)
    (cut : Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ) (wL : M.mem W L) :
    ∃ F, M.mem F L ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F W θ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have lc := ja_value_mono_l K (oa.transitive b ba) lev hC
  have θL := ((height θ).mp cut.baseMem).1
  obtain_dep ⟨ξ,f,ξμ,fL,inj⟩ := ja_limit_set_small_l Z hw lim lev height wL
  have ξL := ((height ξ).mp ξμ).1
  obtain_dep ⟨G,gC,g⟩ := cut.small ξ ξμ
  obtain_dep ⟨F,fC,number⟩ := ja_comp_inj_l Z oa hC (lc W wL) (lc ξ ξL) (lc θ θL)
    (lc f fL) gC inj g
  obtain_dep ⟨P,pL,prod⟩ := ja_prod_l k (ja_value_closed_l K lim.1 lev).1 wL θL
  have sub : M.MemberSubset F P := by
    intro p pf
    obtain_dep ⟨x,y,tag⟩ := number.1.1.1 p pf
    have xy : M.PairMember I x y F := ⟨p,tag,pf⟩
    exact (prod p).mpr ⟨x,number.1.input_mem_of_pairMember xy,y,number.1.output_mem_of_pairMember xy,tag⟩
  exact ⟨F,cut.bounded_subset_mem_l Z hw oa hC acc lim ba lev height pL fC sub,number⟩

end YesMetaZFC.SetTheory.InnerModel
