import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumCutBound
import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumTransitiveClosure

/-! # 第一投影初段的遗传大小刻画

原层里的遗传小集，其传递闭包的每个成员都落在一个固定的基数截点以下。
用背景模型自己的成员归纳，把较小编号的子集逐个放入截点层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ Ra_cardinal_cut_d.transitive_subset_l (Z : M.Models ZF)
    {ω A α C b L θ μ T ξ F}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α) (lim : M.IsLimitOrdinal b)
    (ba : M.mem b α) (lev : Ja_value_d A b L) (height : Ra_height_d μ L)
    (cut : Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ)
    (tC : M.mem T C) (tTr : M.TransitiveSet T) (ξθ : M.mem ξ θ) (fC : M.mem F C)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F T ξ) :
    M.MemberSubset T L := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have θC := tr μ cut.inside θ cut.baseMem
  have largeTarget : M.IsSetInjectionFromTo I F T θ :=
    ⟨inj.1.mono_target_l I (cut.baseLimit.1.transitive ξ ξθ),inj.2⟩
  let η : Env M 2 := ⟨Fin.cases T (fun _ => L),fun _ => T⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)) }
  have sat y : φ.denote η y ↔ (M.mem y T → M.mem y L) := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff]
    rfl
  have all := ZF.mem_ind_l M Z I φ η (by
    intro y ih
    apply (sat y).mpr
    intro yT
    have yC := tr T tC y yT
    have sub z (zy : M.mem z y) : M.mem z L := (sat z).mp (ih z zy) (tTr y yT z zy)
    obtain_dep ⟨G,gC,number⟩ :=
      ja_restrict_injection_l Z oa hC fC yC θC largeTarget (tTr y yT)
    obtain_dep ⟨W,wL,bounded⟩ := cut.bound_l Z hw oa hC acc lim ba lev height yC gC number sub
    exact cut.bounded_subset_mem_l Z hw oa hC acc lim ba lev height wL yC bounded)
  exact fun y yT => (sat y).mp (all y) yT

/-- 原层中一个小传递集合的每个成员都属于第一投影初段。 -/
theoremₛ Ra_r1_d.mem_of_small_transitive_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S x T ξ F}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (tC : M.mem T C) (tTr : M.TransitiveSet T) (xT : M.mem x T)
    (ξρ : M.mem ξ ρ) (fC : M.mem F C)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F T ξ) : M.mem x B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  rcases h.index_cases_l Z hw oa hC hs hρ acc pC with eq | lim
  · subst ρ
    obtain_dep ⟨e,_,ew⟩ := hw.1.1
    have eB := ((h.height e).mp ew).1
    have fin : Finite_d (kp_pair_l k) ω T := ⟨ξ,ξρ,F,inj⟩
    have tB := rd_transitive_finite_mem_l Z hw (ja_value_closed_l K h.index.1 h.level).1 eB tTr fin
    exact ja_value_trans_l K h.level T tB x xT
  · rcases KP.ordinal_trichotomy_l k h.index.1 oa with eq | βα | αβ
    · have same := ja_value_unique_l K (eq ▸ h.level) hC
      exact same.symm ▸ (ja_value_trans_l K hC T tC x xT)
    · obtain_dep ⟨b,L,μ,θ,lb,bβ,lev,height,ξθ,cut⟩ :=
        h.hereditary_cardinal_cut_l Z hw oa hC hs hρ lim βα ξρ
      have ba : M.mem b α := by
        rcases KP.ordinal_trichotomy_l k lb.1 lim.1 with same | bb | bb
        · exact same.symm ▸ βα
        · exact oa.transitive β βα b bb
        · exact (KP.mem_irrefl_d k β (bβ β bb)).elim
      have xL := cut.transitive_subset_l Z hw oa hC acc lb ba lev height tC tTr ξθ fC inj x xT
      exact ja_value_mono_l K bβ lev h.level x xL
    · exact (KP.mem_irrefl_d k α (h.index.2.1 α αβ)).elim

/-- Zeman 1.2.3(b)。第一投影初段恰由原层内部的遗传小集组成。 -/
theoremₛ Ra_r1_d.hereditary_iff_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) :
    M.mem x B ↔ ∃ T ξ f, M.mem T C ∧ Tc_d x T ∧ M.mem ξ ρ ∧ M.mem f C ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f T ξ := by
  refine ⟨h.hereditary_mem_l Z hw oa hC hs hρ acc pC,?_⟩
  rintro ⟨T,ξ,F,tC,tc,ξρ,fC,inj⟩
  exact h.mem_of_small_transitive_l Z hw oa hC hs hρ acc pC tC tc.1 tc.2.1 ξρ fC inj

end YesMetaZFC.SetTheory.InnerModel
