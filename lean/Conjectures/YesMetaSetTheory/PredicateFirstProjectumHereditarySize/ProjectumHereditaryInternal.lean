import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumHereditaryCharacterization
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 原 Jensen 层解释的遗传大小

传递闭包在原层的隶属结构里取最小，编号图也在原层解释。投影等于原层
序数高度时，比较界仍通过背景模型的序数隶属给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 利用 Jensen 层的无序对闭包解释同一套 Kuratowski 有序对。 -/
noncomputable def ja_rt_pair_l (Z : M.Models ZF) {A α C}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ne : Nonempty {x // M.mem x C}) :
    kpair_convention_l.Interpretation (rt_model_l C ne) :=
  rt_pair_l (ja_value_trans_l (ZF.models_kpi_l Z) hC) ne Z.1 (fun _ _ xC yC =>
    (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1.exists_l (ZF.modelsKP Z) .pair xC yC xC)

private theoremₛ ja_rt_transitive_l {C} (tr : M.TransitiveSet C)
    (ne : Nonempty {x // M.mem x C}) (T : (rt_model_l C ne).Domain) :
    (rt_model_l C ne).TransitiveSet T ↔ M.TransitiveSet T.val := by
  constructor
  · intro h a aT b ba
    let a' : (rt_model_l C ne).Domain := ⟨a,tr T.val T.property a aT⟩
    exact h a' aT ⟨b,tr a a'.property b ba⟩ ba
  · exact fun h a ha b hb => h a.val ha b.val hb

private theoremₛ ja_rt_tc_l {C} (tr : M.TransitiveSet C)
    (ne : Nonempty {x // M.mem x C}) (x T : (rt_model_l C ne).Domain)
    (tc : Tc_d (M := M) x.val T.val) : Tc_d (M := rt_model_l C ne) x T := by
  refine ⟨(ja_rt_transitive_l tr ne T).mpr tc.1,tc.2.1,?_⟩
  intro U uTr xU y yT
  exact tc.2.2 U.val ((ja_rt_transitive_l tr ne U).mp uTr) xU y.val yT

/-- 第一投影初段的成员由原层内的遗传大小决定，也允许投影等于原层高度。 -/
theoremₛ Ra_r1_d.hereditary_relative_iff_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (ne : Nonempty {x // M.mem x C}) (x : (rt_model_l C ne).Domain) :
    M.mem x.val B ↔ ∃ T ξ : (rt_model_l C ne).Domain,
      Tc_d (M := rt_model_l C ne) x T ∧ M.mem ξ.val ρ ∧
      (rt_model_l C ne).CardinalLessOrEqual (ja_rt_pair_l Z oa hC ne) T ξ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let N := rt_model_l C ne
  have tr := ja_value_trans_l K hC
  have pairs : ∀ a b, M.mem a C → M.mem b C → ∃ p, M.mem p C ∧ Pair_d M p a b :=
    fun _ _ aC bC => (ja_value_closed_l K oa hC).1.exists_l k .pair aC bC aC
  have read (F T ξ : N.Domain) :
      N.IsSetInjectionFromTo (ja_rt_pair_l Z oa hC ne) F T ξ ↔
      M.IsSetInjectionFromTo (kp_pair_l k) F.val T.val ξ.val :=
    rt_injection_l tr ne Z.1 (KP.exists_pair k) pairs F T ξ
  constructor
  · intro xB
    obtain_dep ⟨T,ξ,F,tC,tc,ξρ,fC,inj⟩ := h.hereditary_mem_l Z hw oa hC hs hρ acc pC xB
    let U : N.Domain := ⟨T,tC⟩
    let i : N.Domain := ⟨ξ,h.initial ξ ((h.height ξ).mp ξρ).1⟩
    let g : N.Domain := ⟨F,fC⟩
    exact ⟨U,i,ja_rt_tc_l tr ne x U tc,ξρ,g,(read g U i).mpr inj⟩
  · rintro ⟨T,ξ,tc,ξρ,F,inj⟩
    exact h.mem_of_small_transitive_l Z hw oa hC hs hρ acc pC T.property
      ((ja_rt_transitive_l tr ne T).mp tc.1) tc.2.1 ξρ F.property ((read F T ξ).mp inj)

/-- 投影本身属于原层时，刻画等价于库中原有的内部遗传大小谓词。 -/
theoremₛ Ra_r1_d.hereditary_internal_iff_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (ne : Nonempty {x // M.mem x C}) (ρC : M.mem ρ C)
    (x : (rt_model_l C ne).Domain) :
    M.mem x.val B ↔ Hmem_d (ja_rt_pair_l Z oa hC ne) ⟨ρ,ρC⟩ x :=
  h.hereditary_relative_iff_l Z hw oa hC hs hρ acc pC ne x

/-- 真投影时，初段本身就是原层中由 H(ρ) 定义的集合。 -/
theoremₛ Ra_r1_d.hereditary_internal_set_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (ne : Nonempty {x // M.mem x C}) (ρC : M.mem ρ C) :
    ∃ H : (rt_model_l C ne).Domain, H.val = B ∧ H_d (ja_rt_pair_l Z oa hC ne) ⟨ρ,ρC⟩ H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have βα : M.mem β α := by
    rcases KP.ordinal_trichotomy_l k h.index.1 oa with eq | lt | gt
    · have same := ja_value_unique_l K (eq ▸ h.level) hC
      have ρB : M.mem ρ B := same.symm ▸ ρC
      exact (KP.mem_irrefl_d k ρ ((h.height ρ).mpr ⟨ρB,hρ.1⟩)).elim
    · exact lt
    · exact (KP.mem_irrefl_d k α (h.index.2.1 α gt)).elim
  let H : (rt_model_l C ne).Domain := ⟨B,ja_value_mem_l K βα h.level hC⟩
  exact ⟨H,rfl,fun x => h.hereditary_internal_iff_l Z hw oa hC hs hρ acc pC ne ρC x⟩

end YesMetaZFC.SetTheory.InnerModel
