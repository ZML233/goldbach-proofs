import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefKPCollection
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefKPSeparation
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefRud
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefInduction

/-! # 带谓词 Def 并类中的 KP 与成员归纳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)
section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_reduct_kp_l : ((jpdef_reduct_l Z P ρ hw)).Models KP := by
  let k := ZF.modelsKP Z
  let hE := jpdef_reduct_ext_l Z P ρ hw
  have same (x y : ((jpdef_reduct_l Z P ρ hw)).Domain) : ((jpdef_reduct_l Z P ρ hw)).SameMembers x y ↔ x.val = y.val :=
    ⟨fun h => congrArg Subtype.val (hE.eq_of_same_members x y h),
      fun eq => (show x = y from Subtype.ext eq) ▸ fun _ => Iff.rfl⟩
  refine ⟨hE, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq hE]
    exact hE.eq_of_same_members
  | emptySet =>
    obtain ⟨e, he⟩ := KP.exists_empty k
    exact (Axioms.satisfies_emptySet_iff f).mpr
      ⟨⟨e, jpdef_member_ordinal_zf_l Z P ρ hw (Structure.IsOrdinal.of_no_members he)⟩, fun x => he x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain ⟨p, hp⟩ := KP.exists_pair k x.val y.val
    have hp' := jpdef_rud_closed_zf_l Z P ρ hw (g := .pair) x.property y.property x.property hp
    exact ⟨⟨p, hp'⟩, fun t => (hp t.val).trans (or_congr (same t x).symm (same t y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtainₛ y, hy := ⟪⋃x.val⟫
    have hy' := jpdef_rud_closed_zf_l Z P ρ hw (g := .union) x.property x.property x.property hy
    exact ⟨⟨y, hy'⟩, fun t => (hy t.val).trans
      ⟨fun ⟨a, ax, ta⟩ => ⟨⟨a, jpdef_member_trans_zf_l Z P ρ hw x.property ax⟩, ax, ta⟩,
        fun ⟨a, ax, ta⟩ => ⟨a.val, ax, ta⟩⟩⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    rintro x ⟨y, yx⟩
    obtain_dep ⟨a, ax, min⟩ := KP.mem_minimal_exists_d k ⟨y.val, yx⟩
    exact ⟨⟨a, jpdef_member_trans_zf_l Z P ρ hw x.property ax⟩, ax, fun z hz => min z.val hz⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    have hw' := jpdef_member_ordinal_zf_l Z P ρ hw (hw.isOrdinal k)
    refine ⟨⟨ω, hw'⟩, ?_, fun x hx => ?_⟩
    · obtain_dep ⟨o, empty, ow⟩ := hw.1.1
      exact ⟨⟨o, jpdef_member_trans_zf_l Z P ρ hw hw' ow⟩, fun x => empty x.val, ow⟩
    · obtain_dep ⟨s, succ, sw⟩ := hw.1.2 x.val hx
      refine ⟨⟨s, jpdef_member_trans_zf_l Z P ρ hw hw' sw⟩, fun y => (succ y.val).trans (or_congr_right ?_), sw⟩
      exact ⟨fun h v => h v.val, fun h => (same y x).mp h ▸ fun _ => Iff.rfl⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro b
    balance [Iff.mpr, Axioms.Schema.separation_sat_iff_d, jpdef_reduct_separation_l]
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro b
    balance [Iff.mpr, Axioms.Schema.collection_sat_iff_d, jpdef_reduct_collection_l]

/-- 实际 Def 并类在任意 ZF 背景中满足内部成员归纳。 -/
theoremₛ jpdef_reduct_kpi_l : ((jpdef_reduct_l Z P ρ hw)).Models KPi :=
  KPi.models_iff_l.mpr ⟨jpdef_reduct_kp_l Z P ρ hw, jpdef_reduct_mem_ind_l Z P ρ hw⟩

end Reduct

section Model
variable (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_model_kp_l : ((jpdef_model_l Z P ρ wf hw)).Models KP :=
  jpdef_reduct_kp_l Z P ρ hw

theoremₛ jpdef_model_kpi_l : ((jpdef_model_l Z P ρ wf hw)).Models KPi :=
  jpdef_reduct_kpi_l Z P ρ hw

end Model

end YesMetaZFC.SetTheory.InnerModel
