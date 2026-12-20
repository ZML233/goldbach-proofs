import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.SetTheory.InnerModel.RankClass
import YesMetaZFC.SetTheory.Ord.Recursion
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefFromJensen

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal

theorem Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {n : Nat} (P : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n)
    (ρ : YesMetaZFC.SetTheory.Env M n) {ω : M.Domain}, M.IsOmega ω →
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let subset (U T Y : M.Domain) :=
    M.MemberSubset Y U ∧
      ((∀ x, ¬ M.mem x Y) ∨ ∃ c R a i u s,
        YesMetaZFC.SetTheory.Internal.Spred_d I c U T R ∧
        (∃ l F r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a l F r) ∧
        M.mem i ω ∧ M.mem u U ∧
        ∀ x, M.mem x U →
          (M.mem x Y ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c U u a i s x))
  let trace (U T : M.Domain) :=
    ∀ x, M.mem x T ↔ M.mem x U ∧ P.denote ρ x
  let next (U D : M.Domain) :=
    ∃ T, trace U T ∧ ∀ Y, M.mem Y D ↔ subset U T Y
  let history (H Y : M.Domain) :=
    ∀ x, M.mem x Y ↔ ∃ b U D, M.PairMember I b U H ∧ next U D ∧ M.mem x D
  let layer (a U : M.Domain) := M.IsRecursionValue I history a U
  let defClass (x : M.Domain) :=
    ∃ a U, M.IsOrdinal a ∧ layer a U ∧ M.mem x U
  (∀ a, M.IsOrdinal a → ∃ U, layer a U ∧ ∀ V, layer a V → V = U) ∧
  (∀ a U, (∀ x, ¬ M.mem x a) → layer a U → ∀ x, ¬ M.mem x U) ∧
  (∀ a b U V, M.SuccessorOf b a → layer a U → layer b V →
    M.mem U V ∧ ∃ T, M.mem T V ∧ trace U T ∧ ∀ Y, M.mem Y V ↔ subset U T Y) ∧
  (∀ a U, M.IsLimitOrdinal a → layer a U → ∀ x,
    M.mem x U ↔ ∃ b V, M.mem b a ∧ layer b V ∧ M.mem x V) ∧
  (∀ a U x, M.IsOrdinal a → M.IsOrdinal x → layer a U → (M.mem x U ↔ M.mem x a)) ∧
  (∀ x, defClass x ↔ YesMetaZFC.SetTheory.InnerModel.Lp_d P ρ x) ∧
  ∃ ordDef : ∀ a, M.IsOrdinal a → defClass a,
    (YesMetaZFC.SetTheory.InnerModel.rc_model_l Z defClass ordDef).Models YesMetaZFC.SetTheory.ZF := by
  intro M Z n P ρ ω hw I subset trace next history layer defClass
  have history_eq :
      (jpdef_history_s (𝒞 := kpair_convention_l) P).denote (ρ.push ω) = history := by
    funext H Y
    apply propext
    change (jpdef_history_s (𝒞 := kpair_convention_l) P).denote (ρ.push ω) H Y ↔
      Jpdef_history_d I P ρ ω H Y
    exact jpdef_history_schema_l I P Z.1 ρ ω H Y
  have value_iff (a U : M.Domain) : Jpdef_value_d I P ρ ω a U ↔ layer a U := by
    change Jpdef_value_d I P ρ ω a U ↔ M.IsRecursionValue I history a U
    rw [Jpdef_value_d, history_eq]
  have class_eq : Jpdef_member_d I P ρ ω = defClass := by
    funext x
    apply propext
    change (∃ a U, M.IsOrdinal a ∧ Jpdef_value_d I P ρ ω a U ∧ M.mem x U) ↔
      ∃ a U, M.IsOrdinal a ∧ layer a U ∧ M.mem x U
    simp only [value_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a oa
    obtain ⟨U, hU⟩ := jpdef_value_exists_l Z P ρ ω oa
    refine ⟨U, (value_iff a U).mp hU, ?_⟩
    intro V hV
    exact jpdef_value_unique_l Z P ρ ((value_iff a V).mpr hV) hU
  · intro a U empty hU x
    exact jpdef_value_zero_l Z P ρ empty ((value_iff a U).mpr hU) x
  · intro a b U V successor hU hV
    have old := (value_iff a U).mpr hU
    have new := (value_iff b V).mpr hV
    obtain ⟨T, readTrace, step⟩ := jpdef_value_successor_zf_l Z P ρ hw successor old new
    obtain ⟨uV, S, sV, readS⟩ := jpdef_successor_trace_zf_l Z P ρ hw successor old new
    have same : S = T :=
      Z.1.eq_of_same_members S T (fun x => (readS x).trans (readTrace x).symm)
    exact ⟨uV, T, same ▸ sV, readTrace, step⟩
  · intro a U limit hU x
    refine (jpdef_value_limit_l Z P ρ limit ((value_iff a U).mpr hU) x).trans ?_
    constructor
    · rintro ⟨b, ba, V, hV, xV⟩
      exact ⟨b, V, ba, (value_iff b V).mp hV, xV⟩
    · rintro ⟨b, V, ba, hV, xV⟩
      exact ⟨b, ba, V, (value_iff b V).mpr hV, xV⟩
  · intro a U x oa ox hU
    exact jpdef_ordinal_height_zf_l Z P ρ hw oa ((value_iff a U).mpr hU) ox
  · rw [← class_eq]
    exact jpdef_member_iff_lp_zf_l Z P ρ hw
  · rw [← class_eq]
    refine ⟨fun _ oa => jpdef_member_ordinal_zf_l Z P ρ hw oa, ?_⟩
    exact jpdef_reduct_zf_l Z P ρ hw
