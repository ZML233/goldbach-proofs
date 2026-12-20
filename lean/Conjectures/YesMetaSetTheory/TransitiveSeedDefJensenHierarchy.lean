import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.RankClass
import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefComparison
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.TransitiveSeed
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefHeight

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.InnerModel.Relative
open YesMetaZFC.SetTheory.Definitional.Project

theorem Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    (X : M.Domain) {ω : M.Domain}, M.IsOmega ω →
  ∃ S, YesMetaZFC.SetTheory.Tc_d X S ∧
    (M.TransitiveSet X → ∀ x, M.mem x S ↔ M.mem x X ∨ x = X) ∧
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let subset (U Y : M.Domain) :=
      M.MemberSubset Y U ∧
        ((∀ x, ¬ M.mem x Y) ∨ ∃ c R a i u s,
          YesMetaZFC.SetTheory.Internal.Smem_d I c U R ∧
          (∃ l F r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a l F r) ∧
          M.mem i ω ∧ M.mem u U ∧
          ∀ x, M.mem x U →
            (M.mem x Y ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c U u a i s x))
    let next (U D : M.Domain) :=
      ∀ Y, M.mem Y D ↔ subset U Y
    let history (H Y : M.Domain) :=
      ∀ x, M.mem x Y ↔ M.mem x S ∨ ∃ b U D,
        M.PairMember I b U H ∧ next U D ∧ M.mem x D
    let layer (a U : M.Domain) := M.IsRecursionValue I history a U
    let defClass (x : M.Domain) := ∃ a U, M.IsOrdinal a ∧ layer a U ∧ M.mem x U
    (∀ a, M.IsOrdinal a → ∃ U, layer a U ∧ (∀ V, layer a V → V = U) ∧
      M.TransitiveSet U ∧ YesMetaZFC.SetTheory.InnerModel.Relative.La_d S U ∧
      ∃ F, YesMetaZFC.SetTheory.InnerModel.Relative.La_d S F ∧
        M.IsRecursiveSequence I history F a ∧ history F U) ∧
    (∀ a U, (∀ x, ¬ M.mem x a) → layer a U → U = S) ∧
    (∀ a b U V, M.SuccessorOf b a → layer a U → layer b V →
      M.mem U V ∧ next U V ∧
      ((∀ x, ¬ M.mem x U) → ∀ Y, M.mem Y V ↔ Y = U) ∧
      (WellFounded M.mem → ∀ (hn : Nonempty {x : M.Domain // M.mem x U}) (Y : M.Domain),
        M.mem Y V ↔ ∃ (d : Nat) (φ : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema d)
          (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l U hn) d),
          ∀ x : M.Domain, M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote ρ ⟨x, hx⟩)) ∧
    (∀ a U, M.IsLimitOrdinal a → layer a U → ∀ x,
      M.mem x U ↔ ∃ b V, M.mem b a ∧ layer b V ∧ M.mem x V) ∧
    (∃ θ, M.IsOrdinal θ ∧
      (∀ x, M.mem x θ ↔ M.mem x S ∧ M.IsOrdinal x) ∧
      ∀ a U, M.IsOrdinal a → layer a U → ∃ δ, M.IsOrdinalAddition I δ θ a ∧
        M.IsOrdinal δ ∧ (∀ ε, M.IsOrdinalAddition I ε θ a → ε = δ) ∧
        ∀ x, M.mem x δ ↔ M.mem x U ∧ M.IsOrdinal x) ∧
    (M.TransitiveSet X → ∀ a U V, M.IsOrdinal a → (∃ b, M.mem b a) →
      YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d X a U →
      YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d S a V → U = V) ∧
    (∀ x, defClass x ↔ YesMetaZFC.SetTheory.InnerModel.Relative.La_d S x) ∧
    (M.TransitiveSet X → ∀ x, defClass x ↔ YesMetaZFC.SetTheory.InnerModel.Relative.La_d X x) ∧
    ∃ ordDef : ∀ a, M.IsOrdinal a → defClass a,
      (YesMetaZFC.SetTheory.InnerModel.rc_model_l Z defClass ordDef).Models YesMetaZFC.SetTheory.ZF := by
  intro M Z X ω hw
  let I₀ := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨S, hS⟩ := ZF.tc_exists_l I₀ Z X
  refine ⟨S, hS, ?_, ?_⟩
  · intro hX x
    have adjoin := tc_eq_adjoin_transitive_l (ZF.modelsKP Z) hX hS
    exact (adjoin x).trans (or_congr_right
      ⟨Z.1.eq_of_same_members x X, fun equal => equal ▸ fun _ => Iff.rfl⟩)
  · intro I subset next history layer defClass
    have value (a U : M.Domain) : Jrdef_value_d I ω S a U ↔ layer a U := Iff.rfl
    have classEq : Jrdef_member_d I ω S = defClass := by
      funext x
      apply propext
      change (∃ a U, M.IsOrdinal a ∧ Jrdef_value_d I ω S a U ∧ M.mem x U) ↔
        ∃ a U, M.IsOrdinal a ∧ layer a U ∧ M.mem x U
      simp only [value]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a oa
      obtain ⟨U, hU⟩ := jrdef_value_exists_l Z ω S oa
      obtain ⟨inside, F, hF, run, last⟩ := jrdef_value_in_la_l Z hw hS.1 oa hU
      have tr := jrdef_value_trans_l Z hw hS.1 hU
      refine ⟨U, (value a U).mp hU, ?_, tr, inside, F, hF, run, last⟩
      intro V hV
      exact jrdef_value_unique_l Z ((value a V).mpr hV) hU
    · intro a U empty hU
      exact jrdef_value_zero_l Z empty ((value a U).mpr hU)
    · intro a b U V succ hU hV
      have old := (value a U).mpr hU
      have new := (value b V).mpr hV
      have step := jrdef_value_successor_l Z hw hS.1 succ old new
      refine ⟨jrdef_value_mem_l Z hw hS.1 succ.predecessor_mem old new, step,
        fun empty Y => jdef_empty_l Z step empty Y, fun wf hn Y => ?_⟩
      exact jdef_mem_iff_formula_l Z wf hw (jrdef_value_trans_l Z hw hS.1 old) (Y := Y) step hn
    · intro a U lim hU x
      exact jrdef_value_limit_l Z lim ((value a U).mpr hU) x
    · obtain ⟨θ, oθ, seedCut⟩ := jrdef_seed_height_l Z hS.1
      refine ⟨θ, oθ, seedCut, ?_⟩
      intro a U oa hU
      obtain ⟨δ, sum, unique⟩ := ZF.ordinalAddition_existsUnique Z I θ oa
      exact ⟨δ, sum, ZF.ordinalAddition_isOrdinal Z I oθ oa sum, unique,
        jrdef_value_height_l Z hw hS.1 oθ seedCut oa ((value a U).mpr hU) sum⟩
    · intro hX a U V oa positive hU hV
      exact ja_adjoin_seed_eq_l (ZF.models_kpi_l Z)
        (tc_eq_adjoin_transitive_l (ZF.modelsKP Z) hX hS) oa positive hU hV
    · rw [← classEq]
      exact jrdef_member_iff_la_l Z hw hS.1
    · rw [← classEq]
      intro hX x
      exact (jrdef_member_iff_la_l Z hw hS.1 x).trans
        (la_tc_eq_of_transitive_l (ZF.models_kpi_l Z) hX hS).symm
    · rw [← classEq]
      refine ⟨fun _ oa => jrdef_member_ordinal_l Z hw hS.1 oa, ?_⟩
      exact jrdef_model_zf_l Z hw hS.1
