import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeSharpCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode
import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.BoundedPredicateShift
import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.SeedPredicateCode
import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.SeedPredicateShift

theorem Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ U V E : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z E
  ∀ (omega : M.IsOmega ω) (above : M.mem ω κ) (critical : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U)
    (rank : YesMetaZFC.SetTheory.V_d I κ V), M.mem E V →
    ∃ (A : L.Domain) (e : L.Domain → L.Domain),
      (∀ x, M.mem x A.val ↔ M.mem x E ∧ YesMetaZFC.SetTheory.InnerModel.Ja_member_d E x) ∧
      (∀ α X, M.IsOrdinal α → (YesMetaZFC.SetTheory.InnerModel.Ja_value_d E α X ↔
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d A.val α X)) ∧
      YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) e ∧
      M.mem κ (e ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z E critical⟩).val ∧
      e A = A ∧
      (∀ x : L.Domain, M.mem x.val V → e x = x) ∧
      (∀ x : L.Domain, YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d
        Z measure.ultra x.val (e x).val) ∧
      (∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n), p.FreeClosed →
        ∀ ρ : YesMetaZFC.SetTheory.Env L n,
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : L.Domain => M.mem x.val E) ρ p ↔
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : L.Domain => M.mem x.val E) (YesMetaZFC.SetTheory.image_env_l e ρ) p) ∧
      (∀ {δ c X R B H C₀ Q S P T J N F D zero r : M.Domain},
        M.IsOrdinal δ →
        YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
        YesMetaZFC.SetTheory.Internal.Mc_family_d K ω δ c X B A.val C₀ Q S P T J N F →
        YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B A.val H →
        YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B A.val H J D →
        (∀ x, ¬ M.mem x zero) →
        YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d I ω D zero r →
        M.MemberSubset B X → M.MemberSubset H δ →
        ∀ (layer : YesMetaZFC.SetTheory.InnerModel.Ja_member_d E X),
        M.TransitiveSet X →
        ∀ {nx : Nonempty {x : M.Domain // M.mem x X}} (name : M.mem A.val X),
          let W := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx
          let includeLayer (x : W.Domain) : L.Domain := ⟨x.val, layer.transitive_l Z x.property⟩
          YesMetaZFC.SetTheory.Pe_d (M := W) (N := L) includeLayer →
          YesMetaZFC.SetTheory.InnerModel.Sharp_relative_real_d I ω c X B A.val H zero r ∧
          ∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n), p.FreeClosed →
            ∃ len q l G s i bit : M.Domain,
              YesMetaZFC.SetTheory.Internal.Num_d n len ∧
              YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l G s ∧
              YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q i ∧
              YesMetaZFC.SetTheory.Oc_pair_d I i len bit ∧ M.mem bit ω ∧
              ∀ g : Fin n → W.Domain, (∀ k, M.mem (g k).val H) →
                (∀ j k, j < k → M.mem (g j).val (g k).val) →
                let ρ : YesMetaZFC.SetTheory.Env W n := ⟨g, fun _ => ⟨A.val, name⟩⟩
                let η := YesMetaZFC.SetTheory.image_env_l includeLayer ρ
                let pred (x : L.Domain) := M.mem x.val E
                (M.mem bit r ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred η p) ∧
                (M.mem bit r ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred
                  (YesMetaZFC.SetTheory.image_env_l e η) p)) := by
  intro M C ω κ U V E Z K I L omega above critical measure rank small
  obtain ⟨A, e, trace, levels, elementary, moved, fixedName, fixedRank, diagonal, truth⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_ja_bounded_measure_trace_l
      C omega above critical measure rank small
  refine ⟨A, e, trace, levels, elementary, moved, fixedName, fixedRank, diagonal, @truth, ?_⟩
  intro δ c X R B H C₀ Q S P T J N F D zero r
    ordinal source family indiscernible blueprint empty code base coords layer transitive nx name W
    includeLayer inclusion
  have agreement (x : L.Domain) : M.mem x.val E ↔ M.mem x.val A.val :=
    ⟨fun hx => (trace x.val).mpr ⟨hx, x.property⟩, fun hx => ((trace x.val).mp hx).1⟩
  let a : L.Domain := ⟨A.val, layer.transitive_l Z name⟩
  have fixed : e a = a := by
    have same : a = A := Subtype.ext rfl
    rw [same]
    exact fixedName
  refine ⟨YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d.relative_real_l
    Z omega empty family blueprint code, ?_⟩
  intro n p closed
  exact YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d.read_predicate_class_l
    Z omega empty family blueprint code ordinal source indiscernible base coords layer
    transitive (nx := nx) name agreement inclusion e elementary fixed p closed
