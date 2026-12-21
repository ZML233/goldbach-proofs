import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeSharpCode
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredEmbedding

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal LargeCardinal

universe u

variable {M : Structure.{u}}

private theorem finite_measured_publication_step_iff (Z : M.Models ZF)
    {ω κ U zero a D : M.Domain} :
    let I := kp_pair_l (ZF.modelsKP Z)
    Sharp_measured_step_d I ω κ U zero a D ↔
      (M.MemberSubset a ω ∧ (∀ x, ¬ M.mem x zero) ∧
        ∃ α X c R H : M.Domain,
          M.IsOrdinal α ∧ Ja_value_d a α X ∧ Ra_height_d κ X ∧ M.mem a X ∧
          Smem_d I c X R ∧ M.mem H U ∧ Mc_indiscernible_d I ω c X zero a H ∧
          Sharp_relative_real_d I ω c X zero a H zero D) := by
  intro I
  constructor
  · intro h
    obtain ⟨real, empty, α, X, c, R, H, ordinal, layer, height, named, src, large, ind, bits⟩ := h
    have code : Sharp_relative_real_d I ω c X zero a H zero D := fun v => bits v
    have levelHeight : Ra_height_d κ X := fun v => height v
    refine ⟨real, empty, α, X, c, R, H, ordinal, layer, levelHeight, ?_⟩
    exact ⟨named, src, large, ind, code⟩
  · intro h
    obtain ⟨real, empty, α, X, c, R, H, ordinal, layer, height, named, src, large, ind, code⟩ := h
    refine ⟨real, empty, α, X, c, R, H, ordinal, layer, ?_, ?_⟩
    · exact fun v => height v
    · exact ⟨named, src, large, ind, fun v => code v⟩

private theorem finite_measured_publication_history_iff (Z : M.Models ZF)
    {ω κ U zero A₀ length F : M.Domain} :
    let I := kp_pair_l (ZF.modelsKP Z)
    let Step := fun (a D : M.Domain) =>
      M.MemberSubset a ω ∧ (∀ x, ¬ M.mem x zero) ∧
      ∃ α X c R H : M.Domain,
        M.IsOrdinal α ∧ Ja_value_d a α X ∧ Ra_height_d κ X ∧ M.mem a X ∧
        Smem_d I c X R ∧ M.mem H U ∧ Mc_indiscernible_d I ω c X zero a H ∧
        Sharp_relative_real_d I ω c X zero a H zero D
    SharpMeasuredCodeHistory_d I ω κ U zero A₀ length F ↔
      (M.IsSequenceOfLength I F length ∧ M.PairMember I zero A₀ F ∧
        (∀ {n A : M.Domain}, M.PairMember I n A F → M.MemberSubset A ω) ∧
        (∀ {s t a D : M.Domain}, M.SuccessorOf t s →
          M.PairMember I s a F → M.PairMember I t D F → Step a D)) := by
  intro I Step
  constructor
  · intro history
    refine ⟨history.sequence, history.start, @history.real_row, ?_⟩
    intro s t a D next prior row
    exact (finite_measured_publication_step_iff Z
      (ω := ω) (κ := κ) (U := U) (zero := zero) (a := a) (D := D)).mp
      (history.step next prior row)
  · rintro ⟨sequence, start, realRows, steps⟩
    refine ⟨sequence, start, @realRows, ?_⟩
    intro s t a D next prior row
    exact (finite_measured_publication_step_iff Z
      (ω := ω) (κ := κ) (U := U) (zero := zero) (a := a) (D := D)).mpr
      (steps next prior row)

private theorem finite_measured_publication_source_iff (Z : M.Models ZF)
    {ω κ U zero a D : M.Domain} :
    let K := ZF.modelsKP Z
    let I := kp_pair_l K
    (∃ source : Sharp_relative_measured_source_m Z ω κ U a,
      source.B = zero ∧ source.D = D) ↔
    (∃ α X B c R H E J Δ D' : M.Domain,
      B = zero ∧ D' = D ∧ M.IsOmega ω ∧ M.IsLimitOrdinal κ ∧ M.MemberSubset a ω ∧
      M.IsOrdinal α ∧ Ja_value_d a α X ∧ Ra_height_d κ X ∧ M.mem a X ∧
      (∀ x, ¬ M.mem x B) ∧ Smem_d I c X R ∧ Nm_measure_d κ U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I E κ H ∧ M.IsIncreasingOrdinalSequence I E κ ∧
      Mc_indiscernible_d I ω c X B a H ∧
      (∃ C Q S P T A F : M.Domain, Mc_family_d K ω κ c X B a C Q S P T J A F) ∧
      Bp_set_d I ω c X B a H J Δ ∧ Sharp_relative_real_d I ω c X B a H B D') := by
  intro K I
  constructor
  · rintro ⟨source, base, output⟩
    rcases source with ⟨α, X, B, c, R, H, E, J, Δ, D', omega, limit, real, ordinal,
      layer, height, named, empty, src, measure, large, enumeration, increasing,
      indiscernible, family, blueprint, code⟩
    refine ⟨α, X, B, c, R, H, E, J, Δ, D', base, output, omega, limit, real, ordinal, ?_⟩
    refine ⟨layer, height, named, empty, src, measure, large, ?_⟩
    exact ⟨enumeration, increasing, indiscernible, family, blueprint, code⟩
  · rintro ⟨α, X, B, c, R, H, E, J, Δ, D', base, output, omega, limit, real, ordinal,
      layer, height, named, empty, src, measure, large, enumeration, increasing,
      indiscernible, family, blueprint, code⟩
    let source : Sharp_relative_measured_source_m Z ω κ U a :=
      ⟨α, X, B, c, R, H, E, J, Δ, D', omega, limit, real, ordinal, layer,
        height, named, empty, src, measure, large, enumeration, increasing, indiscernible,
        family, blueprint, code⟩
    exact ⟨source, base, output⟩

private def finite_measured_native_spec_d : Prop :=
  ∀ {M : Structure.{u}} (Z : M.Models ZF) {ω κ U zero A₀ length : M.Domain},
    let K := ZF.modelsKP Z
    let I := kp_pair_l K
    M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ → Nm_measure_d κ U →
    (∀ x, ¬ M.mem x zero) →
    ((M.mem length ω → M.mem zero length → M.MemberSubset A₀ ω →
        ∃ F, SharpMeasuredCodeHistory_d I ω κ U zero A₀ length F) ∧
      (∀ (C : M.Models ZFC) {F s t a D : M.Domain},
        SharpMeasuredCodeHistory_d I ω κ U zero A₀ length F →
        M.SuccessorOf t s → M.PairMember I s a F → M.PairMember I t D F →
        ∃ source : Sharp_relative_measured_source_m Z ω κ U a,
          source.B = zero ∧ source.D = D ∧ Sharp_measured_real_embedding_d Z κ a))

private theorem finite_measured_native_spec_l : finite_measured_native_spec_d.{u} := by
  unfold finite_measured_native_spec_d
  intro M Z ω κ U zero A₀ length K I hw card above measure empty
  constructor
  · intro lengthω zeroIn real
    exact sharp_measured_code_history_l Z hw card above measure empty lengthω zeroIn real
  · intro C F s t a D history next prior row
    exact SharpMeasuredCodeHistory_d.normal_embedding_step_l C history
      hw card above measure empty next prior row

private theorem finite_measured_sharp_frozen_context_equivalence :
    finite_measured_native_spec_d.{u} ↔
    (∀ {M : YesMetaZFC.SetTheory.Structure.{u}} (Z : M.Models YesMetaZFC.SetTheory.ZF)
        {ω κ U zero A₀ length : M.Domain},
      let K := YesMetaZFC.SetTheory.ZF.modelsKP Z;
      let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K;
      let Step := fun (a D : M.Domain) =>
        M.MemberSubset a ω ∧ (∀ x, ¬ M.mem x zero) ∧
        ∃ α X c R H : M.Domain,
          M.IsOrdinal α ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d a α X ∧
          YesMetaZFC.SetTheory.InnerModel.Ra_height_d κ X ∧ M.mem a X ∧
          YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧ M.mem H U ∧
          YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X zero a H ∧
          YesMetaZFC.SetTheory.InnerModel.Sharp_relative_real_d I ω c X zero a H zero D;
      let History := fun (F : M.Domain) =>
        M.IsSequenceOfLength I F length ∧ M.PairMember I zero A₀ F ∧
        (∀ {n A : M.Domain}, M.PairMember I n A F → M.MemberSubset A ω) ∧
        (∀ {s t a D : M.Domain}, M.SuccessorOf t s →
          M.PairMember I s a F → M.PairMember I t D F → Step a D);
      let Source := fun (a D : M.Domain) =>
        ∃ α X B c R H E J Δ D' : M.Domain,
          B = zero ∧ D' = D ∧ M.IsOmega ω ∧ M.IsLimitOrdinal κ ∧ M.MemberSubset a ω ∧
          M.IsOrdinal α ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d a α X ∧
          YesMetaZFC.SetTheory.InnerModel.Ra_height_d κ X ∧ M.mem a X ∧ (∀ x, ¬ M.mem x B) ∧
          YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧
          YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U ∧ M.mem H U ∧
          M.IsSetBijectionFromTo I E κ H ∧ M.IsIncreasingOrdinalSequence I E κ ∧
          YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B a H ∧
          (∃ C Q S P T A F : M.Domain,
            YesMetaZFC.SetTheory.Internal.Mc_family_d K ω κ c X B a C Q S P T J A F) ∧
          YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B a H J Δ ∧
          YesMetaZFC.SetTheory.InnerModel.Sharp_relative_real_d I ω c X B a H B D';
      let Embedding := fun (a : M.Domain) =>
        let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a;
        ∃ (e : L.Domain → L.Domain) (critical named : L.Domain),
          critical.val = κ ∧ named.val = a ∧ YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) e ∧
          M.mem κ (e critical).val ∧ (∀ x : L.Domain, M.mem x.val κ → e x = x) ∧ e named = named ∧
          ∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n),
            p.FreeClosed → ∀ ρ : YesMetaZFC.SetTheory.Env L n,
              YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
                (fun x : L.Domain => M.mem x.val a) ρ p ↔
              YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
                (fun x : L.Domain => M.mem x.val a) (YesMetaZFC.SetTheory.image_env_l e ρ) p;
      M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ →
      YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U → (∀ x, ¬ M.mem x zero) →
      ((M.mem length ω → M.mem zero length → M.MemberSubset A₀ ω → ∃ F, History F) ∧
        (∀ (C : M.Models YesMetaZFC.SetTheory.ZFC) {F s t a D : M.Domain},
          History F → M.SuccessorOf t s → M.PairMember I s a F → M.PairMember I t D F →
          Source a D ∧ Embedding a))) := by
  constructor
  · intro native M Z ω κ U zero A₀ length K I Step History Source Embedding
    intro hw card above measure empty
    unfold finite_measured_native_spec_d at native
    obtain ⟨construct, read⟩ := native (M := M) Z (ω := ω) (κ := κ) (U := U)
      (zero := zero) (A₀ := A₀) (length := length) hw card above measure empty
    constructor
    · intro lengthω zeroIn real
      obtain ⟨F, history⟩ := construct lengthω zeroIn real
      exact ⟨F, (finite_measured_publication_history_iff Z).mp history⟩
    · intro C F s t a D history next prior row
      have actual : SharpMeasuredCodeHistory_d I ω κ U zero A₀ length F :=
        (finite_measured_publication_history_iff Z).mpr history
      obtain ⟨source, base, output, embedding⟩ := read C actual next prior row
      constructor
      · exact (finite_measured_publication_source_iff Z).mp ⟨source, base, output⟩
      · change Sharp_measured_real_embedding_d Z κ a
        exact embedding
  · intro explicit
    unfold finite_measured_native_spec_d
    intro M Z ω κ U zero A₀ length K I hw card above measure empty
    obtain ⟨construct, read⟩ := explicit (M := M) Z (ω := ω) (κ := κ) (U := U)
      (zero := zero) (A₀ := A₀) (length := length) hw card above measure empty
    constructor
    · intro lengthω zeroIn real
      obtain ⟨F, history⟩ := construct lengthω zeroIn real
      exact ⟨F, (finite_measured_publication_history_iff Z).mpr history⟩
    · intro C F s t a D history next prior row
      obtain ⟨source, embedding⟩ := read C
        ((finite_measured_publication_history_iff Z).mp history) next prior row
      have actual : ∃ source : Sharp_relative_measured_source_m Z ω κ U a,
          source.B = zero ∧ source.D = D :=
        (finite_measured_publication_source_iff Z).mpr source
      obtain ⟨source, base, output⟩ := actual
      change Sharp_measured_real_embedding_d Z κ a at embedding
      exact ⟨source, base, output, embedding⟩

end YesMetaZFC.SetTheory.InnerModel


theorem Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω κ U zero A₀ length : M.Domain},
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z;
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K;
  let Step := fun (a D : M.Domain) =>
    M.MemberSubset a ω ∧ (∀ x, ¬ M.mem x zero) ∧
    ∃ α X c R H : M.Domain,
      M.IsOrdinal α ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d a α X ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d κ X ∧ M.mem a X ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧ M.mem H U ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X zero a H ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_relative_real_d I ω c X zero a H zero D;
  let History := fun (F : M.Domain) =>
    M.IsSequenceOfLength I F length ∧ M.PairMember I zero A₀ F ∧
    (∀ {n A : M.Domain}, M.PairMember I n A F → M.MemberSubset A ω) ∧
    (∀ {s t a D : M.Domain}, M.SuccessorOf t s →
      M.PairMember I s a F → M.PairMember I t D F → Step a D);
  let Source := fun (a D : M.Domain) =>
    ∃ α X B c R H E J Δ D' : M.Domain,
      B = zero ∧ D' = D ∧ M.IsOmega ω ∧ M.IsLimitOrdinal κ ∧ M.MemberSubset a ω ∧
      M.IsOrdinal α ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d a α X ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d κ X ∧ M.mem a X ∧ (∀ x, ¬ M.mem x B) ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I E κ H ∧ M.IsIncreasingOrdinalSequence I E κ ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B a H ∧
      (∃ C Q S P T A F : M.Domain,
        YesMetaZFC.SetTheory.Internal.Mc_family_d K ω κ c X B a C Q S P T J A F) ∧
      YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B a H J Δ ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_relative_real_d I ω c X B a H B D';
  let Embedding := fun (a : M.Domain) =>
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a;
    ∃ (e : L.Domain → L.Domain) (critical named : L.Domain),
      critical.val = κ ∧ named.val = a ∧ YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) e ∧
      M.mem κ (e critical).val ∧ (∀ x : L.Domain, M.mem x.val κ → e x = x) ∧ e named = named ∧
      ∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n),
        p.FreeClosed → ∀ ρ : YesMetaZFC.SetTheory.Env L n,
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : L.Domain => M.mem x.val a) ρ p ↔
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : L.Domain => M.mem x.val a) (YesMetaZFC.SetTheory.image_env_l e ρ) p;
  M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ →
  YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U → (∀ x, ¬ M.mem x zero) →
  ((M.mem length ω → M.mem zero length → M.MemberSubset A₀ ω → ∃ F, History F) ∧
    (∀ (C : M.Models YesMetaZFC.SetTheory.ZFC) {F s t a D : M.Domain},
      History F → M.SuccessorOf t s → M.PairMember I s a F → M.PairMember I t D F →
      Source a D ∧ Embedding a)) := by
  exact YesMetaZFC.SetTheory.InnerModel.finite_measured_sharp_frozen_context_equivalence.mp YesMetaZFC.SetTheory.InnerModel.finite_measured_native_spec_l
