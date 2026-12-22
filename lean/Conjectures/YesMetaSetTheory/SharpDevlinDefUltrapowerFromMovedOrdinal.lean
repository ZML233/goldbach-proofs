import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Embedding.Relative
import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.PureFormulaCollapseAbsoluteness
import Conjectures.YesMetaSetTheory.SharpDevlinDefUltrapowerFromMovedOrdinal.DevlinDefStageFromMotion

theorem Conjectures.YesMetaSetTheory.SharpDevlinDefUltrapowerFromMovedOrdinal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω α A B E cA RA cB RB j τ τ' κ₀ : M.Domain}
    (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d ω),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let subsetDef := fun U T Y : M.Domain => M.MemberSubset Y U ∧
    ((∀ x, ¬ M.mem x Y) ∨ ∃ c R a i u s : M.Domain,
      YesMetaZFC.SetTheory.Internal.Spred_d I c U T R ∧
      (∃ n F r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a n F r) ∧
      M.mem i ω ∧ M.mem u U ∧
      ∀ x, M.mem x U → (M.mem x Y ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c U u a i s x))
  let historyDef := fun H Y : M.Domain =>
    ∀ x, M.mem x Y ↔ ∃ b U D : M.Domain, M.PairMember I b U H ∧
      (∃ T : M.Domain, (∀ v, M.mem v T ↔ M.mem v U ∧ M.mem v E) ∧
        ∀ S, M.mem S D ↔ subsetDef U T S) ∧ M.mem x D
  let typeZero := fun γ x : M.Domain =>
    M.IsLimitCardinal I x ∧ ∃ μ, M.mem γ μ ∧ M.IsCofinality I μ x
  let tailSuccessor := fun V x : M.Domain =>
    M.mem x V ∧ ∃ W : M.Domain,
      (∀ y, M.mem y W ↔ M.mem y V ∧ M.mem y x) ∧ M.CardinalLessOrEqual I x W
  let typeAt := fun γ θ x : M.Domain =>
    ∃ τ χ U F V : M.Domain, M.SuccessorOf τ θ ∧ M.SuccessorOf χ x ∧
      (∀ y, M.mem y U ↔ M.mem y χ ∧ M.mem γ y ∧ typeZero γ y) ∧
      (M.IsSequenceOfLength I F τ ∧
        ∀ i W, M.PairMember I i W F → ∀ y,
          M.mem y W ↔ M.mem y U ∧
            ∀ l S, M.mem l i → M.PairMember I l S F → tailSuccessor S y) ∧
      M.PairMember I θ V F ∧ M.mem x V
  ∀ (lim : M.IsLimitOrdinal α) (empty : ∀ x, ¬ M.mem x E)
    (source : M.IsRecursionValue I historyDef α A) (trB : M.TransitiveSet B)
    (srcA : YesMetaZFC.SetTheory.Internal.Smem_d I cA A RA)
    (srcB : YesMetaZFC.SetTheory.Internal.Smem_d I cB B RB)
    (elem : YesMetaZFC.SetTheory.Internal.Smap_d I ω cA cB A B j)
    (card : M.IsCardinalOf I κ₀ α) (below : M.mem τ κ₀)
    (row : entry τ τ' j) (moved : τ' ≠ τ),
  ∃ γ γ' ν θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁ : M.Domain,
    M.IsOrdinal γ ∧ M.MemberSubset γ τ ∧ M.mem γ κ₀ ∧ M.mem ν κ₀ ∧
    M.IsInfiniteCardinal I ω ν ∧ M.CardinalLessOrEqual I γ ν ∧
    ¬ M.CardinalLessOrEqual I α ν ∧ entry γ γ' j ∧
    M.mem γ γ' ∧ (∀ i, M.mem i γ → entry i i j) ∧
    M.IsHartogsNumber I θ ω ∧ typeAt γ θ κ ∧ M.IsCardinalSuccessor I Λ κ ∧
    YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C ∧
    YesMetaZFC.SetTheory.InnerModel.Jh_value_d Λ X ∧
    (∀ s, M.mem s P ↔ M.mem s A ∧ M.MemberSubset s γ) ∧
    (∀ s, M.mem s P ↔ YesMetaZFC.SetTheory.InnerModel.L_d s ∧ M.MemberSubset s γ) ∧
    (∀ s, M.mem s U ↔ M.MemberSubset s γ ∧ ∃ t, M.PairMember I s t j ∧ M.mem γ t) ∧
    YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d γ P U ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧
    YesMetaZFC.SetTheory.Internal.Rp_model_d I γ X U R d G q Q T ∧
    YesMetaZFC.SetTheory.Wf_rel_d Q T ∧ YesMetaZFC.SetTheory.Wc_iso_d Q T Y f ∧
    YesMetaZFC.SetTheory.InnerModel.J_d a Y ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b Y S ∧
    YesMetaZFC.SetTheory.Internal.Smap_d I ω c b X Y π ∧
    (∀ x y, entry x y π ↔ M.mem x X ∧
      ∃ g t, M.mem g G ∧ YesMetaZFC.SetTheory.Internal.Rs_const_d γ x g ∧
        entry g t q ∧ entry t y f) ∧
    entry C C π ∧ M.IsSetInjectionFromTo I r C C ∧
    (∀ x y, entry x y r ↔ M.mem x C ∧ entry x y π) ∧
    ∃ hn : Nonempty {x // M.mem x C},
      let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn
      ∃ (δ : N.Domain) (e : N.Domain → N.Domain),
        δ.val = γ ∧ YesMetaZFC.SetTheory.Pe_d (M := N) (N := N) e ∧
        (∀ x, entry x.val (e x).val r) ∧ (e δ).val = γ₁ ∧ M.mem γ γ₁ ∧
        (∀ x : N.Domain, M.mem x.val γ → e x = x) ∧
        (∀ x : N.Domain, M.mem x.val κ → typeZero γ x.val → e x = x) ∧
        ∃ c₀ R₀ z Enum H D : M.Domain,
          YesMetaZFC.SetTheory.Internal.Smem_d I c₀ C R₀ ∧
          M.mem z C ∧ (∀ x, ¬ M.mem x z) ∧
          M.IsSetBijectionFromTo I Enum θ H ∧ M.IsIncreasingOrdinalSequence I Enum θ ∧
          ¬ M.CardinalLessOrEqual I H ω ∧ M.MemberSubset H C ∧
          YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ C z z H ∧
          YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω C R₀ H D ∧
          ∀ x y : N.Domain, M.mem x.val H → M.mem y.val H → M.mem x.val y.val →
            ∃ h : N.Domain → N.Domain, YesMetaZFC.SetTheory.Pe_d (M := N) (N := N) h ∧ h x = y ∧
              (∀ w, M.mem w.val x.val → h w = w) ∧
              ∀ w, M.mem w.val H → M.mem y.val w.val → h w = w := by
  intro M ZC ω α A B E cA RA cB RB j τ τ' κ₀ hw standard
  dsimp only
  intro lim empty source trB srcA srcB elem card below row moved
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let P := YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
  let ρ := YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l E
  have read (H Y : M.Domain) :
      (∀ x, M.mem x Y ↔ ∃ b U D : M.Domain, M.PairMember I b U H ∧
        (∃ T : M.Domain, (∀ v, M.mem v T ↔ M.mem v U ∧ M.mem v E) ∧
          ∀ S, M.mem S D ↔ M.MemberSubset S U ∧
            ((∀ v, ¬ M.mem v S) ∨ ∃ c R a i u s : M.Domain,
              YesMetaZFC.SetTheory.Internal.Spred_d I c U T R ∧
              (∃ n F r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a n F r) ∧
              M.mem i ω ∧ M.mem u U ∧
              ∀ v, M.mem v U →
                (M.mem v S ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c U u a i s v))) ∧
        M.mem x D) →
      (YesMetaZFC.SetTheory.InnerModel.jpdef_history_s
        (𝒞 := YesMetaZFC.SetTheory.kpair_convention_l) P).denote (ρ.push ω) H Y := by
    intro h
    refine (YesMetaZFC.SetTheory.InnerModel.jpdef_history_schema_l I P Z.1 ρ ω H Y).mpr ?_
    intro x
    refine (h x).trans ⟨?_, ?_⟩
    · rintro ⟨b, U, D, row, ⟨T, setTrace, step⟩, hit⟩
      exact ⟨b, U, D, row, ⟨T, fun v => (setTrace v).trans (and_congr Iff.rfl
        (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_sat_l E v).symm), step⟩, hit⟩
    · rintro ⟨b, U, D, row, ⟨T, setTrace, step⟩, hit⟩
      exact ⟨b, U, D, row, ⟨T, fun v => (setTrace v).trans (and_congr Iff.rfl
        (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_sat_l E v)), step⟩, hit⟩
  have sourceValue : YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I P ρ ω α A := by
    obtain ⟨H, seq, value⟩ := source
    refine ⟨H, ⟨seq.1, ?_⟩, read H A value⟩
    intro i hi U row
    obtain ⟨F, restriction, chosen⟩ := seq.2 i hi U row
    exact ⟨F, restriction, read F U chosen⟩
  exact YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_stage_converse_from_motion_l ZC
    hw standard lim empty sourceValue trB srcA srcB elem card below row moved
