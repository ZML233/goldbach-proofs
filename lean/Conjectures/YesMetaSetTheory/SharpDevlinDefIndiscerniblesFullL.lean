import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageWellFounded
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenClassHull
import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DefLevelCardinality
import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefJensenLayer
import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefIndiscerniblesFullL

theorem Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω α A₀ e H₀ c₀ R₀ b₀ : M.Domain} (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalNames := {a : M.Domain // M.IsOrdinal a}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let rankMap := fun τ r : M.Domain =>
    M.IsOrdinal τ ∧ M.IsSetBijectionFromTo I r H₀ τ ∧
      (∀ x i, M.PairMember I x i r →
        ∀ j, M.mem j i ↔ ∃ y, M.mem y H₀ ∧ M.mem y x ∧ M.PairMember I y j r)
  let realization := fun θ A d q H E : M.Domain =>
    M.MemberSubset H A ∧ M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω d A q q H
  let candidate := fun θ i : M.Domain =>
    M.IsOrdinal i ∧ ∃ A H E d S q : M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d i A ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d A S ∧
        M.mem q A ∧ (∀ x, ¬ M.mem x q) ∧ realization θ A d q H E
  ∀ (card : M.IsUncountableCardinal I ω α) (empty : ∀ x, ¬ M.mem x e)
    (defLayer : YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l e) ω α A₀)
    (src : YesMetaZFC.SetTheory.Internal.Smem_d I c₀ A₀ R₀) (bA : M.mem b₀ A₀) (bEmpty : ∀ x, ¬ M.mem x b₀)
    (inside : M.MemberSubset H₀ A₀) (ordinals : ∀ x, M.mem x H₀ → M.IsOrdinal x)
    (uncountable : ¬ M.CardinalLessOrEqual I H₀ ω)
    (ind : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ A₀ b₀ b₀ H₀),
    ∃ θ τ rankGraph E₀ U₀ G₀ : M.Domain,
      M.IsHartogsNumber I θ ω ∧ M.IsUncountableCardinal I ω θ ∧ M.IsRegularCardinal I θ ∧
      rankMap τ rankGraph ∧ M.IsSetBijectionFromTo I E₀ τ H₀ ∧ M.IsIncreasingOrdinalSequence I E₀ τ ∧
      (∀ i x, entry i x E₀ ↔ entry x i rankGraph) ∧ M.MemberSubset U₀ H₀ ∧
      (∀ x, M.mem x U₀ ↔ ∃ i, M.mem i θ ∧ M.PairMember I i x E₀) ∧
      M.IsRestrictionOf I G₀ E₀ θ ∧ M.IsSetBijectionFromTo I G₀ θ U₀ ∧ M.IsIncreasingOrdinalSequence I G₀ θ ∧
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d α A₀ ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ A₀ b₀ b₀ U₀ ∧
      ∃ a A H E d S q z X β B F δ V G c R b T real : M.Domain,
        M.IsLimitOrdinal a ∧ (∀ i, M.mem i a → ¬ candidate θ i) ∧
        YesMetaZFC.SetTheory.InnerModel.Jh_value_d a A ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I d A S ∧ M.mem q A ∧ (∀ x, ¬ M.mem x q) ∧
        realization θ A d q H E ∧ entry ω z E ∧
        (∀ x, M.mem x z → ¬ ∃ H' E', realization θ A d q H' E' ∧ entry ω x E') ∧
        YesMetaZFC.SetTheory.InnerModel.J_d β B ∧ YesMetaZFC.SetTheory.Mc_iso_d X B F ∧
        M.IsOrdinal δ ∧ (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
        M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ ∧
        (∀ i y, entry i y G ↔ ∃ x, entry i x E ∧ entry x y F) ∧ M.IsCofinalSubset V δ ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I c B R ∧ M.mem b B ∧ (∀ x, ¬ M.mem x b) ∧
        YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c B b b V ∧
        YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω B R V real ∧
        YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_formula_code_d Z ω T real ∧
        ∃ (source : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω δ)
          (shift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source),
          source.real = real ∧ source.X = B ∧ source.H = V ∧ source.T = T ∧
          YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) shift.map ∧
          M.IsOrdinal shift.critical.val ∧ M.mem shift.critical.val (shift.map shift.critical).val ∧
          (∀ x : L.Domain, M.mem x.val shift.critical.val → shift.map x = x) ∧
          (∀ i, M.IsOrdinal (shift.generator i).val) ∧
          (∀ i j, M.mem i.val j.val → M.mem (shift.generator i).val (shift.generator j).val) ∧
          (∀ x : L.Domain, M.IsOrdinal x.val → ∃ i, M.mem x.val (shift.generator i).val) ∧
          (∀ i j, M.SuccessorOf j.val i.val → shift.map (shift.generator i) = shift.generator j) ∧
          YesMetaZFC.SetTheory.InnerModel.SharpOrderIndiscernible_d shift.generator ∧
          (∀ x : L.Domain, YesMetaZFC.SetTheory.InnerModel.SharpDefinableFrom_d
            (fun y => ∃ i, shift.generator i = y) x) ∧
          (∀ (j : L.Domain → L.Domain), YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) j →
            (∀ i k, M.SuccessorOf k.val i.val → j (shift.generator i) = shift.generator k) → j = shift.map) ∧
          ∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n), φ.FreeClosed →
            ∀ σ : Fin n → ordinalNames, (∀ i j, i < j → M.mem (σ i).val (σ j).val) →
            ∀ z : L.Domain, YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real φ ↔
              YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
                YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
                (⟨fun i => shift.generator (σ i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L n) φ := by
  intro M ZC ω α A₀ e H₀ c₀ R₀ b₀ hw wf
  dsimp only
  intro card empty defLayer src bA bEmpty inside ordinals uncountable ind
  obtain ⟨θ, τ, rankGraph, E₀, U₀, G₀, first, length, regular, rank, enumeration, increasing, inverse,
    subset, image, restriction, initialEnumeration, initialIncreasing, sameLayer, initialIndiscernible,
    a, A, H, E, d, S, q, z, X, β, B, F, δ, V, G, c, R, b, T, real, limit, least, layer, sourceA, qA,
    qEmpty, contained, enumerated, grows, indiscernible, omegaRow, leastRow, condensed, collapse, oδ, height,
    bijection, increasingImage, rows, cofinal, sourceB, bB, emptyB, indB, code, remarkable, source, shift,
    sameReal, sameCondensation, sameGenerators, sameLabels, classIndiscernible, spans, unique⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_indiscernibles_full_l_l ZC
      hw wf card empty defLayer src bA bEmpty inside ordinals uncountable ind
  refine ⟨θ, τ, rankGraph, E₀, U₀, G₀, first, length, regular, rank, enumeration, increasing, inverse,
    subset, image, restriction, initialEnumeration, initialIncreasing, sameLayer, initialIndiscernible,
    a, A, H, E, d, S, q, z, X, β, B, F, δ, V, G, c, R, b, T, real, limit, ?_, layer, sourceA, qA,
    qEmpty, ⟨contained, enumerated, grows, indiscernible⟩, omegaRow, ?_, condensed, collapse, oδ, height,
    bijection, increasingImage, rows, cofinal, sourceB, bB, emptyB, indB, code, remarkable, source, shift,
    sameReal, sameCondensation, sameGenerators, sameLabels, shift.elementary, shift.critical_ordinal,
    shift.critical_move, shift.critical_fixed, shift.generator_ordinal, shift.generator_increasing,
    shift.generator_cofinal, shift.successor, classIndiscernible, spans, unique, ?_⟩
  · intro i hi witness
    obtain ⟨oi, A', H', E', d', S', q', level, read, qA', empty', ⟨sub, en, inc, ind'⟩⟩ := witness
    exact least i hi ⟨oi, A', H', E', d', S', q', level, read, qA', empty', sub, en, inc, ind'⟩
  · intro x hx witness
    obtain ⟨H', E', ⟨sub, en, inc, ind'⟩, row⟩ := witness
    exact leastRow x hx ⟨H', E', sub, en, inc, ind', row⟩
  · intro n φ closed σ ordered z'
    rw [← sameReal]
    exact shift.truth φ closed σ ordered z'
