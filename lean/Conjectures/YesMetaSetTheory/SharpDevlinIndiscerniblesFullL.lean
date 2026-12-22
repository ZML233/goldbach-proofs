import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleCofinality
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenClassHull
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockIndices
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockSubstitution
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockEnumeration
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockValues
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinLeastOmegaRegression
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinProjectedRegression
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinIndiscerniblesFullL

theorem Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω θ α C c R b H E : M.Domain} (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalNames := {a : M.Domain // M.IsOrdinal a}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let realization := fun A d q U G : M.Domain =>
    M.MemberSubset U A ∧ M.IsSetBijectionFromTo I G θ U ∧
    M.IsIncreasingOrdinalSequence I G θ ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω d A q q U
  let candidate := fun i : M.Domain =>
    M.IsOrdinal i ∧ ∃ A d S q U G : M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d i A ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d A S ∧ M.mem q A ∧
      (∀ x, ¬ M.mem x q) ∧ realization A d q U G
  ∀ (cardinal : M.IsUncountableCardinal I ω θ) (regular : M.IsRegularCardinal I θ)
    (ord : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Jh_value_d α C)
    (structureCode : YesMetaZFC.SetTheory.Internal.Smem_d I c C R)
    (bc : M.mem b C) (empty : ∀ x, ¬ M.mem x b) (source : realization C c b H E),
    ∃ a A U J d S q z X β B F δ V G e R₁ p T real : M.Domain,
      M.IsLimitOrdinal a ∧ (∀ i, M.mem i a → ¬ candidate i) ∧
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d a A ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d A S ∧ M.mem q A ∧ (∀ x, ¬ M.mem x q) ∧
      realization A d q U J ∧ entry ω z J ∧
      (∀ x, M.mem x z → ¬ ∃ U' J', realization A d q U' J' ∧ entry ω x J') ∧
      YesMetaZFC.SetTheory.InnerModel.J_d β B ∧ YesMetaZFC.SetTheory.Mc_iso_d X B F ∧
      M.IsOrdinal δ ∧ (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ ∧
      (∀ i y, entry i y G ↔ ∃ x, entry i x J ∧ entry x y F) ∧ M.IsCofinalSubset V δ ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I e B R₁ ∧ M.mem p B ∧ (∀ x, ¬ M.mem x p) ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω e B p p V ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω B R₁ V real ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_formula_code_d Z ω T real ∧
      ∃ (g : ordinalNames → L.Domain) (shift : L.Domain → L.Domain) (critical : L.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) shift ∧
        M.IsOrdinal critical.val ∧ M.mem critical.val (shift critical).val ∧
        (∀ x : L.Domain, M.mem x.val critical.val → shift x = x) ∧
        (∀ i, M.IsOrdinal (g i).val) ∧
        (∀ i j, M.mem i.val j.val → M.mem (g i).val (g j).val) ∧
        (∀ x : L.Domain, M.IsOrdinal x.val → ∃ i, M.mem x.val (g i).val) ∧
        (∀ i j, M.SuccessorOf j.val i.val → shift (g i) = g j) ∧
        YesMetaZFC.SetTheory.InnerModel.SharpOrderIndiscernible_d g ∧
        (∀ x : L.Domain, YesMetaZFC.SetTheory.InnerModel.SharpDefinableFrom_d
          (fun y => ∃ i, g i = y) x) ∧
        (∀ (j : L.Domain → L.Domain), YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) j →
          (∀ i k, M.SuccessorOf k.val i.val → j (g i) = g k) → j = shift) ∧
        ∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n), φ.FreeClosed →
          ∀ σ : Fin n → ordinalNames, (∀ i j, i < j → M.mem (σ i).val (σ j).val) →
          ∀ z : L.Domain, YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real φ ↔
            YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
              YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
              (⟨fun i => g (σ i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L n) φ := by
  intro M ZC ω θ α C c R b H E hw wf Z I L ordinalNames entry realization candidate
  intro cardinal regular ord level structureCode bc empty source
  obtain ⟨sub₀, enum₀, inc₀, ind₀⟩ := source
  have initial : YesMetaZFC.SetTheory.InnerModel.Devlin_indiscernible_candidate_d I ω θ α :=
    ⟨ord, C, H, E, c, R, b, level, structureCode, bc, empty, sub₀, enum₀, inc₀, ind₀⟩
  obtain ⟨a, A, U, J, d, S, q, z, X, β, B, F, δ, V, G, e, R₁, p, T, real,
    limit, least, layerA, srcA, qA, qEmpty, sub, en, inc, ind, row, leastRow, layerB, iso,
    ordδ, height, bij, grows, rows, cofinal, srcB, pB, pEmpty, indB, code, remarkable,
    shiftSource, shift, sameReal, _, _, _, order, generates, unique⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_indiscernibles_full_l_l ZC hw wf cardinal regular ord initial
  refine ⟨a, A, U, J, d, S, q, z, X, β, B, F, δ, V, G, e, R₁, p, T, real,
    limit, ?_, layerA, srcA, qA, qEmpty, ⟨sub, en, inc, ind⟩, row, ?_, layerB, iso,
    ordδ, height, bij, grows, rows, cofinal, srcB, pB, pEmpty, indB, code, remarkable,
    shift.generator, shift.map, shift.critical,
    shift.elementary, shift.critical_ordinal, shift.critical_move, shift.critical_fixed,
    shift.generator_ordinal, shift.generator_increasing, shift.generator_cofinal, shift.successor,
    order, generates, unique, ?_⟩
  · intro i ii hit
    obtain ⟨oi, A', d', S', q', U', J', layer, structureCode', qA', qEmpty', sub', en', inc', ind'⟩ := hit
    exact least i ii ⟨oi, A', U', J', d', S', q', layer, structureCode', qA', qEmpty', sub', en', inc', ind'⟩
  · intro x xz hit
    obtain ⟨U', J', realizes, row'⟩ := hit
    obtain ⟨sub', en', inc', ind'⟩ := realizes
    exact leastRow x xz ⟨U', J', sub', en', inc', ind', row'⟩
  · intro n φ closed σ increasing z'
    rw [← sameReal]
    exact shift.truth φ closed σ increasing z'
