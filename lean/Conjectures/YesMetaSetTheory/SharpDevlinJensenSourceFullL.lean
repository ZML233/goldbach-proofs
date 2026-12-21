import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import YesMetaZFC.Model.SetTheory.Embedding.Relative
import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.Source.Basic
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.IndiscernibleShift
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.CriticalTrace
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinStageRemarkable

theorem Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω ν α A B cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalNames := {a : M.Domain // M.IsOrdinal a}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let termBinder := fun {d k : Nat} {T : M.Domain}
    (t : YesMetaZFC.SetTheory.Internal.Wt_term_m (Fin k)
      (YesMetaZFC.SetTheory.Internal.St_label_m I ω T)) (input : Fin k → Fin d) =>
    YesMetaZFC.SetTheory.Internal.st_term_m I t (fun i => .bound (input i).succ.succ)
      (.bound 1) .newest
  let remarkable := fun (T real : M.Domain) =>
    ∀ {h n : Nat} (t : YesMetaZFC.SetTheory.Internal.Wt_term_m (Fin (h + (n + 1)))
        (YesMetaZFC.SetTheory.Internal.St_label_m I ω T)),
      let first : Fin (h + (n + 1)) → Fin (h + (n + 1) + (n + 1)) := fun i => i.castAdd (n + 1)
      let second : Fin (h + (n + 1)) → Fin (h + (n + 1) + (n + 1)) :=
        Fin.addCases (fun i => (i.castAdd (n + 1)).castAdd (n + 1)) (fun i => i.natAdd (h + (n + 1)))
      let emptyFormula := YesMetaZFC.SetTheory.Internal.source_core_l
        (YesMetaZFC.SetTheory.Definitional.Project.Formula.isEmpty
          (.newest : YesMetaZFC.SetTheory.Definitional.Project.Term (h + (n + 1) + (n + 1) + 1)))
      YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real
        (.existsE (.conj emptyFormula
          (.existsE (.conj (termBinder t first) (.mem .newest (.bound (first ((0 : Fin (n + 1)).natAdd h)).succ.succ)))))) →
      YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real
        (.existsE (.conj emptyFormula (.existsE (.conj (termBinder t first) (termBinder t second)))))
  ∀ (inf : M.IsInfiniteCardinal I ω ν) (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual I γ ν)
    (source : YesMetaZFC.SetTheory.InnerModel.J_d α A) (thin : ¬ M.CardinalLessOrEqual I α ν)
    (trB : M.TransitiveSet B) (srcA : YesMetaZFC.SetTheory.Internal.Smem_d I cA A RA)
    (srcB : YesMetaZFC.SetTheory.Internal.Smem_d I cB B RB)
    (elem : YesMetaZFC.SetTheory.Internal.Smap_d I ω cA cB A B j)
    (row : entry γ γ' j) (seed : M.mem γ γ') (fixed : ∀ i, M.mem i γ → entry i i j),
  ∃ θ κ C π r a U H E X β Y F δ V G c R D T real : M.Domain,
    M.IsHartogsNumber I θ ω ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C ∧
    entry C C π ∧ (∀ x y, entry x y r ↔ M.mem x C ∧ entry x y π) ∧
    M.IsLimitOrdinal a ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d a U ∧
    M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
    (∀ x, M.mem x X → M.IsOrdinal x → ∃ y, M.mem y H ∧ M.mem x y) ∧
    YesMetaZFC.SetTheory.InnerModel.J_d β Y ∧ YesMetaZFC.SetTheory.Mc_iso_d X Y F ∧
    (∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
    M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ ∧
    (∀ i y, entry i y G ↔ ∃ x, entry i x E ∧ entry x y F) ∧ M.IsCofinalSubset V δ ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c Y R ∧ M.mem D Y ∧ (∀ x, ¬ M.mem x D) ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c Y D D V ∧
    YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω Y R V real ∧ remarkable T real ∧
    ∃ (g : ordinalNames → L.Domain) (shift : L.Domain → L.Domain) (critical : L.Domain),
      YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) shift ∧
      M.IsOrdinal critical.val ∧ M.mem critical.val (shift critical).val ∧
      (∀ x : L.Domain, M.mem x.val critical.val → shift x = x) ∧
      (∀ i, M.IsOrdinal (g i).val) ∧
      (∀ i k, M.mem i.val k.val → M.mem (g i).val (g k).val) ∧
      (∀ x : L.Domain, M.IsOrdinal x.val → ∃ i, M.mem x.val (g i).val) ∧
      (∀ i k, M.SuccessorOf k.val i.val → shift (g i) = g k) ∧
      YesMetaZFC.SetTheory.InnerModel.SharpOrderIndiscernible_d g ∧
      (∀ x : L.Domain, YesMetaZFC.SetTheory.InnerModel.SharpDefinableFrom_d
        (fun y => ∃ i, g i = y) x) ∧
      (∀ (f : L.Domain → L.Domain), YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) f →
        (∀ i k, M.SuccessorOf k.val i.val → f (g i) = g k) → f = shift) ∧
      ∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n),
        φ.FreeClosed → ∀ σ : Fin n → ordinalNames,
          (∀ i k, i < k → M.mem (σ i).val (σ k).val) → ∀ z : L.Domain,
          YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real φ ↔
            YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
              YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
              (⟨fun i => g (σ i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L n) φ := by
  intro M ZC ω ν α A B cA RA cB RB j γ γ' hw wf
  dsimp only
  intro inf og small source thin trB srcA srcB elem row seed fixed
  obtain ⟨θ, κ, C, π, r, a, U, H, E, X, β, Y, F, δ, V, G, c, R, D, T, real,
    depth, layerC, fixes, readRestrict, limit, layerU, enum, inc, hullCofinal, layerY, iso,
    height, imageEnum, imageInc, readImage, cofinal, codeY, emptyIn, empty, indY, realY, remarkable,
    origin, fullShift, sameReal, _, _, _, indL, generates, unique⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_stage_converse_remarkable_l ZC
      hw wf inf og small source thin trB srcA srcB elem row seed fixed
  refine ⟨θ, κ, C, π, r, a, U, H, E, X, β, Y, F, δ, V, G, c, R, D, T, real,
    depth, layerC, fixes, readRestrict, limit, layerU, enum, inc, hullCofinal, layerY, iso,
    height, imageEnum, imageInc, readImage, cofinal, codeY, emptyIn, empty, indY, realY, remarkable,
    fullShift.generator, fullShift.map, fullShift.critical,
    fullShift.elementary, fullShift.critical_ordinal, fullShift.critical_move, fullShift.critical_fixed,
    fullShift.generator_ordinal, fullShift.generator_increasing, fullShift.generator_cofinal,
    fullShift.successor, indL, generates, unique, ?_⟩
  intro n φ closed σ increasing z
  rw [← sameReal]
  exact fullShift.truth φ closed σ increasing z
