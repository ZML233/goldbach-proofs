import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinIndiscerniblesFullL
import Conjectures.YesMetaSetTheory.SharpDevlinOriginalCondensationNotConstructible.DevlinConstructibleGenerators
import Conjectures.YesMetaSetTheory.SharpDevlinOriginalCondensationNotConstructible.DevlinNonconstructibility

theorem Conjectures.YesMetaSetTheory.SharpDevlinOriginalCondensationNotConstructible :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω : M.Domain} (wf : WellFounded M.mem),
  (∀ {κ : M.Domain} (source : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω κ),
    ¬ YesMetaZFC.SetTheory.InnerModel.L_d source.real) ∧
  (let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
   let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
   ∀ {θ α : M.Domain} (hw : M.IsOmega ω)
     (cardinal : M.IsUncountableCardinal I ω θ) (regular : M.IsRegularCardinal I θ)
     (ord : M.IsOrdinal α)
     (initial : YesMetaZFC.SetTheory.InnerModel.Devlin_indiscernible_candidate_d I ω θ α),
     ∃ X B F δ V G E R T real : M.Domain,
       YesMetaZFC.SetTheory.Mc_iso_d X B F ∧
       (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
       (∀ i y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y G ↔
         ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x E ∧
           YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧
       M.IsCofinalSubset V δ ∧
       YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω B R V real ∧
       YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_formula_code_d Z ω T real ∧
       ∃ origin : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω δ,
         origin.real = real ∧ origin.X = B ∧ origin.H = V ∧ origin.T = T ∧
         ¬ YesMetaZFC.SetTheory.InnerModel.L_d real) := by
  intro M ZC ω wf
  constructor
  · intro κ source
    exact YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m.pure_real_not_constructible_l source wf
  · dsimp only
    intro θ α hw cardinal regular ord initial
    obtain ⟨a, A, H, E, c₀, R₀, b₀, z, X, β, B, F, δ, V, G, c, R, b, T, real,
      limit, least, layerA, srcA, bA, emptyA, sub, en, inc, ind, row, leastRow, layerB, collapse,
      ordδ, height, bij, grows, rows, cofinal, srcB, bB, emptyB, indB, code, remarkable,
      origin, shift, sameReal, sameLayer, sameGenerators, sameTerms, order, generates, unique⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_devlin_indiscernibles_full_l_l ZC hw wf cardinal regular ord initial
    refine ⟨X, B, F, δ, V, G, E, R, T, real, collapse, height, rows, cofinal, code, remarkable,
      origin, sameReal, sameLayer, sameGenerators, sameTerms, ?_⟩
    rw [← sameReal]
    exact YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m.pure_real_not_constructible_l origin wf
