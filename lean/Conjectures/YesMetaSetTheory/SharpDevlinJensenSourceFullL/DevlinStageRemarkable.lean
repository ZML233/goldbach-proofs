import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinStageCofinal
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinCofinalRemarkable

/-! # Full L from the original Devlin Jensen-stage embedding -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Devlin V.4.3 for the Jensen-stage source, preserving the original restriction
    graph and the actual cofinal collapse used to make the remarkable real. -/
theoremₛ sharp_devlin_stage_converse_remarkable_l
    {ω ν α A B cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν) (og : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) :
    ∃ θ κ C π r a L H E X β Y F δ V G c R D T real,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ Jh_value_d κ C ∧ Rd_entry_d C C π ∧
      (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      M.IsLimitOrdinal a ∧ Jh_value_d a L ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
      SharpHullCofinal_d X H ∧ J_d β Y ∧ Mc_iso_d X Y F ∧
      (∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧
      M.IsCofinalSubset V δ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c Y R ∧ M.mem D Y ∧ (∀ x, ¬ M.mem x D) ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c Y D D V ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Y R V real ∧
      Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real ∧
      ∃ (origin : Sharp_remarkable_source_m ZC ω δ)
        (shift : Sharp_remarkable_l_shift_m ZC origin),
      origin.real = real ∧ origin.X = Y ∧ origin.H = V ∧ origin.T = T ∧
      SharpOrderIndiscernible_d shift.generator ∧
      (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
      (∀ (j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d j →
        (∀ i k, M.SuccessorOf k.val i.val → j (shift.generator i) = shift.generator k) →
        j = shift.map) := by
  obtain_dep ⟨θ, κ, C, π, r, _, _, a, L, H, E, b, X, β, Y, F, δ, V, G,
    first, layerC, original, restrict, _, _, _, limit, layer, enum, inc,
    ⟨ha, hb, _, _, moves, shell, _⟩, hullCofinal, level, iso, _, height, image, grows,
    rows, cofinal⟩ := sharp_devlin_stage_converse_cofinal_l ZC hw wf inf og small source thin
      trB srcA srcB elem row seed fixed
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have regular := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, self⟩ first
  have cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ :=
    ⟨regular.isCardinal, (first.2 ω (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))).mpr self⟩
  obtain_dep ⟨c, R, D, T, real, src, dY, empty, ind, code, remarkable,
    origin, shift, sameReal, sameLayer, sameTail, sameLabels, genInd, spans, unique⟩ :=
    sharp_devlin_cofinal_remarkable_l ZC hw wf cardinal regular.isLimitOrdinal layer level shell
      moves enum inc iso image grows rows height cofinal
  exact ⟨θ, κ, C, π, r, a, L, H, E, X, β, Y, F, δ, V, G, c, R, D, T, real,
    first, layerC, original, restrict, limit, layer, enum, inc, hullCofinal, level, iso,
    height, image, grows, rows, cofinal, src, dY, empty, ind, code, remarkable,
    origin, shift, sameReal, sameLayer, sameTail, sameLabels, genInd, spans, unique⟩

end YesMetaZFC.SetTheory.InnerModel
