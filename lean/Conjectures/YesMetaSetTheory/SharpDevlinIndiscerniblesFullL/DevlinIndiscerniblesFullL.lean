import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleSuccessor
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinLeastOmegaRegression
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinProjectedRegression
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenClassHull

/-! # 从实际不可分辨枚举构造全 L 的初等移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Devlin V.2.16(iii) → (i) on the Jensen presentation with an actual
    enumeration of internal uncountable regular length. The minimum is taken
    first in the layer and then in its original `ω` row. The remarkable real
    comes from that enumeration's actual condensation and drives the full
    constructible class shift. -/
theoremₛ sharp_devlin_indiscernibles_full_l_l {ω θ α : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ)
    (ord : M.IsOrdinal α) (initial : Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ α) :
    ∃ a A H E c₀ R₀ b₀ z X β B F δ V G c R b T real,
      M.IsLimitOrdinal a ∧ (∀ i, M.mem i a → ¬ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ i) ∧
      Jh_value_d a A ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ A R₀ ∧ M.mem b₀ A ∧ (∀ x, ¬ M.mem x b₀) ∧
      M.MemberSubset H A ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ A b₀ b₀ H ∧ Rd_entry_d ω z E ∧
      (∀ x, M.mem x z → ¬ Devlin_omega_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ A c₀ b₀ x) ∧
      J_d β B ∧ Mc_iso_d X B F ∧ M.IsOrdinal δ ∧
      (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧
      M.IsCofinalSubset V δ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c B R ∧ M.mem b B ∧ (∀ x, ¬ M.mem x b) ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c B b b V ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B R V real ∧
      Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real ∧
      ∃ (source : Sharp_remarkable_source_m ZC ω δ) (shift : Sharp_remarkable_l_shift_m ZC source),
      source.real = real ∧ source.X = B ∧ source.H = V ∧ source.T = T ∧
      SharpOrderIndiscernible_d shift.generator ∧
      (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
      (∀ (j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d j →
        (∀ i k, M.SuccessorOf k.val i.val → j (shift.generator i) = shift.generator k) →
        j = shift.map) := by
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  obtain_dep ⟨a, limit, valid, least⟩ :=
    sharp_devlin_indiscernible_minimum_limit_l (ZFC.models_zf_l ZC) hw standard card reg ord initial
  obtain_dep ⟨_, A, H₀, E₀, c₀, R₀, b₀, layer, srcA, bA, emptyA, sub₀, en₀, inc₀, ind₀⟩ := valid
  obtain_dep ⟨z, H, E, sub, en, inc, ind, omegaRow, leastRow⟩ :=
    sharp_devlin_omega_coordinate_minimum_l (ZFC.models_zf_l ZC) card.2 sub₀ en₀ inc₀ ind₀
  let ha : Nonempty {x // M.mem x A} := ⟨⟨b₀, bA⟩⟩
  obtain_dep ⟨X, β, B, F, δ, V, G, c, R, b, hull, _, level, iso, oδ, height,
    bij, grows, rows, cofinal, srcB, bB, emptyB, indB⟩ :=
    sharp_devlin_indiscernible_cofinal_collapse_l (hn := ha) (ZFC.models_zf_l ZC) hw standard limit layer bA emptyA
      sub srcA reg en inc ind least
  let hb : Nonempty {x // M.mem x B} := ⟨⟨b, bB⟩⟩
  have trA := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  have inside (x : M.Domain) (hx : M.mem x V) : M.mem x B :=
    ((height x).mp (cofinal.2.1 x hx)).1
  obtain_dep ⟨j, el, _, mem, tail⟩ := hull.projected_tails_l (ZFC.models_zf_l ZC) iso en bij rows hb
  obtain_dep ⟨C, S, T, D, Q, weak⟩ := wsk_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw c bB
  obtain_dep ⟨real, code⟩ := sharp_pure_real_exists_l (ZFC.models_zf_l ZC) ω B R V
  have preserve : Sharp_em_tail_preservation_d (ZFC.models_zf_l ZC) (ω := ω) (T := T) (nx := ha) H ⟨b₀, bA⟩ :=
    sharp_devlin_least_omega_tail_l (hn := ha) (T := T) (ZFC.models_zf_l ZC) hw standard reg card.2 srcA trA
      bA emptyA sub en inc ind omegaRow leastRow
  have remarkable : Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real :=
    code.remarkable_code_of_projected_regression_l (ha := ha) (hb := hb) (ZFC.models_zf_l ZC) hw srcB
      inside bB indB (card.1.1.transitive ω card.2) bij.1.1 grows trA bA emptyA j el mem
      (fun x hx => (tail x).mp hx) preserve
  exact ⟨a, A, H, E, c₀, R₀, b₀, z, X, β, B, F, δ, V, G, c, R, b, T, real, limit, least, layer,
    srcA, bA, emptyA, sub, en, inc, ind, omegaRow, leastRow, level, iso, oδ, height, bij, grows, rows,
    cofinal, srcB, bB, emptyB, indB, code, remarkable,
    code.remarkable_full_l_l (ZC := ZC) hw wf level height emptyB srcB weak card bij.1.1 grows cofinal indB
      remarkable⟩

end YesMetaZFC.SetTheory.InnerModel
