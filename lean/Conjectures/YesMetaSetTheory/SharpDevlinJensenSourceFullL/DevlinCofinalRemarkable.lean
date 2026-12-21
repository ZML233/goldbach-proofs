import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinCollapsedIndiscernible
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinCollapsedTails
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinRemarkableBits
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenClassHull

/-! # A remarkable real and the full L shift from the original cofinal collapse -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- The actual cofinal collapse of the least movable layer has a remarkable
    code. Its original collapsed coordinates give the full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) shift by the
    same term interpretation and its existing Jensen stage graphs. -/
theoremₛ sharp_devlin_cofinal_remarkable_l
    {ω θ a C H E X β B F δ V G : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ) (lim : M.IsLimitOrdinal θ)
    (layer : Jh_value_d a C) (level : J_d β B)
    {hn : Nonempty {x // M.mem x C}} {b : (rt_model_l C hn).Domain}
    (shell : SharpOrdinalHull_d hn b H X)
    (moves : SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H))
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (iso : Mc_iso_d X B F) (image : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ V)
    (grows : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ)
    (rows : ∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F)
    (height : ∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x)
    (cofinal : M.IsCofinalSubset V δ) :
    ∃ c R D T real, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c B R ∧ M.mem D B ∧ (∀ x, ¬ M.mem x D) ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c B D D V ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B R V real ∧
      Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real ∧
      ∃ (source : Sharp_remarkable_source_m ZC ω δ)
        (shift : Sharp_remarkable_l_shift_m ZC source),
      source.real = real ∧ source.X = B ∧ source.H = V ∧ source.T = T ∧
      SharpOrderIndiscernible_d shift.generator ∧
      (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
      (∀ (j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d j →
        (∀ i k, M.SuccessorOf k.val i.val → j (shift.generator i) = shift.generator k) →
        j = shift.map) := by
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  have trC := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  have trB := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) level.2
  let hb := iso.toMc_map_d.nonempty_l shell.nonempty
  have inhabited : ∃ x, M.mem x B := hb.elim (fun x => ⟨x.val, x.property⟩)
  obtain_dep ⟨D, dB, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l ZC)) inhabited
  have empty (x : M.Domain) : ¬ M.mem x D := fun dx => minimal x (trB D dB x dx) dx
  have inB : M.MemberSubset V B := fun x hx => ((height x).mp (cofinal.2.1 x hx)).1
  have inC : M.MemberSubset H C := fun x hx => shell.subset x (shell.tail x hx)
  have ord (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, ix⟩ := en.2 x hx
    exact inc.1.2 i hi x ix
  have next (x : M.Domain) (hx : M.mem x H) : ∃ y, M.mem y H ∧ M.mem x y := by
    obtain_dep ⟨i, hi, ix⟩ := en.2 x hx
    obtain_dep ⟨j, hj, ij⟩ := lim.2.2 i hi
    obtain_dep ⟨y, hy, jy⟩ := en.1.1.2.2 j hj
    exact ⟨y, hy, inc.2 i hi j hj ij x y ix jy⟩
  obtain_dep ⟨lift, el, _, mem, tail⟩ := shell.projected_tails_l (ZFC.models_zf_l ZC) iso en image rows hb
  obtain_dep ⟨c, R, smdl, read⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (X := B) ⟨D, dB⟩
  have src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c B R := ⟨smdl, read⟩
  have ind := sharp_projected_tail_indiscernible_l (ZFC.models_zf_l ZC) hw standard src trC trB dB empty inB lift el
    mem (fun _ => (tail _).mp) inC ord next moves
  obtain_dep ⟨C₁, S, T, D₁, G₁, weak⟩ := wsk_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw c dB
  obtain_dep ⟨real, code⟩ := sharp_pure_real_exists_l (ZFC.models_zf_l ZC) ω B R V
  have terms : SharpRemarkable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T (fun x : (rt_model_l B hb).Domain => M.mem x.val V) :=
    sharp_projected_tail_remarkable_l (ZFC.models_zf_l ZC) trC trB lift el mem (fun _ => (tail _).mp) ord moves
  have remarkable : Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real := by
    intro r n t
    exact code.remarkable_code_of_tail_l (hn := hb) (ZFC.models_zf_l ZC) hw src trB inB dB ind
      (card.1.1.transitive ω card.2) image.1.1 grows terms (r := r) (n := n) t
  exact ⟨c, R, D, T, real, src, dB, empty, ind, code, remarkable,
    code.remarkable_full_l_l (ZC := ZC) hw wf level height empty src weak card image.1.1 grows cofinal ind
      remarkable⟩

end YesMetaZFC.SetTheory.InnerModel
