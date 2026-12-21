import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportTransport
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.PrefixOrdinalInjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 全长分支在移动序数处的 Jensen 初段

在源栈内部取得高度恰为 κ 的宏层、其编号图和递归历史。
限制嵌入把同一份递归历史送到高度 λ 的目标初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_length_source_layer_l {ω κ A E a : M.Domain}
    (hw : M.IsOmega ω) (κlim : M.IsLimitOrdinal κ) (κA : M.mem κ A)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A) :
    ∃ b U, M.IsOrdinal b ∧ M.mem b A ∧ M.mem U A ∧ Ja_value_d E b U ∧
      Ra_height_d κ U ∧ ∃ f, M.mem f A ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f U κ := by
  let L := ZF.models_kpi_l Z
  have trA := ja_value_trans_l L lev
  obtain_dep ⟨b, U, ob, _, low, height⟩ := ja_height_exists_l Z (A := E) hw κlim
  have below := ja_index_le_of_ordinals_l Z hw ob oa low lev
    (fun x xu ox => trA κ κA x ((height x).mpr ⟨xu, ox⟩))
  have ba : M.mem b a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob oa with eq | ba | ab
    · have same : U = A := ja_value_unique_l L (eq ▸ low) lev
      have κU : M.mem κ U := same.symm ▸ κA
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ ((height κ).mpr ⟨κU, κlim.1⟩)).elim
    · exact ba
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (below a ab)).elim
  have uA := ja_value_mem_l L ba low lev
  exact ⟨b, U, ob, ja_value_ordinals_l L oa lev b ba, uA, low, height,
    ja_prefix_ordinal_injection_l Z hw oa lev ob low uA κA κlim height⟩

private theoremₛ Stacking_stack_map_d.ordinal_height_image_l
    {κ lam A B j U W : M.Domain} (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (olam : M.IsOrdinal lam)
    (uw : Rd_entry_d U W j) (height : Ra_height_d κ U) : Ra_height_d lam W := by
  let φ : Formula 1 2 := .conj (Formula.subset .newest (.bound 1))
    (Formula.forallMem (.bound 1)
      (.imp (KP.ord0_m .newest) (.mem .newest (.bound 1))))
  let ρ (d s : M.Domain) : Env M 2 := ⟨Fin.cases d (fun _ => s), fun _ => d⟩
  have read (d s : M.Domain) :
      Formula.satisfies (ρ d s) φ ↔ M.MemberSubset d s ∧
        (∀ x, M.mem x s → M.IsOrdinal x → M.mem x d) := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      KP.ord0_sat_l (ZF.modelsKP Z), Formula.satisfies_mem_iff] <;> rfl
  have closed : φ.FreeClosed := ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl, rfl⟩,
    ⟨⟨rfl, rfl⟩, ⟨KP.ord0_m_freeClosed _ rfl, ⟨rfl, rfl⟩⟩⟩⟩
  have moved := map.delta (φ := φ)
    (.conj (.atom ..) (.forallMem _ (.imp (KP.ord0_delta_l _) (.mem ..)))) closed
    (ρ κ U) (ρ lam W) (Fin.cases (.inl map.move) (fun _ => .inl uw))
  have halves := (read lam W).mp (moved.mp ((read κ U).mpr
    ⟨fun x hx => ((height x).mp hx).1, fun x xu ox => (height x).mpr ⟨xu, ox⟩⟩))
  exact fun x => ⟨fun hx => ⟨halves.1 x hx, olam.mem hx⟩,
    fun ⟨hx, ox⟩ => halves.2 x hx ox⟩

private theoremₛ Stacking_stack_map_d.history_image_l
    {κ lam A B j b b' U W C C' F F' : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (bb : Rd_entry_d b b' j) (uw : Rd_entry_d U W j)
    (cc : Rd_entry_d C C' j) (ff : Rd_entry_d F F' j)
    (hist : Ra_history_d C b U F) : Ra_history_d C' b' W F' := by
  let φ : Formula 1 4 := ra_history_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  let ρ (c a s f : M.Domain) : Env M 4 :=
    ⟨Fin.cases c (Fin.cases a (Fin.cases s (fun _ => f))), fun _ => c⟩
  have read (c a s f : M.Domain) :
      Formula.satisfies (ρ c a s f) φ ↔ Ra_history_d c a s f :=
    ra_history_sat_l (ZF.modelsKP Z) (ρ c a s f) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := ra_history_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have moved := map.delta (φ := φ) (ra_history_delta_l ..) closed
    (ρ C b U F) (ρ C' b' W F')
    (Fin.cases (.inl cc) (Fin.cases (.inl bb) (Fin.cases (.inl uw) (fun _ => .inl ff))))
  exact (read C' b' W F').mp (moved.mp ((read C b U F).mpr hist))

/-- The original stack contains the Jensen layer of height κ and its injection
into κ. The same restriction graph sends its history and predicate cut to
the actual layer of height λ in the image stack. -/
theoremₛ stacking_length_layer_image_l {ω κ lam A B j E E' a : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j) (hw : M.IsOmega ω)
    (κlim : M.IsLimitOrdinal κ) (olam : M.IsOrdinal lam)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (cutImage : ∀ ⦃U W C C'⦄, Rd_entry_d U W j → Rd_entry_d C C' j →
      Ra_cut_d E U C → Ra_cut_d E' W C') :
    ∃ b b' U W C C', M.IsOrdinal b ∧ M.IsOrdinal b' ∧ Ja_value_d E b U ∧ Ra_height_d κ U ∧
      Ja_value_d E' b' W ∧ Ra_height_d lam W ∧ Rd_entry_d U W j ∧
      Rd_entry_d C C' j ∧ Ra_cut_d E U C ∧ Ra_cut_d E' W C' ∧
      ∃ f, M.mem f A ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f U κ := by
  let L := ZF.models_kpi_l Z
  have κA := map.inject.1.input_mem_of_pairMember map.move
  obtain_dep ⟨b, U, ob, bA, uA, low, height, small⟩ :=
    stacking_length_source_layer_l Z hw κlim κA oa lev
  obtain_dep ⟨b', _, bb⟩ := map.inject.1.2.2 b bA
  obtain_dep ⟨W, _, uw⟩ := map.inject.1.2.2 U uA
  obtain_dep ⟨C, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E U
  have closed := ja_value_closed_l L oa lev
  have cA := closed.2 U uA C cut
  obtain_dep ⟨C', _, cc⟩ := map.inject.1.2.2 C cA
  have imageCut := cutImage uw cc cut
  obtain_dep ⟨F, fA, hist⟩ := ra_history_local_l Z ob low uA (ja_value_trans_l L lev) closed
  have cutHist := ra_history_congr_l Z hist
    (fun x hx => (((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)).symm)
  obtain_dep ⟨F', _, ff⟩ := map.inject.1.2.2 F fA
  have history := map.history_image_l Z bb uw cc ff cutHist
  have target := ja_value_congr_l L history.1 (ra_history_sound_l Z history).1
    (fun x hx => ((ra_cut_iff_l.mp imageCut) x).trans (and_iff_right hx))
  exact ⟨b, b', U, W, C, C', ob, history.1, low, height, target,
    map.ordinal_height_image_l Z olam uw height, uw, cc, cut, imageCut, small⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
