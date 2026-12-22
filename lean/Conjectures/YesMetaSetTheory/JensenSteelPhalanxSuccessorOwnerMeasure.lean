import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorNode
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportSourceCut
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxSuccessorMeasure

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  ∀ {ω Ω α T Q G E c₀ i s d Y S : M.Domain},
    M.mem ω Ω → M.IsRegularCardinal I Ω →
    YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E → M.mem s α →
    M.SuccessorOf s i → entry s d Q → membership d Y S → M.TransitiveSet Y →
    (∀ h c, entry h c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c) →
    (∀ h c X R, M.mem h s → entry h c Q → membership c X R → ¬ M.mem Ω X) →
    (∀ c P R κ L F, entry i c Q → membership c P R →
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω P R κ L F →
      ∀ n D, M.mem n ω → M.mem D P →
        YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
        ∃ H, M.mem H P ∧ YesMetaZFC.SetTheory.FilterZF.Source_d P D H) →
    (∀ k c X R K κ, pred T k s → entry k c Q →
      YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R →
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_successor_source_d kp X K Ω) →
    M.mem Ω Y →
    ∃ k c b P R X V j p κ L F γ H U,
      pred T k s ∧ entry i c Q ∧ entry k b Q ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧ entry i p E ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F ∧ membership c P R ∧ membership b X V ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω P R κ L F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ P X ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L F b d j ∧ M.mem γ X ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d X κ γ ∧
      M.mem H P ∧ YesMetaZFC.SetTheory.FilterZF.Source_d P κ H ∧
      (∃ n z a D W f, M.mem n ω ∧ M.mem z n ∧
        YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a ∧ entry z κ a ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧ entry a W F ∧
        M.mem f P ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_coord_d κ D z f ∧
        M.IsSetBijectionFromTo I f D κ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ed_push_d D κ W f U) ∧
      ∃ hκ : M.mem κ P, ∃ hU : M.mem U P,
        YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
          (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l P ⟨⟨κ, hκ⟩⟩)
          ⟨κ, hκ⟩ ⟨U, hU⟩ := by
  intro M Z
  dsimp only
  intro ω Ω α T Q G E c₀ i s d Y S ωΩ regular tree hs succ row my ty literal earlier powers classify overflow
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_successor_overflow_measure_l
    Z ωΩ regular tree hs succ row my ty literal earlier powers classify overflow
