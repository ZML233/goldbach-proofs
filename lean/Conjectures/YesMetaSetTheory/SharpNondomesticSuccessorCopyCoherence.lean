import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyCoherence.ValuePresentations
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyCoherence.TopExtenderSuccessorCoherence

theorem Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyCoherence :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let value := YesMetaZFC.SetTheory.LargeCardinal.Ep_value_d (M := M)
  let copyValues (σ q e q' e' t : M.Domain) :=
    ∀ a a' u u' x y, entry a a' σ → entry u u' σ →
      value q e a u x → value q' e' a' u' y → entry x y t
  (∀ {ω κ L X R F c J O U A p T V q C W N e J' O' U' A' p' T' V' q' C' W' N' e' : M.Domain}
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J O U A p T V)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T V q C W)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d C W N e)
    (system' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J' O' U' A' p' T' V')
    (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A' p' T' V' q' C' W')
    (collapse' : YesMetaZFC.SetTheory.Wc_iso_d C' W' N' e'),
    ∀ a f x, value q e a f x ↔ value q' e' a f x) ∧
  (∀ {ω c₀ α T Q G E C i k i₁ k₁ κ μ σ f g c d c₁ d₁ X R Y S P W P' W' : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (si : M.SuccessorOf i₁ i) (sk : M.SuccessorOf k₁ k)
    (left : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i i₁ f)
    (right : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k k₁ g)
    (ia : entry i κ C) (kb : entry k μ C) (ic : entry i c Q) (kd : entry k d Q)
    (ic₁ : entry i₁ c₁ Q) (kd₁ : entry k₁ d₁ Q)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (mp : YesMetaZFC.SetTheory.Internal.Smem_d I c₁ P W)
    (mp' : YesMetaZFC.SetTheory.Internal.Smem_d I d₁ P' W')
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y σ) (critical : entry κ μ σ)
    (images : ∀ p p' L L' F F', entry i p E → entry k p' E →
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p' μ L' F' → entry L L' σ ∧ entry F F' σ),
    ∃ L L' F F' p p' t, entry i p E ∧ entry k p' E ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p' μ L' F' ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c₁ d₁ P P' t ∧ entry κ μ t ∧
      (∀ x x' y y', entry x x' σ → entry x y f → entry x' y' g → entry y y' t) ∧
      ∀ J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ B₀ S₀ e₀ J₁ O₁ U₁ A₁ p₁ T₁ V₁ q₁ B₁ S₁ e₁,
        YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J₀ O₀ U₀ A₀ p₀ T₀ V₀ →
        YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ V₀ q₀ B₀ S₀ →
        YesMetaZFC.SetTheory.Wc_iso_d B₀ S₀ P e₀ →
        YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω μ L' Y S F' J₁ O₁ U₁ A₁ p₁ T₁ V₁ →
        YesMetaZFC.SetTheory.Internal.Di_limit_d A₁ p₁ T₁ V₁ q₁ B₁ S₁ →
        YesMetaZFC.SetTheory.Wc_iso_d B₁ S₁ P' e₁ →
        copyValues σ q₀ e₀ q₁ e₁ t ∧
        ∀ v, YesMetaZFC.SetTheory.InnerModel.Fn0_d P P' v → copyValues σ q₀ e₀ q₁ e₁ v → v = t) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_⟩
  · exact @YesMetaZFC.SetTheory.LargeCardinal.ep_value_presentations_l M Z
  · exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.successor_copy_coherent_l M Z
