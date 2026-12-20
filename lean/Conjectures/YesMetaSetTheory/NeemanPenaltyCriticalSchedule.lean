import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import Conjectures.YesMetaSetTheory.IterationLimitPrefix
import Conjectures.YesMetaSetTheory.IterationPenaltyRetreat
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TerminalCriticalSchedule

theorem Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω c₀ θ U Q G E B H α S φ copies η d N W P : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let critical := fun (P i : M.Domain) =>
      ∃ a X R f r κ k, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q ∧ YesMetaZFC.SetTheory.Internal.Smem_d I a X R ∧
        M.TransitiveSet X ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧
        (∀ x, M.mem x r ↔ ∃ j, M.mem j i ∧ ∃ ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j ρ H ∧ M.mem x ρ) ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X f κ k ∧ M.mem r κ
    ∀ (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ θ U Q G E) (lim : M.IsLimitOrdinal θ)
      (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d θ U B)
      (labels : M.IsSetFunction I H ∧ M.IsDomainOf I θ H ∧
        (∀ i ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ H → M.IsOrdinal ρ) ∧
        ∀ i j ρ σ, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j σ H → M.mem ρ σ)
      (stages : ∀ i a, M.mem i θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q →
        ∃ X R, YesMetaZFC.SetTheory.Internal.Smem_d I a X R ∧ M.TransitiveSet X ∧ YesMetaZFC.SetTheory.Internal.Sc_power_d X)
      (active : ∀ n p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E → ∃ κ L F, YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F)
      (support : ∀ n p κ L F ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n ρ H → M.mem ρ L)
      (least : ∀ n i j p κ L F, M.SuccessorOf j n → YesMetaZFC.SetTheory.LargeCardinal.It_pred_d U i j →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
        (∀ ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ H → M.mem κ ρ) ∧
        ∀ q ρ, M.mem q i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q ρ H → ¬ M.mem κ ρ)
      (top : YesMetaZFC.SetTheory.Internal.Smem_d I d N W) (trans : M.TransitiveSet N)
      (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω B Q G d N W P)
      (picks : YesMetaZFC.SetTheory.LargeCardinal.It_picks_unique_wf_branches_d Z ω θ U Q G)
      (oα : M.IsOrdinal α) (hη : M.mem η α) (inside : M.MemberSubset S α)
      (cofinal : ∀ i, M.mem i α → ∃ j, M.mem j S ∧ (i = j ∨ M.mem i j))
      (indices : M.IsSetFunctionFromTo I φ S θ) (onto : M.IsSetSurjectiveOnto I φ S θ)
      (mono : ∀ i j x y, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j y φ →
        x = y ∨ M.mem x y)
      (cont :
        (∀ t, M.mem t α → M.IsLimitOrdinal t →
          (∀ u, M.mem u t → ∃ v, M.mem v S ∧ M.mem v t ∧ M.mem u v) → M.mem t S) ∧
        (∀ t y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t y φ →
          (∀ u, M.mem u t → ∃ v, M.mem v S ∧ M.mem v t ∧ M.mem u v) →
          ∀ r, M.mem r y → ∃ v ζ, M.mem v t ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v ζ φ ∧ M.mem r ζ))
      (copyFunc : M.IsSetFunction I copies) (copyDomain : M.IsDomainOf I S copies),
      ∃ ξ γ, M.mem ξ B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ ξ φ ∧ M.mem γ S ∧ (η = γ ∨ M.mem η γ) ∧
        (∀ i y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y φ → ((i = γ ∨ M.mem i γ) ↔ (y = ξ ∨ M.mem y ξ))) ∧
        (∃ s, M.mem s θ ∧
          (∀ x, M.mem x s ↔ ∃ i y, M.mem i η ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y φ ∧ M.mem x y) ∧
          M.mem s ξ ∧ ∀ i, M.mem i ξ → M.mem i B → M.mem s i → ¬ critical P i) ∧
        critical P ξ ∧
        (∃ θ' U' Q' G' E', M.SuccessorOf θ' ξ ∧ M.mem θ' θ ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ θ' U' Q' G' E' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_picks_unique_wf_branches_d Z ω θ' U' Q' G' ∧
          (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j U' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j U ∧ M.mem j θ') ∧
          (∀ i a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q' ↔ M.mem i θ' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q) ∧
          (∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i j f ↔ M.mem j θ' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f) ∧
          ∀ i p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E' ↔ (∃ j, M.mem j θ' ∧ M.SuccessorOf j i) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E) ∧
        ∃ S' φ' copies' θ', M.SuccessorOf θ' ξ ∧
          (∀ i, M.mem i S' ↔ M.mem i S ∧ (i = γ ∨ M.mem i γ)) ∧
          M.IsSetFunctionFromTo I φ' S' θ' ∧ M.IsSetSurjectiveOnto I φ' S' θ' ∧
          M.IsSetFunction I copies' ∧ M.IsDomainOf I S' copies' ∧
          (∀ i y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y φ' ↔ M.mem i S' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y φ) ∧
          (∀ i g, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g copies' ↔ M.mem i S' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g copies) ∧
          ∀ i, M.mem i S → M.mem i η → M.mem i S') ∧
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω c₀ α T Q G E H β : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let critical := fun (P i : M.Domain) =>
      ∃ a X R f r κ k, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q ∧ YesMetaZFC.SetTheory.Internal.Smem_d I a X R ∧
        M.TransitiveSet X ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧
        (∀ x, M.mem x r ↔ ∃ j, M.mem j i ∧ ∃ ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j ρ H ∧ M.mem x ρ) ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X f κ k ∧ M.mem r κ
    ∀ (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E) (hβ : M.mem β α) (lim : M.IsLimitOrdinal β)
      (labels : M.IsSetFunction I H ∧ M.IsDomainOf I β H ∧
        (∀ i ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ H → M.IsOrdinal ρ) ∧
        ∀ i j ρ σ, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j σ H → M.mem ρ σ)
      (stages : ∀ i a, M.mem i α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q →
        ∃ X R, YesMetaZFC.SetTheory.Internal.Smem_d I a X R ∧ M.TransitiveSet X ∧ YesMetaZFC.SetTheory.Internal.Sc_power_d X)
      (active : ∀ n p, M.mem n β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E → ∃ κ L F, YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F)
      (support : ∀ n p κ L F ρ, M.mem n β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E →
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n ρ H → M.mem ρ L)
      (least : ∀ n i j p κ L F, M.mem j β → M.SuccessorOf j n → YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T i j →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
        (∀ ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ H → M.mem κ ρ) ∧
        ∀ q ρ, M.mem q i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q ρ H → ¬ M.mem κ ρ)
      (countable : M.CardinalLessOrEqual I β ω),
      ∃ B P F, (∀ i, M.mem i B ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T) ∧
        (∀ i f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ↔ M.mem i B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i β f) ∧
        M.IsCofinalOrdinalSequence I F ω β ∧
        ∀ n i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n i F → M.mem i B ∧ critical P i) := by
  constructor
  · intro M Z ω c₀ θ U Q G E B H α S φ copies η d N W P pair critical
    intro tree lim branch labels stages active support least top trans cone picks
      oα hη inside cofinal indices onto mono cont copyFunc copyDomain
    have rho : YesMetaZFC.SetTheory.LargeCardinal.It_rho_labels_d Z θ H :=
      ⟨labels.1, labels.2.1, labels.2.2.1, labels.2.2.2⟩
    have continuous : YesMetaZFC.SetTheory.LargeCardinal.It_relevant_continuous_d α S φ := ⟨cont.1, cont.2⟩
    obtain ⟨ξ, γ, cutoff⟩ := YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.penalty_cut_l Z tree lim branch rho stages
      active support least top trans cone picks oα hη inside cofinal indices onto mono
      continuous copyFunc copyDomain
    exact ⟨ξ, γ, cutoff.stage, cutoff.fiber, cutoff.old_stage, cutoff.penalty_le, cutoff.fiber_cut,
      cutoff.image_bound, cutoff.critical, cutoff.initial_trees, cutoff.retained⟩
  · intro M Z ω c₀ α T Q G E H β pair critical
    intro tree hβ lim labels stages active support least countable
    have rho : YesMetaZFC.SetTheory.LargeCardinal.It_rho_labels_d Z β H :=
      ⟨labels.1, labels.2.1, labels.2.2.1, labels.2.2.2⟩
    exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.rho_limit_critical_sequence_l Z tree hβ lim rho stages active
      support least countable
