import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.DropWitness
import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.SelfJustifyingBranches
import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.WitnessStabilization
import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.ShrubLimitTail

theorem Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω c₀ α T Q G E H Θ : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let witness :=
      M.IsSetFunction I Θ ∧ M.IsDomainOf I α Θ ∧
      (∀ i c X R θ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.Internal.Smem_d I c X R → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i θ Θ → YesMetaZFC.SetTheory.Internal.Sc_inaccessible_d ω X θ) ∧
      (∀ i c X R θ p κ L F, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.Internal.Smem_d I c X R → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i θ Θ →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F → ∃ V, M.mem V X ∧ YesMetaZFC.SetTheory.Vr_d X θ V ∧ M.mem p V) ∧
      (∀ i j θᵢ θⱼ f y, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i θᵢ Θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j θⱼ Θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θᵢ y f →
        θⱼ = y ∨ M.mem θⱼ y)
    let dropPoint := fun (β ι : M.Domain) =>
      ∀ i j θᵢ θⱼ f y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T → M.mem i ι → M.mem ι j → M.mem j β →
        ¬ (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ι T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ι j T) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i θᵢ Θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j θⱼ Θ →
        YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θᵢ y f → M.mem θⱼ y
    let strictDrops :=
      ∀ β, M.mem β α → M.IsLimitOrdinal β → ∀ b, M.mem b β →
        ∃ i, M.mem i β ∧ M.mem b i ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T ∧ dropPoint β i ∧
          ∃ c X R f r κ κ', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ∧ YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i β f ∧
            YesMetaZFC.SetTheory.LargeCardinal.It_rho_floor_d H i r ∧ YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X f κ κ' ∧ M.mem r κ
    let switchesByWitness := fun (S : M.Domain) =>
      ∀ s, M.mem s S → ∃ n k f θₖ θₛ y, M.SuccessorOf s n ∧ YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k θₖ Θ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s θₛ Θ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θₖ y f ∧ M.mem θₛ y
    let switchesRead := fun (β S D : M.Domain) =>
      ∀ i, M.mem i D ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T ∧ M.mem i S
    ∀ (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E)
      (literal : ∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
      (w : witness) (drops : strictDrops),
      YesMetaZFC.SetTheory.LargeCardinal.It_picks_unique_wf_branches_d Z ω α T Q G ∧
      ∀ β S, M.mem β α → M.IsLimitOrdinal β → switchesByWitness S →
        (∀ δ, M.mem δ α → M.IsLimitOrdinal δ →
          ∃ D, YesMetaZFC.SetTheory.Finite_d I ω D ∧ switchesRead δ S D) →
        ∃ B a D C L, (∀ i, M.mem i B ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T) ∧ M.mem a B ∧
          (∀ s, M.mem s B → M.mem a s → ¬ M.mem s S) ∧
          YesMetaZFC.SetTheory.Finite_d I ω D ∧ switchesRead β S D ∧
          (∀ i, M.mem i C ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T ∧ ∀ s, M.mem s D → M.mem s i) ∧
          YesMetaZFC.SetTheory.Internal.Di_order_d C L ∧
          (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L ↔ M.mem i C ∧ M.mem j C ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T) ∧
          (∀ i, M.mem i β → ∃ j, M.mem j C ∧ M.mem i j) ∧
          (∀ i j, M.mem i C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T → M.mem j β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j β T → M.mem j C) ∧
          (∀ i s, M.mem i C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T → M.mem s β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s β T → ¬ M.mem s S) ∧
          ∃ j, M.mem j C ∧ M.mem a j) := by
  intro M Z ω c₀ α T Q G E H Θ
  dsimp only
  intro tree literal witness drops
  rcases witness with ⟨fn, dom, inaccessible, rank, nondecreasing⟩
  have witness : YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d Z ω α Q G E Θ :=
    ⟨fn, dom, inaccessible, rank, nondecreasing⟩
  have self : YesMetaZFC.SetTheory.LargeCardinal.It_self_justifying_d Z ω α T Q G E H :=
    ⟨Θ, witness, drops⟩
  refine ⟨YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.picks_unique_of_self_justifying_l Z tree literal self, ?_⟩
  intro β S hβ lim switches finiteSwitches
  have shrub : YesMetaZFC.SetTheory.LargeCardinal.It_shrub_switches_d Z ω α T S := by
    refine ⟨?_, finiteSwitches⟩
    intro s hs
    obtain ⟨n, k, f, θₖ, θₛ, y, successor, pred, map, rest⟩ := switches s hs
    exact ⟨(tree.diagram.order.bound k s (tree.diagram.map_bound_l Z map)).2, n, successor⟩
  obtain ⟨B, a, readB, ha, bounded⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d.switches_bounded_l Z witness
      tree.toIt_tree_core_d hβ lim literal switches
  obtain ⟨D, C, L, finiteD, readD, readC, directedL, readL, cofinal, upper, noSwitch⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.It_shrub_switches_d.limit_tail_l Z tree.diagram.order tree.omega shrub hβ lim
  exact ⟨B, a, D, C, L, readB, ha, bounded, finiteD, readD, readC, directedL, readL, cofinal,
    upper, noSwitch, cofinal a ((readB a).mp ha).1⟩
