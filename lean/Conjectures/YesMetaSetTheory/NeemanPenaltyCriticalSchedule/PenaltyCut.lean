import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.StrictBranchCritical
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.PenaltyFibers
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.RhoMaximalMoves

/-! # Neeman Claim 2.4 的实际退回截点

用同一枝极限的实际入腿选出满足 Claim 2.4 的最小背景结点，再取其纤维最大元。
沿两个截点限制原指标与复制图，把保留阶段和所选背景节点交给后续回拉。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- A strict critical-point bound for an actual leg of the chosen branch cone. -/
set_predicate It_penalty_critical_d / it_penalty_critical_m (Q H P i) in M using (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪∃ a X R f r κ k, rd_entry0_sat_l(i, a, Q) ∧ Smem_d(a, X, R) ∧
    Formula.satisfies_isTransitive_iff(X) ∧ rd_entry0_sat_l(i, f, P) ∧
    It_rho_floor_d(H, i, r) ∧ wd_crit_sat_l(X, f, κ, k) ∧ r ∈ κ⟫

/-- The cutoff for Claim 2.5, with the original limit leg and the original top model. -/
structure It_penalty_cut_d (ω c₀ θ U Q G E B H S φ copies η P ξ γ : M.Domain) : Prop where
  stage : M.mem ξ B
  fiber : Rd_entry_d γ ξ φ
  old_stage : M.mem γ S
  penalty_le : η = γ ∨ M.mem η γ
  fiber_cut : ∀ i y, Rd_entry_d i y φ → ((i = γ ∨ M.mem i γ) ↔ (y = ξ ∨ M.mem y ξ))
  image_bound : ∃ s, M.mem s θ ∧
    (∀ x, M.mem x s ↔ ∃ i y, M.mem i η ∧ Rd_entry_d i y φ ∧ M.mem x y) ∧
    M.mem s ξ ∧
    ∀ i, M.mem i ξ → M.mem i B → M.mem s i → ¬ It_penalty_critical_d Z Q H P i
  critical : It_penalty_critical_d Z Q H P ξ
  initial_trees : ∃ θ' U' Q' G' E', M.SuccessorOf θ' ξ ∧ M.mem θ' θ ∧
    It_tree_d Z ω c₀ θ' U' Q' G' E' ∧ It_picks_unique_wf_branches_d Z ω θ' U' Q' G' ∧
    (∀ i j, Rd_entry_d i j U' ↔ Rd_entry_d i j U ∧ M.mem j θ') ∧
    (∀ i a, Rd_entry_d i a Q' ↔ M.mem i θ' ∧ Rd_entry_d i a Q) ∧
    (∀ i j f, It_map_d G' i j f ↔ M.mem j θ' ∧ It_map_d G i j f) ∧
    ∀ i p, Rd_entry_d i p E' ↔ (∃ j, M.mem j θ' ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p E
  retained : ∃ S' φ' copies' θ', M.SuccessorOf θ' ξ ∧
    (∀ i, M.mem i S' ↔ M.mem i S ∧ (i = γ ∨ M.mem i γ)) ∧
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) φ' S' θ' ∧
    M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) φ' S' θ' ∧
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) copies' ∧
    M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) S' copies' ∧
    (∀ i y, Rd_entry_d i y φ' ↔ M.mem i S' ∧ Rd_entry_d i y φ) ∧
    (∀ i g, Rd_entry_d i g copies' ↔ M.mem i S' ∧ Rd_entry_d i g copies) ∧
    ∀ i, M.mem i S → M.mem i η → M.mem i S'

/-- Claim 2.4 gives a safe cutoff on the actual branch cone returned by Diagram 5.
The same cutoff supplies the shorter background tree and retains all pre-penalty
source rows and their actual copy arrows. -/
theoremₛ It_tree_d.penalty_cut_l {ω c₀ θ U Q G E B H α S φ copies η d N W P}
    (tree : It_tree_d Z ω c₀ θ U Q G E) (lim : M.IsLimitOrdinal θ)
    (branch : It_branch_d θ U B) (labels : It_rho_labels_d Z θ H)
    (stages : ∀ i a, M.mem i θ → Rd_entry_d i a Q →
      ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ M.TransitiveSet X ∧ Sc_power_d X)
    (active : ∀ n p, Rd_entry_d n p E → ∃ κ L F, It_payload_d p κ L F)
    (support : ∀ n p κ L F ρ, Rd_entry_d n p E → It_payload_d p κ L F →
      Rd_entry_d n ρ H → M.mem ρ L)
    (least : ∀ n i j p κ L F, M.SuccessorOf j n → It_pred_d U i j →
      Rd_entry_d n p E → It_payload_d p κ L F →
      (∀ ρ, Rd_entry_d i ρ H → M.mem κ ρ) ∧
      ∀ q ρ, M.mem q i → Rd_entry_d q ρ H → ¬ M.mem κ ρ)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (picks : It_picks_unique_wf_branches_d Z ω θ U Q G)
    (oα : M.IsOrdinal α) (hη : M.mem η α) (inside : M.MemberSubset S α)
    (cofinal : ∀ i, M.mem i α → ∃ j, M.mem j S ∧ (i = j ∨ M.mem i j))
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (mono : ∀ i j x y, M.mem i j → Rd_entry_d i x φ → Rd_entry_d j y φ → x = y ∨ M.mem x y)
    (cont : It_relevant_continuous_d (M := M) α S φ)
    (copyFunc : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) copies)
    (copyDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) S copies) :
    ∃ ξ γ, It_penalty_cut_d Z ω c₀ θ U Q G E B H S φ copies η P ξ γ := by
  let K := ZF.modelsKP Z
  have moves := tree.rho_moves_of_support_l Z branch labels stages active support least
  obtain_dep ⟨s, hs, sup⟩ := it_penalty_image_bound_l Z oα lim.1 hη inside cofinal indices mono
  obtain_dep ⟨A, af, ad, ar⟩ := labels.floor_exists_l Z
  obtain_dep ⟨ζ, a, X, R, f, r, κ, κ', sζ, hζ, row, mx, tx, leg, hr, crit, strict⟩ :=
    tree.rho_cone_critical_cofinal_l Z lim branch labels moves af ad ar mn tn cone s hs
  obtainₛ C, candidates := ⟪i ∈ B | s ∈ i ∧ It_penalty_critical_d(Q, H, P, i)⟫
  have Cζ : M.mem ζ C :=
    (candidates ζ).mpr ⟨hζ, sζ, a, X, R, f, r, κ, κ', row, mx, tx, leg, ((ar ζ r).mp hr).2, crit, strict⟩
  obtain_dep ⟨ξ, hC, least⟩ := lim.1.least_eq_l Z.1
    (fun i hi => branch.subset i ((candidates i).mp hi).1) ⟨ζ, Cζ⟩
  obtain_dep ⟨hξ, sξ, critical⟩ := (candidates ξ).mp hC
  have ξθ := branch.subset ξ hξ
  have earliest i (iξ : M.mem i ξ) (hi : M.mem i B) (si : M.mem s i)
      (test : It_penalty_critical_d Z Q H P i) : False := by
    rcases least i ((candidates i).mpr ⟨hi, si, test⟩) with eq | ξi
    · exact KP.mem_irrefl_d K ξ (eq.symm ▸ iξ)
    · exact KP.mem_irrefl_d K ξ ((lim.1.mem ξθ).transitive i iξ ξ ξi)
  obtain_dep ⟨γ, γS, γξ, fiber⟩ := it_penalty_fiber_max_l Z oα lim inside indices onto mono cont ξθ
  have ξBelow {i y} (hi : M.mem i η) (iy : Rd_entry_d i y φ) : M.mem y ξ := by
    rcases KP.ordinal_trichotomy_l K (lim.1.mem (indices.output_mem_of_pairMember iy)) (lim.1.mem hs)
      with eq | lt | gt
    · exact eq.symm ▸ sξ
    · exact (lim.1.mem ξθ).transitive s sξ y lt
    · exact (KP.mem_irrefl_d K s ((sup s).mpr ⟨i, y, hi, iy, gt⟩)).elim
  have ηγ : η = γ ∨ M.mem η γ := by
    rcases oα.compare_eq_l Z.1 hη (inside γ γS) with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (KP.mem_irrefl_d K ξ (ξBelow gt γξ)).elim
  obtain_dep ⟨θ', oθ', succ⟩ := KP.ordinal_successor_l K (lim.1.mem ξθ)
  have short := Pmax.Prep.succ_mem_limit_l Z lim ξθ succ
  obtain_dep ⟨U', Q', G', E', core, orderRead, modelRead, mapRead, moveRead⟩ :=
    tree.toIt_tree_core_d.prefix_l Z short ⟨ξ, succ.predecessor_mem⟩
  have next : It_tree_d Z ω c₀ θ' U' Q' G' E' :=
    ⟨core, fun i c hc => tree.sources i c ((modelRead i c).mp hc).2⟩
  have nextPicks := picks.prefix_l Z oθ' (lim.1.transitive θ' short) orderRead modelRead mapRead
  obtain_dep ⟨γ', _, γsucc⟩ := KP.ordinal_successor_l K (oα.mem (inside γ γS))
  obtainₛ S', cut := ⟪i ∈ S | i ∈ γ'⟫
  have rs (i : M.Domain) : M.mem i S' ↔ M.mem i S ∧ (i = γ ∨ M.mem i γ) := by
    refine (cut i).trans (and_congr Iff.rfl ⟨?_, ?_⟩)
    · intro hi
      exact ((γsucc i).mp hi).elim Or.inr
        (fun same => Or.inl (Z.1.eq_of_same_members i γ same))
    · rintro (rfl | hi)
      · exact (γsucc _).mpr (.inr (fun _ => Iff.rfl))
      · exact (γsucc _).mpr (.inl hi)
  obtainₛ φ', is := ⟪φ ↾ S'⟫ using (kp_pair_l K)
  obtainₛ C', cs := ⟪copies ↾ S'⟫ using (kp_pair_l K)
  have sourceSub : M.MemberSubset S' S := fun i hi => ((rs i).mp hi).1
  have fromTo : M.IsSetFunctionFromTo (kp_pair_l K) φ' S' θ' := by
    have old := is.isSetFunctionFromTo indices sourceSub
    refine ⟨old.1, old.2.1, ?_⟩
    intro i hi
    obtain_dep ⟨y, _, iy⟩ := old.2.2 i hi
    have lr := ((fiber i y ((is.2 i y).mp iy).2).mp ((rs i).mp hi).2)
    refine ⟨y, (succ y).mpr ?_, iy⟩
    rcases lr with rfl | less
    · exact Or.inr fun _ => Iff.rfl
    · exact Or.inl less
  have onto' : M.IsSetSurjectiveOnto (kp_pair_l K) φ' S' θ' := by
    intro y hy
    have yξ : y = ξ ∨ M.mem y ξ :=
      ((succ y).mp hy).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members y ξ eq))
    have yθ := yξ.elim (fun eq => eq.symm ▸ ξθ) (lim.1.transitive ξ ξθ y)
    obtain_dep ⟨i, hi, iy⟩ := onto y yθ
    have hi' := (rs i).mpr ⟨hi, (fiber i y iy).mpr yξ⟩
    exact ⟨i, hi', (is.2 i y).mpr ⟨hi', iy⟩⟩
  have copyDomain' : M.IsDomainOf (kp_pair_l K) S' C' := by
    intro i
    refine ⟨?_, fun ⟨q, hq⟩ => ((cs.2 i q).mp hq).1⟩
    intro hi
    obtain_dep ⟨q, hq⟩ := (copyDomain i).mp (sourceSub i hi)
    exact ⟨q, (cs.2 i q).mpr ⟨hi, hq⟩⟩
  refine ⟨ξ, γ, ⟨hξ, γξ, γS, ηγ, fiber,
    ⟨s, hs, sup, sξ, earliest⟩, critical,
    ⟨θ', U', Q', G', E', succ, short, next, nextPicks, orderRead, modelRead, mapRead, moveRead⟩,
    ⟨S', φ', C', θ', succ, rs, fromTo, onto', cs.isSetFunction copyFunc, copyDomain', is.2, cs.2, ?_⟩⟩⟩
  intro i hi iη
  obtain_dep ⟨y, _, iy⟩ := indices.2.2 i hi
  exact (rs i).mpr ⟨hi, (fiber i y iy).mpr (Or.inr (ξBelow iη iy))⟩

end YesMetaZFC.SetTheory.LargeCardinal
