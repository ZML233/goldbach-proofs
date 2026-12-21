import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderOldStepReadback
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitHullDiagram
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TreeCoreReflectReadback

/-! # 指定极限商的实际可数树核心 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- 旧步从同一壳中的原坍塌超幂读回，末步仍使用指定的未坍塌商。
    极限前的全部操作和末步共有同一棵实际树。 -/
theoremₛ Nd_top_predicate_history_d.reflected_limit_tree_l
    {ω c₀ α T Q G E C Q' G' E' p' H Rₕ b Jₕ Y Rᵧ y Jᵧ L V π
      cₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ dₛ bₛ jₛ pₛ}
    (h : Nd_top_predicate_history_d (ZFC.models_zf_l CM) ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (sh : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Jₕ H Rₕ) (sy : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Jᵧ Y Rᵧ)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b H Rₕ) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) y Y Rᵧ) (outer : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω b y H Y π)
    (read : Fs_read_d ω L) (lv : Rd_entry_d L V π) (reflect : Lr_reflect_d nd_old_top_m V)
    (nl : Nonempty {x // M.mem x L}) (ρ : Env (rt_model_l L nl) 7)
    (rω : (ρ.bound 6).val = ω) (rc : (ρ.bound 5).val = cₛ) (rγ : (ρ.bound 4).val = γₛ)
    (rt : (ρ.bound 3).val = Tₛ) (rq : (ρ.bound 2).val = Qₛ)
    (rg : (ρ.bound 1).val = Gₛ) (re : (ρ.bound 0).val = Eₛ)
    (inside : Formula.satisfies ρ
      (it_tree_core_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))
    (aa : Rd_entry_d αₛ α π) (qq : Rd_entry_d Qₛ Q' π)
    (gg : Rd_entry_d Gₛ G' π) (ee : Rd_entry_d Eₛ E' π)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω γₛ Tₛ Qₛ Gₛ) (linear : It_branch_d γₛ Tₛ γₛ)
    (first : M.SuccessorOf βₛ αₛ) (last : M.SuccessorOf γₛ βₛ)
    (oldModels : ∀ i a, M.mem i α → (Rd_entry_d i a Q' ↔ Rd_entry_d i a Q))
    (oldMaps : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f))
    (oldMoves : ∀ i p, Rd_entry_d i p E' ↔ Rd_entry_d i p E ∨ i = α ∧ p = p')
    (atLimit : Rd_entry_d αₛ dₛ Qₛ) (atLast : Rd_entry_d βₛ bₛ Qₛ)
    (lastMap : It_map_d Gₛ αₛ βₛ jₛ) (lastMove : Rd_entry_d αₛ pₛ Eₛ)
    (lastActive : It_active_d (ZFC.models_zf_l CM) ω dₛ dₛ bₛ jₛ pₛ) :
    It_tree_core_d (ZFC.models_zf_l CM) ω cₛ γₛ Tₛ Qₛ Gₛ Eₛ := by
  have hw := h.tree.omega
  have hw₀ : M.IsOmega (ρ.bound 6).val := rω.symm ▸ hw
  have order := diagram.order
  have smallLimit := (outer.limit_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my aa).mpr lim
  have diag₀ : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ρ.bound 6).val (ρ.bound 4).val (ρ.bound 3).val
      (ρ.bound 2).val (ρ.bound 1).val := by
    simpa only [rω, rγ, rt, rq, rg] using diagram
  have smallFields := rt_tree_core_fields_l read.transitive nl (ZFC.models_zf_l CM) ρ
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest hw₀ inside
  have moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Eₛ := by
    have fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ρ.bound 0).val := smallFields.2.1
    exact re ▸ fn
  have image {x : M.Domain} (hx : M.mem x L) :=
    outer.1.1.2.2 x (sh.transitive L (outer.1.1.input_mem_of_pairMember lv) x hx)
  have entry {a a' z z' f f' : M.Domain} (pa : Rd_entry_d a a' π)
      (pz : Rd_entry_d z z' π) (pf : Rd_entry_d f f' π) :=
    outer.entry_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my pa pz pf
  have successorImage {i i' j j' : M.Domain} (ii : Rd_entry_d i i' π) (jj : Rd_entry_d j j' π)
      (s : M.SuccessorOf j i) : M.SuccessorOf j' i' := by
    let ρ₀ : Env M 2 := ⟨Fin.cases j (fun _ => i), fun _ => i⟩
    let ρ₁ : Env M 2 := ⟨Fin.cases j' (fun _ => i'), fun _ => i'⟩
    have shift := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer (n := 2)
      (KP.succ0_m .newest (.bound 1)) (by simp -implicitDefEqProofs) (KP.succ0_delta_l ..)
      ρ₀ ρ₁ (Fin.cases jj (fun _ => ii))
    simp only [KP.succ0_sat_l (ZFC.models_zf_l CM).1] at shift
    change (M.SuccessorOf j i ↔ M.SuccessorOf j' i') at shift
    exact shift.mp s
  have core : It_tree_core_d (ZFC.models_zf_l CM) (ρ.bound 6).val (ρ.bound 5).val (ρ.bound 4).val
      (ρ.bound 3).val (ρ.bound 2).val (ρ.bound 1).val (ρ.bound 0).val := by
    apply rt_tree_core_reflect_read_l read.transitive nl (ZFC.models_zf_l CM) ρ
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest hw₀ diag₀ inside
    intro _ η w a b m f p _ i k j we hj succ pred ia kb jm edge ip
    change (w.eval η).val = (ρ.bound 6).val at we
    change M.mem j (ρ.bound 4).val at hj
    change It_pred_d (ρ.bound 3).val k j at pred
    change Rd_entry_d i (a.eval η).val (ρ.bound 2).val at ia
    change Rd_entry_d k (b.eval η).val (ρ.bound 2).val at kb
    change Rd_entry_d j (m.eval η).val (ρ.bound 2).val at jm
    change It_map_d (ρ.bound 1).val k j (f.eval η).val at edge
    change Rd_entry_d i (p.eval η).val (ρ.bound 0).val at ip
    rw [rω] at we
    rw [rγ] at hj
    rw [rt] at pred
    rw [rq] at ia kb jm
    rw [rg] at edge
    rw [re] at ip
    have hi := order.ordinal.transitive j hj i succ.predecessor_mem
    have ki : k = i := by
      rcases (succ k).mp pred.1 with hki | eq
      · have ij := linear.forward_l order hi hj (Or.inr succ.predecessor_mem)
        rcases (pred.2 i).mp ij with eq | ik
        · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) j (eq ▸ succ.predecessor_mem)).elim
        · rcases order.forward i k ik with eq | hik
          · exact eq.symm
          · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) i ((order.ordinal.mem hi).transitive k hki i hik)).elim
      · exact (ZFC.models_zf_l CM).1.eq_of_same_members k i eq
    subst k
    have ba := diagram.model_function.2 i _ _ kb ia
    rw [we, ba]
    rcases (last j).mp hj with beforeLast | atFinal
    · rcases (first j).mp beforeLast with beforeLimit | atLimitIndex
      · have γL : M.mem γₛ L := rγ ▸ (ρ.bound 4).property
        obtain_dep ⟨i', _, ii⟩ := image (read.transitive γₛ γL i hi)
        obtain_dep ⟨j', _, jj⟩ := image (read.transitive γₛ γL j hj)
        obtain_dep ⟨a', _, ca⟩ := image (a.eval η).property
        obtain_dep ⟨m', _, cm⟩ := image (m.eval η).property
        obtain_dep ⟨f', _, cf⟩ := image (f.eval η).property
        obtain_dep ⟨p', _, cp⟩ := image (p.eval η).property
        have hj' := (outer.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw mh my jj aa).mp beforeLimit
        have succ' := successorImage ii jj succ
        have hi' := lim.1.transitive j' hj' i' succ'.predecessor_mem
        have ha' := (oldModels i' a' hi').mp ((entry ii ca qq).mp ia)
        have hm' := (oldModels j' m' hj').mp ((entry jj cm qq).mp jm)
        have map' := (oldMaps i' j' f' hj').mp
          ((ep_iteration_map_pull_l (ZFC.models_zf_l CM) sh sy mh my outer gg ii jj cf).mp edge)
        have op' := ((oldMoves i' p').mp ((entry ii cp ee).mp ip)).resolve_right
          (fun equal => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (equal.1 ▸ hi'))
        obtain_dep ⟨_, _, _, _, _, active⟩ :=
          h.reflected_old_step_active_l CM lim hj' succ' ha' hm' map' op' sh sy mh my outer read lv reflect
            (a.eval η).property (m.eval η).property (f.eval η).property (p.eval η).property ca cm cf cp
        exact active
      · have ej := (ZFC.models_zf_l CM).1.eq_of_same_members j αₛ atLimitIndex
        subst j
        exact (it_successor_not_limit_l (ZFC.models_zf_l CM).1 (smallLimit.1.mem succ.predecessor_mem) succ smallLimit).elim
    · have ej := (ZFC.models_zf_l CM).1.eq_of_same_members j βₛ atFinal
      subst j
      have ei := Structure.SuccessorOf.predecessor_eq (ZFC.models_zf_l CM).1 (order.ordinal.mem hi) succ first
      subst i
      have ar := diagram.model_function.2 αₛ _ _ ia atLimit
      have mr := diagram.model_function.2 βₛ _ _ jm atLast
      have fr := diagram.map_unique_l (ZFC.models_zf_l CM) edge lastMap
      have pr := moveFunction.2 αₛ _ _ ip lastMove
      rw [ar, mr, fr, pr]
      exact lastActive
  simpa only [rω, rc, rγ, rt, rq, rg, re] using core

end YesMetaZFC.SetTheory.LargeCardinal
