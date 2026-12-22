import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.CountableClub
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # Stacking 定理 3.4 中后继与非可数共尾壳的闭性

对连续链的一个极限壳，内部序列的各个值先落到不同原阶段。共尾度将这些
阶段界在同一个原后继壳以下，因此整个序列已在该后继壳中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_chain_hit_d / stacking_chain_hit_m (g F n i) in M :=
  ⟪∃ x A, Rd_entry_d(n, x, g) ∧ Rd_entry_d(i, A, F) ∧ x ∈ A⟫

variable (C : M.Models ZFC)

/-- 对定理 3.4 的 `E₀`，每个实取的壳行都继承原链后继行的可数闭性。
    极限情形直接使用同一壳链中的阶段选择图及其实际有界值域。 -/
theoremₛ stacking_hull_chain_omega_closed_l
    {ω θ F Q α X : M.Domain} (ordθ : M.IsOrdinal θ)
    (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F θ Q)
    (mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F) (αX : Rd_entry_d α X F)
    (continuous : ∀ i A, Rd_entry_d i A F → M.IsLimitOrdinal i →
      ∀ x, M.mem x A ↔ ∃ j B, M.mem j i ∧ Rd_entry_d j B F ∧ M.mem x B)
    (closedSuccessor : ∀ i j B, M.SuccessorOf j i → Rd_entry_d j B F →
      ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω B → M.mem g B)
    (index : (∃ i, M.SuccessorOf α i) ∨ (∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν α ∧ M.mem ω ν)) :
    ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X := by
  intro g gg
  rcases index with ⟨i, succ⟩ | ⟨ν, cf, wν⟩
  · exact closedSuccessor i α X succ αX g gg
  · obtain_dep ⟨_, cofinal⟩ := cf.hasCofinalSequence
    have lim := cofinal.isLimitOrdinal
    have αθ := chain.input_mem_of_pairMember αX
    have atLimit := continuous α X αX lim
    let φ : BinarySchema 2 := {
      code := closedₛ stacking_chain_hit_m (.bound 3) (.bound 2) (.bound 1) .newest }
    let ρ : Env M 2 := ⟨Fin.cases F (fun _ => g), fun _ => X⟩
    have sat n i : φ.denote ρ n i ↔ Stacking_chain_hit_d g F n i :=
      readₛ stacking_chain_hit_sat_l (ZFC.models_zf_l C).1 ..
    obtain_dep ⟨q, qf, qRead⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φ ρ (X := ω) (Y := α) (by
      intro n hn
      obtain_dep ⟨x, xX, nx⟩ := gg.2.2 n hn
      obtain_dep ⟨i, A, iα, iA, xA⟩ := (atLimit x).mp xX
      exact ⟨i, iα, (sat n i).mpr ⟨x, A, nx, iA, xA⟩⟩)
    obtainₛ V, range := ⟪ranₛ(q)⟫
    obtain_dep ⟨b, bα, bound⟩ := (cf.range_bounded_of_domain_mem (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) wν qf range).exists_bound
    obtainₛ j, succ := ⟪succₛ(b)⟫
    have jα := oc_succ_in_lim_l (ZF.modelsKP (ZFC.models_zf_l C)) lim bα succ
    have jθ := ordθ.transitive α αθ j jα
    obtain_dep ⟨B, _, jB⟩ := chain.2.2 j jθ
    have gf := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) gg
    have ggB : Fn0_d ω B g := gf.retarget_l (by
      intro n x nx
      obtain_dep ⟨i, _, ni⟩ := qf.2.2 n (gg.input_mem_of_pairMember nx)
      obtain_dep ⟨y, A, ny, iA, yA⟩ := (sat n i).mp (qRead n i ni)
      have ij : M.mem i j := (bound i ((range i).mpr ⟨n, ni⟩)).elim
        (fun h => h.symm ▸ succ.predecessor_mem)
        (fun h => (lim.1.mem jα).transitive b succ.predecessor_mem i h)
      have same := gg.1.2 n y x ny nx
      exact same ▸ (mono i j A B ij iA jB y yA))
    have gB := closedSuccessor b j B succ jB g (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) ggB)
    exact (atLimit g).mpr ⟨j, B, jα, jB, gB⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
