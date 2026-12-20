import Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment.IndexClub
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative

/-! # 贯穿指标的序数次序与可数定向性

Schimmerling 引理 4.6 沿同侧贯穿指标取直极限。任意内部可数列的
指标先在栈高下有界，再由同一闭无界集给出严格更后的指标。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 在实际贯穿指标集上生成弱序数次序的关系图。 -/
theorem stacking_thread_index_order_l (Z : M.Models ZF) {ν B : M.Domain}
    (limit : M.IsLimitOrdinal ν) (club : Oc_club_d ν B) :
    ∃ L, Di_order_d B L ∧ ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j) := by
  let K := ZF.modelsKP Z
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ .disj (Formula.extensionalEq (.bound 1) .newest) (.mem (.bound 1) .newest)
    delta0 := deltaₛ .disj (.atom _ _ _) (.mem _ _) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  obtain_dep ⟨L, relation⟩ := rw_rel_exists_l K φ ρ B
  have sat i j : φ.toBinarySchema.denote ρ i j ↔ i = j ∨ M.mem i j := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq K.1, Formula.satisfies_mem_iff]; rfl
  have read i j : Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j) :=
    (relation.entry_l K).trans (and_congr_right fun _ => and_congr_right fun _ => sat i j)
  refine ⟨L, ⟨?_, ?_, ?_, ?_⟩, read⟩
  · intro i hi
    exact (read i i).mpr ⟨hi, hi, Or.inl rfl⟩
  · intro i j k ij jk
    obtain ⟨hi, _, ij⟩ := (read i j).mp ij
    obtain ⟨_, hk, jk⟩ := (read j k).mp jk
    refine (read i k).mpr ⟨hi, hk, ?_⟩
    rcases ij with rfl | ij
    · exact jk
    rcases jk with rfl | jk
    · exact Or.inr ij
    exact Or.inr ((limit.1.mem (club.1.1 k hk)).transitive j jk i ij)
  · intro i j ij
    obtain ⟨hi, hj, _⟩ := (read i j).mp ij
    exact ⟨hi, hj⟩
  · intro i j hi hj
    rcases limit.1.compare_eq_l Z.1 (club.1.1 i hi) (club.1.1 j hj) with eq | ij | ji
    · subst j
      exact ⟨i, hi, (read i i).mpr ⟨hi, hi, Or.inl rfl⟩, (read i i).mpr ⟨hi, hi, Or.inl rfl⟩⟩
    · exact ⟨j, hj, (read i j).mpr ⟨hi, hj, Or.inr ij⟩, (read j j).mpr ⟨hj, hj, Or.inl rfl⟩⟩
    · exact ⟨i, hi, (read i i).mpr ⟨hi, hi, Or.inl rfl⟩, (read j i).mpr ⟨hj, hi, Or.inr ji⟩⟩

/-- 每个对象可数指标族在同一贯穿中有严格更后的指标。 -/
theorem stacking_thread_indices_advance_l (Z : M.Models ZF) {ω κ ν B f : M.Domain}
    (cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν) (small : M.mem ω κ)
    (club : Oc_club_d ν B) (function : Fn0_d ω B f) :
    ∃ j, M.mem j B ∧ ∀ n i, Rd_entry_d n i f → M.mem i j := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have ff : M.IsSetFunctionFromTo I f ω ν := fn0_function_l K (function.mono_target_l club.1.1)
  obtainₛ X, range := ⟪ranₛ(f)⟫ using I via ff
  obtain ⟨bound, inHeight, upper⟩ := (cofinality.range_bounded_of_domain_mem Z I small ff range).exists_bound
  obtain ⟨j, inClub, step⟩ := club.2 bound inHeight
  obtain ⟨_, witness⟩ := cofinality.hasCofinalSequence
  refine ⟨j, inClub, fun n i edge => ?_⟩
  rcases upper i ((range i).mpr ⟨n, edge⟩) with eq | below
  · exact eq.symm ▸ step
  · exact (witness.isLimitOrdinal.1.mem (club.1.1 j inClub)).transitive bound step i below

/-- 栈高的不可数共尾度给出同侧指标系统的可数定向性。 -/
theorem stacking_thread_indices_sigma_l (Z : M.Models ZF) {ω κ ν B L : M.Domain}
    (cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν) (small : M.mem ω κ)
    (club : Oc_club_d ν B)
    (read : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j)) :
    Di_sigma_d ω B L := by
  intro f function
  obtain ⟨j, hj, advance⟩ := stacking_thread_indices_advance_l Z cofinality small club function
  exact ⟨j, hj, fun n i edge =>
    (read i j).mpr ⟨(function.bound_l edge).2, hj, Or.inr (advance n i edge)⟩⟩

end YesMetaZFC.SetTheory.Ideal
