import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch

/-! # Neeman §4.2 的有限换源与极限尾段

在极限结点的严格前驱中取换源集的交。若交非空，限制到其最大元
以上。尾段的自反树序是取直极限时使用的定向指标序。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 基本 shrub 的换源位置及每条极限枝上的内部有限性。 -/
structure It_shrub_switches_d (ω α T S : M.Domain) : Prop where
  successors : ∀ j, M.mem j S → M.mem j α ∧ ∃ n, M.SuccessorOf j n
  finite : ∀ δ, M.mem δ α → M.IsLimitOrdinal δ →
    ∃ D, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω D ∧
      ∀ i, M.mem i D ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i S

/-- 条件 8 给出条件 9 的实际定向指标序。尾段沿原树序向上封闭，
其中所有结点以及它们到极限结点之间的严格前驱都不换源。 -/
theoremₛ It_shrub_switches_d.limit_tail_l {ω α T S δ}
    (order : It_order_d α T) (hω : M.IsOmega ω)
    (switches : It_shrub_switches_d Z ω α T S)
    (hδ : M.mem δ α) (limit : M.IsLimitOrdinal δ) :
    ∃ D C L, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω D ∧
      (∀ i, M.mem i D ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i S) ∧
      (∀ i, M.mem i C ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧
        ∀ s, M.mem s D → M.mem s i) ∧
      Di_order_d C L ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i C ∧ M.mem j C ∧ Rd_entry_d i j T) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j C ∧ M.mem i j) ∧
      (∀ i j, M.mem i C → Rd_entry_d i j T → M.mem j δ → Rd_entry_d j δ T →
        M.mem j C) ∧
      ∀ i s, M.mem i C → Rd_entry_d i s T → M.mem s δ → Rd_entry_d s δ T →
        ¬ M.mem s S := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨D, finite, readD⟩ := switches.finite δ hδ limit
  obtainₛ C, readC := ⟪i ∈ δ | Rd_entry_d(i, δ, T) ∧ ∀ s ∈ D, s ∈ i⟫
  have above (i) (hi : M.mem i δ) :
      ∃ j, M.mem j δ ∧ Rd_entry_d j δ T ∧ M.mem i j := by
    obtain_dep ⟨t, ht, it⟩ := limit.2.2 i hi
    obtain_dep ⟨j, hj, jδ, le⟩ := order.cofinal δ hδ limit t ht
    exact ⟨j, hj, jδ, le.elim (fun eq => eq ▸ it) (fun tj => (limit.1.mem hj).transitive t tj i it)⟩
  have cofinal i (hi : M.mem i δ) : ∃ j, M.mem j C ∧ M.mem i j := by
    by_cases ne : ∃ s, M.mem s D
    · have sub : M.MemberSubset D δ := fun s hs => ((readD s).mp hs).1
      obtain_dep ⟨m, hm, greatest⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z hω limit.1 finite sub ne
      have both : ∃ j, M.mem j δ ∧ Rd_entry_d j δ T ∧ M.mem i j ∧ M.mem m j := by
        rcases limit.1.compare_eq_l Z.1 hi (sub m hm) with eq | im | mi
        · obtain_dep ⟨j, hj, jδ, ij⟩ := above i hi
          exact ⟨j, hj, jδ, ij, eq ▸ ij⟩
        · obtain_dep ⟨j, hj, jδ, mj⟩ := above m (sub m hm)
          exact ⟨j, hj, jδ, (limit.1.mem hj).transitive m mj i im, mj⟩
        · obtain_dep ⟨j, hj, jδ, ij⟩ := above i hi
          exact ⟨j, hj, jδ, ij, (limit.1.mem hj).transitive i ij m mi⟩
      obtain_dep ⟨j, hj, jδ, ij, mj⟩ := both
      exact ⟨j, (readC j).mpr ⟨hj, jδ, fun s hs => (greatest s hs).elim
        ((limit.1.mem hj).transitive m mj s) (fun eq => eq.symm ▸ mj)⟩, ij⟩
    · obtain_dep ⟨j, hj, jδ, ij⟩ := above i hi
      exact ⟨j, (readC j).mpr ⟨hj, jδ, fun s hs => (ne ⟨s, hs⟩).elim⟩, ij⟩
  obtainₛ L, _relation, readL := ⟪i, j ∈ C | Rd_entry_d(i, j, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have refl i (hi : M.mem i C) : Rd_entry_d i i L :=
    (readL i i).mpr ⟨hi, hi, order.refl i (order.ordinal.transitive δ hδ i ((readC i).mp hi).1)⟩
  have tailOrder : Di_order_d C L := by
    refine ⟨refl, ?_, ?_, ?_⟩
    · intro i j k ij jk
      obtain_dep ⟨hi, _, hij⟩ := (readL i j).mp ij
      obtain_dep ⟨_, hk, hjk⟩ := (readL j k).mp jk
      exact (readL i k).mpr ⟨hi, hk, order.trans i j k hij hjk⟩
    · intro i j ij
      exact ⟨((readL i j).mp ij).1, ((readL i j).mp ij).2.1⟩
    · intro i j hi hj
      rcases order.chain i j δ ((readC i).mp hi).2.1 ((readC j).mp hj).2.1 with ij | ji
      · exact ⟨j, hj, (readL i j).mpr ⟨hi, hj, ij⟩, refl j hj⟩
      · exact ⟨i, hi, refl i hi, (readL j i).mpr ⟨hj, hi, ji⟩⟩
  refine ⟨D, C, L, finite, readD, readC, tailOrder, readL, cofinal, ?_, ?_⟩
  · intro i j hi ij hj jδ
    rcases order.forward i j ij with eq | ij
    · exact eq ▸ hi
    · exact (readC j).mpr ⟨hj, jδ, fun s hs =>
        (limit.1.mem hj).transitive i ij s (((readC i).mp hi).2.2 s hs)⟩
  · intro i s hi edge hs sδ hS
    have si := ((readC i).mp hi).2.2 s ((readD s).mpr ⟨hs, sδ, hS⟩)
    rcases order.forward i s edge with eq | his
    · exact KP.mem_irrefl_d K i (eq.symm ▸ si)
    · exact KP.mem_irrefl_d K s ((limit.1.mem hs).transitive i his s si)

end YesMetaZFC.SetTheory.LargeCardinal
