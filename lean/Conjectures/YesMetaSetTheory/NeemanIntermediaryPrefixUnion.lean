import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import Conjectures.YesMetaSetTheory.NeemanIntermediaryPrefixUnion.IntermediaryPrefixUnion

theorem Conjectures.YesMetaSetTheory.NeemanIntermediaryPrefixUnion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω α D F : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let bound := fun a : Fin 7 => if a.val < 4 then (0 : Fin 9) else 1
  let column := fun a : Fin 7 => a.succ.succ
  ∀ (hω : M.IsOmega ω) (oα : M.IsOrdinal α) (function : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω D F)
    (rows : ∀ n s, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s F → ∃ v : Fin 9 → M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s ∧ M.mem (v 0) α ∧ M.SuccessorOf (v 1) (v 0) ∧
      (∀ a, M.IsSetFunction I (v (column a))) ∧
      (∀ a i, M.mem i (v (bound a)) → ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x (v (column a))))
    (cofinal : ∀ i, M.mem i α → ∃ n s, ∃ v : Fin 9 → M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s F ∧ YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s ∧ M.mem i (v 0))
    (next : ∀ n m s t, M.SuccessorOf m n → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m t F →
      ∀ (v w : Fin 9 → M.Domain), YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d w t →
      ∀ a i x, M.mem i (v (bound a)) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x (v (column a)) →
        M.mem i (w (bound a)) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x (w (column a))) (a : Fin 7),
    ∃ H, M.IsSetFunction I H ∧ M.IsDomainOf I α H ∧
      (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x H ↔ ∃ v : Fin 9 → M.Domain, ∃ n s,
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s F ∧ YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s ∧ M.mem i (v (bound a)) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x (v (column a))) ∧
      (∀ n s (v : Fin 9 → M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s F → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s →
        ∀ i, M.mem i (v (bound a)) → ∀ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x H ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x (v (column a))) ∧
      ∀ U, M.IsSetFunction I U → M.IsDomainOf I α U →
        (∀ n s (v : Fin 9 → M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s F → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s →
          ∀ i, M.mem i (v (bound a)) → ∀ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x (v (column a)) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x U) → U = H := by
  intro M Z ω α D F I bound column hω oα function rows cofinal next a
  have tables : YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_tables_d Z ω α D F := by
    refine ⟨function, ?_, cofinal, next⟩
    intro n s ns
    obtain ⟨v, vs, terminal, length, graphs, total⟩ := rows n s ns
    exact ⟨v, vs, ⟨terminal, length, graphs, total⟩⟩
  exact YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_tables_d.column_union_l Z hω oα tables a
