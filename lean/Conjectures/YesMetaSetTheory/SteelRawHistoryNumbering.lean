import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff
import Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering.WeakRawHistoryNumbering

theorem Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  ∀ {ω J n z o A H E : M.Domain}
    (play : YesMetaZFC.SetTheory.LargeCardinal.It_weak_stable_history_d I ω n H) (reals : M.IsSetFunction I E)
    (codes : ∀ i w, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i w E ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
      ∃ v r c d f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v A ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d I ω J z v r ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_read_move_d K z o r w c d f)
    (rooted : ∀ i c d f X S, M.mem i ω → (n = i ∨ M.mem n i) →
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f → YesMetaZFC.SetTheory.Internal.Smdl_d I c X S →
      ∃ w, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i w E ∧ YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω w X),
      ∃ D Q G F, (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      M.IsSetFunction I Q ∧ M.IsDomainOf I D Q ∧
      (∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f) ∧
      M.IsSetFunction I G ∧
      (∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_round_decoding_d I ω D Q F ∧
      ∀ i t x, YesMetaZFC.SetTheory.LargeCardinal.It_round_decoded_d F i t x ↔
        M.mem i D ∧ ∃ v r w c d f X, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v A ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d I ω J z v r ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_read_move_d K z o r w c d f ∧ YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω w X ∧
          YesMetaZFC.SetTheory.Descriptive.Rc_numbered_member_d I ω w X t x := by
  intro M Z K I ω J n z o A H E play reals codes rooted
  exact YesMetaZFC.SetTheory.LargeCardinal.it_weak_raw_history_numbering_l Z play reals codes rooted
