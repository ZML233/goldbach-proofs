import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthFailure
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundInput

/-! # 从序数语法和无下降实码进入实际请求 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 原树长通过检查后，同一组树长和阶段行构造实际请求。实际树序
    和阶段的坐标保留原关系中的零号根前驱。 -/
theorem It_weak_raw_round_rows_d.request_of_length_check_l
    {ω J z v w l t q g a X A R c e b : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (rows : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a)
    (wellShaped : It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v)
    (safe : ¬ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f)
    (root : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (answer : It_weak_raw_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e b)
    (models : ∀ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α → M.IsOrdinal α →
      It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q z c ∧
      ∀ i, M.mem i α → ∃ d, It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i d)
    (arrows : ∀ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α → M.IsOrdinal α → ∀ i j s,
      It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j → It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s →
      ∃ f, It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f) :
    ∃ α r T Q G k S P D L f, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α ∧ M.IsOrdinal α ∧
      It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧ It_weak_pred_round_input_d r w c e b α T Q G ∧
      It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Q ∧ Rd_entry_d z c Q ∧
      Num_d 1 k ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v k S P ∧
      M.MemberSubset D ω ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) L D ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D α ∧
      (∀ i, M.mem i D ↔ Rd_entry_d i z P) ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ Rd_entry_d i j P) ∧
      (∀ i x, Rd_entry_d i x f ↔ Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α i x) ∧
      ∀ i j x y, Rd_entry_d i x f → Rd_entry_d j y f →
        (Rd_entry_d x y T ↔ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t i j) := by
  obtain ⟨k, S, P, one, _, read, raw, length, _⟩ := rows.length_outcome_l Z hω empty pairing
  obtain ⟨α, code, ord⟩ := length.mpr ⟨wellShaped, safe⟩
  obtain ⟨first, rest⟩ := models α code ord
  obtain ⟨r, T, Q, G, request, input, tables, modelDomain, firstStage, _⟩ :=
    it_weak_raw_request_l Z pairing rows root source code first answer rest (arrows α code ord)
  obtain ⟨D, L, f, numbered, rel, bij, carrier, edge, coordinate, tree⟩ :=
    it_weak_raw_length_numbering_restrict_l Z empty read code tables
  exact ⟨α, r, T, Q, G, k, S, P, D, L, f, code, ord, request, input, tables, modelDomain,
    firstStage, one, raw, numbered, rel, bij, carrier, edge, coordinate, tree⟩

end YesMetaZFC.SetTheory.LargeCardinal
