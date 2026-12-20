import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateAccept
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateCanonical
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 由原走法记录读取唯一应答 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 一轮的解码记录保存起点实码、带谓词起点、II 的走法标记及参数，
    还有 I 的树长、树序、阶段模型表和边图。 -/
set_predicate It_weak_pred_round_input_d / it_weak_pred_round_input_m (r w c e b α T Q G) in M :=
  ⟪∃ s t, KPair_d(r, s, t) ∧ Rd_quad_d(s, w, c, e, b) ∧ Rd_quad_d(t, α, T, Q, G)⟫

theorem It_weak_pred_round_input_d.unique_l
    {r w c e b α T Q G w' c' e' b' α' T' Q' G' : M.Domain}
    (left : It_weak_pred_round_input_d r w c e b α T Q G)
    (right : It_weak_pred_round_input_d r w' c' e' b' α' T' Q' G') :
    w = w' ∧ c = c' ∧ e = e' ∧ b = b' ∧ α = α' ∧ T = T' ∧ Q = Q' ∧ G = G' := by
  obtain ⟨s, t, pair, data, tree⟩ := left
  obtain ⟨s', t', pair', data', tree'⟩ := right
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
  obtain ⟨ew, ec, ee, eb⟩ := Rd_quad_d.unique_l data data'
  exact ⟨ew, ec, ee, eb, Rd_quad_d.unique_l tree tree'⟩

variable (kp : M.Models KP) in
/-- 接受参数是末节点，选枝参数是实际分支。两种走法各自读回原图上的应答。 -/
set_predicate It_weak_pred_read_move_d / it_weak_pred_read_move_m (z o r w c d f) in M
    using kp, kp.1, (kp_pair_l kp) :=
  ⟪∃ e b α T Q G, It_weak_pred_round_input_d(r, w, c, e, b, α, T, Q, G) ∧
    ((e = z ∧ It_weak_pred_accept_move_d(α, Q, G, z, b, d, f)) ∨
      (e = o ∧ It_weak_pred_limit_move_d(T, Q, G, b, z, d, f)))⟫

variable (kp : M.Models KP) in
set_predicate It_weak_pred_answer_row_d / it_weak_pred_answer_row_m (z o P i s) in M
    using kp, kp.1, (kp_pair_l kp) :=
  ⟪∃ r w c d f, Rd_entry_d(i, r, P) ∧
    It_weak_pred_read_move_d(z, o, r, w, c, d, f) ∧ Rd_triple_d(s, c, d, f)⟫

variable (Z : M.Models ZF)

/-- 同一轮实际走法唯一确定原起点实码、起点码、传递应答及根映射。 -/
theorem It_weak_pred_read_move_d.unique_l {z o r w c d f w' c' d' f' : M.Domain}
    (different : o ≠ z)
    (tables : ∀ w c e b α T Q G, It_weak_pred_round_input_d r w c e b α T Q G →
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (left : It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f)
    (right : It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w' c' d' f') :
    w = w' ∧ c = c' ∧ d = d' ∧ f = f' := by
  obtain ⟨e, b, α, T, Q, G, data, answer⟩ := left
  obtain ⟨e', b', α', T', Q', G', data', answer'⟩ := right
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := data.unique_l data'
  refine ⟨rfl, rfl, ?_⟩
  rcases answer with ⟨ez, accept⟩ | ⟨eo, select⟩
  · rcases answer' with ⟨_, accept'⟩ | ⟨eo, _⟩
    · obtain ⟨q, g⟩ := tables w c e b α T Q G data
      exact accept.unique_of_tables_l Z q g accept'
    · exact (different ((Z.1.eq_of_same_members _ _ eo).symm.trans
        (Z.1.eq_of_same_members _ _ ez))).elim
  · rcases answer' with ⟨ez, _⟩ | ⟨_, select'⟩
    · exact (different ((Z.1.eq_of_same_members _ _ eo).symm.trans
        (Z.1.eq_of_same_members _ _ ez))).elim
    · exact select.unique_l Z select'

end YesMetaZFC.SetTheory.LargeCardinal
