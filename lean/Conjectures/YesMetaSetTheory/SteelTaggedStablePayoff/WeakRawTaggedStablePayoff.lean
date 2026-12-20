import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawFirstStop
import Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering.WeakRawHistoryNumbering
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakCodedHistoryPayoff

/-! # 处处继续的对局及稳定尾段的实际收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 处处继续时，扩充博弈读取同一条局史的无限收益。 -/
theorem it_weak_tagged_wins_infinite_iff_l
    {ω J z o κ A W U : M.Domain} {infinite : Prop}
    (go : ∀ i, M.mem i ω → It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i) :
    It_weak_tagged_wins_d (ZF.modelsKP Z) ω J z o κ A W U infinite ↔ infinite := by
  constructor
  · rintro (⟨i, stop, _⟩ | ⟨_, win⟩)
    · exact (stop.2.1 (go i stop.1)).elim
    · exact win
  · exact fun win => Or.inr ⟨go, win⟩

/-- 实际扩充对局处处以普通应答继续时，已稳定的尾段用原起点实码编号。
    同一个数字图为规范直极限提供可数性，结果实数判定扩充局的无限收益。 -/
theorem it_weak_tagged_stable_payoff_l {ω B J z o κ A W U V n k : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (hk : M.mem k ω) (later : n = k ∨ M.mem n k)
    (requests : Fn0_d ω B A)
    (go : ∀ i, M.mem i ω → It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i)
    (stableMove : ∀ i v b, M.mem i ω → (n = i ∨ M.mem n i) →
      Rd_entry_d i v A → It_weak_plain_answer_d (ZF.modelsKP Z) ω J z o v b →
      ∃ r w c d f X P R Y Q S, It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧
        It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) c X P R ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y Q S ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b))
    (uncut : ∀ i j v v' r s w w' c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) →
      M.SuccessorOf j i → Rd_entry_d i v A → Rd_entry_d j v' A →
      It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r → It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v' s →
      It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f → It_weak_pred_read_move_d (ZF.modelsKP Z) z o s w' a b g →
        d = a)
    (payoff : ∀ w, M.mem w V ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) :
    ∃ H D Q G F L C S A₀ p T R q w, It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧
      (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      (∀ i t x, It_round_decoded_d F i t x ↔
        M.mem i D ∧ It_weak_raw_history_value_d (ZF.modelsKP Z) ω J z o A i t x) ∧
      (∀ i c, Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, It_weak_round_entry_d H i c d f) ∧
      (∀ i j f, It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, It_weak_round_entry_d H i c d f) ∧
      It_tag_d D Q A₀ p R ∧
      Di_system_d D L A₀ p T R ∧ Di_limit_d A₀ p T R q C S ∧
      M.mem w B ∧ (It_weak_tagged_wins_d (ZF.modelsKP Z) ω J z o κ A W U (Wf_rel_d C S) ↔ M.mem w V) := by
  have fn := fn0_function_l (ZF.modelsKP Z) requests
  obtain ⟨_, _, E, H, _, _, _, reals, codes, play, rooted⟩ :=
    it_weak_raw_move_history_l Z different fn.1 fn.2.1 (fun i v hi tail iv => by
      obtain ⟨v', _, b, iv', _, _, answer⟩ := go i hi
      have same := fn.1.2 i v' v iv' iv
      subst v'
      exact stableMove i v b hi tail iv answer) uncut
  obtain ⟨D, Q, _, F, members, qFn, qDom, qRead, _, _, decoder, exactCoordinates⟩ :=
    it_weak_raw_history_numbering_l Z play reals codes rooted
  obtain ⟨_, family⟩ := it_model_family_l (ZF.modelsKP Z) qFn qDom
  have total : ∀ i c d f X S x, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S → M.mem x X →
      ∃ t, It_round_decoded_d F i t x := by
    intro i c d f X S x hi tail row model hx
    have iD := (members i).mpr ⟨hi, tail⟩
    obtain ⟨a, ia⟩ := (qDom i).mp iD
    obtain ⟨b, g, row'⟩ := ((qRead i a).mp ia).2
    obtain ⟨u, iu, tuple⟩ := row
    obtain ⟨v, iv, tuple'⟩ := row'
    have eq := play.1.2 i u v iu iv
    subst v
    obtain ⟨same, _, _⟩ := Rd_triple_d.unique_l tuple' tuple
    subst a
    exact decoder.total i x iD ((ep_at_read_l family ia model.1).mpr hx)
  obtain ⟨D', Q', G', L, A₀, p, T, R, q, C, S, _, _, _, _, _, _, _, _, w,
    members', qRead', gRead', tags, system, limit, _, _, _, _, _, hw, _, _, win⟩ :=
    it_weak_coded_history_real_payoff_l Z space pairing hz ho different play hk later
      decoder.function decoder.natural decoder.unique total payoff
  have same : D' = D := Z.1.eq_of_same_members D' D (fun i => (members' i).trans (members i).symm)
  subst D'
  exact ⟨H, D, Q', G', F, L, C, S, A₀, p, T, R, q, w, play, decoder.function, members,
    exactCoordinates, qRead', gRead', tags, system, limit, hw,
    (it_weak_tagged_wins_infinite_iff_l Z go).trans win⟩

end YesMetaZFC.SetTheory.LargeCardinal
