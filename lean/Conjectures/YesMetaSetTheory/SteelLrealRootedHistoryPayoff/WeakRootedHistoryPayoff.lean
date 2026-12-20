import Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering.WeakRoundRootedCode
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakCodedHistoryPayoff

/-! # 从原局史的起点实码构造稳定尾段的收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 稳定轮次的原实码给出同一张自然数解码图和规范商。
    源模型、后继映射与解码图都能逐项从原局史读回。
    更晚尾段使用同一个实数判定良基性。 -/
theorem it_weak_rooted_history_real_payoff_l {ω B J z o H E U n k : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (play : It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H) (hk : M.mem k ω) (later : n = k ∨ M.mem n k)
    (reals : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (rooted : ∀ i c d f X S, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S →
      ∃ b, Rd_entry_d i b E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω b X)
    (payoff : ∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) :
    ∃ F D Q G L A p T R q C S D₀ L₀ A₀ p₀ T₀ R₀ q₀ e w,
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧
      (∀ i t x, It_round_decoded_d F i t x ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i t x) ∧
      (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      (∀ i c, Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, It_weak_round_entry_d H i c d f) ∧
      (∀ i j f, It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, It_weak_round_entry_d H i c d f) ∧
      It_tag_d D Q A p R ∧ Di_system_d D L A p T R ∧ Di_limit_d A p T R q C S ∧
      Di_classes_d A T q ∧ (∀ i, M.mem i D₀ ↔ M.mem i ω ∧ (k = i ∨ M.mem k i)) ∧
      Di_system_d D₀ L₀ A₀ p₀ T₀ R₀ ∧ Di_limit_d A₀ p₀ T₀ R₀ q₀ C S ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C ω ∧ M.mem w B ∧
      (∀ i, (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i e) ∧
        (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q₀ ∧ Rd_entry_d c i e)) ∧
      (∀ a b c d i j, Rd_entry_d c i e → Rd_entry_d d j e →
        (Rd_entry_d a c q → Rd_entry_d b d q →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p T R a b)) ∧
        (Rd_entry_d a c q₀ → Rd_entry_d b d q₀ →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p₀ T₀ R₀ a b))) ∧
      (Wf_rel_d C S ↔ M.mem w U) := by
  obtain ⟨F, fn, codes, natural, unique, total⟩ := it_weak_rooted_decode_l Z reals rooted
  obtain ⟨D, Q, G, L, A, p, T, R, q, C, S, D₀, L₀, A₀, p₀, T₀, R₀, q₀, e, w, certified⟩ :=
    it_weak_coded_history_real_payoff_l Z space pairing hz ho different play hk later fn natural unique total payoff
  exact ⟨F, D, Q, G, L, A, p, T, R, q, C, S, D₀, L₀, A₀, p₀, T₀, R₀, q₀, e, w, fn, codes, certified⟩

end YesMetaZFC.SetTheory.LargeCardinal
