import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakRoundHistory
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakRoundLimit
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakRoundNumbering
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakStableRoundPayoff

/-! # 编有统一自然数编号的弱迭代局史

同一个局史解码图给每轮的起点模型编号。编号经轮次标记后单射到自然数，
从而在对象 ZF 中构造稳定尾段直极限的实数收益，并保留原相邻映射的来源。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从同一内部解码表取得稳定尾段的可数性。原尾段与更晚尾段共用良基性收益码。 -/
theorem it_weak_coded_history_real_payoff_l {ω B J z o H U n k F : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (play : It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H) (hk : M.mem k ω) (later : n = k ∨ M.mem n k)
    (decodeFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (decodeNat : ∀ i t x, It_round_decoded_d F i t x → M.mem t ω)
    (decodeUnique : ∀ i t s x, It_round_decoded_d F i t x → It_round_decoded_d F i s x → t = s)
    (decodeTotal : ∀ i c d f X S x, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S → M.mem x X →
      ∃ t, It_round_decoded_d F i t x)
    (payoff : ∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) :
    ∃ D Q G L A p T R q C S D₀ L₀ A₀ p₀ T₀ R₀ q₀ e w,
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
  obtain ⟨D, Q, G, rounds, qFn, qDom, qRead, stages, gFn, gRead, maps, embeds⟩ :=
    it_weak_stable_history_tables_l Z play
  have models (i c : M.Domain) (ic : Rd_entry_d i c Q) : ∃ X S, Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S := by
    obtain ⟨X, S, model, _⟩ := stages i c ic
    exact ⟨X, S, model⟩
  obtain ⟨_, family⟩ := it_model_family_l (ZF.modelsKP Z) qFn qDom
  have decoding : It_round_decoding_d (kp_pair_l (ZF.modelsKP Z)) ω D Q F := by
    refine ⟨decodeFn, decodeNat, ?_, decodeUnique⟩
    intro i x hi hx
    obtain ⟨c, ic⟩ := (qDom i).mp hi
    obtain ⟨d, f, row⟩ := ((qRead i c).mp ic).2
    obtain ⟨X, S, model⟩ := models i c ic
    obtain ⟨iω, tail⟩ := (rounds i).mp hi
    exact decodeTotal i c d f X S x iω tail row model ((ep_at_read_l family ic model.1).mp hx)
  obtain ⟨L, A, p, T, R, q, C, S, tags, system, order, limit, classes, _⟩ :=
    it_weak_round_limit_l Z space.1 rounds qFn qDom models gFn maps embeds
  obtain ⟨e₀, inject₀, _⟩ :=
    it_round_tag_numbering_l Z pairing (fun i hi => ((rounds i).mp hi).1) tags decoding
  obtain ⟨D₀, L₀, A₀, p₀, T₀, R₀, q₀, e, w, cutoff, restricted, restrictedLimit, inject, real,
    field, edges, wins⟩ :=
    di_stable_round_real_payoff_l Z space pairing hz ho different system limit rounds order
      ((rounds k).mpr ⟨hk, later⟩) ⟨e₀, inject₀⟩ payoff
  exact ⟨D, Q, G, L, A, p, T, R, q, C, S, D₀, L₀, A₀, p₀, T₀, R₀, q₀, e, w, rounds, qRead, gRead,
    tags, system, limit, classes, cutoff, restricted, restrictedLimit, inject, real, field, edges, wins⟩

end YesMetaZFC.SetTheory.LargeCardinal
