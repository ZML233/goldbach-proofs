import Conjectures.YesMetaSetTheory.SteelLrealRootedHistoryPayoff.WeakPayoffNative
import Conjectures.YesMetaSetTheory.SteelLrealRootedHistoryPayoff.WeakRootedHistoryPayoff

/-! # 实际 L(ℝ) 读取原弱迭代局史的稳定尾段 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Relative Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原局史的两个稳定尾段给出同一个商以及同一个 (InnerModel.Relative.lr_model_l Z)(ℝ) 实数。
    该实数在内模型的实际余解析收益中的归属，判定背景里的商关系良基性。 -/
theorem lr_weak_rooted_history_payoff_l {ω B S H E n k : M.Domain}
    (seed : Lr_seed_d Z ω B S)
    (play : It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H) (hk : M.mem k ω) (later : n = k ∨ M.mem n k)
    (reals : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (rooted : ∀ i c d f X R, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R →
      ∃ b, Rd_entry_d i b E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω b X) :
    ∃ (w b V J z o U r : ((InnerModel.Relative.lr_model_l Z)).Domain)
      (F D Q G J₀ A p T R q C S₀ D₁ J₁ A₁ p₁ T₁ R₁ q₁ e : M.Domain),
      w.val = ω ∧ b.val = B ∧ Baire_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w b ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w w V ∧
      Npair_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w J ∧ Coan_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w V b J U ∧ ((InnerModel.Relative.lr_model_l Z)).mem r b ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧
      (∀ i t x, It_round_decoded_d F i t x ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i t x) ∧
      (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      (∀ i c, Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, It_weak_round_entry_d H i c d f) ∧
      (∀ i j f, It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, It_weak_round_entry_d H i c d f) ∧
      It_tag_d D Q A p R ∧ Di_system_d D J₀ A p T R ∧ Di_limit_d A p T R q C S₀ ∧
      Di_classes_d A T q ∧ (∀ i, M.mem i D₁ ↔ M.mem i ω ∧ (k = i ∨ M.mem k i)) ∧
      Di_system_d D₁ J₁ A₁ p₁ T₁ R₁ ∧ Di_limit_d A₁ p₁ T₁ R₁ q₁ C S₀ ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C ω ∧
      (∀ i, (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J.val z.val o.val r.val i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i e) ∧
        (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J.val z.val o.val r.val i ↔ ∃ a c, Rd_entry_d a c q₁ ∧ Rd_entry_d c i e)) ∧
      (∀ a a' c c' i j, Rd_entry_d c i e → Rd_entry_d c' j e →
        (Rd_entry_d a c q → Rd_entry_d a' c' q →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J.val o.val r.val i j ↔ Di_rel_d p T R a a')) ∧
        (Rd_entry_d a c q₁ → Rd_entry_d a' c' q₁ →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J.val o.val r.val i j ↔ Di_rel_d p₁ T₁ R₁ a a'))) ∧
      (Wf_rel_d C S₀ ↔ ((InnerModel.Relative.lr_model_l Z)).mem r U) := by
  obtain ⟨w, b, V, J, z, o, U, ew, eb, space, finite, nativePair, coanalytic, pair, hz, ho, diff, payoff⟩ :=
    lr_wlp_native_coanalytic_l Z seed
  obtain ⟨F, D, Q, G, J₀, A, p, T, R, q, C, S₀, D₁, J₁, A₁, p₁, T₁, R₁, q₁, e, r₀,
    fn, codes, tail, stages, maps, tags, system, limit, classes, laterTail, laterSystem,
    laterLimit, number, real, field, edges, accepts⟩ :=
    it_weak_rooted_history_real_payoff_l Z seed.1 pair hz ho diff play hk later reals rooted payoff
  obtain ⟨r, rb, rfl⟩ := (Pmax.lr_inclusion_full_l Z b r₀).mp (eb.symm ▸ real)
  exact ⟨w, b, V, J, z, o, U, r, F, D, Q, G, J₀, A, p, T, R, q, C, S₀, D₁, J₁, A₁, p₁,
    T₁, R₁, q₁, e, ew, eb, space, finite, nativePair, coanalytic, rb, fn, codes, tail, stages, maps,
    tags, system, limit, classes, laterTail, laterSystem, laterLimit, number, field, edges, accepts⟩

end YesMetaZFC.SetTheory.LargeCardinal
