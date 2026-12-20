import Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering
import Conjectures.YesMetaSetTheory.SteelLrealRootedHistoryPayoff.WeakPayoffNative
import Conjectures.YesMetaSetTheory.SteelLrealRootedHistoryPayoff.WeakRootedHistoryLRealPayoff

theorem Conjectures.YesMetaSetTheory.SteelLrealRootedHistoryPayoff :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω B S H E n k : M.Domain},
  let L := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let I₀ := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_zf_l Z))
  ∀ (seed : YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S)
    (play : YesMetaZFC.SetTheory.LargeCardinal.It_weak_stable_history_d I ω n H)
    (hk : M.mem k ω) (later : n = k ∨ M.mem n k)
    (reals : M.IsSetFunction I E)
    (rooted : ∀ i c d f X R, M.mem i ω → (n = i ∨ M.mem n i) →
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f →
      YesMetaZFC.SetTheory.Internal.Smdl_d I c X R →
      ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b E ∧
        YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω b X),
    ∃ (w b V J z o U r : L.Domain)
      (F D Q G J₀ A p T R q C S₀ D₁ J₁ A₁ p₁ T₁ R₁ q₁ e : M.Domain),
      w.val = ω ∧ b.val = B ∧ YesMetaZFC.SetTheory.Descriptive.Baire_d I₀ w b ∧
      YesMetaZFC.SetTheory.Fseq_space_d I₀ w w V ∧
      YesMetaZFC.SetTheory.Descriptive.Npair_d I₀ w J ∧
      YesMetaZFC.SetTheory.Descriptive.Coan_d I₀ w V b J U ∧ L.mem r b ∧ M.IsSetFunction I F ∧
      (∀ i t x, YesMetaZFC.SetTheory.LargeCardinal.It_round_decoded_d F i t x ↔
        M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_weak_rooted_value_d I ω H E i t x) ∧
      (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      (∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ↔ M.mem i D ∧
        ∃ d f, YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f) ∧
      (∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ↔
        M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_tag_d D Q A p R ∧
      YesMetaZFC.SetTheory.Internal.Di_system_d D J₀ A p T R ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p T R q C S₀ ∧
      YesMetaZFC.SetTheory.Internal.Di_classes_d A T q ∧
      (∀ i, M.mem i D₁ ↔ M.mem i ω ∧ (k = i ∨ M.mem k i)) ∧
      YesMetaZFC.SetTheory.Internal.Di_system_d D₁ J₁ A₁ p₁ T₁ R₁ ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A₁ p₁ T₁ R₁ q₁ C S₀ ∧
      M.IsSetInjectionFromTo I e C ω ∧
      (∀ i, (YesMetaZFC.SetTheory.LargeCardinal.Wlp_field_d I ω J.val z.val o.val r.val i ↔
        ∃ a c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e) ∧
        (YesMetaZFC.SetTheory.LargeCardinal.Wlp_field_d I ω J.val z.val o.val r.val i ↔
          ∃ a c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q₁ ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e)) ∧
      (∀ a a' c c' i j,
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c' j e →
        (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a' c' q →
          (YesMetaZFC.SetTheory.LargeCardinal.Wlp_edge_d I ω J.val o.val r.val i j ↔
            YesMetaZFC.SetTheory.Internal.Di_rel_d p T R a a')) ∧
        (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q₁ →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a' c' q₁ →
          (YesMetaZFC.SetTheory.LargeCardinal.Wlp_edge_d I ω J.val o.val r.val i j ↔
            YesMetaZFC.SetTheory.Internal.Di_rel_d p₁ T₁ R₁ a a'))) ∧
      (YesMetaZFC.SetTheory.Wf_rel_d C S₀ ↔ L.mem r U) := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.lr_weak_rooted_history_payoff_l
