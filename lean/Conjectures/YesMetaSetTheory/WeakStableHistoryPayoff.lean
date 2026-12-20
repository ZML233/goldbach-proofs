import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakCodedHistoryPayoff

theorem Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω B S₀ Words : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let row := fun (H i c d f : M.Domain) =>
      ∃ s, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s H ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_triple_d s c d f
    let decoded := fun (F i t x : M.Domain) =>
      ∃ a, YesMetaZFC.SetTheory.KPair_d M a i t ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x F
    YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S₀ →
    YesMetaZFC.SetTheory.Fseq_space_d I ω ω Words →
    M.CardinalLessOrEqual I Words ω →
    ∃ J z o U, YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J ∧
      M.mem z ω ∧ M.mem o ω ∧ o ≠ z ∧
      YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z U ∧
      YesMetaZFC.SetTheory.Descriptive.Coan_d I ω Words B J U ∧
      ∀ {H n k F : M.Domain}, M.IsSetFunction I H → M.IsDomainOf I ω H →
        (∀ i s, M.mem i ω → (n = i ∨ M.mem n i) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s H →
          ∃ c d f, YesMetaZFC.SetTheory.InnerModel.Rd_triple_d s c d f ∧
            ∃ X R Y S, YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧
              YesMetaZFC.SetTheory.Internal.Smem_d I d Y S ∧ M.CardinalLessOrEqual I X ω ∧
              M.IsSetInjectionFromTo I f X Y ∧
              ∀ x y a b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a f →
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y b f → (M.mem x y ↔ M.mem a b)) →
        (∀ i j c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) → M.SuccessorOf j i →
          row H i c d f → row H j a b g → d = a) →
        M.mem k ω → (n = k ∨ M.mem n k) →
        M.IsSetFunction I F →
        (∀ i t x, decoded F i t x → M.mem t ω) →
        (∀ i t s x, decoded F i t x → decoded F i s x → t = s) →
        (∀ i c d f X S x, M.mem i ω → (n = i ∨ M.mem n i) →
          row H i c d f → YesMetaZFC.SetTheory.Internal.Smdl_d I c X S → M.mem x X →
          ∃ t, decoded F i t x) →
        ∃ D Q G L A p T R q C S D₀ L₀ A₀ p₀ T₀ R₀ q₀ e w,
          (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
          (∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ↔
            M.mem i D ∧ ∃ d f, row H i c d f) ∧
          (∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ↔
            M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧ ∃ c d, row H i c d f) ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_tag_d D Q A p R ∧
          YesMetaZFC.SetTheory.Internal.Di_system_d D L A p T R ∧
          YesMetaZFC.SetTheory.Internal.Di_limit_d A p T R q C S ∧
          YesMetaZFC.SetTheory.Internal.Di_classes_d A T q ∧
          (∀ i, M.mem i D₀ ↔ M.mem i ω ∧ (k = i ∨ M.mem k i)) ∧
          YesMetaZFC.SetTheory.Internal.Di_system_d D₀ L₀ A₀ p₀ T₀ R₀ ∧
          YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ R₀ q₀ C S ∧
          M.IsSetInjectionFromTo I e C ω ∧ M.mem w B ∧
          (∀ i, (YesMetaZFC.SetTheory.LargeCardinal.Wlp_field_d I ω J z o w i ↔
              ∃ a c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q ∧
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e) ∧
            (YesMetaZFC.SetTheory.LargeCardinal.Wlp_field_d I ω J z o w i ↔
              ∃ a c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q₀ ∧
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e)) ∧
          (∀ a b c d i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d j e →
            (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b d q →
              (YesMetaZFC.SetTheory.LargeCardinal.Wlp_edge_d I ω J o w i j ↔
                YesMetaZFC.SetTheory.Internal.Di_rel_d p T R a b)) ∧
            (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b d q₀ →
              (YesMetaZFC.SetTheory.LargeCardinal.Wlp_edge_d I ω J o w i j ↔
                YesMetaZFC.SetTheory.Internal.Di_rel_d p₀ T₀ R₀ a b))) ∧
          (YesMetaZFC.SetTheory.Wf_rel_d C S ↔ M.mem w U) := by
  intro M Z ω B S₀ Words I row decoded seed wordSpace wordCount
  obtain ⟨J, z, o, U, pairing, hz, ho, distinct, inner, payoff, _⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.lr_di_limit_real_payoff_l Z seed
  refine ⟨J, z, o, U, pairing, hz, ho, distinct, inner, ?_, ?_⟩
  · exact YesMetaZFC.SetTheory.LargeCardinal.wlp_payoff_coanalytic_l
      Z seed.1 wordSpace wordCount pairing hz ho payoff
  · intro H n k F historyFn historyDom certifies next hk later decodeFn decodeNat decodeUnique decodeTotal
    have play : YesMetaZFC.SetTheory.LargeCardinal.It_weak_stable_history_d I ω n H :=
      ⟨historyFn, historyDom, certifies, next⟩
    exact YesMetaZFC.SetTheory.LargeCardinal.it_weak_coded_history_real_payoff_l
      Z seed.1 pairing hz ho distinct play hk later decodeFn decodeNat decodeUnique decodeTotal payoff
