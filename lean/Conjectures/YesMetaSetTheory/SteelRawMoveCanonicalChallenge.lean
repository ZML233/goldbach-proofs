import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakChallengeTransport
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakChallengeEncoding
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakMoveChallengeFailure
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawLengthNumbering
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawStageNumbering
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawMoveChallenge

theorem Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω B J z v r w₀ d₀ e₀ b α T Q G : M.Domain}
    (space : YesMetaZFC.SetTheory.Descriptive.Baire_d I ω B) (empty : ∀ x, ¬ M.mem x z) (pairing : YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J)
    (raw : YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d I ω J z v r)
    (input : YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_round_input_d r w₀ d₀ e₀ b α T Q G) (oα : M.IsOrdinal α)
    (stages : ∀ i, M.mem i α → ∃ d X S, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q ∧ YesMetaZFC.SetTheory.Internal.Smdl_d I d X S),
      ∃ H D L e w, YesMetaZFC.SetTheory.LargeCardinal.It_weak_numbered_round_d I ω z H D L ∧ M.IsSetBijectionFromTo I e D α ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω w ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_relation_d I ω J w z D L ∧
      (∀ i X R, YesMetaZFC.SetTheory.LargeCardinal.It_weak_check_stage_d L z i →
        (YesMetaZFC.SetTheory.LargeCardinal.It_weak_relation_row_d H i X R ↔ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_relation_d I ω J w i X R)) ∧
      (∀ c, YesMetaZFC.SetTheory.LargeCardinal.It_weak_check_stage_d L z c ↔ c = z ∨
        ∃ a i j, M.SuccessorOf c a ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a i e ∧ M.mem j α ∧ M.mem i j) ∧
      (∀ a i k X R, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a i e → M.SuccessorOf k a → YesMetaZFC.SetTheory.LargeCardinal.It_weak_relation_row_d H k X R →
        ∃ d Y S E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q ∧ YesMetaZFC.SetTheory.Internal.Smdl_d I d Y S ∧ YesMetaZFC.SetTheory.Internal.Di_mem_d Y S E ∧
          (YesMetaZFC.SetTheory.Wf_rel_d X R ↔ YesMetaZFC.SetTheory.Wf_rel_d Y E)) ∧
      (∀ c f, YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_reply_d I ω J z w c f ↔ YesMetaZFC.SetTheory.LargeCardinal.It_weak_canonical_challenge_d ω z H L c f) ∧
      (YesMetaZFC.SetTheory.LargeCardinal.It_weak_rows_wf_d ω z H L ↔ (∀ j, M.mem j α → ∀ i, M.mem i j → ∀ d X S E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q →
          YesMetaZFC.SetTheory.Internal.Smdl_d I d X S → YesMetaZFC.SetTheory.Internal.Di_mem_d X S E → YesMetaZFC.SetTheory.Wf_rel_d X E)) ∧
      ((∃ c f, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_challenge_d I ω J z w c f) ↔
        ¬ (∀ j, M.mem j α → ∀ i, M.mem i j → ∀ d X S E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q →
          YesMetaZFC.SetTheory.Internal.Smdl_d I d X S → YesMetaZFC.SetTheory.Internal.Di_mem_d X S E → YesMetaZFC.SetTheory.Wf_rel_d X E)) ∧
      ((¬ (∀ j, M.mem j α → ∀ i, M.mem i j → ∀ d X S E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q →
          YesMetaZFC.SetTheory.Internal.Smdl_d I d X S → YesMetaZFC.SetTheory.Internal.Di_mem_d X S E → YesMetaZFC.SetTheory.Wf_rel_d X E)) ↔
        ∃ c f, YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_reply_d I ω J z w c f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_canonical_challenge_d ω z H L c f ∧
          YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_challenge_d I ω J z w c f ∧
          ∀ d g, YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_reply_d I ω J z w d g ∨
            YesMetaZFC.SetTheory.LargeCardinal.It_weak_canonical_challenge_d ω z H L d g → d = c ∧ g = f) := by
  intro M Z I ω B J z v r w₀ d₀ e₀ b α T Q G space empty pairing raw input oα stages
  exact YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d.challenge_failure_l Z space empty pairing raw input oα stages
