import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallenge
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundInput
import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthSyntax
import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthFailure
import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthReadback

theorem Conjectures.YesMetaSetTheory.SteelRawLengthReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω J z v w l t q g a X A R c e b : M.Domain},
  M.IsOmega ω →
  (∀ (x : M.Domain), ¬M.mem x z) →
  YesMetaZFC.SetTheory.Descriptive.Npair_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω J →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_round_rows_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) J v w l t q g a →
  (∃ c l A R,
  YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧
  YesMetaZFC.SetTheory.Descriptive.Row_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) J c v l ∧
  YesMetaZFC.SetTheory.Descriptive.Bc_binary_d ω l ∧
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_relation_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω J v c A R ∧
  M.mem z A ∧
  YesMetaZFC.SetTheory.Wc_ext_d A R ∧
  (∀ (b : M.Domain),
  M.mem b A →
  ∀ (a : M.Domain),
  M.mem a A →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b z R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a z R) ∧
  (∀ (a : M.Domain),
  M.mem a A →
  ∀ (b : M.Domain),
  M.mem b A →
  ∀ (c : M.Domain),
  M.mem c A →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a z R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b z R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c z R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b c R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c R) ∧
  ∀ (a : M.Domain),
  M.mem a A →
  ∀ (b : M.Domain),
  M.mem b A →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a z R →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b z R →
  a = b ∨
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b R ∨
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b a R) →
  (¬∃ f,
  YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω f ∧
  ∃ c,
  YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_challenge_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω J c v c
  f) →
  YesMetaZFC.SetTheory.Descriptive.Rc_read_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω w X →
  YesMetaZFC.SetTheory.Internal.Spred_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X A R →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_answer_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω J a e b →
  (∀ (α : M.Domain),
  YesMetaZFC.SetTheory.Descriptive.Rc_read_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω l α →
  M.IsOrdinal α →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_stage_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω J l α
  q z c ∧
  ∀ (i : M.Domain),
  M.mem i α →
  ∃ d,
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_stage_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω
  J l α q i d) →
  (∀ (α : M.Domain),
  YesMetaZFC.SetTheory.Descriptive.Rc_read_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω l α →
  M.IsOrdinal α →
  ∀ (i j s : M.Domain),
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_tree_edge_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω l
  α t i j →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_edge_row_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω
  J l α g i j s →
  ∃ f,
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_edge_map_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  ω J l α g i j f) →
  ∃ α r T Q G k S P D L f,
  YesMetaZFC.SetTheory.Descriptive.Rc_read_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω l α ∧
  M.IsOrdinal α ∧
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω J z
  v r ∧
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_round_input_d r w c e b α T Q G ∧
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_tables_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω
  J l α t q g T Q G ∧
  YesMetaZFC.SetTheory.Structure.IsDomainOf
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  α Q ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z c Q ∧
  YesMetaZFC.SetTheory.Internal.Num_d 1 k ∧
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_relation_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  ω J v k S P ∧
  M.MemberSubset D ω ∧
  YesMetaZFC.SetTheory.Structure.IsSetRelationOn
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  L D ∧
  YesMetaZFC.SetTheory.Structure.IsSetBijectionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  f D α ∧
  (∀ (i : M.Domain),
  M.mem i D ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i z P) ∧
  (∀ (i j : M.Domain),
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L ↔
  M.mem i D ∧
  M.mem j D ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j P) ∧
  (∀ (i x : M.Domain),
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x f ↔
    YesMetaZFC.SetTheory.Descriptive.Rc_numbered_member_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω l α i x) ∧
  ∀ (i j x y : M.Domain),
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x f →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j y f →
    (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y T ↔
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_tree_bit_d
        (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω t i j) := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_round_rows_d.request_of_length_check_l
