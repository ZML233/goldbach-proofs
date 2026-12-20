import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthReadback
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveTreeSyntax
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveTreeOrder
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMovePayload
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveArrows
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveLegality

theorem Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω J z o v w l t q g a X U S c e b A R D L : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := @YesMetaZFC.SetTheory.InnerModel.Rd_entry_d M
  let bit := YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_tree_bit_d I ω t
  let raw := YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_relation_d I ω J
  let hasSucc := fun (x y : M.Domain) =>
    ∀ u, M.mem u D → (entry u y L ↔ entry u x L ∨ u = x)
  let isLimit := fun (y : M.Domain) =>
    (∃ x, M.mem x D ∧ entry x y L) ∧
      ∀ x, M.mem x D → entry x y L → ∃ u, M.mem u D ∧ entry x u L ∧ entry u y L
  let treeCore :=
    (∀ x, M.mem x D → bit x x) ∧
    (∀ x y, M.mem x D → M.mem y D → bit x y → x = y ∨ entry x y L) ∧
    (∀ x y u, M.mem x D → M.mem y D → M.mem u D → bit x y → bit y u → bit x u) ∧
    (∀ x y u, M.mem x D → M.mem y D → M.mem u D → bit x u → bit y u →
      bit x y ∨ bit y x)
  let tree :=
    treeCore ∧
      (∀ x y, M.mem x D → M.mem y D → hasSucc x y →
        ∃ s, M.mem s D ∧ entry s y L ∧ ∀ u, M.mem u D → (bit u y ↔ u = y ∨ bit u s)) ∧
      ∀ y, M.mem y D → isLimit y → ∀ x, M.mem x D → entry x y L →
        ∃ s, M.mem s D ∧ entry s y L ∧ bit s y ∧ (x = s ∨ entry x s L)
  let payload := fun (r k : M.Domain) =>
    (∃ p C H, YesMetaZFC.SetTheory.Descriptive.Row_d I J k r p ∧ YesMetaZFC.SetTheory.Descriptive.Bc_binary_d ω p ∧
      raw r k C H ∧ M.mem z C ∧ YesMetaZFC.SetTheory.Wc_ext_d C H) ∧
      ¬ ∃ f, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_challenge_d I ω J k r k f
  let arrowMark := fun (x y : M.Domain) =>
    ∃ k, M.mem k ω ∧ ∃ p, M.mem p ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J x y k ∧
      YesMetaZFC.SetTheory.Descriptive.Np_d I J k z p ∧ entry p o g
  let arrows :=
    ∀ x y, M.mem x D → M.mem y D → bit x y → arrowMark x y →
      ∃ k, M.mem k ω ∧ ∃ s, YesMetaZFC.SetTheory.Descriptive.Np_d I J x y k ∧ YesMetaZFC.SetTheory.Descriptive.Row_d I J k g s ∧ payload s o
  M.IsOmega ω → YesMetaZFC.SetTheory.Internal.Num_d 0 z → YesMetaZFC.SetTheory.Internal.Num_d 1 o →
  YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_round_rows_d I J v w l t q g a →
  raw v o A R → (∀ i, M.mem i D ↔ entry i z R) →
  (∀ i j, entry i j L ↔ M.mem i D ∧ M.mem j D ∧ entry i j R) →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_length_syntax_d I ω J z v →
  (¬ ∃ f, YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_length_challenge_d I ω J v f) →
  tree → (∀ i, M.mem i D → payload q i) → arrows →
  YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω w X → YesMetaZFC.SetTheory.Internal.Spred_d I c X U S →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_answer_d I ω J a e b →
  (∀ α, YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω l α → M.IsOrdinal α →
    YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_stage_d I ω J l α q z c) →
  ∃ α r T Q G F, YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d I ω J z v r ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_round_input_d r w c e b α T Q G ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_order_d α T ∧
    M.IsDomainOf I α Q ∧ entry z c Q ∧ M.IsSetBijectionFromTo I F D α ∧
    (∀ i n, entry i n F ↔ YesMetaZFC.SetTheory.Descriptive.Rc_numbered_member_d I ω l α i n) ∧
    (∀ i d, entry i d Q ↔ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_stage_d I ω J l α q i d) ∧
    ∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ↔
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_tree_edge_d I ω l α t i j ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_edge_map_d I ω J l α g i j f := by
  intro M Z ω J z o v w l t q g a X U S c e b A R D L I entry bit raw hasSucc isLimit treeCore tree payload arrowMark arrows
  intro hw zero one pair rows lengthRow domain strict lengthShape safe treeOk stages arrowOk root source answer rootStage
  have treeChecked : YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_tree_order_d I ω D L t := by
    obtain ⟨⟨refl, forward, transitive, chain⟩, successor, limit⟩ := treeOk
    exact ⟨⟨refl,
      fun x hx y hy xy => forward x y hx hy xy,
      fun x hx y hy u hu xy yu => transitive x y u hx hy hu xy yu,
      fun x hx y hy u hu xu yu => chain x y u hx hy hu xu yu⟩,
      fun x hx y hy step => successor x y hx hy step, limit⟩
  have arrowsChecked : YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_arrow_payloads_d I ω J z o D t g :=
    fun x hx y hy edge mark => arrowOk x y hx hy edge mark
  exact YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_round_rows_d.request_of_digit_checks_l Z hw zero one pair rows
    lengthRow domain strict lengthShape safe treeChecked stages arrowsChecked root source answer rootStage
