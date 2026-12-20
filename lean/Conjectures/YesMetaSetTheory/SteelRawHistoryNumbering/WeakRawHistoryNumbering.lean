import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundHistory
import Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering.WeakRoundRootedCode

/-! # 由原走法的起点实码编号稳定局史 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 内部自然数 i 和 t 分别给出原实数的轮次和该轮起点实码中的位置。 -/
set_predicate It_weak_raw_history_value_d / it_weak_raw_history_value_m (ω J z o A i t x) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪∃ v r w c d f X, rd_entry0_sat_l(i,v,A) ∧ It_weak_raw_request_d(ω,J,z,v,r) ∧
    It_weak_pred_read_move_d(z,o,r,w,c,d,f) ∧ Rc_read_d(ω,w,X) ∧
    Rc_numbered_member_d(ω,w,X,t,x)⟫

variable (Z : M.Models ZF)

/-- 用原稳定局史及其精确的根实码读法构造内部编号图。两张轮次表为
    直极限给出模型及相邻映射，解码在实际模型的整个载体上覆盖。 -/
theorem it_weak_raw_history_numbering_l {ω J n z o A H E : M.Domain}
    (play : It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H) (reals : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (codes : ∀ i w, Rd_entry_d i w E ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
      ∃ v r c d f, Rd_entry_d i v A ∧ It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧
        It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f)
    (rooted : ∀ i c d f X S, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S →
      ∃ w, Rd_entry_d i w E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X) :
    ∃ D Q G F, (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) D Q ∧
      (∀ i c, Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, It_weak_round_entry_d H i c d f) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      (∀ i j f, It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, It_weak_round_entry_d H i c d f) ∧
      It_round_decoding_d (kp_pair_l (ZF.modelsKP Z)) ω D Q F ∧
      ∀ i t x, It_round_decoded_d F i t x ↔
        M.mem i D ∧ It_weak_raw_history_value_d (ZF.modelsKP Z) ω J z o A i t x := by
  obtain ⟨D, Q, G, rounds, qFn, qDom, qRead, models, gFn, gRead, _, _⟩ :=
    it_weak_stable_history_tables_l Z play
  obtain ⟨F, fn, entries, natural, unique, total⟩ := it_weak_rooted_decode_l Z reals rooted
  obtain ⟨_, family⟩ := it_model_family_l (ZF.modelsKP Z) qFn qDom
  have decode : It_round_decoding_d (kp_pair_l (ZF.modelsKP Z)) ω D Q F := by
    refine ⟨fn, natural, ?_, unique⟩
    intro i x hi hx
    obtain ⟨c, ic⟩ := (qDom i).mp hi
    obtain ⟨d, f, row⟩ := ((qRead i c).mp ic).2
    obtain ⟨X, S, model, _⟩ := models i c ic
    obtain ⟨iω, later⟩ := (rounds i).mp hi
    exact total i c d f X S x iω later row model ((ep_at_read_l family ic model.1).mp hx)
  refine ⟨D, Q, G, F, rounds, qFn, qDom, qRead, gFn, gRead, decode, ?_⟩
  intro i t x
  constructor
  · intro edge
    obtain ⟨iω, later, c, d, f, X, S, w, row, model, iw, number⟩ := (entries i t x).mp edge
    obtain ⟨w', iw', root⟩ := rooted i c d f X S iω later row model
    have eq := reals.2 i w w' iw iw'
    subst w'
    obtain ⟨_, _, v, r, a, b, g, iv, raw, move⟩ := (codes i w).mp iw
    exact ⟨(rounds i).mpr ⟨iω, later⟩, v, r, w, a, b, g, X, iv, raw, move, root, number⟩
  · rintro ⟨hi, v, r, w, c, d, f, X, iv, raw, move, root, number⟩
    obtain ⟨iω, later⟩ := (rounds i).mp hi
    have iw := (codes i w).mpr ⟨iω, later, v, r, c, d, f, iv, raw, move⟩
    obtain ⟨a, ia⟩ := (qDom i).mp hi
    obtain ⟨b, g, row⟩ := ((qRead i a).mp ia).2
    obtain ⟨Y, S, model, _⟩ := models i a ia
    obtain ⟨w', iw', root'⟩ := rooted i a b g Y S iω later row model
    have eq := reals.2 i w w' iw iw'
    subst w'
    have carrier := root.unique_l Z root'
    subst Y
    exact (entries i t x).mpr ⟨iω, later, a, b, g, X, S, w, row, model, iw, number⟩

/-- 两份原局史的实数行在前缀内逐项相同，则同一稳定轮次的原编号逐点相同。
    因此截取到前缀后，数字读回与整局解码交换。 -/
theorem it_weak_raw_history_numbering_prefix_l {ω J n z o k A A' D D' F F' : M.Domain}
    (indices : ∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (indices' : ∀ i, M.mem i D' ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (original : ∀ i v, M.mem i k → (Rd_entry_d i v A ↔ Rd_entry_d i v A'))
    (left : ∀ i t x, It_round_decoded_d F i t x ↔
      M.mem i D ∧ It_weak_raw_history_value_d (ZF.modelsKP Z) ω J z o A i t x)
    (right : ∀ i t x, It_round_decoded_d F' i t x ↔
      M.mem i D' ∧ It_weak_raw_history_value_d (ZF.modelsKP Z) ω J z o A' i t x) :
    ∀ i t x, M.mem i k → (It_round_decoded_d F i t x ↔ It_round_decoded_d F' i t x) := by
  intro i t x hi
  refine (left i t x).trans ((and_congr ((indices i).trans (indices' i).symm) ?_).trans
    (right i t x).symm)
  constructor
  · rintro ⟨v, r, w, c, d, f, X, iv, raw, move, root, number⟩
    exact ⟨v, r, w, c, d, f, X, (original i v hi).mp iv, raw, move, root, number⟩
  · rintro ⟨v, r, w, c, d, f, X, iv, raw, move, root, number⟩
    exact ⟨v, r, w, c, d, f, X, (original i v hi).mpr iv, raw, move, root, number⟩

/-- 对原局史与数字图分别作实际截取。数字前缀中的每一项都可从同一
    原局史前缀读回。 -/
theorem it_weak_raw_history_numbering_cut_l {ω J z o k A D F : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (decoded : ∀ i t x, It_round_decoded_d F i t x ↔
      M.mem i D ∧ It_weak_raw_history_value_d (ZF.modelsKP Z) ω J z o A i t x) :
    ∃ P F₀, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) P A k ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F₀ ∧
      ∀ i t x, It_round_decoded_d F₀ i t x ↔
        M.mem i k ∧ M.mem i D ∧ It_weak_raw_history_value_d (ZF.modelsKP Z) ω J z o P i t x := by
  obtainₛ P, historyCut := ⟪A ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U, keys := ⟪k × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ F₀, cut := ⟪F ↾ U⟫ using (kp_pair_l (ZF.modelsKP Z))
  have small : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F₀ :=
    ⟨cut.1, fun a x y ax ay => fn.2 a x y ((cut.2 a x).mp ax).2 ((cut.2 a y).mp ay).2⟩
  refine ⟨P, F₀, historyCut, small, ?_⟩
  intro i t x
  constructor
  · rintro ⟨a, tag, ax⟩
    obtain ⟨ha, value⟩ := (cut.2 a x).mp ax
    obtain ⟨j, hj, s, _, tag'⟩ := (keys a).mp ha
    obtain ⟨eqRound, eqCoordinate⟩ := kpair_injective_l M tag' tag
    subst j s
    obtain ⟨hi, v, r, w, c, d, f, X, iv, raw, move, root, number⟩ :=
      (decoded i t x).mp ⟨a, tag, value⟩
    exact ⟨hj, hi, v, r, w, c, d, f, X, (historyCut.2 i v).mpr ⟨hj, iv⟩, raw, move, root, number⟩
  · rintro ⟨hk, hi, v, r, w, c, d, f, X, iv, raw, move, root, number⟩
    obtain ⟨a, tag, ax⟩ := (decoded i t x).mpr
      ⟨hi, v, r, w, c, d, f, X, ((historyCut.2 i v).mp iv).2, raw, move, root, number⟩
    exact ⟨a, tag, (cut.2 a x).mpr ⟨(keys a).mpr ⟨i, hk, t, number.1, tag⟩, ax⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
