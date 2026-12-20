import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthReadback
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveTreeOrder
import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveArrows

/-! # 将数字树序与载荷检查接入实际拟树请求 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从尚未坍塌的原树长行及原树序、箭头行收集数字检查所需的实际关系。
    树序位的原槽和值同时给出，供有限错误见证和随后的请求构造共同使用。 -/
theorem It_weak_raw_round_rows_d.digit_failures_l {ω J z o v w l t q g a : M.Domain}
    (hω : M.IsOmega ω) (zero : Num_d 0 z) (one : Num_d 1 o) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (real : Fn0_d ω ω v) (rows : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a) :
    ∃ A R D L, It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v o A R ∧
      M.MemberSubset D ω ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) L D ∧
      (∀ i, M.mem i D ↔ Rd_entry_d i z R) ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ Rd_entry_d i j R) ∧
      (∀ i j, M.mem i D → M.mem j D →
        ∃ k h, M.mem k ω ∧ M.mem h ω ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i j k ∧ Rd_entry_d k h t ∧
          (It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t i j ↔ M.SuccessorOf h k)) ∧
      ((It_weak_raw_tree_core_bad_d (kp_pair_l (ZF.modelsKP Z)) ω D L t ∨ It_weak_raw_arrow_tag_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z o D t g) ↔
        ¬ (It_weak_raw_tree_core_d (kp_pair_l (ZF.modelsKP Z)) ω D L t ∧ It_weak_raw_arrow_tags_d (kp_pair_l (ZF.modelsKP Z)) ω J z o D t g)) := by
  obtain ⟨k, A, R, index, _, _, raw, _, _⟩ := rows.length_outcome_l Z hω zero pairing
  have sameIndex := num_unique_l Z.1 index one
  subst k
  obtain ⟨D, L, numbered, rel, domain, strict⟩ := it_weak_raw_stage_order_exists_l Z (z := z) raw
  obtain ⟨i, two, treeRow⟩ := rows.2.2.1
  obtain ⟨t', tFn, other⟩ := row_exists_l (kp_pair_l (ZF.modelsKP Z)) Z pairing (num_mem_l Z.1 (k := 2) hω two) (fn0_function_l (ZF.modelsKP Z) real)
  have eq := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 other treeRow
  subst t'
  refine ⟨A, R, D, L, raw, numbered, rel, domain, strict,
    fun i j hi hj => it_weak_raw_tree_slot_l Z hω (fn0_of_function_l (ZF.modelsKP Z) tFn) (numbered i hi) (numbered j hj), ?_⟩
  have core := it_weak_raw_tree_core_bad_iff_l (kp_pair_l (ZF.modelsKP Z)) (ω := ω) (D := D) (L := L) (t := t)
  have tag := it_weak_raw_arrow_tag_bad_iff_l (kp_pair_l (ZF.modelsKP Z)) (ω := ω) (J := J) (z := z) (o := o) (D := D) (t := t) (g := g)
  constructor
  · intro bad good
    exact bad.elim (fun h => core.mp h good.1) (fun h => tag.mp h good.2)
  · intro failed
    classical
    by_cases validCore : It_weak_raw_tree_core_d (kp_pair_l (ZF.modelsKP Z)) ω D L t
    · exact Or.inr (tag.mpr (fun validTags => failed ⟨validCore, validTags⟩))
    · exact Or.inl (core.mpr validCore)

private theorem weak_raw_collapse_edge_l {A R U F a b x y : M.Domain}
    (iso : Wc_iso_d A R U F) (ax : Rd_entry_d a x F) (byf : Rd_entry_d b y F) :
    Rd_entry_d a b R ↔ M.mem x y :=
  iso.member a (iso.function.bound_l ax).1 b (iso.function.bound_l byf).1
    x (iso.function.bound_l ax).2 y (iso.function.bound_l byf).2 ax byf

private theorem weak_raw_length_coordinate_l {ω l z α A R : M.Domain}
    (empty : ∀ x, ¬ M.mem x z) (read : Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω l A R) (code : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) :
    ∃ U F, Wc_iso_d A R U F ∧ Rd_entry_d z α F ∧
      ∀ a x, Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a x ↔ Rd_entry_d a x F ∧ M.mem x α := by
  obtain ⟨binary, o, A', R', U, F, oω, empty', read', iso, root⟩ := code
  obtain ⟨sameA, sameR⟩ := read.unique_l Z read'
  subst A' R'
  have eq := Z.1.eq_of_same_members o z (fun a => iff_of_false (empty' a) (empty a))
  subst o
  obtain ⟨V, bounded, bits, field, rel, edges⟩ := read
  have diag a := (field a).trans (bits a a)
  have strict a b := (edges a b).trans (and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => bits a b)
  refine ⟨U, F, iso, root, fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, hx, _, B, S, W, G, _, _, ⟨_, diag', rel', strict', other⟩, _, ax⟩
    have domainEq := Z.1.eq_of_same_members A B (fun i => (diag i).trans (diag' i).symm)
    subst B
    have relationEq := rel.eq_of_pairMember_iff Z.1 rel' (fun i j => (strict i j).trans (strict' i j).symm)
    subst S
    have graphEq := iso.graph_unique_l Z other
    subst G
    exact ⟨ax, hx⟩
  · rintro ⟨ax, hx⟩
    have aω := (bounded.2 a a ((field a).mp (iso.function.bound_l ax).1)).1
    exact ⟨aω, hx, z, A, R, U, F, oω, empty, ⟨binary, diag, rel, strict, iso⟩, root, ax⟩

/-- 阶段读值使用树长原图中指向零号根的严格边。坏走法检查可以先分离
    这组编号，再用它逐行读取阶段与过渡图。 -/
theorem it_weak_raw_stage_coordinate_iff_l {ω l z α A R a : M.Domain}
    (empty : ∀ x, ¬ M.mem x z) (read : Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω l A R) (code : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) :
    (∃ x, Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a x) ↔ Rd_entry_d a z R := by
  obtain ⟨_, F, iso, root, coordinate⟩ := weak_raw_length_coordinate_l Z empty read code
  constructor
  · rintro ⟨x, ax⟩
    obtain ⟨af, hx⟩ := (coordinate a x).mp ax
    exact (weak_raw_collapse_edge_l iso af root).mpr hx
  · intro az
    obtain ⟨_, _, _, _, _, edge⟩ := read
    obtain ⟨x, _, af⟩ := iso.function.2.1 a ((edge a z).mp az).1
    exact ⟨x, (coordinate a x).mpr ⟨af, (weak_raw_collapse_edge_l iso af root).mp az⟩⟩

/-- 树长有效后，从原数字树序及逐行载荷检查构造同一实际拟树请求。
    可直接在结果上使用原阶段表、原箭头表与实际树序。根阶段等于当前起点是局面的输入条件。 -/
theorem It_weak_raw_round_rows_d.request_of_digit_checks_l
    {ω J z o v w l t q g a X U S c e b A R D L : M.Domain}
    (hω : M.IsOmega ω) (zero : Num_d 0 z) (one : Num_d 1 o) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (rows : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a)
    (lengthRow : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v o A R)
    (domain : ∀ i, M.mem i D ↔ Rd_entry_d i z R)
    (strict : ∀ i j, Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ Rd_entry_d i j R)
    (wellShaped : It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v)
    (safe : ¬ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f)
    (tree : It_weak_raw_tree_order_d (kp_pair_l (ZF.modelsKP Z)) ω D L t)
    (stages : ∀ i, M.mem i D → It_weak_raw_payload_checked_d (kp_pair_l (ZF.modelsKP Z)) ω J z q i)
    (arrows : It_weak_raw_arrow_payloads_d (kp_pair_l (ZF.modelsKP Z)) ω J z o D t g)
    (root : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X U S) (answer : It_weak_raw_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e b)
    (rootStage : ∀ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α → M.IsOrdinal α → It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q z c) :
    ∃ α r T Q G F, It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧
      It_weak_pred_round_input_d r w c e b α T Q G ∧ It_order_d α T ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Q ∧ Rd_entry_d z c Q ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) F D α ∧
      (∀ i n, Rd_entry_d i n F ↔ Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α i n) ∧
      (∀ i d, Rd_entry_d i d Q ↔ It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i d) ∧
      ∀ i j f, It_map_d G i j f ↔
        It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j ∧ It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f := by
  obtain ⟨k, B, P, index, _, read, raw, _, _⟩ := rows.length_outcome_l Z hω zero pairing
  have indexEq := num_unique_l Z.1 index one
  subst k
  obtain ⟨domainEq, relationEq⟩ := raw.unique_l Z lengthRow
  subst B P
  have inside {α : M.Domain} (length : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) (i n : M.Domain)
      (atStage : Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α i n) : M.mem i D :=
    (domain i).mpr ((it_weak_raw_stage_coordinate_iff_l Z zero read length).mp ⟨n, atStage⟩)
  have models (α : M.Domain) (length : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) (ord : M.IsOrdinal α) :
      It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q z c ∧
        ∀ j, M.mem j α → ∃ d, It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q j d := by
    refine ⟨rootStage α length ord, ?_⟩
    intro j hj
    obtain ⟨i, atStage⟩ := length.numbered_member_l Z hj
    exact it_weak_raw_stage_of_payload_l Z hω zero pairing atStage (stages i (inside length i j atStage))
  have maps (α : M.Domain) (length : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) (_ : M.IsOrdinal α) :
      ∀ i j s, It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j → It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s →
        ∃ f, It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f :=
    fun _ _ _ edge row => it_weak_raw_edge_of_payload_l Z hω zero one pairing (inside length) arrows edge row
  obtain ⟨α, r, T, Q, G, k, A', R', D', _, F, length, ord, request, input, tables,
    modelDomain, first, index', raw', _, _, enum, carrier, _, coordinate, treeRead⟩ :=
    rows.request_of_length_check_l Z hω zero pairing wellShaped safe root source answer models maps
  have indexEq := num_unique_l Z.1 index' one
  subst k
  obtain ⟨domainEq, relationEq⟩ := raw'.unique_l Z lengthRow
  subst A' R'
  have stagesEq := Z.1.eq_of_same_members D D' (fun i => (domain i).trans (carrier i).symm)
  subst D'
  obtain ⟨_, _, iso, _, position⟩ := weak_raw_length_coordinate_l Z zero read length
  have ordRead (i j x y : M.Domain) (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y F) :
      Rd_entry_d i j L ↔ M.mem x y := by
    have edgeAt := weak_raw_collapse_edge_l iso ((position i x).mp ((coordinate i x).mp ix)).1
      ((position j y).mp ((coordinate j y).mp jy)).1
    exact (strict i j).trans ⟨fun h => edgeAt.mp h.2.2, fun xy =>
      ⟨enum.1.1.input_mem_of_pairMember ix, enum.1.1.input_mem_of_pairMember jy, edgeAt.mpr xy⟩⟩
  have treeRelation : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) T α := ⟨tables.1, fun i j ij => by
    obtain ⟨_, _, ai, bj, _⟩ := (tables.2.1 i j).mp ij
    exact ⟨ai.2.1, bj.2.1⟩⟩
  have order := (it_weak_raw_tree_order_iff_l Z ord enum treeRelation ordRead treeRead).mp tree
  exact ⟨α, r, T, Q, G, F, request, input, order, modelDomain, first, enum, coordinate,
    tables.2.2.2.1, fun _ _ _ => tables.map_iff_l Z⟩

end YesMetaZFC.SetTheory.LargeCardinal
