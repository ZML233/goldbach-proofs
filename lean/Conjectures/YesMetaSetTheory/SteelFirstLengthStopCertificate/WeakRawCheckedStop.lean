import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawLengthTagged

/-! # 在弱迭代原局史中计入树长错误 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate It_weak_checked_continue_at_d / it_weak_checked_continue_at_m (ω J z o A U i) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪It_weak_continue_at_d(ω,J,z,o,A,U,i) ∧
    ∃ v, rd_entry0_sat_l(i,v,A) ∧ It_weak_length_readable_d(ω,J,v)⟫

variable (K : M.Models KP) in
set_predicate It_weak_checked_first_stop_d / it_weak_checked_first_stop_m (ω J z o A U i) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪i ∈ ω ∧ ¬ It_weak_checked_continue_at_d(ω,J,z,o,A,U,i) ∧
    ∀ j ∈ i, It_weak_checked_continue_at_d(ω,J,z,o,A,U,j)⟫

variable (pair : kpair_convention_l.Interpretation M) in
/-- 零标签记 I 的树长语法违规，载荷保留原请求。树长质疑带原一号行和下降实数。
    实际树长可读时，阶段质疑仍读该轮已有的检查实码。 -/
set_predicate It_weak_stop_evidence_at_d / it_weak_stop_evidence_at_m
    (ω J z κ η A W U i e c f) in M using pair, (Extensional M) :=
  ⟪∃ v, rd_entry0_sat_l(i,v,A) ∧
    ((e = z ∧ num0_sat_l[1] (c) ∧ f = v ∧ ¬ It_weak_raw_length_syntax_d(ω,J,z,v)) ∨
      (∃ a, rd_entry0_sat_l(i,a,U) ∧
        ((e = η ∧ It_weak_raw_length_syntax_d(ω,J,z,v) ∧ num0_sat_l[1] (c) ∧
          It_weak_tagged_answer_d(ω,J,a,η,c,f) ∧ It_weak_raw_length_challenge_d(ω,J,v,f)) ∨
          (e = κ ∧ It_weak_length_readable_d(ω,J,v) ∧ ∃ w, rd_entry0_sat_l(i,w,W) ∧
            It_weak_tagged_answer_d(ω,J,a,κ,c,f) ∧ It_weak_raw_challenge_d(ω,J,z,w,c,f)))))⟫

/-- 首个终止轮有一项有效证据时 II 胜，处处继续时改用稳定尾段的收益。 -/
def It_weak_checked_wins_d (K : M.Models KP) (ω J z o κ η A W U : M.Domain) (infinite : Prop) : Prop :=
  (∃ i e c f, It_weak_checked_first_stop_d K ω J z o A U i ∧
    It_weak_stop_evidence_at_d (kp_pair_l K) ω J z κ η A W U i e c f) ∨
  ((∀ i, M.mem i ω → It_weak_checked_continue_at_d K ω J z o A U i) ∧ infinite)

variable (Z : M.Models ZF)

theorem It_weak_checked_first_stop_d.of_unreadable_l {ω J z o A U i v : M.Domain}
    (requests : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A) (hi : M.mem i ω) (iv : Rd_entry_d i v A)
    (bad : ¬ It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v)
    (before : ∀ j, M.mem j i → It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U j) :
    It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i := by
  refine ⟨hi, ?_, before⟩
  rintro ⟨_, v', iv', ready⟩
  exact bad (requests.2 i v' v iv' iv ▸ ready)

theorem it_weak_checked_first_stop_or_all_l {ω J z o A U : M.Domain}
    (hω : M.IsOmega ω) :
    (∃ i, It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i) ∨
      ∀ i, M.mem i ω → It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U i := by
  classical
  obtainₛ S, read := ⟪i ∈ ω | ¬ It_weak_checked_continue_at_d(ω,J,z,o,A,U,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  by_cases nonempty : ∃ i, M.mem i S
  · obtain ⟨i, iS, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    obtain ⟨iω, stop⟩ := (read i).mp iS
    refine Or.inl ⟨i, iω, stop, ?_⟩
    intro j ji
    exact Classical.byContradiction fun fails =>
      minimal j ((read j).mpr ⟨(hω.isOrdinal (ZF.modelsKP Z)).transitive i iω j ji, fails⟩) ji
  · exact Or.inr fun i iω => Classical.byContradiction fun stop =>
      nonempty ⟨i, (read i).mpr ⟨iω, stop⟩⟩

theorem It_weak_checked_first_stop_d.unique_l {ω J z o A U i j : M.Domain}
    (hω : M.IsOmega ω)
    (left : It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i)
    (right : It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U j) : i = j := by
  rcases (hω.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 left.1 right.1 with eq | ij | ji
  · exact eq
  · exact (left.2.1 (right.2.2 i ij)).elim
  · exact (right.2.1 (left.2.2 j ji)).elim

theorem It_weak_checked_first_stop_d.wins_iff_l
    {ω J z o κ η A W U i : M.Domain} {infinite : Prop}
    (hω : M.IsOmega ω) (stop : It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i) :
    It_weak_checked_wins_d (ZF.modelsKP Z) ω J z o κ η A W U infinite ↔
      ∃ e c f, It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i e c f := by
  constructor
  · rintro (⟨j, e, c, f, other, evidence⟩ | ⟨all, _⟩)
    · have same := other.unique_l Z hω stop
      subst j
      exact ⟨e, c, f, evidence⟩
    · exact (stop.2.1 (all i stop.1)).elim
  · rintro ⟨e, c, f, evidence⟩
    exact Or.inl ⟨i, e, c, f, stop, evidence⟩

/-- 在实际终止轮上只读这轮的原请求与应答。树长语法错误直接结束。
    语法完整而无实际序数读值时，只有原树长的有效下降应答可胜；
    已知树长可读时，接受该轮 R10 的阶段质疑判定。 -/
theorem It_weak_checked_first_stop_d.branch_iff_l
    {ω J z o κ η A W U i v a : M.Domain} {infinite : Prop}
    (hω : M.IsOmega ω) (requests : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A) (answers : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U)
    (iv : Rd_entry_d i v A) (ia : Rd_entry_d i a U)
    (stop : It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i) :
    It_weak_checked_wins_d (ZF.modelsKP Z) ω J z o κ η A W U infinite ↔
      ¬ It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∨
        (It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧ It_weak_tagged_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J η v a) ∨
        (It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v ∧ It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W U i) := by
  refine (stop.wins_iff_l Z hω).trans ⟨?_, ?_⟩
  · rintro ⟨e, c, f, v', iv', evidence⟩
    have same := requests.2 i v' v iv' iv
    subst v'
    rcases evidence with bad | ⟨a', ia', hit⟩
    · exact Or.inl bad.2.2.2
    · have same := answers.2 i a' a ia' ia
      subst a'
      rcases hit with ⟨_, shape, one, tag, desc⟩ | ⟨_, ready, w, iw, tag, desc⟩
      · exact Or.inr (Or.inl ⟨shape, c, f, one, tag, desc⟩)
      · exact Or.inr (Or.inr ⟨ready, w, a, iw, ia, c, f, tag, desc⟩)
  · rintro (bad | ⟨shape, c, f, one, tag, desc⟩ | ⟨ready, w, a', iw, ia', c, f, tag, desc⟩)
    · obtain ⟨c, one⟩ := num_exists_l (ZF.modelsKP Z) 1
      exact ⟨z, c, v, v, iv, Or.inl ⟨fun _ => Iff.rfl, one, fun _ => Iff.rfl, bad⟩⟩
    · exact ⟨η, c, f, v, iv, Or.inr ⟨a, ia, Or.inl ⟨fun _ => Iff.rfl, shape, one, tag, desc⟩⟩⟩
    · exact ⟨κ, c, f, v, iv, Or.inr ⟨a', ia', Or.inr ⟨fun _ => Iff.rfl, ready, w, iw, tag, desc⟩⟩⟩

/-- 每轮都有实际序数树长时，两份收益判据在同一局史上逐项一致。 -/
theorem it_weak_checked_wins_readable_iff_l
    {ω B J z o κ η A W U : M.Domain} {infinite : Prop}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (requests : Fn0_d ω B A)
    (readable : ∀ i v, M.mem i ω → Rd_entry_d i v A → It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v) :
    It_weak_checked_wins_d (ZF.modelsKP Z) ω J z o κ η A W U infinite ↔
      It_weak_tagged_wins_d (ZF.modelsKP Z) ω J z o κ A W U infinite := by
  have ordinary (i : M.Domain) (hi : M.mem i ω) :
      It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U i ↔ It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i := by
    refine ⟨And.left, fun go => ⟨go, ?_⟩⟩
    obtain ⟨v, _, iv⟩ := requests.2.1 i hi
    exact ⟨v, iv, readable i v hi iv⟩
  have earlier (i : M.Domain) (hi : M.mem i ω) (j : M.Domain) (ji : M.mem j i) :
      It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U j ↔ It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U j :=
    ordinary j ((space.1.isOrdinal (ZF.modelsKP Z)).transitive i hi j ji)
  have stops (i : M.Domain) : It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i ↔
      It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U i := by
    constructor
    · rintro ⟨hi, stopped, prior⟩
      exact ⟨hi, fun go => stopped ((ordinary i hi).mpr go),
        fun j ji => (earlier i hi j ji).mp (prior j ji)⟩
    · rintro ⟨hi, stopped, prior⟩
      exact ⟨hi, fun go => stopped ((ordinary i hi).mp go),
        fun j ji => (earlier i hi j ji).mpr (prior j ji)⟩
  have stage (i : M.Domain) (hi : M.mem i ω) :
      (∃ e c f, It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i e c f) ↔
        It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W U i := by
    constructor
    · rintro ⟨e, c, f, v, iv, event⟩
      have vFn := fn0_of_function_l (ZF.modelsKP Z) ((space.2 v).mp (requests.bound_l iv).2)
      obtain ⟨shape, safe⟩ := (it_weak_length_readable_iff_l Z space.1 empty pairing vFn).mp (readable i v hi iv)
      rcases event with ⟨_, _, _, bad⟩ | ⟨a, ia, checked⟩
      · exact (bad shape).elim
      · rcases checked with ⟨_, _, _, _, desc⟩ | ⟨_, _, w, iw, tag, desc⟩
        · exact (safe ⟨f, desc⟩).elim
        · exact ⟨w, a, iw, ia, c, f, tag, desc⟩
    · rintro ⟨w, a, iw, ia, c, f, tag, desc⟩
      obtain ⟨v, _, iv⟩ := requests.2.1 i hi
      exact ⟨κ, c, f, v, iv, Or.inr ⟨a, ia, Or.inr ⟨fun _ => Iff.rfl, readable i v hi iv, w, iw, tag, desc⟩⟩⟩
  have finite :
      (∃ i e c f, It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i ∧
        It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i e c f) ↔
        ∃ i, It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U i ∧ It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W U i := by
    constructor
    · rintro ⟨i, e, c, f, stopped, evidence⟩
      exact ⟨i, (stops i).mp stopped, (stage i stopped.1).mp ⟨e, c, f, evidence⟩⟩
    · rintro ⟨i, stopped, challenge⟩
      obtain ⟨e, c, f, evidence⟩ := (stage i stopped.1).mpr challenge
      exact ⟨i, e, c, f, (stops i).mpr stopped, evidence⟩
  have all :
      (∀ i, M.mem i ω → It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U i) ↔
        ∀ i, M.mem i ω → It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i :=
    ⟨fun go i hi => (ordinary i hi).mp (go i hi), fun go i hi => (ordinary i hi).mpr (go i hi)⟩
  exact or_congr finite (and_congr all Iff.rfl)

/-- 全局继续时，带树长检查的收益仍由同一个无限局判定。 -/
theorem it_weak_checked_wins_infinite_iff_l {ω J z o κ η A W U : M.Domain} {infinite : Prop}
    (go : ∀ i, M.mem i ω → It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U i) :
    It_weak_checked_wins_d (ZF.modelsKP Z) ω J z o κ η A W U infinite ↔ infinite := by
  constructor
  · rintro (⟨i, _, _, _, stop, _⟩ | ⟨_, win⟩)
    · exact (stop.2.1 (go i stop.1)).elim
    · exact win
  · exact fun win => Or.inr ⟨go, win⟩

end YesMetaZFC.SetTheory.LargeCardinal
