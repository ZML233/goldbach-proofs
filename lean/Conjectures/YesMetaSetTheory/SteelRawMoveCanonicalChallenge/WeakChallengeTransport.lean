import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallengeReply

/-! # 同一原走法的实码质疑与解码表质疑 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem weak_raw_bad_iff_l
    {ω J z w H D L c : M.Domain}
    (length : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D L)
    (rows : ∀ i X R, It_weak_check_stage_d L z i →
      (It_weak_relation_row_d H i X R ↔ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R)) :
    It_weak_raw_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ↔ It_weak_bad_check_d H L z c := by
  have eligible : It_weak_raw_eligible_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ↔ It_weak_check_stage_d L z c :=
    it_weak_raw_eligible_iff_l Z length
  constructor
  · rintro ⟨allowed, X, R, row, ill⟩
    have check := eligible.mp allowed
    exact ⟨check, X, R, (rows c X R check).mpr row, ill⟩
  · rintro ⟨allowed, X, R, row, ill⟩
    exact ⟨eligible.mpr allowed, X, R, (rows c X R allowed).mp row, ill⟩

/-- 给定同一组数字行的实际读值，两种规范对应逐项读出同一编号及同一下降图。 -/
theorem it_weak_raw_reply_iff_l
    {ω J z w H D L c f : M.Domain}
    (length : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D L)
    (rows : ∀ i X R, It_weak_check_stage_d L z i →
      (It_weak_relation_row_d H i X R ↔ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R)) :
    It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ↔ It_weak_canonical_challenge_d ω z H L c f := by
  have eligible : It_weak_raw_eligible_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ↔ It_weak_check_stage_d L z c :=
    it_weak_raw_eligible_iff_l Z length
  constructor
  · rintro ⟨hc, allowed, least, X, R, row, run⟩
    have check := eligible.mp allowed
    refine ⟨hc, check, ?_, X, R, (rows c X R check).mpr row, run⟩
    intro b bc bad
    exact least b bc ((weak_raw_bad_iff_l Z length rows).mpr bad)
  · rintro ⟨hc, allowed, least, X, R, row, run⟩
    refine ⟨hc, eligible.mpr allowed, ?_, X, R, (rows c X R allowed).mp row, run⟩
    intro b bc bad
    exact least b bc ((weak_raw_bad_iff_l Z length rows).mp bad)

private theorem it_weak_exists_bad_iff_l {ω z H L : M.Domain} :
    (∃ c, M.mem c ω ∧ It_weak_bad_check_d H L z c) ↔ ¬ It_weak_rows_wf_d ω z H L := by
  constructor
  · rintro ⟨c, hc, allowed, X, R, row, ill⟩ all
    exact ill (all c hc allowed X R row)
  · intro fails
    apply Classical.byContradiction
    intro noBad
    apply fails
    intro c hc allowed X R row
    exact Classical.byContradiction fun ill => noBad ⟨c, hc, allowed, X, R, row, ill⟩

/-- 任一有效实码质疑暴露一条不良基的必查行。反之，该类失败给出唯一的规范应答，
    在原实码与指定关系表中使用完全相同的一对见证。 -/
theorem It_weak_numbered_round_d.challenge_failure_iff_l {ω J z w H D L : M.Domain}
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L)
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (wFn : Fn0_d ω ω w)
    (length : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D L)
    (rows : ∀ i X R, It_weak_check_stage_d L z i →
      (It_weak_relation_row_d H i X R ↔ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R)) :
    ((∃ c f, Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f) ↔
      ¬ It_weak_rows_wf_d ω z H L) ∧
    ((¬ It_weak_rows_wf_d ω z H L) ↔
      ∃ c f, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧ It_weak_canonical_challenge_d ω z H L c f ∧
        Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧
        ∀ d g, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w d g ∨
          It_weak_canonical_challenge_d ω z H L d g → d = c ∧ g = f) := by
  have canon : (¬ It_weak_rows_wf_d ω z H L) ↔
      ∃ c f, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧ It_weak_canonical_challenge_d ω z H L c f ∧
        Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧
        ∀ d g, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w d g ∨
          It_weak_canonical_challenge_d ω z H L d g → d = c ∧ g = f := by
    constructor
    · intro failure
      have someBad := it_weak_exists_bad_iff_l.mpr failure
      obtain ⟨c, f, answer, unique⟩ :=
        (it_weak_canonical_challenge_exists_unique_l Z hω empty table).mp someBad
      have raw := (it_weak_raw_reply_iff_l Z length rows).mpr answer
      obtain ⟨ff, valid⟩ := raw.valid_l Z
      refine ⟨c, f, raw, answer, ff, valid, fun d g other => unique d g ?_⟩
      exact other.elim (it_weak_raw_reply_iff_l Z length rows).mp id
    · rintro ⟨c, f, _, answer, _, _, _⟩
      exact it_weak_exists_bad_iff_l.mp ⟨c, answer.1, answer.bad_l Z hω⟩
  refine ⟨⟨?_, ?_⟩, canon⟩
  · rintro ⟨c, f, ff, valid⟩
    obtain ⟨hc, bad⟩ := valid.bad_l Z hω pairing wFn ff empty
    exact it_weak_exists_bad_iff_l.mp ⟨c, hc, (weak_raw_bad_iff_l Z length rows).mp bad⟩
  · intro fail
    obtain ⟨c, f, _, _, ff, valid, _⟩ := canon.mp fail
    exact ⟨c, f, ff, valid⟩

end YesMetaZFC.SetTheory.LargeCardinal
