import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallenge
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakCanonicalChallenge

/-! # 原实码上的规范质疑应答

合法性读取原数字位。规范应答从最小失败编号和唯一最小前驱下降列得到，
可以直接以原实码为参数用内部替代收集。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_bad_d / it_weak_raw_bad_m (ω J z w c) in M using I, (Extensional M) :=
  ⟪It_weak_raw_eligible_d(ω,J,z,w,c) ∧
    ∃ X R, It_weak_raw_relation_d(ω,J,w,c,X,R) ∧ ¬ Wf_rel_d(X,R)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 此判据以原实码为参数，避免在策略的每个局史上另选解码表。 -/
set_predicate It_weak_raw_reply_d / it_weak_raw_reply_m (ω J z w c f) in M using I, (Extensional M) :=
  ⟪c ∈ ω ∧ It_weak_raw_eligible_d(ω,J,z,w,c) ∧
    (∀ b ∈ c, ¬ It_weak_raw_bad_d(ω,J,z,w,b)) ∧
    ∃ X R, It_weak_raw_relation_d(ω,J,w,c,X,R) ∧ Wf_least_numeric_descent_d(ω,z,X,R,f)⟫

variable (Z : M.Models ZF)

/-- 有效的质疑直接决定同一原实码中有一条不良基的必查行。 -/
theorem It_weak_raw_challenge_d.bad_l {ω J z w c f : M.Domain}
    (hω : M.IsOmega ω) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (wFn : Fn0_d ω ω w)
    (fFn : Fn0_d ω ω f) (empty : ∀ x, ¬ M.mem x z)
    (valid : It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f) :
    M.mem c ω ∧ It_weak_raw_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c := by
  obtain ⟨H, D, L, table, rows⟩ := it_weak_raw_numbered_round_l Z hω empty pairing wFn
  have length := ((rows z D L).mp table.length_row).2
  have eligible : It_weak_check_stage_d L z c := (it_weak_raw_eligible_iff_l Z length).mp valid.1
  have hc := table.check_mem_l Z hω empty eligible
  obtain ⟨X, R, row⟩ := table.row_exists c hc eligible
  have raw := ((rows c X R).mp row).2
  obtain ⟨_, typed, desc⟩ := (it_weak_raw_challenge_iff_l Z raw fFn).mp valid
  exact ⟨hc, valid.1, X, R, raw, fun wf => wf_no_desc_l Z hω wf typed desc⟩

theorem It_weak_raw_reply_d.valid_l {ω J z w c f : M.Domain}
    (reply : It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f) :
    Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f := by
  obtain ⟨_, eligible, _, X, R, row, run⟩ := reply
  obtain ⟨typed, desc⟩ := run.descent_l
  have ff := typed.mono_target_l (row.numbered_l (Z := Z))
  exact ⟨ff, (it_weak_raw_challenge_iff_l Z row ff).mpr ⟨eligible, typed, desc⟩⟩

/-- 只需某条必查原行不良基，即可从该实码构造唯一规范应答。 -/
theorem it_weak_raw_reply_exists_unique_l {ω J z w : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (wFn : Fn0_d ω ω w) :
    (∃ c, M.mem c ω ∧ It_weak_raw_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c) ↔
    ∃ c f, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧
      ∀ d g, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w d g → d = c ∧ g = f := by
  obtain ⟨H, D, L, table, rows⟩ := it_weak_raw_numbered_round_l Z hω empty pairing wFn
  have length := ((rows z D L).mp table.length_row).2
  have eligible c : It_weak_raw_eligible_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ↔ It_weak_check_stage_d L z c :=
    it_weak_raw_eligible_iff_l Z length
  have sameBad c (hc : M.mem c ω) :
      It_weak_raw_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ↔ It_weak_bad_check_d H L z c := by
    constructor
    · rintro ⟨allowed, X, R, row, ill⟩
      exact ⟨(eligible c).mp allowed, X, R, (rows c X R).mpr ⟨hc, row⟩, ill⟩
    · rintro ⟨allowed, X, R, row, ill⟩
      exact ⟨(eligible c).mpr allowed, X, R, ((rows c X R).mp row).2, ill⟩
  have sameReply c f :
      It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ↔ It_weak_canonical_challenge_d ω z H L c f := by
    constructor
    · rintro ⟨hc, allowed, least, X, R, row, run⟩
      refine ⟨hc, (eligible c).mp allowed, ?_, X, R, (rows c X R).mpr ⟨hc, row⟩, run⟩
      intro b bc bad
      exact least b bc ((sameBad b ((hω.isOrdinal (ZF.modelsKP Z)).transitive c hc b bc)).mpr bad)
    · rintro ⟨hc, allowed, least, X, R, row, run⟩
      refine ⟨hc, (eligible c).mpr allowed, ?_, X, R, ((rows c X R).mp row).2, run⟩
      intro b bc bad
      exact least b bc ((sameBad b ((hω.isOrdinal (ZF.modelsKP Z)).transitive c hc b bc)).mp bad)
  constructor
  · rintro ⟨c, hc, bad⟩
    obtain ⟨d, f, chosen, unique⟩ := (it_weak_canonical_challenge_exists_unique_l Z hω empty table).mp
      ⟨c, hc, (sameBad c hc).mp bad⟩
    exact ⟨d, f, (sameReply d f).mpr chosen, fun e g other => unique e g ((sameReply e g).mp other)⟩
  · rintro ⟨c, f, reply, _⟩
    have chosen := (sameReply c f).mp reply
    exact ⟨c, chosen.1, (sameBad c chosen.1).mpr (chosen.bad_l Z hω)⟩

end YesMetaZFC.SetTheory.LargeCardinal
