import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthSyntax
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveRows
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallenge
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.RelationCanonicalDescent

/-! # 原走法的树长语法和下降实码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 第 1 行满足序数根实码的有限语法，由原走法的自然数位置读取。 -/
set_predicate It_weak_raw_length_syntax_d / it_weak_raw_length_syntax_m (ω J z v) in M
    using I, (Extensional M) :=
  ⟪∃ c l A R, num0_sat_l[1] (c) ∧ Row_d(J,c,v,l) ∧ bc_binary_sat_l(ω,l) ∧
    It_weak_raw_relation_d(ω,J,v,c,A,R) ∧ It_weak_raw_length_shape_d(z,A,R)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 第 1 行是树长，因此可以直接质疑。在必查行的判据中把无条件可质疑的
    位置指定为第 1 行，下降步骤逐项读取原走法的位。 -/
set_predicate It_weak_raw_length_challenge_d / it_weak_raw_length_challenge_m (ω J v f) in M
    using I, (Extensional M) :=
  ⟪Fn0_d(ω,ω,f) ∧ ∃ c, num0_sat_l[1] (c) ∧ It_weak_raw_challenge_d(ω,J,c,v,c,f)⟫

variable (Z : M.Models ZF)

private theorem weak_length_syntax_iff_l {ω J z v c l A R : M.Domain}
    (one : Num_d 1 c) (row : Row_d (kp_pair_l (ZF.modelsKP Z)) J c v l) (raw : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v c A R) :
    It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ↔ Bc_binary_d ω l ∧ It_weak_raw_length_shape_d z A R := by
  constructor
  · rintro ⟨d, b, B, S, one', row', binary, raw', shape⟩
    have eq := num_unique_l Z.1 one one'
    subst d
    have sameRow := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'
    subst b
    obtain ⟨sameA, sameR⟩ := raw.unique_l Z raw'
    subst B S
    exact ⟨binary, shape⟩
  · rintro ⟨binary, shape⟩
    exact ⟨c, l, A, R, one, row, binary, raw, shape⟩

/-- 树长质疑所用的下降实数始终在同一原载体上取值。 -/
theorem it_weak_raw_length_challenge_iff_l {ω J v c f A R : M.Domain}
    (one : Num_d 1 c) (raw : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v c A R) :
    It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f ↔ Fn0_d ω A f ∧ Wf_desc_d R f := by
  constructor
  · rintro ⟨ff, d, one', challenge⟩
    have eq := num_unique_l Z.1 one one'
    subst d
    exact ((it_weak_raw_challenge_iff_l Z raw ff).mp challenge).2
  · rintro ⟨typed, desc⟩
    have ff := typed.mono_target_l (raw.numbered_l (Z := Z))
    exact ⟨ff, c, one, (it_weak_raw_challenge_iff_l Z raw ff).mpr ⟨Or.inl rfl, typed, desc⟩⟩

/-- 在同一走法的第 1 行上，序数读值恰由有限语法和无下降实码给出。
    一旦整张原图不良基，取唯一的最小前驱下降实码。 -/
theorem It_weak_raw_round_rows_d.length_outcome_l {ω J z v w l t q g a : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (rows : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a) :
    ∃ c A R, Num_d 1 c ∧ Row_d (kp_pair_l (ZF.modelsKP Z)) J c v l ∧ Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω l A R ∧
      It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v c A R ∧
      ((∃ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α ∧ M.IsOrdinal α) ↔
        It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧
          ¬ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f) ∧
      ((¬ Wf_rel_d A R) ↔ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f ∧
        Wf_least_numeric_descent_d ω z A R f ∧
        ∀ h, Wf_least_numeric_descent_d ω z A R h → h = f) := by
  obtain ⟨c, one, row⟩ := rows.2.1
  obtain ⟨A, R, read⟩ := wo_decode_l Z hω l
  have raw := it_weak_raw_row_relation_l Z pairing row read
  have challenge (f : M.Domain) := it_weak_raw_length_challenge_iff_l Z (f := f) one raw
  have unique := wf_least_numeric_descent_exists_unique_l Z (R := R) hω empty
    (raw.numbered_l (Z := Z))
  have produce : (¬ Wf_rel_d A R) ↔ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f ∧
      Wf_least_numeric_descent_d ω z A R f ∧
      ∀ h, Wf_least_numeric_descent_d ω z A R h → h = f :=
    unique.trans ⟨fun ⟨f, desc, only⟩ => ⟨f, (challenge f).mpr desc.descent_l, desc, only⟩,
      fun ⟨f, _, desc, only⟩ => ⟨f, desc, only⟩⟩
  have safe : Wf_rel_d A R ↔ ¬ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f := by
    constructor
    · intro wf
      rintro ⟨f, valid⟩
      obtain ⟨ff, desc⟩ := (challenge f).mp valid
      exact wf_no_desc_l Z hω wf ff desc
    · intro none
      apply Classical.byContradiction
      intro ill
      obtain ⟨f, valid, _, _⟩ := produce.mp ill
      exact none ⟨f, valid⟩
  have syntaxCheck := weak_length_syntax_iff_l Z (z := z) one row raw
  refine ⟨c, A, R, one, row, read, raw, ?_, produce⟩
  exact (it_weak_raw_length_ordinal_iff_l Z hω empty read).trans
    ⟨fun ⟨binary, shape, wf⟩ => ⟨syntaxCheck.mpr ⟨binary, shape⟩, safe.mp wf⟩,
      fun ⟨wellShaped, noDescent⟩ =>
        ⟨(syntaxCheck.mp wellShaped).1, (syntaxCheck.mp wellShaped).2, safe.mpr noDescent⟩⟩

/-- 对无法读取序数的走法，先判定有限语法。通过语法后才要求下降实码。 -/
theorem It_weak_raw_round_rows_d.length_failure_iff_l {ω J z v w l t q g a : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (rows : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a) :
    (¬ ∃ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α ∧ M.IsOrdinal α) ↔
      ¬ It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∨
        (It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f) := by
  obtain ⟨_, _, _, _, _, _, _, outcome, _⟩ := rows.length_outcome_l Z hω empty pairing
  constructor
  · intro failure
    classical
    by_cases wellShaped : It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v
    · refine Or.inr ⟨wellShaped, ?_⟩
      apply Classical.byContradiction
      intro none
      exact failure (outcome.mpr ⟨wellShaped, none⟩)
    · exact Or.inl wellShaped
  · intro failure decoded
    obtain ⟨wellShaped, none⟩ := outcome.mp decoded
    exact failure.elim (fun bad => bad wellShaped) (fun bad => none bad.2)

end YesMetaZFC.SetTheory.LargeCardinal
