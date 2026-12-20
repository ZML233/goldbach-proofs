import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawFirstStop
import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthFailure

/-! # 树长的原序数读值和下降应答 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (pair : kpair_convention_l.Interpretation M) in
/-- 直接从原请求的第一号行读取实际序数。 -/
set_predicate It_weak_length_readable_d / it_weak_length_readable_m (ω J v) in M
    using pair, (Extensional M) :=
  ⟪∃ c l α, num0_sat_l[1] (c) ∧ Row_d(J,c,v,l) ∧
    Rc_read_d(ω,l,α) ∧ Formula.satisfies_isOrdinal_iff(α)⟫

variable (pair : kpair_convention_l.Interpretation M) in
/-- 外层标签标记树长质疑，行号固定为原实数中的一号。 -/
set_predicate It_weak_tagged_length_answer_d / it_weak_tagged_length_answer_m (ω J η v a) in M
    using pair, (Extensional M) :=
  ⟪∃ c f, num0_sat_l[1] (c) ∧ It_weak_tagged_answer_d(ω,J,a,η,c,f) ∧
    It_weak_raw_length_challenge_d(ω,J,v,f)⟫

variable (pair : kpair_convention_l.Interpretation M) in
set_predicate It_weak_canonical_length_answer_d / it_weak_canonical_length_answer_m (ω J z η v a) in M
    using pair, (Extensional M) :=
  ⟪∃ c f A R, num0_sat_l[1] (c) ∧ It_weak_tagged_answer_d(ω,J,a,η,c,f) ∧
    It_weak_raw_relation_d(ω,J,v,c,A,R) ∧ Wf_least_numeric_descent_d(ω,z,A,R,f)⟫

variable (Z : M.Models ZF)

include Z in
/-- 普通应答使用零标签，阶段质疑和树长质疑各有一个可构造的内部自然数标签。 -/
theorem it_weak_distinct_stop_tags_l {ω z : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) :
    ∃ κ η, M.mem κ ω ∧ M.mem η ω ∧ κ ≠ z ∧ η ≠ z ∧ η ≠ κ := by
  obtain ⟨κ, two⟩ := num_exists_l (ZF.modelsKP Z) 2
  obtain ⟨η, three⟩ := num_exists_l (ZF.modelsKP Z) 3
  have zero : Num_d 0 z := empty
  refine ⟨κ, η, num_mem_l Z.1 hω two, num_mem_l Z.1 hω three, ?_, ?_, ?_⟩
  · intro eq
    subst κ
    exact (by decide : (2 : Nat) ≠ 0) (num_injective_l (ZF.modelsKP Z) two zero)
  · intro eq
    subst η
    exact (by decide : (3 : Nat) ≠ 0) (num_injective_l (ZF.modelsKP Z) three zero)
  · intro eq
    subst η
    exact (by decide : (3 : Nat) ≠ 2) (num_injective_l (ZF.modelsKP Z) three two)

theorem it_weak_length_readable_iff_l {ω J z v : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (vFn : Fn0_d ω ω v) :
    It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v ↔ It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧
      ¬ ∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f := by
  obtain ⟨w, l, t, q, g, a, rows⟩ := it_weak_raw_round_rows_l Z hω pairing (fn0_function_l (ZF.modelsKP Z) vFn)
  obtain ⟨c, A, R, one, row, _, _, outcome, _⟩ := rows.length_outcome_l Z hω empty pairing
  have read : It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v ↔ ∃ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α ∧ M.IsOrdinal α := by
    constructor
    · rintro ⟨c', l', α, one', row', code, ordinal⟩
      have eq := num_unique_l Z.1 one one'
      subst c'
      have eq := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'
      subst l'
      exact ⟨α, code, ordinal⟩
    · rintro ⟨α, code, ordinal⟩
      exact ⟨c, l, α, one, row, code, ordinal⟩
  exact read.trans outcome

theorem It_weak_canonical_length_answer_d.valid_l {ω J z η v a : M.Domain}
    (answer : It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v a) :
    It_weak_tagged_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J η v a := by
  obtain ⟨c, f, A, R, one, tag, raw, descent⟩ := answer
  exact ⟨c, f, one, tag, (it_weak_raw_length_challenge_iff_l Z one raw).mpr descent.descent_l⟩

/-- 若原树长有任一下降见证，从同一原行构造唯一的规范应答实数。 -/
theorem it_weak_canonical_length_answer_iff_l {ω J z η v : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hη : M.mem η ω) (vFn : Fn0_d ω ω v) :
    (∃ f, It_weak_raw_length_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J v f) ↔
      ∃ a, It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v a ∧
        ∀ b, It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v b → b = a := by
  constructor
  · rintro ⟨g, valid⟩
    obtain ⟨w, l, t, q, s, b, rows⟩ := it_weak_raw_round_rows_l Z hω pairing (fn0_function_l (ZF.modelsKP Z) vFn)
    obtain ⟨c, A, R, one, _, _, raw, _, choose⟩ := rows.length_outcome_l Z hω empty pairing
    obtain ⟨typed, desc⟩ := (it_weak_raw_length_challenge_iff_l Z one raw).mp valid
    obtain ⟨f, answer, descent, unique⟩ := choose.mp (fun wf => wf_no_desc_l Z hω wf typed desc)
    obtain ⟨a, tag⟩ := It_weak_tagged_answer_d.exists_l Z pairing hη (num_mem_l Z.1 hω one) answer.1
    refine ⟨a, ⟨c, f, A, R, one, tag, raw, descent⟩, ?_⟩
    rintro a' ⟨c', f', A', R', one', tag', raw', descent'⟩
    have same := num_unique_l Z.1 one one'
    subst c'
    obtain ⟨rfl, rfl⟩ := raw.unique_l Z raw'
    have same := unique f' descent'
    subst f'
    exact tag'.unique_l Z pairing tag
  · rintro ⟨a, answer, _⟩
    obtain ⟨_, f, _, _, desc⟩ := answer.valid_l Z
    exact ⟨f, desc⟩

theorem it_weak_length_read_failure_l {ω J z η v : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hη : M.mem η ω) (vFn : Fn0_d ω ω v) :
    (¬ It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v) ↔
      ¬ It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∨
        (It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧
          ∃ a, It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v a ∧
            ∀ b, It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v b → b = a) := by
  classical
  have read := it_weak_length_readable_iff_l Z hω empty pairing vFn
  have answer := it_weak_canonical_length_answer_iff_l Z hω empty pairing hη vFn
  constructor
  · intro unreadable
    by_cases shape : It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v
    · refine Or.inr ⟨shape, answer.mp ?_⟩
      exact Classical.byContradiction fun safe => unreadable (read.mpr ⟨shape, safe⟩)
    · exact Or.inl shape
  · intro failure decoded
    obtain ⟨shape, safe⟩ := read.mp decoded
    exact failure.elim (fun bad => bad shape) (fun bad => safe (answer.mpr bad.2))

end YesMetaZFC.SetTheory.LargeCardinal
