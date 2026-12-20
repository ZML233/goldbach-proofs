import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawFirstStop

/-! # 在已核验检查实码的局面上搬运 II 的策略 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- W 在原局面上给出必查关系的实码。存在坏行时选择规范质疑，否则保留
    原策略在该局面的普通载荷。 -/
set_predicate It_weak_tagged_strategy_entry_d / it_weak_tagged_strategy_entry_m
    (ω J z κ W σ p a) in M using I, (Extensional M) :=
  ⟪∃ w, rd_entry0_sat_l(p,w,W) ∧
    (It_weak_canonical_answer_d(ω,J,z,κ,w,a) ∨
      (¬ (∃ t, It_weak_challenge_answer_d(ω,J,z,κ,w,t)) ∧
        ∃ b, rd_entry0_sat_l(p,b,σ) ∧ It_weak_tagged_answer_d(ω,J,a,z,z,b)))⟫

/-- 普通策略在实际原局史读到同一普通载荷，且该载荷合法。 -/
def It_weak_plain_follow_at_d (K : M.Models KP) (ω J z o A H σ i : M.Domain) : Prop :=
  ∃ p v b, Rd_entry_d i p H ∧ Rd_entry_d i v A ∧ Rd_entry_d p b σ ∧
    It_weak_plain_answer_d K ω J z o v b

variable (Z : M.Models ZF)

/-- 对局面集使用对象 ZF 的唯一值替代，得到取值于 Baire 空间的实际策略图。 -/
theorem it_weak_tagged_strategy_l {ω B J z κ P W σ : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hκ : M.mem κ ω) (checks : Fn0_d P B W) (base : Fn0_d P B σ) :
    ∃ τ, Fn0_d P B τ ∧ ∀ p a, Rd_entry_d p a τ ↔
      M.mem p P ∧ It_weak_tagged_strategy_entry_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W σ p a := by
  classical
  have zω := num_mem_l Z.1 (k := 0) space.1 empty
  obtainₛ τ, fn, values := ⟪p ∈ P ↦ a ∈ B |
    It_weak_tagged_strategy_entry_d(ω,J,z,κ,W,σ,p,a)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain ⟨w, hw, pw⟩ := checks.2.1 p hp
    have wFn := fn0_of_function_l (ZF.modelsKP Z) ((space.2 w).mp hw)
    by_cases bad : ∃ a, It_weak_challenge_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a
    · obtain ⟨a, reply, _⟩ := (it_weak_canonical_answer_iff_l Z space.1 empty pairing hκ wFn).mp bad
      exact ⟨a, w, pw, Or.inl reply⟩
    · obtain ⟨b, hb, pb⟩ := base.2.1 p hp
      obtain ⟨a, code⟩ := It_weak_tagged_answer_d.exists_l Z pairing zω zω
        (fn0_of_function_l (ZF.modelsKP Z) ((space.2 b).mp hb))
      exact ⟨a, w, pw, Or.inr ⟨bad, b, pb, code⟩⟩
  case unique =>
    rintro p _ a a' ⟨w, pw, left⟩ ⟨w', pw', right⟩
    have same := (fn0_function_l (ZF.modelsKP Z) checks).1.2 p w w' pw pw'
    subst w'
    rcases left with canonical | ⟨no, b, pb, code⟩
    · rcases right with canonical' | ⟨no, _⟩
      · have wFn := fn0_of_function_l (ZF.modelsKP Z) ((space.2 w).mp (checks.bound_l pw).2)
        obtain ⟨q, _, unique⟩ := (it_weak_canonical_answer_iff_l Z space.1 empty pairing hκ wFn).mp
          ⟨a, canonical.valid_l Z⟩
        exact (unique a canonical).trans (unique a' canonical').symm
      · exact (no ⟨a, canonical.valid_l Z⟩).elim
    · rcases right with canonical | ⟨_, b', pb', code'⟩
      · exact (no ⟨a', canonical.valid_l Z⟩).elim
      · have eq := (fn0_function_l (ZF.modelsKP Z) base).1.2 p b b' pb pb'
        subst b'
        exact code.unique_l Z pairing code'
  case bound =>
    rintro p a _ ⟨_, _, reply | ⟨_, _, _, code⟩⟩
    · obtain ⟨_, _, code, _⟩ := reply
      exact (space.2 a).mpr (fn0_function_l (ZF.modelsKP Z) (code.real_l Z pairing))
    · exact (space.2 a).mpr (fn0_function_l (ZF.modelsKP Z) (code.real_l Z pairing))
  exact ⟨τ, fn0_of_function_l (ZF.modelsKP Z) fn, values⟩

/-- 服从扩充策略的继续轮，确实沿用原策略的普通应答图。 -/
theorem it_weak_tagged_follows_plain_l
    {ω J z o κ P W σ τ A H U i : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (different : κ ≠ z)
    (positions : Fn0_d ω P H)
    (read : ∀ p a, Rd_entry_d p a τ ↔
      M.mem p P ∧ It_weak_tagged_strategy_entry_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W σ p a)
    (follows : ∀ p a, Rd_entry_d i p H → Rd_entry_d i a U → Rd_entry_d p a τ)
    (hi : M.mem i ω) (go : It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i) :
    It_weak_plain_follow_at_d (ZF.modelsKP Z) ω J z o A H σ i := by
  obtain ⟨p, _, ip⟩ := positions.2.1 i hi
  obtain ⟨v, a, b, iv, ia, tag, answer⟩ := go
  obtain ⟨_, _, _, rule⟩ := (read p a).mp (follows p a ip ia)
  rcases rule with reply | ⟨_, b', pb', tag'⟩
  · obtain ⟨_, _, tag', _⟩ := reply
    exact (different (tag'.read_unique_l Z pairing tag).1).elim
  · have eq := (tag.read_unique_l Z pairing tag').2.2
    subst b'
    exact ⟨p, v, b, ip, iv, pb', answer⟩

/-- 从原策略搬运到带质疑的策略。此前均合法继续时，首个终止轮必因
    规范质疑而胜。若处处继续，则无限局仍沿用原策略及其收益。 -/
theorem it_weak_tagged_strategy_transport_l
    {ω B J z o κ P W σ τ A H U : M.Domain} {infinite : Prop}
    (hω : M.IsOmega ω) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (different : κ ≠ z)
    (positions : Fn0_d ω P H) (requests : Fn0_d ω B A) (answers : Fn0_d ω B U)
    (checks : Fn0_d P B W)
    (read : ∀ p a, Rd_entry_d p a τ ↔
      M.mem p P ∧ It_weak_tagged_strategy_entry_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W σ p a)
    (follows : ∀ i p a, Rd_entry_d i p H → Rd_entry_d i a U → Rd_entry_d p a τ)
    (legal : ∀ i p v b w, M.mem i ω → Rd_entry_d i p H → Rd_entry_d i v A →
      Rd_entry_d p b σ → Rd_entry_d p w W → (¬ ∃ t, It_weak_challenge_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w t) →
      (∀ j, M.mem j i → It_weak_plain_follow_at_d (ZF.modelsKP Z) ω J z o A H σ j) →
      It_weak_plain_answer_d (ZF.modelsKP Z) ω J z o v b)
    (win : (∀ i, M.mem i ω → It_weak_plain_follow_at_d (ZF.modelsKP Z) ω J z o A H σ i) → infinite) :
    ∃ C, Fn0_d ω B C ∧ (∀ i w, Rd_entry_d i w C ↔
      ∃ p, Rd_entry_d i p H ∧ Rd_entry_d p w W) ∧
      It_weak_tagged_wins_d (ZF.modelsKP Z) ω J z o κ A C U infinite := by
  obtain ⟨C, comp⟩ := cp0_exists_l (ZF.modelsKP Z) positions checks
  have checkRead (i w : M.Domain) := comp.entry_l positions checks (x := i) (z := w)
  refine ⟨C, comp.1, checkRead, ?_⟩
  have project (i : M.Domain) (hi : M.mem i ω) (go : It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i) :
      It_weak_plain_follow_at_d (ZF.modelsKP Z) ω J z o A H σ i :=
    it_weak_tagged_follows_plain_l Z pairing different positions read (follows i) hi go
  rcases it_weak_first_stop_or_all_l Z (A := A) (U := U) (J := J) (z := z) (o := o) hω with
    ⟨i, stop⟩ | all
  · obtain ⟨p, _, ip⟩ := positions.2.1 i stop.1
    obtain ⟨a, _, ia⟩ := answers.2.1 i stop.1
    obtain ⟨_, w, pw, rule⟩ := (read p a).mp (follows i p a ip ia)
    rcases rule with reply | ⟨no, b, pb, tag⟩
    · exact Or.inl ⟨i, stop, w, a, (checkRead i w).mpr ⟨p, ip, pw⟩, ia, reply.valid_l Z⟩
    · obtain ⟨v, _, iv⟩ := requests.2.1 i stop.1
      have prior (j : M.Domain) (ji : M.mem j i) :
          It_weak_plain_follow_at_d (ZF.modelsKP Z) ω J z o A H σ j :=
        project j ((hω.isOrdinal (ZF.modelsKP Z)).transitive i stop.1 j ji) (stop.2.2 j ji)
      exact (stop.2.1 ⟨v, a, b, iv, ia, tag, legal i p v b w stop.1 ip iv pb pw no prior⟩).elim
  · exact Or.inr ⟨all, win (fun i hi => project i hi (all i hi))⟩

end YesMetaZFC.SetTheory.LargeCardinal
