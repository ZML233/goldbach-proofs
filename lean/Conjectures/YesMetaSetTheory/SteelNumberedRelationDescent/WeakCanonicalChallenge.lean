import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakChallengeRows
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.RelationCanonicalDescent

/-! # 拟迭代树的规范质疑

在原拟树的关系表上分离所有允许质疑且不良基的编号。最小编号和该行
唯一的规范下降图共同决定 II 的应答。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate It_weak_canonical_challenge_d / it_weak_canonical_challenge_m (ω z H L c f) in M
    using ext :=
  ⟪c ∈ ω ∧ It_weak_check_stage_d(L,z,c) ∧
    (∀ b ∈ c, ¬ It_weak_bad_check_d(H,L,z,b)) ∧
    ∃ X R, It_weak_relation_row_d(H,c,X,R) ∧ Wf_least_numeric_descent_d(ω,z,X,R,f)⟫

variable (Z : M.Models ZF)

include Z in
theorem It_weak_canonical_challenge_d.bad_l {ω z H L c f : M.Domain}
    (hω : M.IsOmega ω) (answer : It_weak_canonical_challenge_d ω z H L c f) :
    It_weak_bad_check_d H L z c := by
  obtain ⟨_, eligible, _, X, R, row, run⟩ := answer
  obtain ⟨ff, follows⟩ := run.descent_l
  exact ⟨eligible, X, R, row, fun wf => wf_no_desc_l Z hω wf ff follows⟩

/-- 最小性确定编号，原关系表确定该行，下降图的递归确定整条应答。 -/
theorem It_weak_canonical_challenge_d.unique_l {ω z H D L c d f g : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L)
    (left : It_weak_canonical_challenge_d ω z H L c f)
    (right : It_weak_canonical_challenge_d ω z H L d g) :
    c = d ∧ f = g := by
  have same : c = d := by
    rcases (hω.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 left.1 right.1 with eq | cd | dc
    · exact eq
    · exact (right.2.2.1 c cd (left.bad_l Z hω)).elim
    · exact (left.2.2.1 d dc (right.bad_l Z hω)).elim
  subst d
  obtain ⟨X, R, row, run⟩ := left.2.2.2
  obtain ⟨Y, S, row', run'⟩ := right.2.2.2
  obtain ⟨eqModel, eqRelation⟩ := row.unique_l Z table.function row'
  subst Y S
  exact ⟨rfl, run.unique_l Z hω empty (table.numbered c X R row) run'⟩

/-- 任一坏行都产生唯一的规范质疑。这一陈述可直接用于收集策略的应答图。 -/
theorem it_weak_canonical_challenge_exists_unique_l {ω z H D L : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L) :
    (∃ c, M.mem c ω ∧ It_weak_bad_check_d H L z c) ↔
    ∃ c f, It_weak_canonical_challenge_d ω z H L c f ∧
      ∀ d g, It_weak_canonical_challenge_d ω z H L d g → d = c ∧ g = f := by
  constructor
  · rintro ⟨c, hc, bad⟩
    obtainₛ B, spec := ⟪b ∈ ω | It_weak_bad_check_d(H,L,z,b)⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtain ⟨d, hd, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨c, (spec c).mpr ⟨hc, bad⟩⟩
    obtain ⟨dω, eligible, X, R, row, ill⟩ := (spec d).mp hd
    have earlier b (bd : M.mem b d) : ¬ It_weak_bad_check_d H L z b := fun bad' =>
      minimal b ((spec b).mpr ⟨(hω.isOrdinal (ZF.modelsKP Z)).transitive d dω b bd, bad'⟩) bd
    obtain ⟨f, run, _⟩ := (wf_least_numeric_descent_exists_unique_l Z hω empty
      (table.numbered d X R row)).mp ill
    have chosen : It_weak_canonical_challenge_d ω z H L d f :=
      ⟨dω, eligible, earlier, X, R, row, run⟩
    exact ⟨d, f, chosen, fun _ _ other => other.unique_l Z hω empty table chosen⟩
  · rintro ⟨c, f, answer, _⟩
    exact ⟨c, answer.1, answer.bad_l Z hω⟩

end YesMetaZFC.SetTheory.LargeCardinal
