import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter

/-! # Prikry 条件的尾段命中与模型内稠密性

从条件茎开始逐轮命中该树的实际测度一后继集，便能恢复整条分支的成员关系。
滤子遇到模型所算的每个全局稠密集合时，也遇到任一滤子条件之下的内部稠密集合。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在选到稠密条件之后，逐轮命中它的后继集便保证该条件属于分支滤子。 -/
theorem prikry_branch_condition_of_tail_l {ω F T G P p C : M.Domain}
    {path : M.Domain → Prop} (prefixAt value : Nat → M.Domain) (start : Nat)
    (members : ∀ r, M.mem r P ↔ ∃ c D, KPair_d M r c D ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c D)
    (path_read : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (nodes : ∀ n, M.mem (prefixAt n) F)
    (next : ∀ n, Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω (prefixAt (n + 1)) (prefixAt n) (value n))
    (code : KPair_d M p (prefixAt start) C)
    (condition : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G (prefixAt start) C)
    (hit : ∀ n, start ≤ n → ∀ U A, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (prefixAt n) U G →
      PrikrySucc_d (kp_pair_l (ZF.modelsKP Z)) ω C (prefixAt n) A → M.mem A U → M.mem (value n) A) :
    PrikryBranchFilter_d P path p := by
  have nested {m n : Nat} (le : m ≤ n) : M.MemberSubset (prefixAt m) (prefixAt n) := by
    induction le with
    | refl => exact fun _ hx => hx
    | @step n _ ih =>
      exact fun x hx => Fseq_end_d.subset_l (kp_pair_l (ZF.modelsKP Z)) (next n) x (ih x hx)
  have stem : M.mem (prefixAt start) C := condition.1.2.2.1
  have after (n : Nat) (le : start ≤ n) : M.mem (prefixAt n) C := by
    induction le with
    | refl => exact stem
    | @step n le ih =>
      obtain ⟨U, A, measure, successors, large⟩ := condition.2 (prefixAt n) ih (nested le)
      obtain ⟨t, ht, endAt⟩ := (successors (value n)).mp (hit n le U A measure successors large)
      exact (fseq_end_rebuild_l (kp_pair_l (ZF.modelsKP Z)) Z.1 endAt (next n)) ▸ ht
  refine ⟨(members p).mpr ⟨prefixAt start, C, code, condition⟩, prefixAt start, C, code,
    (path_read _).mpr ⟨start, rfl⟩, ?_⟩
  intro s hs
  obtain ⟨n, rfl⟩ := (path_read s).mp hs
  rcases Nat.le_total start n with later | earlier
  · exact after n later
  · exact condition.1.1.2 (prefixAt start) stem (prefixAt n) (nodes n) (nested earlier)

/-- 将全局内部稠密命中转换为真值定理要求的相对稠密命中。
    通过分离补入在原集合中没有加强的条件。滤子的共同加强排除补入的情形。 -/
theoremₛ prikry_branch_generic_of_dense_l {ω X F T B G P R : M.Domain} {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (meet : ∀ D, (∀ q, M.mem q P → ∃ r, Below_d M P R P r q ∧ M.mem r D) →
      ∃ q, PrikryBranchFilter_d P path q ∧ M.mem q D) :
    Generic_d M P R P (PrikryBranchFilter_d P path) := by
  classical
  let filter := prikry_branch_filter_l Z hw space pair branch O members order
  have nonzero (q : M.Domain) (hq : M.mem q P) : q ≠ P :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hq)
  refine ⟨fun p hp => ⟨hp.1, nonzero p hp.1⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := filter.inhabited
    exact ⟨p.1, hp⟩
  · intro p q hp hq pq
    exact filter.upward (p := ⟨p, hp.1⟩) (q := ⟨q, hq⟩) hp pq
  · intro p q hp hq
    obtain ⟨r, hr, rp, rq⟩ := filter.directed (p := ⟨p, hp.1⟩) (q := ⟨q, hq.1⟩) hp hq
    exact ⟨r.1, hr, rp, rq⟩
  · intro p hp D dense
    obtainₛ E, read := ⟪q ∈ P | q ∈ D ∨ ¬ (∃ r ∈ P, entry_sat_l(r, q, R) ∧ r ∈ D)⟫
    have globallyDense q (hq : M.mem q P) : ∃ r, Below_d M P R P r q ∧ M.mem r E := by
      by_cases below : ∃ r, M.mem r P ∧ Entry_d M r q R ∧ M.mem r D
      · obtain ⟨r, hr, rq, inD⟩ := below
        exact ⟨r, ⟨hr, nonzero r hr, rq⟩, (read r).mpr ⟨hr, Or.inl inD⟩⟩
      · exact ⟨q, below_refl_l O hq (nonzero q hq), (read q).mpr ⟨hq, Or.inr below⟩⟩
    obtain ⟨q, hq, inE⟩ := meet E globallyDense
    rcases ((read q).mp inE).2 with inD | blocked
    · exact ⟨q, hq, inD⟩
    · obtain ⟨r, _, rp, rq⟩ := filter.directed (p := ⟨p, hp.1⟩) (q := ⟨q, hq.1⟩) hp hq
      obtain ⟨t, ht, inD⟩ := dense r.1 ⟨r.2, nonzero r.1 r.2, rp⟩
      exact (blocked ⟨t, ht.1, O.trans t r.1 q ht.1 r.2 hq.1 ht.2.2 rq, inD⟩).elim

end YesMetaZFC.SetTheory.LargeCardinal
