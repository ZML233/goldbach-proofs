import YesMetaZFC.SetTheory.Descriptive.Game.GameAttemptRank
import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikryStrategyReply

/-! # 沿给定分支的实际策略终止

在合法尝试树中沿分支续走，使用的是原策略图。每次续走在相邻支撑内
构造两个真实追加历史。尝试树的序数秩严格下降，直至读到稠密条件的茎。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} {K : Structure.{w}} (Z : M.Models ZF)

private theorem prikry_ranked_append_l {ω X F h t u A x : M.Domain}
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (hh : M.mem h F) (ht : M.mem t F)
    (first : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h A) (second : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω u t x) :
    M.MemberSubset h u ∧ h ≠ u ∧
      ∃ i m, M.mem i ω ∧ M.mem m ω ∧ M.SuccessorOf m i ∧
        Fn0_d i X h ∧ Fn0_d m X t := by
  have hu := Fseq_end_d.subset_l (kp_pair_l (ZF.modelsKP Z)) second
  have sub := Fseq_end_d.subset_l (kp_pair_l (ZF.modelsKP Z)) first
  obtain ⟨m, i, ends⟩ := first
  obtain ⟨k, _, hfun⟩ := (space h).mp hh
  obtain ⟨l, _, tfun⟩ := (space t).mp ht
  have hi := ends.prefix_sequence.2.2.2.eq Z.1 hfun.2.1
  have hm := ends.source.2.2.2.eq Z.1 tfun.2.1
  subst k l
  refine ⟨fun p hp => hu p (sub p hp), ?_, i, m, ends.predecessor_mem_omega,
    ends.source.1, ends.length_successor, fn0_of_function_l (ZF.modelsKP Z) hfun,
    fn0_of_function_l (ZF.modelsKP Z) tfun⟩
  intro eq
  obtain ⟨p, code, inT⟩ := ends.last_value
  have inH : M.mem p h := eq.symm ▸ hu p inT
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((ends.prefix_restriction.2 i A).mp ⟨p, code, inH⟩).1

/-- Neeman 4.6.6 的策略终止。沿分支的每一轮使用当前茎的原测度，
    并选择原策略应答真正等于该分支值的合法出招。若在任何阶段都得不到
    稠密条件的茎，沿真实合法历史的序数秩将无穷下降。 -/
theorem prikry_ranked_strategy_dense_stem_l
    {ω X F J L G σ R e α H P D : M.Domain}
    (hw : M.IsOmega ω) (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) false ω e X F L G J σ R)
    (rank : Cg_rank_d ω X R α H) (wf : WellFounded M.mem)
    (start : Nat) (prefixAt value : Nat → M.Domain)
    (supports : Nat → Structure.{v}) (models : ∀ n, (supports n).Models ZF)
    (j : (n : Nat) → (supports n).Domain → M.Domain)
    (elementary : ∀ n, Pe_d (j n))
    (increasing : ∀ n a, ∃ b, j (n + 1) b = j n a)
    (omegaIn : ∀ n, start ≤ n → ∃ a, j n a = ω)
    (spaceIn : ∀ n, start ≤ n → ∃ a, j n a = F)
    (strategyIn : ∀ n, start ≤ n → ∃ a, j n a = σ)
    (valueIn : ∀ n, start ≤ n → ∃ b, j (n + 1) b = value n)
    (ground : K.Domain → M.Domain)
    (full : ∀ a y, M.mem y (ground a) ↔ ∃ t, K.mem t a ∧ ground t = y)
    (support : Nat → K.Domain → Prop)
    (trace : ∀ n a, (∃ b, j n b = ground a) ↔ support n a)
    (measure : Nat → K.Domain) (successors : Nat → M.Domain)
    (measureIn : ∀ n, start ≤ n → ∃ a, j n a = ground (measure n))
    (complete : ∀ n, start ≤ n → PrikryMeasureComplete_d (successors n) (ground (measure n)))
    (choices : ∀ n, start ≤ n → M.MemberSubset (ground (measure n)) X)
    (meet : ∀ n A, start ≤ n → K.mem A (measure n) → support n A → M.mem (value n) (ground A))
    (tracks : Nat → M.Domain → Prop)
    (initial : tracks start e) (rootIn : ∃ a, j start a = e)
    (turns : ∀ n h i m, tracks n h → Fn0_d i X h → M.SuccessorOf m i →
      M.mem i J ∧ ¬ M.mem m J)
    (moveLegal : ∀ n h A t, tracks n h →
      (¬ ∃ p C, M.mem p P ∧ M.mem p D ∧ KPair_d M p (prefixAt n) C) →
      M.mem A (ground (measure n)) → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h A → M.mem t L)
    (replyLegal : ∀ n h A x, tracks n h →
      (¬ ∃ p C, M.mem p P ∧ M.mem p D ∧ KPair_d M p (prefixAt n) C) →
      M.mem A (ground (measure n)) → PrikryReplyRow_d (kp_pair_l (ZF.modelsKP Z)) ω F σ h A x →
      M.mem x (successors n) ∧ M.mem x A)
    (nextTracks : ∀ n h A t u, tracks n h → M.mem A (ground (measure n)) →
      Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h A → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω u t (value n) → tracks (n + 1) u) :
    ∃ n, start ≤ n ∧ ∃ p C, M.mem p P ∧ M.mem p D ∧ KPair_d M p (prefixAt n) C := by
  classical
  let reaches (n : Nat) := ∃ p C, M.mem p P ∧ M.mem p D ∧ KPair_d M p (prefixAt n) C
  let Descends (a : M.Domain) : Prop :=
    ∀ n h, start ≤ n → M.mem h R → tracks n h →
      (∃ b, j n b = h) → Rd_entry_d h a H → ∃ m, start ≤ m ∧ reaches m
  have descend (a : M.Domain) : Descends a := by
    induction a using wf.induction with
    | h a ih =>
      intro n h hn hR track hIn hrank
      by_cases stop : reaches n
      · exact ⟨n, hn, stop⟩
      have hF := ((control.legal h).mp ((control.positions h).mp hR).1).1
      obtain ⟨A, t, u, hA, _, _, ht, _, move, reply, step, uIn⟩ :=
        prikry_supported_strategy_reply_l Z (models (n + 1))
          ground (j n) (j (n + 1)) (elementary n) (elementary (n + 1)) full
          (increasing n) (support n) (trace n) hw control.space control.strategy hF
          (choices n hn) (omegaIn n hn) (spaceIn n hn) (strategyIn n hn) hIn
          (measureIn n hn) (valueIn n hn) (complete n hn)
          (fun A y hA row => replyLegal n h A y track stop hA row)
          (fun A hA supportA => meet n A hn hA supportA)
      have moveIn : M.mem (ground A) (ground (measure n)) := (full _ _).mpr ⟨A, hA, rfl⟩
      obtain ⟨sub, proper, i, m, hi, hm, succ, hfun, tfun⟩ :=
        prikry_ranked_append_l Z control.space hF ht move step
      obtain ⟨own, opponent⟩ := turns n h i m track hfun succ
      have tR := control.step i h (ground A) t hi hR ((choices n hn) _ moveIn) hfun move
        (Or.inl ⟨own, moveLegal n h _ t track stop moveIn move⟩)
      have replyIn := (control.strategy.bound_l reply).2
      have uR := control.step m t (value n) u hm tR replyIn tfun step (Or.inr ⟨opponent, reply⟩)
      obtain ⟨b, _, brank⟩ := rank.function.2.1 u uR
      exact ih b (rank.proper h u a b hrank brank sub proper) (n + 1) u
        (Nat.le_trans hn (Nat.le_succ n)) uR (nextTracks n h _ t u track moveIn move step) uIn brank
  obtain ⟨a, _, aRank⟩ := rank.function.2.1 e control.root
  exact descend a start e (Nat.le_refl _) control.root initial rootIn aRank

end YesMetaZFC.SetTheory.LargeCardinal
