import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameReach
import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikryStrategyReply

/-! # 沿分支使用 II 的策略

从带支撑的偶长控制局史出发，用原部分测度寻找使 II 应答等于指定分支
值的合法手。两次追加均在原控制树中，茎读回恰好延长一个分支坐标。
同一控制树的序数秩因此给出稠密终止茎。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} {K : Structure.{w}} (Z : M.Models ZF)

variable {ω X S T Algebras U P D c A F H J L G B W O e σ R : M.Domain}

private theorem prikry_game_appended_turn_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O) (hw : M.IsOmega ω)
    {n h Y t : M.Domain} (hn : M.mem n ω) (fh : Fn0_d n A h) (ht : M.mem t F)
    (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h Y) :
    ∃ m, M.mem m ω ∧ Fn0_d m A t ∧ (M.mem m J ↔ ¬ M.mem n J) := by
  obtain ⟨m, i, ends⟩ := appended
  have eq := ends.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fh).2.1
  subst i
  obtain ⟨k, hk, ft⟩ := (game.space t).mp ht
  have eq := ft.2.1.eq Z.1 ends.source.2.2.2
  subst k
  have here : M.mem n J ↔ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n :=
    ⟨fun a => ((game.turns n).mp a).2, fun a => (game.turns n).mpr ⟨hn, a⟩⟩
  have there : M.mem m J ↔ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω m :=
    ⟨fun a => ((game.turns m).mp a).2, fun a => (game.turns m).mpr ⟨hk, a⟩⟩
  exact ⟨m, hk, fn0_of_function_l (ZF.modelsKP Z) ft,
    there.trans ((gm_even_successor_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn ends.length_successor).trans (not_congr here).symm)⟩

private theorem prikry_game_second_reply_legal_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) false ω e A F L G J σ R) (hw : M.IsOmega ω)
    {n h s Y x : M.Domain} (hR : M.mem h R) (stem : Rd_entry_d h s H)
    (fn : Fn0_d n A h) (turn : M.mem n J) (letter : M.mem Y A)
    (active : ¬ PrikryGameStop_d P D s) (move : PrikryGameMeasureMove_d U s Y)
    (row : PrikryReplyRow_d (kp_pair_l (ZF.modelsKP Z)) ω F σ h Y x) : M.mem x Y := by
  obtain ⟨t, ht, played, choice⟩ := row
  have hn := ((game.turns n).mp turn).1
  obtain ⟨m, hm, ft, switched⟩ := prikry_game_appended_turn_l Z game hw hn fn ht played
  obtain ⟨tR, ts, _, _⟩ := game.control_move_l Z control hn hR fn turn letter ht played stem ⟨active, move⟩
  have xA := (control.strategy.bound_l choice).2
  obtain ⟨k, u, hk, fu, replied⟩ :=
    ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm (fn0_function_l (ZF.modelsKP Z) ft) xA
  have hu := (game.space u).mpr ⟨k, hk, fu⟩
  exact (game.control_reply_l Z control hm tR ft (fun h => switched.mp h turn)
    xA hu played replied ts choice).2.2.1

/-- II 的控制树秩沿原分支严格下降，除非读回一项属于原稠密集的条件。 -/
theorem prikry_branch_reaches_dense_l
    {α ranks : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω S T Algebras U)
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) false ω e A F L G J σ R)
    (rank : Cg_rank_d ω A R α ranks) (wf : WellFounded M.mem)
    (empty : ∀ x, ¬ M.mem x e)
    (start : Nat) (prefixAt value : Nat → M.Domain) (initial : c = prefixAt start)
    (nodes : ∀ n, start ≤ n → M.mem (prefixAt n) T)
    (branchStep : ∀ n, start ≤ n → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω (prefixAt (n + 1)) (prefixAt n) (value n))
    (supports : Nat → Structure.{v}) (models : ∀ n, (supports n).Models ZF)
    (j : (n : Nat) → (supports n).Domain → M.Domain) (elementary : ∀ n, Pe_d (j n))
    (increasing : ∀ n, start ≤ n → ∀ a, ∃ b, j (n + 1) b = j n a)
    (rootIn : ∃ a, j start a = e)
    (omegaIn : ∀ n, start ≤ n → ∃ a, j n a = ω)
    (spaceIn : ∀ n, start ≤ n → ∃ a, j n a = F)
    (strategyIn : ∀ n, start ≤ n → ∃ a, j n a = σ)
    (valueIn : ∀ n, start ≤ n → ∃ a, j (n + 1) a = value n)
    (ground : K.Domain → M.Domain)
    (full : ∀ U y, M.mem y (ground U) ↔ ∃ Y, K.mem Y U ∧ ground Y = y)
    (support : Nat → K.Domain → Prop)
    (trace : ∀ n, start ≤ n → ∀ a, (∃ b, j n b = ground a) ↔ support n a)
    (measure : Nat → K.Domain)
    (measured : ∀ n, start ≤ n → Rd_entry_d (prefixAt n) (ground (measure n)) U)
    (measureIn : ∀ n, start ≤ n → ∃ a, j n a = ground (measure n))
    (complete : ∀ n, start ≤ n → ∀ Y, PrikrySucc_d (kp_pair_l (ZF.modelsKP Z)) ω T (prefixAt n) Y →
      PrikryMeasureComplete_d Y (ground (measure n)))
    (hit : ∀ n, start ≤ n → ∀ Y, K.mem Y (measure n) → support n Y → M.mem (value n) (ground Y)) :
    ∃ n, start ≤ n ∧ PrikryGameStop_d P D (prefixAt n) := by
  classical
  let Descends (a : M.Domain) : Prop :=
    ∀ n h, start ≤ n → PrikryGameEvenHistory_d A R H J (prefixAt n) h →
      (∃ b, j n b = h) → Rd_entry_d h a ranks → ∃ m, start ≤ m ∧ PrikryGameStop_d P D (prefixAt m)
  have descend (a : M.Domain) : Descends a := by
    induction a using wf.induction with
    | h a ih =>
      intro n h after even hIn hRank
      by_cases stop : PrikryGameStop_d P D (prefixAt n)
      · exact ⟨n, after, stop⟩
      obtain ⟨hR, stem, i, turn, fh⟩ := even
      have hi := ((game.turns i).mp turn).1
      have hF := ((control.legal h).mp ((control.positions h).mp hR).1).1
      obtain ⟨Succ, _, V, successors, _, row, measureV⟩ := pair.row (prefixAt n) (nodes n after)
      have eq := pair.measures.2 (prefixAt n) V (ground (measure n)) row (measured n after)
      subst V
      have succAlphabet y (hy : M.mem y Succ) : M.mem y X := by
        obtain ⟨s, hs, last⟩ := (successors y).mp hy
        obtain ⟨_, _, fs⟩ := (space s).mp (pair.tree.1 s hs)
        obtain ⟨_, _, ending⟩ := last
        exact fs.output_mem_of_pairMember ending.last_value
      have choices : M.MemberSubset (ground (measure n)) A :=
        fun Y inY => game.measureAlphabet Y (fun x hx => succAlphabet x (measureV.base.bounds Y inY x hx))
      have legal Y x (inY : M.mem Y (ground (measure n))) (reply : PrikryReplyRow_d (kp_pair_l (ZF.modelsKP Z)) ω F σ h Y x) :
          M.mem x Succ ∧ M.mem x Y := by
        have member := prikry_game_second_reply_legal_l Z game control hw hR stem fh turn
          (choices Y inY) stop ⟨ground (measure n), measured n after, inY⟩ reply
        exact ⟨measureV.base.bounds Y inY x member, member⟩
      obtain ⟨Y, t, u, hY, _, _, tF, uF, played, reply, replied, uIn⟩ :=
        prikry_supported_strategy_reply_l Z (models (n + 1))
          ground (j n) (j (n + 1)) (elementary n) (elementary (n + 1))
          full (increasing n after) (support n) (trace n after) hw game.space control.strategy hF
          choices (omegaIn n after) (spaceIn n after) (strategyIn n after) hIn (measureIn n after)
          (valueIn n after) (complete n after Succ successors) legal (hit n after)
      have YV : M.mem (ground Y) (ground (measure n)) := (full _ _).mpr ⟨Y, hY, rfl⟩
      obtain ⟨tR, ts, _, _⟩ := game.control_move_l Z control hi hR fh turn (choices _ YV) tF
        played stem ⟨stop, ground (measure n), measured n after, YV⟩
      obtain ⟨m, hm, ft, switched⟩ := prikry_game_appended_turn_l Z game hw hi fh tF played
      have odd : ¬ M.mem m J := fun h => switched.mp h turn
      obtain ⟨uR, _, _, next, nextStem, endNext⟩ :=
        game.control_reply_l Z control hm tR ft odd (control.strategy.bound_l reply).2
          uF played replied ts reply
      obtain ⟨k, _, fu, switchedBack⟩ := prikry_game_appended_turn_l Z game hw hm ft uF replied
      have eq := fseq_end_rebuild_l (kp_pair_l (ZF.modelsKP Z)) Z.1 endNext (branchStep n after)
      have nextEven : PrikryGameEvenHistory_d A R H J (prefixAt (n + 1)) u :=
        ⟨uR, eq ▸ nextStem, k, switchedBack.mpr odd, fu⟩
      obtain ⟨b, _, tRank⟩ := rank.function.2.1 t tR
      obtain ⟨d, _, uRank⟩ := rank.function.2.1 u uR
      have ba := rank.decrease h t a b hRank tRank ((tb_step_l Z hw game.space hF tF).mpr ⟨_, played⟩)
      have db := rank.decrease t u b d tRank uRank ((tb_step_l Z hw game.space tF uF).mpr ⟨_, replied⟩)
      have da := (rank.ordinal.mem (rank.function.bound_l hRank).2).transitive b ba d db
      exact ih d da (n + 1) u (Nat.le_trans after (Nat.le_succ n)) nextEven uIn uRank
  obtain ⟨z, hz, zw⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members z e (fun x => iff_of_false (hz x) (empty x))
  have eJ := (game.turns e).mpr ⟨eq ▸ zw, gm_even_zero_l (kp_pair_l (ZF.modelsKP Z)) Z hw empty⟩
  have stem : Rd_entry_d e (prefixAt start) H := initial ▸ (game.root_l Z hw empty).2
  have first : PrikryGameEvenHistory_d A R H J (prefixAt start) e :=
    ⟨control.root, stem, e, eJ, fn0_of_function_l (ZF.modelsKP Z) (ds_empty_fun_l (kp_pair_l (ZF.modelsKP Z)) empty)⟩
  obtain ⟨a, _, rootRank⟩ := rank.function.2.1 e control.root
  exact descend a start e (Nat.le_refl _) first rootIn rootRank

end YesMetaZFC.SetTheory.LargeCardinal
