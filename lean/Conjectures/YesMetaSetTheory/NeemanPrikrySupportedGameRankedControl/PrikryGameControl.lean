import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameRules

/-! # 控制局史中的原测度选择和原茎延长

在 I 控制的局史中读其原策略值，在 II 控制的局史中使用当前茎的原测度。
第二手从同一个已提交的集合取点。每次都在实际控制树上取后继，并用
同一张读回图回到原树的节点。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {b : Bool} {ω X S c U P D A F H J L G B W O e σ R : M.Domain}

/-- 出招后茎保持原值。(kp_pair_l (ZF.modelsKP Z)) 使用其实际策略时，合法性同时排除稠密终止，
    并从原测度图读出策略值的测度一证据。 -/
theoremₛ PrikryGame_d.control_move_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) b ω e A F L G J σ R)
    {h Y n t s : M.Domain} (hn : M.mem n ω) (hR : M.mem h R)
    (fh : Fn0_d n A h) (turn : M.mem n J) (move : M.mem Y A)
    (ht : M.mem t F) (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h Y) (stem : Rd_entry_d h s H)
    (rule : if b then Rd_entry_d h Y σ else
      ¬ PrikryGameStop_d P D s ∧ PrikryGameMeasureMove_d U s Y) :
    M.mem t R ∧ Rd_entry_d t s H ∧ ¬ PrikryGameStop_d P D s ∧
      PrikryGameMeasureMove_d U s Y := by
  have check := game.check_append_l Z ht fh appended stem
  have tR : M.mem t R := by
    cases b
    · exact control.step n h Y t hn hR move fh appended
        (Or.inl ⟨turn, check.mpr (Or.inl ⟨turn, rule⟩)⟩)
    · exact control.step n h Y t hn hR move fh appended (Or.inr ⟨turn, rule⟩)
  have tL := control.legal.current_l ((control.positions t).mp tR).1
  have info := ((check.mp tL).resolve_right (fun r => r.1 turn)).2
  obtain ⟨v, _, tv⟩ := game.stems.2.1 t ht
  have eq := (game.appendStem n h Y t s v fh appended stem tv).1 ((game.turns n).mp turn).2
  exact ⟨tR, eq ▸ tv, info⟩

/-- 实际应答读回上一手的原集合并延长原茎。II 在自己的控制树中取其
    原策略应答时，成员性从获胜控制树本身的合法性获得。 -/
theoremₛ PrikryGame_d.control_reply_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) b ω e A F L G J σ R)
    {h Y t n x u s : M.Domain} (hn : M.mem n ω) (tR : M.mem t R)
    (ft : Fn0_d n A t) (turn : ¬ M.mem n J) (letter : M.mem x A)
    (hu : M.mem u F) (played : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h Y)
    (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω u t x) (stem : Rd_entry_d t s H)
    (rule : if b then M.mem x X ∧ M.mem x Y else Rd_entry_d t x σ) :
    M.mem u R ∧ M.mem x X ∧ M.mem x Y ∧
      ∃ v, Rd_entry_d u v H ∧ Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω v s x := by
  have check := game.check_append_l Z hu ft appended stem
  have uR : M.mem u R := by
    cases b
    · exact control.step n t x u hn tR letter ft appended (Or.inr ⟨turn, rule⟩)
    · exact control.step n t x u hn tR letter ft appended
        (Or.inl ⟨turn, check.mpr (Or.inr ⟨turn, rule.1, h, Y, played, rule.2⟩)⟩)
  have uL := control.legal.current_l ((control.positions u).mp uR).1
  obtain ⟨_, hx, q, V, last, inV⟩ := (check.mp uL).resolve_left (fun r => turn r.1)
  have eq := (fseq_end_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 last played).2
  obtain ⟨v, _, uv⟩ := game.stems.2.1 u hu
  have odd : ¬ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n := fun even => turn ((game.turns n).mpr ⟨hn, even⟩)
  exact ⟨uR, hx, eq ▸ inV, v, uv, (game.appendStem n t x u s v ft appended stem uv).2 odd hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
