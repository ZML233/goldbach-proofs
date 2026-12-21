import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameControl

/-! # I 的可达茎及测度一选集

每个可达茎的选集取自一个实际控制局史。在未到达的茎取原测度的顶元。
这是模型内部的一张选择函数图。若在选集内取点，当前茎和其后继都由
同一个控制树读出，因而后继仍是可达茎。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate PrikryGameEvenHistory_d / prikry_game_even_history_m (A R H J s h) in M using Z.1 :=
  ⟪h ∈ R ∧ rd_entry0_sat_l(h, s, H) ∧ (∃ n ∈ J, Fn0_d(n, A, h))⟫

set_predicate PrikryGameReach_d / prikry_game_reach_m (A R H J s) in M using Z.1 :=
  ⟪∃ h, PrikryGameEvenHistory_d(A, R, H, J, s, h)⟫

private set_predicate PrikryGameChoose_d / prikry_game_choose_m (ω T A R H J σ s Y) in M using (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪(∃ h, PrikryGameEvenHistory_d(A, R, H, J, s, h) ∧ rd_entry0_sat_l(h, Y, σ)) ∨
    (¬ PrikryGameReach_d(A, R, H, J, s) ∧ PrikrySucc_d(ω, T, s, Y))⟫

variable {ω X S c U P D A F H J L G B W O e σ R : M.Domain}

private theorem prikry_game_turn_successor_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (hw : M.IsOmega ω) {n m h Y t : M.Domain}
    (hn : M.mem n ω) (hm : M.mem m ω) (fh : Fn0_d n A h)
    (ft : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t m A) (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h Y) :
    M.mem m J ↔ ¬ M.mem n J := by
  obtain ⟨m', n', ends⟩ := appended
  have em := ends.source.2.2.2.eq Z.1 ft.2.1
  have en := ends.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fh).2.1
  subst m' n'
  have atNext : M.mem m J ↔ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω m :=
    ⟨fun h => ((game.turns m).mp h).2, fun h => (game.turns m).mpr ⟨hm, h⟩⟩
  have atCurrent : M.mem n J ↔ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n :=
    ⟨fun h => ((game.turns n).mp h).2, fun h => (game.turns n).mpr ⟨hn, h⟩⟩
  exact atNext.trans ((gm_even_successor_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn ends.length_successor).trans
    (not_congr atCurrent).symm)

private theorem prikry_game_winning_move_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) true ω e A F L G J σ R) (hw : M.IsOmega ω)
    {h s Y : M.Domain} (history : PrikryGameEvenHistory_d A R H J s h)
    (choice : Rd_entry_d h Y σ) :
    ∃ m t, M.mem m ω ∧ ¬ M.mem m J ∧ M.mem t R ∧ Fn0_d m A t ∧
      Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h Y ∧ Rd_entry_d t s H ∧ PrikryGameMeasureMove_d U s Y := by
  obtain ⟨hR, hs, n, turn, fh⟩ := history
  have hn := ((game.turns n).mp turn).1
  have YA := (control.strategy.bound_l choice).2
  obtain ⟨m, t, hm, ft, appended⟩ :=
    ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn (fn0_function_l (ZF.modelsKP Z) fh) YA
  have ht := (game.space t).mpr ⟨m, hm, ft⟩
  have odd : ¬ M.mem m J := fun h => (prikry_game_turn_successor_l Z game hw hn hm fh ft appended).mp h turn
  obtain ⟨tR, ts, _, measured⟩ := game.control_move_l Z control hn hR fh turn YA ht appended hs choice
  exact ⟨m, t, hm, odd, tR, fn0_of_function_l (ZF.modelsKP Z) ft, appended, ts, measured⟩

/-- (kp_pair_l (ZF.modelsKP Z)) 的获胜策略到达的偶长历史不能读出稠密终止茎。 -/
theoremₛ PrikryGame_d.reachable_not_stop_l
    (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP Z)) true ω e A F L G J σ R) (hw : M.IsOmega ω)
    {s : M.Domain} (reached : PrikryGameReach_d A R H J s) : ¬ PrikryGameStop_d P D s := by
  intro stop
  obtain ⟨h, hR, stem, n, turn, fh⟩ := reached
  have legal := ((control.positions h).mp hR).1
  have hF := ((control.legal h).mp legal).1
  obtain ⟨Y, YA, choice⟩ := control.strategy.2.1 h hF
  have hn := ((game.turns n).mp turn).1
  obtain ⟨m, t, hm, ft, appended⟩ :=
    ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn (fn0_function_l (ZF.modelsKP Z) fh) YA
  have ht := (game.space t).mpr ⟨m, hm, ft⟩
  have tR := control.step n h Y t hn hR YA fh appended (Or.inr ⟨turn, choice⟩)
  obtain ⟨_, _, _, _, bad, _⟩ := game.stop_is_first_l Z hw hn legal ht fh turn appended stem stop
  exact bad (control.legal.current_l ((control.positions t).mp tR).1)

/-- 为每个茎选一个实际集合。从可达茎出发在选集内取点时，对应后继仍有偶长控制局史。 -/
theoremₛ PrikryGame_d.reachable_selector_l
    (C : M.Models ZFC)
    (game : PrikryGame_d (ZFC.models_zf_l C) ω X S c U P D A F H J L G B W O)
    (control : Cg_control_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) true ω e A F L G J σ R)
    {T Algebras : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X S)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T Algebras U) :
    ∃ K, M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) K ∧
      (∀ s, M.mem s T → ∃ V Y, Rd_entry_d s V U ∧ Rd_entry_d s Y K ∧ M.mem Y V) ∧
      ∀ s v x Y, PrikryGameReach_d A R H J s → M.mem v T →
        Rd_entry_d s Y K → M.mem x Y → Fseq_end_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω v s x →
        PrikryGameReach_d A R H J v := by
  classical
  let Z := ZFC.models_zf_l C
  let Kp := ZF.modelsKP Z
  let ι := kp_pair_l Kp
  let ρ : Env M 7 := ⟨fun i => [σ, J, H, R, A, T, ω].get i, fun _ => ω⟩
  let φ : BinarySchema 7 := ⟨closedₛ (prikry_game_choose_m
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)⟩
  have read s Y : φ.denote ρ s Y ↔ PrikryGameChoose_d Z ω T A R H J σ s Y :=
    readₛ prikry_game_choose_sat_l (Z := Z) Z ..
  obtain ⟨K, function, choices⟩ := ZFC.uniformize_formula_l ι C φ ρ (X := T) (Y := A) (by
    intro s hs
    by_cases reached : PrikryGameReach_d A R H J s
    · obtain ⟨h, history⟩ := reached
      have hF := ((control.legal h).mp ((control.positions h).mp history.1).1).1
      obtain ⟨Y, YA, choice⟩ := control.strategy.2.1 h hF
      exact ⟨Y, YA, (read s Y).mpr (Or.inl ⟨h, history, choice⟩)⟩
    · obtain ⟨Y, _, _, successors, _, _⟩ := pair.row s hs
      have sub : M.MemberSubset Y X := by
        intro x hx
        obtain ⟨v, hv, step⟩ := (successors x).mp hx
        obtain ⟨_, _, vf⟩ := (space v).mp (pair.tree.1 v hv)
        obtain ⟨_, _, ending⟩ := step
        exact vf.output_mem_of_pairMember ending.last_value
      exact ⟨Y, game.measureAlphabet Y sub, (read s Y).mpr (Or.inr ⟨reached, successors⟩)⟩)
  refine ⟨K, function.1, ?_, ?_⟩
  · intro s hs
    obtain ⟨Y, _, entry⟩ := function.2.2 s hs
    rcases (read s Y).mp (choices s Y entry) with ⟨h, history, choice⟩ | ⟨_, successors⟩
    · obtain ⟨_, _, _, _, _, _, _, _, measure⟩ :=
        prikry_game_winning_move_l Z game control hw history choice
      obtain ⟨V, row, large⟩ := measure
      exact ⟨V, Y, row, entry, large⟩
    · obtain ⟨Y', _, V, successors', _, row, measure⟩ := pair.row s hs
      have eq : Y' = Y := Z.1.eq_of_same_members Y' Y
        (fun x => (successors' x).trans (successors x).symm)
      exact ⟨V, Y, row, entry, eq ▸ measure.base.top⟩
  · intro s v x Y reached hv entry hx appended
    have xX : M.mem x X := by
      obtain ⟨_, _, vf⟩ := (space v).mp (pair.tree.1 v hv)
      obtain ⟨_, _, ending⟩ := appended
      exact vf.output_mem_of_pairMember ending.last_value
    rcases (read s Y).mp (choices s Y entry) with ⟨h, history, choice⟩ | ⟨none, _⟩
    · obtain ⟨m, t, hm, turn, tR, ft, moved, stem, _⟩ :=
        prikry_game_winning_move_l Z game control hw history choice
      have xA := game.alphabet x xX
      obtain ⟨n, u, hn, fu, replied⟩ :=
        ZF.fseq_end_exists_l ι Z hw hm (fn0_function_l Kp ft) xA
      have hu := (game.space u).mpr ⟨n, hn, fu⟩
      obtain ⟨uR, _, _, v', uv, advance⟩ :=
        game.control_reply_l Z control hm tR ft turn xA hu moved replied stem ⟨xX, hx⟩
      have eq := fseq_end_rebuild_l ι Z.1 advance appended
      have nJ := (prikry_game_turn_successor_l Z game hw hm hn ft fu replied).mpr turn
      exact ⟨u, uR, eq ▸ uv, n, nJ, fn0_of_function_l Kp fu⟩
    · exact (none reached).elim

end YesMetaZFC.SetTheory.LargeCardinal
