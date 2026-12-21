import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.Descriptive.Game.GameAttemptRank
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameStem
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryCondition

/-! # Prikry 开博弈的合法历史和收益

I 在偶数轮提交当前茎的测度一集合，II 在奇数轮从刚提交的集合中取点。
若读回的茎已有稠密条件，则下一次 I 出招失败。首次违规收益将此失败
判给 II，同时保留较早非法走法的原胜负。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate PrikryGameStop_d / prikry_game_stop_m (P D s) in M using Z.1 :=
  ⟪∃ p ∈ P, p ∈ D ∧ (∃ C, kpair0_sat_l(p, s, C))⟫

set_predicate PrikryGameMeasureMove_d / prikry_game_measure_move_m (U s Y) in M using Z.1 :=
  ⟪∃ V, rd_entry0_sat_l(s, V, U) ∧ Y ∈ V⟫

set_predicate PrikryGameCheck_d / prikry_game_check_m (ω A X H J U P D t) in M using (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪(∀ z, z ∉ t) ∨ (∃ h x n s,
    fseq_end_sat_l(ω, t, h, x) ∧ Fn0_d(n, A, h) ∧ rd_entry0_sat_l(h, s, H) ∧
    ((n ∈ J ∧ ¬ PrikryGameStop_d(P, D, s) ∧ PrikryGameMeasureMove_d(U, s, x)) ∨
      (n ∉ J ∧ x ∈ X ∧ (∃ q Y, fseq_end_sat_l(ω, h, q, Y) ∧ x ∈ Y))))⟫

structure PrikryGame_d (ω X S c U P D A F H J L G B W O : M.Domain) : Prop where
  alphabet : M.MemberSubset X A
  measureAlphabet : ∀ Y, M.MemberSubset Y X → M.mem Y A
  nonempty : ∃ a, M.mem a A
  space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A F
  stems : Fn0_d F S H
  atRoot : ∀ e s, (∀ x, ¬ M.mem x e) → Rd_entry_d e s H → s = c
  appendStem : ∀ n h x t s v, Fn0_d n A h → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h x →
    Rd_entry_d h s H → Rd_entry_d t v H →
    (Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n → v = s) ∧ (¬ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n → M.mem x X → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω v s x)
  turns : ∀ n, M.mem n J ↔ M.mem n ω ∧ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n
  checks : ∀ t, M.mem t L ↔ M.mem t F ∧ PrikryGameCheck_d Z ω A X H J U P D t
  legal : Cg_legal_d (M := M) F L G
  runs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) B ω A
  payoff : Cg_payoff_d ω A F L J B W
  complement : ∀ f, M.mem f O ↔ M.mem f B ∧ ¬ M.mem f W
  opened : Open_d F B O

/-- 从指定有限列空间、初始茎、测度图和稠密集构造图 17 的对象模型博弈。 -/
theoremₛ prikry_game_l {ω X S c U P D : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S) (hc : M.mem c S) :
    ∃ A F H J L G B W O, PrikryGame_d Z ω X S c U P D A F H J L G B W O := by
  obtain ⟨Q, power⟩ := ZF.exists_powerSet Z X
  obtain ⟨A, alphabet⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) X Q
  have dummy : M.mem X A := (alphabet X).mpr (Or.inr ((power X).mpr (fun _ h => h)))
  have hd : ¬ M.mem X X := KP.mem_irrefl_d (ZF.modelsKP Z) X
  obtain ⟨F, histories⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw A
  obtain ⟨_, H, stems, _, root, append⟩ := prikry_game_stem_map_l Z hw space histories hc dummy hd
  obtainₛ J, turns := ⟪n ∈ ω | Gm_even_d(ω, n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ L, checks := ⟪t ∈ F | PrikryGameCheck_d(ω, A, X, H, J, U, P, D, t)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨G, legal, _⟩ := cg_legal_l (ZF.modelsKP Z) F L
  obtainₛ B, runs := ⟪ω ⟶ A⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨W, O, payoff, complement, opened⟩ := cg_payoff_l Z ω A F L J B
  exact ⟨A, F, H, J, L, G, B, W, O, fun x hx => (alphabet x).mpr (Or.inl hx),
    fun Y sub => (alphabet Y).mpr (Or.inr ((power Y).mpr sub)), ⟨X, dummy⟩,
    histories, stems, root, append, turns, checks, legal, runs, payoff, complement, opened⟩

variable {ω X S c U P D A F H J L G B W O : M.Domain}

theoremₛ PrikryGame_d.root_l (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (hw : M.IsOmega ω) {e : M.Domain} (he : ∀ x, ¬ M.mem x e) :
    M.mem e G ∧ Rd_entry_d e c H := by
  obtain ⟨z, hz, zw⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members z e (fun x => iff_of_false (hz x) (he x))
  have ew : M.mem e ω := eq ▸ zw
  have eF := (game.space e).mpr ⟨e, ew, ds_empty_fun_l (kp_pair_l (ZF.modelsKP Z)) he⟩
  obtain ⟨s, _, es⟩ := game.stems.2.1 e eF
  have eq := game.atRoot e s he es
  subst s
  refine ⟨(game.legal e).mpr ⟨eF, fun q hq sub => ?_⟩, es⟩
  exact (game.checks q).mpr ⟨hq, Or.inl (fun x hx => he x (sub x hx))⟩

/-- 对实际追加局史，检查集逐项读出原茎、原测度与上一手给出的集合。 -/
theoremₛ PrikryGame_d.check_append_l (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    {h x n t s : M.Domain} (ht : M.mem t F) (fh : Fn0_d n A h)
    (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h x) (stem : Rd_entry_d h s H) :
    M.mem t L ↔
      (M.mem n J ∧ ¬ PrikryGameStop_d P D s ∧ PrikryGameMeasureMove_d U s x) ∨
      (¬ M.mem n J ∧ M.mem x X ∧ (∃ q Y, Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω h q Y ∧ M.mem x Y)) := by
  refine ⟨fun hL => ?_, fun rule => (game.checks t).mpr ⟨ht, Or.inr ⟨h, x, n, s, appended, fh, stem, rule⟩⟩⟩
  rcases ((game.checks t).mp hL).2 with empty | ⟨h', x', m, s', append', fh', stem', rules⟩
  · obtain ⟨_, _, endt⟩ := appended
    obtain ⟨p, _, hp⟩ := endt.last_value
    exact (empty p hp).elim
  · obtain ⟨eh, ex⟩ := fseq_end_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 append' appended
    subst h' x'
    have em := fh'.domain_eq_l Z.1 fh
    have es := (fn0_function_l (ZF.modelsKP Z) game.stems).1.2 h s' s stem' stem
    subst m s'
    exact rules

/-- 在 (kp_pair_l (ZF.modelsKP Z)) 的回合前若当前茎已命中稠密集，则在原检查集中任何继续出招
    都给出 (kp_pair_l (ZF.modelsKP Z)) 的首次违规证据。 -/
theoremₛ PrikryGame_d.stop_is_first_l (game : PrikryGame_d Z ω X S c U P D A F H J L G B W O)
    (hw : M.IsOmega ω) {h x n t s : M.Domain} (hn : M.mem n ω)
    (legal : M.mem h G) (ht : M.mem t F) (fh : Fn0_d n A h) (turn : M.mem n J)
    (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h x) (stem : Rd_entry_d h s H)
    (stop : PrikryGameStop_d P D s) : Cg_first_d ω A F L n t := by
  have bad : ¬ M.mem t L := fun hL =>
    ((game.check_append_l Z ht fh appended stem).mp hL).elim
      (fun h => h.2.1 stop) (fun h => h.1 turn)
  obtain ⟨m, i, ends⟩ := appended
  have hf := fn0_function_l (ZF.modelsKP Z) fh
  have eq := ends.prefix_sequence.2.2.2.eq Z.1 hf.2.1
  subst i
  obtain ⟨l, _, ft⟩ := (game.space t).mp ht
  have eq := ft.2.1.eq Z.1 ends.source.2.2.2
  subst l
  exact ⟨m, ends.source.1, fn0_of_function_l (ZF.modelsKP Z) ft,
    ends.length_successor, bad, fun q hq qt tq => ((game.legal h).mp legal).2 q hq
      (ds_before_end_l Z hw game.space hn hf ⟨m, n, ends⟩ hq qt tq)⟩

end YesMetaZFC.SetTheory.LargeCardinal
