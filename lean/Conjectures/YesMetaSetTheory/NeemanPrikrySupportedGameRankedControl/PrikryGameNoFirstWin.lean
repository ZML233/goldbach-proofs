import YesMetaZFC.SetTheory.Descriptive.Tree.RetractionFixed
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameReach
import Conjectures.YesMetaSetTheory.NeemanPrikryStrategyDenseStem.PrikryStrategyCondition

/-! # Claim 4.6.7：I 无获胜策略

沿选集策略的每个可达原茎在实际 I 控制树上有一个偶长历史。把该性质
在原有限茎空间上归纳，再由稠密性找到一个 I 无法继续行动的茎。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate PrikryGamePrefixReach_d / prikry_game_prefix_reach_m
    (T c t A R H J s) in M using Z.1 :=
  ⟪s ∈ T → c ⊆ s → s ⊆ t → PrikryGameReach_d(A, R, H, J, s)⟫

private theorem prikry_game_strategy_reaches_l
    {ω X S T c t A R H J K : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (tree : Tree_d S T) (hc : M.mem c T) (ht : M.mem t T) (ct : M.MemberSubset c t)
    (root : PrikryGameReach_d A R H J c)
    (rules : PrikryStrategyNode_d (kp_pair_l (ZF.modelsKP Z)) ω T c K t)
    (advance : ∀ s v x Y, PrikryGameReach_d A R H J s → M.mem v T →
      Rd_entry_d s Y K → M.mem x Y → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω v s x →
      PrikryGameReach_d A R H J v) : PrikryGameReach_d A R H J t := by
  classical
  rcases rules with tc | ⟨_, rules⟩
  · have eq := Z.1.eq_of_same_members c t (fun x => ⟨ct x, tc x⟩)
    exact eq ▸ root
  let ρ : Env M 7 := ⟨fun i => [J, H, R, A, t, c, T].get i, fun _ => c⟩
  let φ : UnarySchema 7 := ⟨closedₛ (prikry_game_prefix_reach_m
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)⟩
  have read s : φ.denote ρ s ↔ PrikryGamePrefixReach_d T c t A R H J s :=
    readₛ prikry_game_prefix_reach_sat_l Z ..
  have reached := history_ind_l Z hw space φ ρ (by
    intro s empty
    apply (read s).mpr
    intro _ cs _
    have eq := Z.1.eq_of_same_members c s
      (fun x => iff_of_false (fun hx => empty x (cs x hx)) (empty x))
    exact eq ▸ root) (by
    intro s v x hs hv _ ending previous
    apply (read v).mpr
    intro vT cv vt
    by_cases vc : M.MemberSubset v c
    · have eq := Z.1.eq_of_same_members c v (fun x => ⟨cv x, vc x⟩)
      exact eq ▸ root
    · have sv := Fseq_end_d.subset_l (kp_pair_l (ZF.modelsKP Z)) ending
      have sT := tree.2 v vT s hs sv
      obtain ⟨n, hn, fs⟩ := (space s).mp hs
      have cs := ds_before_end_l Z hw space hn fs ending (tree.1 c hc) cv vc
      have st : M.MemberSubset s t := fun x hs => vt x (sv x hs)
      have before := (read s).mp previous sT cs st
      obtain ⟨Y, choose, member⟩ := rules s sT v vT cs vt x ending
      exact advance s v x Y before vT choose member ending)
  exact (read t).mp (reached t (tree.1 t ht)) ht ct (fun _ hx => hx)

/-- Claim 4.6.7。(kp_pair_l (ZF.modelsKP Z)) 的胜策给出一个力迫条件。稠密加强的茎仍读回原游戏的
    控制局史，但该茎已经终止，矛盾。 -/
theoremₛ PrikryGame_d.playerI_cannot_win_l (C : M.Models ZFC)
    {ω X S T Algebras U c P Q D A F H J L G B W O σ : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X S)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T Algebras U)
    (hc : M.mem c T)
    (game : PrikryGame_d (ZFC.models_zf_l C) ω X S c U P D A F H J L G B W O)
    (members : ∀ p, M.mem p P ↔ ∃ d E, KPair_d M p d E ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T U d E)
    (order : ∀ p q, Entry_d M p q Q ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (dense : ∀ p, M.mem p P → ∃ r, Below_d M P Q P r p ∧ M.mem r D) :
    ¬ Cg_win_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) true ω A F J B W σ := by
  let Z := ZFC.models_zf_l C
  let Kp := ZF.modelsKP Z
  let ι := kp_pair_l Kp
  intro win
  obtain ⟨e, he, heω⟩ := hw.1.1
  obtain ⟨eG, ec⟩ := game.root_l Z hw he
  obtain ⟨R, control⟩ :=
    cg_control_l Z hw he game.space game.legal eG game.runs game.payoff win
  have eJ := (game.turns e).mpr ⟨heω, gm_even_zero_l ι Z hw he⟩
  have first : PrikryGameReach_d A R H J c :=
    ⟨e, control.root, ec, e, eJ, fn0_of_function_l Kp (ds_empty_fun_l ι he)⟩
  obtain ⟨K, function, large, advance⟩ :=
    PrikryGame_d.reachable_selector_l C game control hw space pair
  obtain ⟨p, t, E, hp, hd, code, ct, rules⟩ :=
    prikry_strategy_dense_stem_l Z hw space pair hc function (fun s hs _ => large s hs)
      members order dense
  obtain ⟨t', E', other, condition⟩ := (members p).mp hp
  have eq := (kpair_injective_l M other code).1
  have ht : M.mem t T := eq ▸ condition.1.2.1 t' condition.1.2.2.1
  have reached := prikry_game_strategy_reaches_l Z hw space pair.tree hc ht ct first rules advance
  exact game.reachable_not_stop_l Z control hw reached ⟨p, hp, hd, E, code⟩

end YesMetaZFC.SetTheory.LargeCardinal
