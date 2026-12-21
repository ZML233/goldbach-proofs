import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameNoFirstWin
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikrySupportCondition

/-! # II 的胜策、支撑与控制树秩

闭博弈决定性给出胜者，稠密性排除 I。胜策存在由同一个游戏的一阶
公式表达，所以可在含有游戏各集合的支撑模型中取策略，再运回原游戏。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)

private theorem prikry_second_winner_support_l
    (j : N.Domain → M.Domain) (elementary : Pe_d j)
    {ω A F J B W : N.Domain}
    (wins : ∃ σ, Cg_win_d (kp_pair_l (ZF.modelsKP Z)) false (j ω) (j A) (j F) (j J) (j B) (j W) σ) :
    ∃ σ, Cg_win_d (kp_pair_l (ZF.modelsKP Z)) false (j ω) (j A) (j F) (j J) (j B) (j W) (j σ) := by
  let ρ : Env N 6 := ⟨fun i => [W, B, J, F, A, ω].get i, fun _ => ω⟩
  let φ : Formula 1 7 := cg_win_m false (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := cg_win_closed_l false _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  have read (η : Env M 7) : Formula.satisfies η φ ↔
      Cg_win_d (kp_pair_l (ZF.modelsKP Z)) false (η.bound 6) (η.bound 5) (η.bound 4) (η.bound 3)
        (η.bound 2) (η.bound 1) (η.bound 0) := by
    exact cg_win_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 false η _ _ _ _ _ _ _
  obtain ⟨σ, win⟩ := wins
  have existence : Formula.satisfies (image_env_l j ρ) (.existsE φ) :=
    (Formula.satisfies_exists_iff _ _).mpr
      ⟨σ, (read ((image_env_l j ρ).push σ)).mpr win⟩
  obtain ⟨σ₀, source⟩ :=
    (Formula.satisfies_exists_iff ρ φ).mp ((elementary (.existsE φ) closed ρ).mpr existence)
  have target := (elementary φ closed (ρ.push σ₀)).mp source
  rw [image_env_push_l] at target
  exact ⟨σ₀, (read ((image_env_l j ρ).push (j σ₀))).mp target⟩

/-- 选取处在给定支撑中的原 II 胜策，再在实际合法历史中形成控制树和秩。 -/
theoremₛ PrikryGame_d.supported_II_control_l (C : M.Models ZFC)
    {ω X S T Algebras U c P Q D A F H J L G B W O : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X S)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T Algebras U)
    (hc : M.mem c T)
    (game : PrikryGame_d (ZFC.models_zf_l C) ω X S c U P D A F H J L G B W O)
    (members : ∀ p, M.mem p P ↔ ∃ d E, KPair_d M p d E ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T U d E)
    (order : ∀ p q, Entry_d M p q Q ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (dense : ∀ p, M.mem p P → ∃ r, Below_d M P Q P r p ∧ M.mem r D)
    (j : N.Domain → M.Domain) (elementary : Pe_d j)
    (omegaIn : ∃ a, j a = ω) (alphabetIn : ∃ a, j a = A) (historiesIn : ∃ a, j a = F)
    (turnsIn : ∃ a, j a = J) (runsIn : ∃ a, j a = B) (payoffIn : ∃ a, j a = W) :
    ∃ e σ R α ranks, (∀ x, ¬ M.mem x e) ∧ (∃ a, j a = σ) ∧
      Cg_control_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) false ω e A F L G J σ R ∧
      Cg_rank_d ω A R α ranks := by
  let Z := ZFC.models_zf_l C
  let ι := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨_, _, _, _, body⟩ := game.payoff
  obtain ⟨a, aA⟩ := game.nonempty
  have det := cg_tree_det_l C (J := J) hw game.space game.runs body aA
  have wins : ∃ σ, Cg_win_d ι false ω A F J B W σ := by
    rcases det with ⟨σ, first⟩ | second
    · exact (PrikryGame_d.playerI_cannot_win_l C hw space pair hc game members order dense first).elim
    · exact second
  obtain ⟨o, ho⟩ := omegaIn
  obtain ⟨a₀, ha⟩ := alphabetIn
  obtain ⟨f₀, hf⟩ := historiesIn
  obtain ⟨t₀, ht⟩ := turnsIn
  obtain ⟨b₀, hb⟩ := runsIn
  obtain ⟨w₀, hW⟩ := payoffIn
  have moved : ∃ σ, Cg_win_d ι false (j o) (j a₀) (j f₀) (j t₀) (j b₀) (j w₀) σ := by
    simpa only [ho, ha, hf, ht, hb, hW] using wins
  obtain ⟨σ₀, reflected⟩ := prikry_second_winner_support_l Z j elementary moved
  have win : Cg_win_d ι false ω A F J B W (j σ₀) := by
    simpa only [ho, ha, hf, ht, hb, hW] using reflected
  obtain ⟨e, he, _⟩ := hw.1.1
  have root := (game.root_l Z hw he).1
  obtain ⟨R, control⟩ := cg_control_l Z hw he game.space game.legal root game.runs game.payoff win
  obtain ⟨α, ranks, rank⟩ :=
    control.rank_l Z hw (ZFC.dc_l ι C hw) game.runs game.payoff win
  exact ⟨e, j σ₀, R, α, ranks, he, ⟨σ₀, rfl⟩, control, rank⟩

end YesMetaZFC.SetTheory.LargeCardinal
