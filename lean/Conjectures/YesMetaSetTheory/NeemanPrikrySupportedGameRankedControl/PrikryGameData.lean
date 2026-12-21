import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameRules

/-! # 图 17 的原语言游戏数据

一阶矩阵逐项读取实际的字母表、局史、茎图、轮次、合法性检查、完整对局和收益集。
读回时保留原 Prikry 游戏的全部规则。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)


private set_predicate PrikryGameFields_d / prikry_game_fields_m
    (ω X S c U P D A F H J L G B W O) in M using Z, (kp_pair_l (ZF.modelsKP Z)), Z.1
    satisfies prikry_game_fields_read_l :=
  ⟪X ⊆ A ∧
    (∀ Y, Y ⊆ X → Y ∈ A) ∧
    (∃ a, a ∈ A) ∧
    fseq_space_sat_l(ω, A, F) ∧ Fn0_d(F, S, H) ∧
    (∀ e s, (∀ x, x ∉ e) → rd_entry0_sat_l(e, s, H) →
      Formula.satisfies_extensionalEq_iff_eq(s, c)) ∧
    (∀ n h x t s v, Fn0_d(n, A, h) → fseq_end_sat_l(ω, t, h, x) →
      rd_entry0_sat_l(h, s, H) → rd_entry0_sat_l(t, v, H) →
      (Gm_even_d(ω, n) → Formula.satisfies_extensionalEq_iff_eq(v, s)) ∧
      (¬ Gm_even_d(ω, n) → x ∈ X → fseq_end_sat_l(ω, v, s, x))) ∧
    (∀ n, n ∈ J ↔ n ∈ ω ∧ Gm_even_d(ω, n)) ∧
    (∀ t, t ∈ L ↔ t ∈ F ∧ PrikryGameCheck_d(ω, A, X, H, J, U, P, D, t)) ∧
    Cg_legal_d(F, L, G) ∧ Formula.satisfies_isFunctionSpace_iff(B, ω, A) ∧
    Cg_payoff_d(ω, A, F, L, J, B, W) ∧
    (∀ f, f ∈ O ↔ f ∈ B ∧ f ∉ W) ∧ Open_d(F, B, O)⟫

/-- 前七个参数依次为 ω、原字母表、茎空间、初始茎、测度图、力迫和稠密集。
    随后九个坐标与实际游戏构造的见证顺序相同。 -/
noncomputable def prikry_game_data_m : Formula 1 16 :=
  prikry_game_fields_m (.bound 15) (.bound 14) (.bound 13) (.bound 12)
    (.bound 11) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theorem prikry_game_data_closed_l : prikry_game_data_m.FreeClosed := by
  unfold prikry_game_data_m
  apply prikry_game_fields_m_freeClosed <;> rfl

/-- 满足矩阵等价于此前在 Neeman 游戏论证中使用的原规则。 -/
theorem prikry_game_data_sat_l (ρ : Env M 16) :
    Formula.satisfies ρ prikry_game_data_m ↔
      PrikryGame_d Z (ρ.bound 15) (ρ.bound 14) (ρ.bound 13) (ρ.bound 12)
        (ρ.bound 11) (ρ.bound 10) (ρ.bound 9) (ρ.bound 8)
        (ρ.bound 7) (ρ.bound 6) (ρ.bound 5) (ρ.bound 4)
        (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) := by
  unfold prikry_game_data_m
  rw [prikry_game_fields_read_l Z, PrikryGameFields_d]
  exact ⟨fun ⟨alphabet, measureAlphabet, nonempty, space, stems, root, append,
    turns, checks, legal, runs, payoff, complement, opened⟩ =>
      ⟨alphabet, measureAlphabet, nonempty, space, stems, root, append,
        turns, checks, legal, runs, payoff, complement, opened⟩,
    fun game => ⟨game.alphabet, game.measureAlphabet, game.nonempty, game.space, game.stems,
      game.atRoot, game.appendStem, game.turns, game.checks, game.legal, game.runs,
      game.payoff, game.complement, game.opened⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
