import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryForcing
import Conjectures.YesMetaSetTheory.NeemanPrikryStrategyDenseStem.PrikryStrategyCondition
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameData
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameSupportedData

theorem Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl :
  ∀ {M N : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
  (j : N.Domain → M.Domain),
  (∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n), φ.FreeClosed →
    ∀ (ρ : YesMetaZFC.SetTheory.Env N n),
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (ℳ := M)
        ⟨fun i => j (ρ.bound i), fun i => j (ρ.free i)⟩ φ) →
  ∀ {ω X S c U P D : N.Domain} {T Algebras Q : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C;
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let Pair := YesMetaZFC.SetTheory.KPair_d M;
  let Read := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M);
  let Fin := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M);
  let Space := YesMetaZFC.SetTheory.Fseq_space_d I;
  let Append := YesMetaZFC.SetTheory.Fseq_end_d I;
  let Even := YesMetaZFC.SetTheory.Descriptive.Gm_even_d I;
  let Stop := fun (P D s : M.Domain) =>
    ∃ p E, M.mem p P ∧ M.mem p D ∧ Pair p s E;
  let Game := fun (ω X S c U P D A F H J L G B W O : M.Domain) =>
    M.MemberSubset X A ∧
    (∀ Y, M.MemberSubset Y X → M.mem Y A) ∧
    (∃ a, M.mem a A) ∧
    Space ω A F ∧ Fin F S H ∧
    (∀ e s, (∀ x, ¬ M.mem x e) → Read e s H → s = c) ∧
    (∀ n h x t s v, Fin n A h → Append ω t h x → Read h s H → Read t v H →
      (Even ω n → v = s) ∧ (¬ Even ω n → M.mem x X → Append ω v s x)) ∧
    (∀ n, M.mem n J ↔ M.mem n ω ∧ Even ω n) ∧
    (∀ t, M.mem t L ↔ M.mem t F ∧
      ((∀ z, ¬ M.mem z t) ∨
        ∃ h x n s, Append ω t h x ∧ Fin n A h ∧ Read h s H ∧
          ((M.mem n J ∧ ¬ Stop P D s ∧ (∃ V, Read s V U ∧ M.mem x V)) ∨
           (¬ M.mem n J ∧ M.mem x X ∧ (∃ q Y, Append ω h q Y ∧ M.mem x Y))))) ∧
    YesMetaZFC.SetTheory.Descriptive.Cg_legal_d (M := M) F L G ∧
    M.IsFunctionSpace I B ω A ∧
    YesMetaZFC.SetTheory.Descriptive.Cg_payoff_d ω A F L J B W ∧
    (∀ f, M.mem f O ↔ M.mem f B ∧ ¬ M.mem f W) ∧
    YesMetaZFC.SetTheory.Descriptive.Open_d F B O;
  M.IsOmega (j ω) → Space (j ω) (j X) (j S) →
  YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I (j ω) (j S) T Algebras (j U) →
  M.mem (j c) T →
  (∀ p, M.mem p (j P) ↔ ∃ d E, Pair p d E ∧
    YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I (j ω) (j S) T (j U) d E) →
  (∀ p q, YesMetaZFC.Model.Forcing.Internal.Entry_d M p q Q ↔
    M.mem p (j P) ∧ M.mem q (j P) ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryLe_d p q) →
  (∀ p, M.mem p (j P) →
    ∃ r, YesMetaZFC.Model.Forcing.Internal.Below_d M (j P) Q (j P) r p ∧ M.mem r (j D)) →
  ∃ A F H J L G B W O : N.Domain,
    Game (j ω) (j X) (j S) (j c) (j U) (j P) (j D)
      (j A) (j F) (j H) (j J) (j L) (j G) (j B) (j W) (j O) ∧
    ∃ (e R α ranks : M.Domain) (σ : N.Domain), (∀ x, ¬ M.mem x e) ∧
      (Space (j ω) (j A) (j F) ∧
        Fin (j F) (j A) (j σ) ∧
        YesMetaZFC.SetTheory.Descriptive.Cg_legal_d (M := M) (j F) (j L) (j G) ∧
        M.mem e R ∧
        (∀ h, M.mem h R ↔ M.mem h (j G) ∧
          YesMetaZFC.SetTheory.Descriptive.Cg_follows_d I Bool.false (j ω) (j J) (j σ) h) ∧
        (∀ n h a t, M.mem n (j ω) → M.mem h R → M.mem a (j A) → Fin n (j A) h →
          Append (j ω) t h a →
          ((M.mem n (j J) ∧ M.mem t (j L)) ∨
            (¬ M.mem n (j J) ∧ Read h a (j σ))) → M.mem t R)) ∧
      YesMetaZFC.SetTheory.Descriptive.Cg_rank_d (j ω) (j A) R α ranks := by
  intro M N C j elementary ω X S c U P D T Algebras Q Z I Pair Read Fin Space Append Even Stop Game
  intro hw space pair hc members order dense
  have elem : YesMetaZFC.SetTheory.Pe_d j := by
    intro n φ closed ρ
    exact elementary φ closed ρ
  have stop_iff (P D s : M.Domain) :
      YesMetaZFC.SetTheory.LargeCardinal.PrikryGameStop_d P D s ↔ Stop P D s := by
    constructor
    · intro stop
      obtain ⟨p, hp, hd, E, code⟩ := stop
      exact ⟨p, E, hp, hd, code⟩
    · intro stop
      obtain ⟨p, E, hp, hd, code⟩ := stop
      exact ⟨p, hp, hd, E, code⟩
  have check_iff (ω A X H J U P D t : M.Domain) :
      YesMetaZFC.SetTheory.LargeCardinal.PrikryGameCheck_d Z ω A X H J U P D t ↔
        ((∀ z, ¬ M.mem z t) ∨
          ∃ h x n s, Append ω t h x ∧ Fin n A h ∧ Read h s H ∧
            ((M.mem n J ∧ ¬ Stop P D s ∧ (∃ V, Read s V U ∧ M.mem x V)) ∨
             (¬ M.mem n J ∧ M.mem x X ∧ (∃ q Y, Append ω h q Y ∧ M.mem x Y)))) := by
    constructor
    · intro checked
      rcases checked with empty | ⟨h, x, n, s, step, finite, read, turn⟩
      · exact Or.inl empty
      · refine Or.inr ⟨h, x, n, s, step, finite, read, ?_⟩
        rcases turn with ⟨inJ, active, measure⟩ | reply
        · exact Or.inl ⟨inJ, fun stop => active ((stop_iff P D s).mpr stop), measure⟩
        · exact Or.inr reply
    · intro checked
      rcases checked with empty | ⟨h, x, n, s, step, finite, read, turn⟩
      · exact Or.inl empty
      · refine Or.inr ⟨h, x, n, s, step, finite, read, ?_⟩
        rcases turn with ⟨inJ, active, measure⟩ | reply
        · exact Or.inl ⟨inJ, fun stop => active ((stop_iff P D s).mp stop), measure⟩
        · exact Or.inr reply
  obtain ⟨A, F, H, J, L, G, B, W, O, game, e, R, α, ranks, σ, empty, control, rank⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.prikry_game_supported_II_control_l
      C j elem hw space pair hc members order dense
  refine ⟨A, F, H, J, L, G, B, W, O, ?_, e, R, α, ranks, σ, empty,
    ⟨control.space, control.strategy, control.legal, control.root, control.positions, control.step⟩, rank⟩
  exact ⟨game.alphabet, game.measureAlphabet, game.nonempty, game.space, game.stems,
    game.atRoot, game.appendStem, game.turns,
    (fun t => (game.checks t).trans
      (and_congr Iff.rfl (check_iff (j ω) (j A) (j X) (j H) (j J) (j U) (j P) (j D) t))),
    game.legal, game.runs, game.payoff, game.complement, game.opened⟩
