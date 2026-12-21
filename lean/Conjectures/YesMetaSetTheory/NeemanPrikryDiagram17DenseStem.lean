import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryForcing
import Conjectures.YesMetaSetTheory.NeemanPrikryStrategyDenseStem.PrikryStrategyCondition
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateAtoms
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameStem
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameRules
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameControl
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameReach
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameNoFirstWin
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameSecondWin
import Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem.PrikryGameFollow

theorem Conjectures.YesMetaSetTheory.NeemanPrikryDiagram17DenseStem :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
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
  (∀ {K : YesMetaZFC.SetTheory.Structure}
    {ω X S T Algebras U P D c A F H J L G B W O e σ R α ranks : M.Domain},
    M.IsOmega ω → Space ω X S →
    YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω S T Algebras U →
    Game ω X S c U P D A F H J L G B W O →
    YesMetaZFC.SetTheory.Descriptive.Cg_control_d I Bool.false ω e A F L G J σ R →
    YesMetaZFC.SetTheory.Descriptive.Cg_rank_d ω A R α ranks →
    WellFounded M.mem → (∀ x, ¬ M.mem x e) →
    ∀ (start : Nat) (prefixAt value : Nat → M.Domain),
    c = prefixAt start →
    (∀ n, start ≤ n → M.mem (prefixAt n) T) →
    (∀ n, start ≤ n → Append ω (prefixAt (n + 1)) (prefixAt n) (value n)) →
    ∀ (supports : Nat → YesMetaZFC.SetTheory.Structure),
    (∀ n, (supports n).Models YesMetaZFC.SetTheory.ZF) →
    ∀ (j : (n : Nat) → (supports n).Domain → M.Domain),
    (∀ n, YesMetaZFC.SetTheory.Pe_d (j n)) →
    (∀ n, start ≤ n → ∀ a, ∃ b, j (n + 1) b = j n a) →
    (∃ a, j start a = e) →
    (∀ n, start ≤ n → ∃ a, j n a = ω) →
    (∀ n, start ≤ n → ∃ a, j n a = F) →
    (∀ n, start ≤ n → ∃ a, j n a = σ) →
    (∀ n, start ≤ n → ∃ a, j (n + 1) a = value n) →
    ∀ (ground : K.Domain → M.Domain),
    (∀ U y, M.mem y (ground U) ↔ ∃ Y, K.mem Y U ∧ ground Y = y) →
    ∀ (support : Nat → K.Domain → Prop),
    (∀ n, start ≤ n → ∀ a, (∃ b, j n b = ground a) ↔ support n a) →
    ∀ (measure : Nat → K.Domain),
    (∀ n, start ≤ n → Read (prefixAt n) (ground (measure n)) U) →
    (∀ n, start ≤ n → ∃ a, j n a = ground (measure n)) →
    (∀ n, start ≤ n → ∀ Y,
      YesMetaZFC.SetTheory.LargeCardinal.PrikrySucc_d I ω T (prefixAt n) Y →
      YesMetaZFC.SetTheory.LargeCardinal.PrikryMeasureComplete_d Y (ground (measure n))) →
    (∀ n, start ≤ n → ∀ Y,
      K.mem Y (measure n) → support n Y → M.mem (value n) (ground Y)) →
    ∃ n, start ≤ n ∧ Stop P D (prefixAt n)) ∧
  (∀ (C : M.Models YesMetaZFC.SetTheory.ZFC) {ω X S T Algebras U c P Q D : M.Domain},
    M.IsOmega ω → Space ω X S →
    YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω S T Algebras U →
    M.mem c T →
    (∀ p, M.mem p P ↔ ∃ d E, Pair p d E ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I ω S T U d E) →
    (∀ p q, YesMetaZFC.Model.Forcing.Internal.Entry_d M p q Q ↔
      M.mem p P ∧ M.mem q P ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryLe_d p q) →
    (∀ p, M.mem p P → ∃ r, YesMetaZFC.Model.Forcing.Internal.Below_d M P Q P r p ∧ M.mem r D) →
    ∃ A F H J L G B W O,
      Game ω X S c U P D A F H J L G B W O ∧
      (∀ σ, ¬ YesMetaZFC.SetTheory.Descriptive.Cg_win_d I Bool.true ω A F J B W σ) ∧
      (∀ {N : YesMetaZFC.SetTheory.Structure} (j : N.Domain → M.Domain),
        YesMetaZFC.SetTheory.Pe_d j →
        (∃ a, j a = ω) → (∃ a, j a = A) → (∃ a, j a = F) →
        (∃ a, j a = J) → (∃ a, j a = B) → (∃ a, j a = W) →
        ∃ e σ R α ranks, (∀ x, ¬ M.mem x e) ∧ (∃ a, j a = σ) ∧
          YesMetaZFC.SetTheory.Descriptive.Cg_control_d I Bool.false ω e A F L G J σ R ∧
          YesMetaZFC.SetTheory.Descriptive.Cg_rank_d ω A R α ranks)) := by
  intro M Z I Pair Read Fin Space Append Even Stop Game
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
  constructor
  · intro K ω X S T Algebras U P D c A F H J L G B W O e σ R α ranks
    intro hw space pair rules control rank wf empty start prefixAt value initial nodes branchStep
    intro supports models j elementary increasing rootIn omegaIn spaceIn strategyIn valueIn
    intro ground full support trace measure measured measureIn complete hit
    obtain ⟨alphabet, measureAlphabet, nonempty, histories, stems, root, append, turns,
      checks, legal, runs, payoff, complement, opened⟩ := rules
    have game : YesMetaZFC.SetTheory.LargeCardinal.PrikryGame_d Z ω X S c U P D A F H J L G B W O :=
      ⟨alphabet, measureAlphabet, nonempty, histories, stems, root, append, turns,
        (fun t => (checks t).trans (and_congr Iff.rfl (check_iff ω A X H J U P D t).symm)),
        legal, runs, payoff, complement, opened⟩
    obtain ⟨n, atOrAfter, stop⟩ :=
      YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_reaches_dense_l
        Z hw space pair game control rank wf empty start prefixAt value initial nodes branchStep
        supports models j elementary increasing rootIn omegaIn spaceIn strategyIn valueIn
        ground full support trace measure measured measureIn complete hit
    exact ⟨n, atOrAfter, (stop_iff P D (prefixAt n)).mp stop⟩
  · intro C ω X S T Algebras U c P Q D hw space pair hc members order dense
    obtain ⟨A, F, H, J, L, G, B, W, O, game⟩ :=
      YesMetaZFC.SetTheory.LargeCardinal.prikry_game_l Z
        (U := U) (P := P) (D := D) hw space (pair.tree.1 c hc)
    refine ⟨A, F, H, J, L, G, B, W, O, ?_, ?_, ?_⟩
    · exact ⟨game.alphabet, game.measureAlphabet, game.nonempty, game.space, game.stems,
        game.atRoot, game.appendStem, game.turns,
        (fun t => (game.checks t).trans (and_congr Iff.rfl (check_iff ω A X H J U P D t))),
        game.legal, game.runs,
        game.payoff, game.complement, game.opened⟩
    · intro σ
      exact YesMetaZFC.SetTheory.LargeCardinal.PrikryGame_d.playerI_cannot_win_l
        C hw space pair hc game members order dense
    · intro N j elementary omegaIn alphabetIn historiesIn turnsIn runsIn payoffIn
      exact YesMetaZFC.SetTheory.LargeCardinal.PrikryGame_d.supported_II_control_l
        C hw space pair hc game members order dense j elementary
        omegaIn alphabetIn historiesIn turnsIn runsIn payoffIn
