import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.DevlinStageCofinal

theorem Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω ν α A B cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  let graphEntry := fun x y f : M.Domain =>
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let restrictedModel := fun (C : M.Domain) (hn : Nonempty {x // M.mem x C}) =>
    YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn
  let pointwiseMoves := fun (C H : M.Domain) (hn : Nonempty {x // M.mem x C}) =>
    let T := restrictedModel C hn
    ∀ a b : T.Domain, M.mem a.val H → M.mem b.val H → M.mem a.val b.val →
      ∃ e : T.Domain → T.Domain, YesMetaZFC.SetTheory.Pe_d (M := T) (N := T) e ∧ e a = b ∧
        (∀ x : T.Domain, M.mem x.val a.val → e x = x) ∧
        ∀ y : T.Domain, M.mem y.val H → M.mem b.val y.val → e y = y
  let skolemHull := fun (L b H X : M.Domain) (hn : Nonempty {x // M.mem x L}) =>
    let T := restrictedModel L hn
    Nonempty {x // M.mem x X} ∧ M.MemberSubset X L ∧
      M.MemberSubset b X ∧ M.MemberSubset H X ∧
      (∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n)
          (ρ : YesMetaZFC.SetTheory.Env T n),
        (∀ i, M.mem (ρ.bound i).val X) → (∃ x, φ.denote ρ x) →
        ∃ x : T.Domain, M.mem x.val X ∧ φ.denote ρ x) ∧
      ∀ x : T.Domain, M.mem x.val X ↔
        ∃ (n m : Nat) (p : Fin n → T.Domain) (q : Fin m → T.Domain)
          (φ : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema (n + m)),
          (∀ i, M.mem (p i).val b) ∧ (∀ i, M.mem (q i).val H) ∧
          ∀ y, φ.denote ⟨Fin.addCases p q, fun _ => x⟩ y ↔ y = x
  let termCofinality := fun (L H : M.Domain) (hn : Nonempty {x // M.mem x L}) =>
    let T := restrictedModel L hn
    ∀ {n : Nat} (p : Fin n → T.Domain) (a x : T.Domain)
        (φ : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n),
      (∀ i, M.mem (p i).val H) → M.mem a.val H → (∀ i, M.mem (p i).val a.val) →
      M.IsOrdinal x.val → (∀ y, φ.denote ⟨p, fun _ => x⟩ y ↔ y = x) → M.mem x.val a.val
  ∀ (inf : M.IsInfiniteCardinal I ω ν) (og : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual I γ ν)
    (source : YesMetaZFC.SetTheory.InnerModel.J_d α A) (thin : ¬ M.CardinalLessOrEqual I α ν)
    (trB : M.TransitiveSet B)
    (srcA : YesMetaZFC.SetTheory.Internal.Smem_d I cA A RA)
    (srcB : YesMetaZFC.SetTheory.Internal.Smem_d I cB B RB)
    (elem : YesMetaZFC.SetTheory.Internal.Smap_d I ω cA cB A B j)
    (row : graphEntry γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → graphEntry i i j),
  ∃ θ κ C π r H₀ E₀ a L H E b X β Y F δ V G : M.Domain,
    M.IsHartogsNumber I θ ω ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C ∧
    graphEntry C C π ∧ (∀ x y, graphEntry x y r ↔ M.mem x C ∧ graphEntry x y π) ∧
    M.IsSetBijectionFromTo I E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence I E₀ θ ∧
    (∃ hn : Nonempty {x // M.mem x C}, pointwiseMoves C H₀ hn) ∧
    M.IsLimitOrdinal a ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d a L ∧
    M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
    (∃ ha : Nonempty {x // M.mem x L},
      M.mem b L ∧ M.MemberSubset H L ∧ (∀ x, ¬ M.mem x b) ∧
      pointwiseMoves L H ha ∧ skolemHull L b H X ha ∧ termCofinality L H ha) ∧
    (∀ x, M.mem x X → M.IsOrdinal x → ∃ y, M.mem y H ∧ M.mem x y) ∧
    YesMetaZFC.SetTheory.InnerModel.J_d β Y ∧ YesMetaZFC.SetTheory.Mc_iso_d X Y F ∧
    M.IsOrdinal δ ∧ (∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
    M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ ∧
    (∀ i y, graphEntry i y G ↔ ∃ x, graphEntry i x E ∧ graphEntry x y F) ∧
    M.IsCofinalSubset V δ := by
  intro M ZC ω ν α A B cA RA cB RB j γ γ' hw wf
  intro I graphEntry restrictedModel pointwiseMoves skolemHull termCofinality
  intro inf og small source thin trB srcA srcB elem row seed fixed
  obtain ⟨θ, κ, C, π, r, H₀, E₀, a, L, H, E, b, X, β, Y, F, δ, V, G,
      first, initialStage, fixedLayer, reads, initialEnum, initialIncreasing, initialMoves,
      limit, layer, enum, increasing, ⟨ha, hb, sub, empty, moves, shell, terms⟩,
      hullCofinal, targetStage, iso, ordinal, height, cofinalEnum, cofinalIncreasing,
      composition, cofinal⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_stage_converse_cofinal_l ZC
      hw wf inf og small source thin trB srcA srcB elem row seed fixed
  exact ⟨θ, κ, C, π, r, H₀, E₀, a, L, H, E, b, X, β, Y, F, δ, V, G,
    first, initialStage, fixedLayer, reads, initialEnum, initialIncreasing, initialMoves,
    limit, layer, enum, increasing,
    ⟨ha, hb, sub, empty, moves,
      ⟨shell.nonempty, shell.subset, shell.lower, shell.tail,
        fun φ ρ inside existsValue => shell.witness φ ρ inside existsValue, shell.generated⟩, terms⟩,
    hullCofinal, targetStage, iso, ordinal, height, cofinalEnum, cofinalIncreasing,
    composition, cofinal⟩
