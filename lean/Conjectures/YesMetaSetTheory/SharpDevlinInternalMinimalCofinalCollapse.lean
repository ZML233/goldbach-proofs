import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailCoordinates
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse.DevlinCanonicalInternalCofinal

theorem Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {C : M.Domain} {hn : Nonempty {x // M.mem x C}} {ω κ θ τ χ U F W : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  let entry := fun x y j : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j
  let internalMoves := fun c A H : M.Domain =>
    ∀ a b, M.mem a H → M.mem b H → M.mem a b →
      ∃ j, YesMetaZFC.SetTheory.Internal.Smap_d I ω c c A A j ∧ entry a b j ∧
        (∀ x, M.mem x a → entry x x j) ∧
        ∀ y, M.mem y H → M.mem b y → entry y y j
  let candidate := fun p : M.Domain =>
    M.IsOrdinal p ∧ ∃ A H E c R : M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d p A ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c A R ∧ M.MemberSubset H A ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧ internalMoves c A H
  let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn
  ∀ (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d ω)
    (regular : M.IsRegularCardinal I θ) (layer : YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C)
    (γ : N.Domain) (critical : M.IsOrdinal γ.val)
    (e : N.Domain → N.Domain) (elem : YesMetaZFC.SetTheory.Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : N.Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : N.Domain, M.mem x.val κ →
      YesMetaZFC.SetTheory.InnerModel.Sharp_gamma_zero_d I γ.val x.val → e x = x)
    (history : YesMetaZFC.SetTheory.InnerModel.SharpTailHistory_d I τ U F) (ord : M.IsOrdinal χ)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ.val x ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_gamma_zero_d I γ.val x)
    (top : entry θ W F) (point : M.mem κ W),
  ∃ c R G₀ d E₀ H₀ real a A H E b X β B P δ V G c' R' : M.Domain,
    YesMetaZFC.SetTheory.Internal.Smem_d I c C R ∧ M.mem d C ∧ (∀ x, ¬ M.mem x d) ∧
    M.MemberSubset H₀ C ∧ M.IsSetBijectionFromTo I E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence I E₀ θ ∧
    (∀ i y, entry i y E₀ ↔ M.mem i θ ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_history_coordinate_d I ω c C d γ.val G₀ i y) ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c C d d H₀ ∧
    YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω C R H₀ real ∧ internalMoves c C H₀ ∧
    M.IsLimitOrdinal a ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d a A ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c' A R' ∧ internalMoves c' A H ∧
    (∀ p, M.mem p a → ¬ candidate p) ∧
    ∃ ha : Nonempty {x // M.mem x A}, ∃ hb : M.mem b A,
      let T := YesMetaZFC.SetTheory.InnerModel.rt_model_l A ha
      M.MemberSubset H A ∧ M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ a₀ b₀ : T.Domain, M.mem a₀.val H → M.mem b₀.val H → M.mem a₀.val b₀.val →
        ∃ j : T.Domain → T.Domain, YesMetaZFC.SetTheory.Pe_d (M := T) (N := T) j ∧ j a₀ = b₀ ∧
          (∀ x : T.Domain, M.mem x.val a₀.val → j x = x) ∧
          ∀ y : T.Domain, M.mem y.val H → M.mem b₀.val y.val → j y = y) ∧
      (∀ x, ¬ M.mem x b) ∧
      YesMetaZFC.SetTheory.InnerModel.SharpOrdinalHull_d ha (⟨b, hb⟩ : T.Domain) H X ∧
      (∀ x, M.mem x X → M.IsOrdinal x → ∃ y, M.mem y H ∧ M.mem x y) ∧
      (∀ {n : Nat} (p : Fin n → T.Domain) (s x : T.Domain)
        (φ : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n),
        (∀ i, M.mem (p i).val H) → M.mem s.val H →
        (∀ i, M.mem (p i).val s.val) → M.IsOrdinal x.val →
        (∀ y, φ.denote ⟨p, fun _ => x⟩ y ↔ y = x) → M.mem x.val s.val) ∧
      YesMetaZFC.SetTheory.InnerModel.J_d β B ∧ YesMetaZFC.SetTheory.Mc_iso_d X B P ∧
      M.IsOrdinal δ ∧ (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ ∧
      (∀ i y, entry i y G ↔ ∃ x, entry i x E ∧ entry x y P) ∧ M.IsCofinalSubset V δ := by
  intro M ZC C hn ω κ θ τ χ U F W
  intro I entry internalMoves candidate N
  intro hw standard regular layer γ critical e elem moved fixedLower fixedZero history ord root top point
  obtain ⟨c, R, G₀, d, E₀, H₀, real, a, A, H, E, b, X, β, B, P, δ, V, G, c', R',
    sC, dC, dEmpty, H₀C, enum₀, inc₀, coords₀, ind₀, code, maps₀, limit, levelA, sA,
    mapsA, least, ha, hb, HA, enum, inc, slides, empty, shell, hullCofinal, termCofinal,
    levelB, iso, oδ, height, out, grows, graph, cofinal⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_canonical_internal_cofinal_l ZC
      hw standard regular layer γ critical e elem moved fixedLower fixedZero history ord root top point
  refine ⟨c, R, G₀, d, E₀, H₀, real, a, A, H, E, b, X, β, B, P, δ, V, G, c', R',
    sC, dC, dEmpty, H₀C, enum₀, inc₀, coords₀, ind₀, code, ?_, limit, levelA, sA,
    ?_, ?_, ha, hb, HA, enum, inc, slides, empty, shell, hullCofinal, termCofinal,
    levelB, iso, oδ, height, out, grows, graph, cofinal⟩
  · intro x y hx hy xy
    obtain ⟨j, map, edge, low, late⟩ := maps₀ x hx y hy xy
    exact ⟨j, map, edge, low, late⟩
  · intro x y hx hy xy
    obtain ⟨j, map, edge, low, late⟩ := mapsA x hx y hy xy
    exact ⟨j, map, edge, low, late⟩
  · intro p hp counterexample
    obtain ⟨op, D, U', E', c'', R'', level, model, sub, enumeration, increasing, maps⟩ := counterexample
    apply least p hp
    refine ⟨op, D, U', E', c'', R'', level, model, sub, enumeration, increasing, ?_⟩
    intro x hx y hy xy
    obtain ⟨j, map, edge, low, late⟩ := maps x y hx hy xy
    exact ⟨j, map, edge, low, late⟩
