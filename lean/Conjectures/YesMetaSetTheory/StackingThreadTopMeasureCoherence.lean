import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import Conjectures.YesMetaSetTheory.StackingThreadTopMeasureCoherence.ThreadTopMeasureTrace
import Conjectures.YesMetaSetTheory.StackingThreadTopMeasureCoherence.ThreadTopMeasureCoherence

theorem Conjectures.YesMetaSetTheory.StackingThreadTopMeasureCoherence :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω κ μ ν B L₀ A p T R Y H P U c' e' ξ : M.Domain}
    (hw : M.IsOmega ω) (dc : YesMetaZFC.SetTheory.Dc_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω)
    (cofinality : M.IsCofinality (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) κ ν) (small : M.mem ω κ)
    (club : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν B) (after : M.mem ξ ν)
    (index : ∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L₀ ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : YesMetaZFC.SetTheory.Internal.Di_system_d B L₀ A p T R) (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y i p →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y v H → (M.mem u v ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y))
    (moves : (∀ {i j X E Q F X' E' Q' F' x y a : M.Domain}, M.mem i j →
               ((∀ x, M.mem x X ↔ M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p) ∧
                 YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
                 (∀ x y, M.mem x X → M.mem y X →
                   (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y)) ∧
                 M.MemberSubset i Q) →
               ((∀ x, M.mem x X' ↔ M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x j p) ∧
                 YesMetaZFC.SetTheory.Wc_iso_d X' E' Q' F' ∧
                 (∀ x y, M.mem x X' → M.mem y X' →
                   (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y E' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y)) ∧
                 M.MemberSubset j Q') →
               YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y j p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a F →
               (M.mem a i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y a F') ∧ (a = i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y j F')))
    (target : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c' Y U P)
    (shells : ∀ i, M.mem i B → ∃ X E Q G L J e j P₀ c S X₀ V,
      (((∀ x, M.mem x X ↔ M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p) ∧
         YesMetaZFC.SetTheory.Wc_iso_d X E Q G ∧
         (∀ x y, M.mem x X → M.mem y X →
           (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y)) ∧
         M.MemberSubset i Q) ∧
        ∃ predicate : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c Q P₀ S,
          YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c S c' P j predicate.1 target.1 ∧
          (∀ b u, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b u j ↔ ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x b G ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H) ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_closed_d Q ∧ M.MemberSubset ω Q ∧ M.MemberSubset i L ∧ M.MemberSubset e L ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d e e' j ∧ YesMetaZFC.SetTheory.Finite_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω e ∧
          (∀ b, M.mem b J ↔ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L b) ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X₀ V ∧
          (∀ a U w q, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U V → YesMetaZFC.SetTheory.KPair_d M q a w →
            (M.mem q P₀ ↔ M.mem w U))))
    {L' X₁ R₁ V' J' O D A₁ p₁ T₁ R₂ q C W s : M.Domain}
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L' X₁ V')
    (ultrapower : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω μ L' X₁ R₁ V' J' O D A₁ p₁ T₁ R₂)
    (quotient : YesMetaZFC.SetTheory.Internal.Di_limit_d A₁ p₁ T₁ R₂ q C W) (seq : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω C s)
    (supportSplit : ∀ z, M.mem z L' → M.mem z ν ∨ M.mem z e')
    (top : (∀ a rowMeasure w q, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a rowMeasure V' → YesMetaZFC.SetTheory.KPair_d M q a w →
             (M.mem q U ↔ M.mem w rowMeasure))),
    ∃ A' F' τ, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω J' A' ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω X₁ F' ∧ M.mem τ B ∧ M.mem ξ τ ∧
      (∀ n a f x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n a A' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n f F' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x s → YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f x) ∧
      ∀ i, M.mem i B → M.mem τ i → ∃ X E Q G L J e j P₀ c S X₀ V G',
        (((∀ x, M.mem x X ↔ M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p) ∧
           YesMetaZFC.SetTheory.Wc_iso_d X E Q G ∧
           (∀ x y, M.mem x X → M.mem y X →
             (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y)) ∧
           M.MemberSubset i Q) ∧
          ∃ predicate : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c Q P₀ S,
            YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c S c' P j predicate.1 target.1 ∧
            (∀ b u, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b u j ↔ ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x b G ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H) ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_closed_d Q ∧ M.MemberSubset ω Q ∧ M.MemberSubset i L ∧ M.MemberSubset e L ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d e e' j ∧ YesMetaZFC.SetTheory.Finite_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω e ∧
            (∀ b, M.mem b J ↔ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L b) ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X₀ V ∧
            (∀ a U w q, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U V → YesMetaZFC.SetTheory.KPair_d M q a w →
              (M.mem q P₀ ↔ M.mem w U))) ∧
        YesMetaZFC.SetTheory.InnerModel.Fn0_d ω J G' ∧
        ∀ n b a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n b G' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n a A' →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b a j ∧
          (∃ k, M.mem k ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d k L b ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d k L' a ∧
            ∀ m x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m x b → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m y a →
              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ∧ (M.mem y ν → M.mem y i ∧ x = y) ∧ (M.mem x e ↔ M.mem y e')) ∧
          ∃ U₀ U₁, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b U₀ V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U₁ V' ∧
            ∀ w w', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w w' j → (M.mem w U₀ ↔ M.mem w' U₁) := by
  intro M Z ω κ μ ν B L₀ A p T R Y H P U c' e' ξ
    hw dc cofinality small club after index system limit transitive read moves target shells
    L' X₁ R₁ V' J' O D A₁ p₁ T₁ R₂ q C W s family ultrapower quotient seq supportSplit top
  have actualMoves : YesMetaZFC.SetTheory.Ideal.Thread_ordinal_moves_d A p R T := by
    intro i j X E Q F X' E' Q' F' x y a ij row row' xy yj xa
    exact @moves i j X E Q F X' E' Q' F' x y a ij
      ⟨row.carrier, row.collapse, row.membership, row.below⟩
      ⟨row'.carrier, row'.collapse, row'.membership, row'.below⟩ xy yj xa
  have actualShells : ∀ i, M.mem i B → ∃ X E Q G L J e j P₀ c S X₀ V,
      YesMetaZFC.SetTheory.Ideal.Thread_top_node_d Z ω μ A p R H e' i X E Q G L J e j P₀ c S X₀ V target := by
    intro i iB
    obtain ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V,
      ⟨carrier, collapse, membership, below⟩, predicate, elementary, projection,
      closed, naturals, low, high, parameterImage, parameterFinite, indices, measure, trace⟩ := shells i iB
    exact ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V,
      ⟨⟨carrier, collapse, membership, below⟩, predicate, elementary, projection,
        closed, naturals, low, high, parameterImage, parameterFinite, indices, measure, trace⟩⟩
  obtain ⟨A', F', τ, support, functions, τB, ξτ, representatives, late⟩ :=
    YesMetaZFC.SetTheory.Ideal.stacking_thread_top_measure_coherence_l Z
      hw dc cofinality small club after index system limit transitive read actualMoves
      target actualShells family ultrapower quotient seq supportSplit top
  refine ⟨A', F', τ, support, functions, τB, ξτ, representatives, ?_⟩
  intro i iB τi
  obtain ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V, G', row, sourceSupports, compare⟩ :=
    late i iB τi
  exact ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V, G',
    ⟨⟨row.stage.carrier, row.stage.collapse, row.stage.membership, row.stage.below⟩,
      row.predicate, row.elementary, row.projection, row.closed, row.naturals,
      row.low, row.high, row.parameterImage, row.parameterFinite, row.indices, row.measure, row.top⟩,
    sourceSupports, compare⟩
