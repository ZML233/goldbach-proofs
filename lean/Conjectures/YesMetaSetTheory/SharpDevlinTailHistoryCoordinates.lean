import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalChart
import YesMetaZFC.Model.SetTheory.EM.ElementaryShifts
import Conjectures.YesMetaSetTheory.SharpDevlinTailHistoryCoordinates.CoordinateMoves
import Conjectures.YesMetaSetTheory.SharpDevlinTailHistoryCoordinates.CoordinateGraphs
import Conjectures.YesMetaSetTheory.SharpDevlinTailHistoryCoordinates.HullSeedEvaluation
import Conjectures.YesMetaSetTheory.SharpDevlinTailHistoryCoordinates.TailCoordinates

theorem Conjectures.YesMetaSetTheory.SharpDevlinTailHistoryCoordinates :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {C : M.Domain} {hn : Nonempty {x : M.Domain // M.mem x C}}
    {ω κ θ U F c R B u₀ : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  ∀ (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d ω)
    (model : YesMetaZFC.SetTheory.Internal.Smem_d I c C R)
    (card : M.IsCardinal I κ) (wκ : M.mem ω κ)
    (layer : YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain)
    (critical : M.IsOrdinal γ.val)
    (e : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain →
      (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain)
    (elem : YesMetaZFC.SetTheory.Pe_d e) (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain,
      M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain,
      M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧ M.IsCardinal I x)
    (history : M.IsSequenceOfLength I F θ ∧
      ∀ i V, M.PairMember I i V F → ∀ x,
        M.mem x V ↔ M.mem x U ∧
          ∀ j W, M.mem j i → M.PairMember I j W F →
            M.mem x W ∧ ∃ A, (∀ y, M.mem y A ↔ M.mem y W ∧ M.mem y x) ∧
              M.CardinalLessOrEqual I x A)
    (large : ∀ i V, M.PairMember I i V F → M.CardinalLessOrEqual I κ V)
    (param : M.MemberSubset B γ.val) (fallback : M.mem u₀ γ.val),
  let coord (b i y : M.Domain) : Prop :=
    ∃ V, M.PairMember I i V F ∧
      let hull (x : M.Domain) : Prop :=
        ∃ A, (∀ p, M.mem p A ↔ M.mem p γ.val ∨ M.mem p V) ∧
          YesMetaZFC.SetTheory.Internal.Et_seed_eval_d I ω c C b A x
      M.IsOrdinal y ∧ M.mem γ.val y ∧ hull y ∧
        ∀ x, M.mem x y → hull x → M.mem x γ.val
  ∃ b E H, M.mem b C ∧ (∀ t, ¬ M.mem t b) ∧
    M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
    (∀ i y, M.PairMember I i y E ↔ M.mem i θ ∧ coord b i y) ∧
    (∀ E', M.IsSetRelation I E' →
      (∀ i y, M.PairMember I i y E' ↔ M.mem i θ ∧ coord b i y) → E' = E) ∧
    (∀ x, M.mem x H ↔ ∃ i, M.PairMember I i x E) ∧
    (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
    YesMetaZFC.SetTheory.Internal.Mc_shift_d I ω c C B u₀ H ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c C B u₀ H := by
  intro M ZC C hn ω κ θ U F c R B u₀ I hw standard model card wκ layer height γ critical e elem
    moved fixedLower fixedBase base history large param fallback
  have tails : YesMetaZFC.SetTheory.InnerModel.SharpTailHistory_d I θ U F :=
    ⟨history.1, history.2⟩
  exact YesMetaZFC.SetTheory.InnerModel.sharp_tail_history_coordinates_l ZC hw standard model
    card wκ layer height γ critical e elem moved fixedLower fixedBase base tails large param fallback
