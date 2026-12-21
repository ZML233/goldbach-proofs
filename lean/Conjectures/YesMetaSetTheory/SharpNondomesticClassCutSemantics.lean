import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongTransport
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderTailRank
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderTailCoherence
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassStages
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassUnion
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassSemantics

theorem Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let StageIndex := {i : M.Domain // M.IsOrdinal i}
  let graphEntry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω c₀ : M.Domain} (root : StageIndex)
    (code carrier relation critical support move : StageIndex → M.Domain)
    (models : ∀ i, YesMetaZFC.SetTheory.Internal.Smem_d I (code i) (carrier i) (relation i))
    (sources : ∀ i, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω (critical i) (support i) (carrier i) (relation i))
    (rootEmpty : ∀ x, ¬ M.mem x root.val)
    (rootSizes : YesMetaZFC.SetTheory.Internal.Sc_rank_size_d I (carrier root) (critical root))
    (edge : M.Domain → M.Domain → M.Domain → Prop)
    (prefixes : ∀ β : StageIndex, ∃ α T Q G E C d N W P,
      M.mem β.val α ∧ M.IsLimitOrdinal α ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d N W ∧ M.TransitiveSet N ∧
      (∀ i : StageIndex, M.mem i.val α → graphEntry i.val (code i) Q ∧
        graphEntry i.val (critical i) C ∧ graphEntry i.val (move i) E) ∧
      ∀ i j f, M.mem j α → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ↔ edge i j f)),
    ∃ (cut : StageIndex → M.Domain) (inhabited : ∀ i, Nonempty {x : M.Domain // M.mem x (cut i)}),
      (∀ i, YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d (carrier i) (critical i) (cut i)) ∧
      let contains := fun x : M.Domain => ∃ i : StageIndex, M.mem x (cut i)
      let classModel : YesMetaZFC.SetTheory.Structure :=
        { Domain := {x : M.Domain // contains x}
          nonempty := (inhabited root).elim (fun x => ⟨⟨x.val, root, x.property⟩⟩)
          mem := fun x y => M.mem x.val y.val }
      let cutModel := fun i => YesMetaZFC.SetTheory.InnerModel.rt_model_l (cut i) (inhabited i)
      let includeCut := fun (i : StageIndex) (x : (cutModel i).Domain) =>
        (⟨x.val, i, x.property⟩ : classModel.Domain)
      let accepts := fun (i : StageIndex) (x : M.Domain) =>
        ∃ κ L F a B U, YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (move i) κ L F ∧
          YesMetaZFC.SetTheory.KPair_d M x a B ∧ graphEntry a U F ∧ M.mem B U
      let classAccepts := fun x : M.Domain => ∃ i : StageIndex, M.mem x (cut i) ∧ accepts i x
      ∃ (classPair : YesMetaZFC.SetTheory.kpair_convention_l.Interpretation classModel)
        (rootPair : YesMetaZFC.SetTheory.kpair_convention_l.Interpretation (cutModel root)),
        (∀ a : classModel.Domain, classModel.IsOrdinal a ↔ M.IsOrdinal a.val) ∧
        (∀ δ, M.IsOrdinal δ → contains δ) ∧
        (∀ {α T Q G E C d N W P : M.Domain}
          (lim : M.IsLimitOrdinal α)
          (old : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
          (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P)
          (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W) (tn : M.TransitiveSet N)
          (stages : ∀ i : StageIndex, M.mem i.val α → graphEntry i.val (code i) Q ∧
            graphEntry i.val (critical i) C ∧ graphEntry i.val (move i) E),
          ∃ (ν V A e H : M.Domain) (nv : Nonempty {x : M.Domain // M.mem x V})
            (enter : (YesMetaZFC.SetTheory.InnerModel.rt_model_l V nv).Domain → classModel.Domain),
            M.IsCofinalOrdinalSequence I C α ν ∧
            YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d N ν V ∧
            YesMetaZFC.SetTheory.Internal.Spred_d I e N A H ∧
            YesMetaZFC.SetTheory.Pe_d (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l V nv)
              (N := classModel) enter ∧
            (∀ x, (enter x).val = x.val ∧ (M.mem x.val A ↔ classAccepts x.val)) ∧
            ∀ (i : StageIndex), M.mem i.val α → ∀ f, graphEntry i.val f P →
              YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I (carrier i) f (critical i) ν ∧ graphEntry (cut i) V f ∧
              ∀ (x : (cutModel i).Domain) (y : (YesMetaZFC.SetTheory.InnerModel.rt_model_l V nv).Domain),
                graphEntry x.val y.val f ↔ includeCut i x = enter y) ∧
        ∀ {U : M.Domain}
          (rootCut : YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d (carrier root) (critical root) U)
          (strongs : YesMetaZFC.SetTheory.LargeCardinal.Nd_cut_strongs_d U)
          (woodins : ∀ a : (cutModel root).Domain, (cutModel root).IsOrdinal a →
            ∃ δ, (cutModel root).mem a δ ∧ YesMetaZFC.SetTheory.LargeCardinal.Woodin_d rootPair δ)
          (i j : StageIndex) (ordered : i.val = j.val ∨ M.mem i.val j.val),
          (∀ A, ∃ x, contains x ∧ ¬ M.mem x A) ∧
          (∀ a : classModel.Domain, classModel.IsOrdinal a →
            ∃ μ : classModel.Domain, classModel.mem a μ ∧ classModel.IsCardinal classPair μ ∧
              ∀ η θ : classModel.Domain, classModel.IsOrdinal η → classModel.IsOrdinal θ →
                ∃ ω δ X e N f W k : classModel.Domain,
                  classModel.IsOmega ω ∧ classModel.mem μ δ ∧ classModel.mem η δ ∧ classModel.mem θ δ ∧
                  YesMetaZFC.SetTheory.V_d classPair δ X ∧ YesMetaZFC.SetTheory.V_d classPair η W ∧
                  (∀ x, ¬ classModel.mem x e) ∧ classModel.TransitiveSet N ∧
                  classModel.MemberSubset δ N ∧ classModel.MemberSubset W N ∧
                  YesMetaZFC.SetTheory.Internal.Spred_emb_d classPair ω X e N e f ∧
                  YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d classPair X f μ k ∧ classModel.mem η k) ∧
          (∀ a : classModel.Domain, classModel.IsOrdinal a →
            ∃ δ, classModel.mem a δ ∧ YesMetaZFC.SetTheory.LargeCardinal.Woodin_d classPair δ) ∧
          ∃ f, edge i.val j.val f ∧ graphEntry (critical i) (critical j) f ∧
            (M.mem i.val j.val → M.mem (critical i) (critical j)) ∧
            YesMetaZFC.SetTheory.Pe_d (M := cutModel i) (N := classModel) (includeCut i) ∧
            YesMetaZFC.SetTheory.Pe_d (M := cutModel j) (N := classModel) (includeCut j) ∧
            (∀ (x : (cutModel i).Domain) (y : (cutModel j).Domain),
              graphEntry x.val y.val f ↔ includeCut i x = includeCut j y) ∧
            (∀ x, M.mem x (cut i) → (accepts i x ↔ classAccepts x)) ∧
            ∀ x, M.mem x (cut j) → (accepts j x ↔ classAccepts x) := by
  intro M Z I StageIndex graphEntry ω c₀ root code carrier relation critical support move
    models sources rootEmpty rootSizes edge prefixes
  let stage : StageIndex → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_class_stage_d Z ω :=
    fun i => ⟨code i, carrier i, relation i, critical i, support i, move i, models i, sources i⟩
  let history : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀ :=
    ⟨stage, root, rootEmpty, rootSizes, edge, prefixes⟩
  refine ⟨history.cut Z, history.cut_nonempty_l Z, history.cut_rank_l Z,
    history.class_pair_l Z, history.cut_pair_l Z root,
    history.class_ordinal_l Z, history.class_all_ordinals_l Z, ?_, ?_⟩
  · intro α T Q G E C d N W P lim old cone mn tn stages
    exact history.class_prefix_l Z lim old cone mn tn stages
  · intro U rootCut strongs woodins i j ordered
    have rootWoodins : YesMetaZFC.SetTheory.LargeCardinal.Wd_proper_d (history.cut_pair_l Z root) := woodins
    obtain ⟨proper, strong, woodin, originalEdge⟩ :=
      history.class_pair_semantics_l Z rootCut strongs rootWoodins i j ordered
    refine ⟨proper, ?_, woodin, originalEdge⟩
    intro a oa
    obtain ⟨μ, aμ, strength⟩ := strong a oa
    exact ⟨μ, aμ, strength.1, fun η θ hη hθ => strength.2 η θ hη hθ⟩
