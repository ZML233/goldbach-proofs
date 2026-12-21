import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth
import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaMeasurableHeight
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableOriginalCollapse
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.StandardizedOrdinalNames

theorem Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω θ B T Δ real X R c u Labels F E₀ R₀ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let Name := fun A : M.Domain => {i : M.Domain // M.mem i A}
  let OrdinalName := {i : M.Domain // M.IsOrdinal i}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let Real := YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω
  let truth := @YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d M Z ω real
  let pure := @YesMetaZFC.SetTheory.Internal.source_core_l
  let label := YesMetaZFC.SetTheory.Internal.St_label_m I ω
  let atom := YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω
  let term := YesMetaZFC.SetTheory.Internal.Bp_term_m I ω
  let finiteTerm := YesMetaZFC.SetTheory.Internal.Wt_term_m
  let Formula := YesMetaZFC.SetTheory.Definitional.Project.Formula
  let stage := @YesMetaZFC.SetTheory.InnerModel.rt_model_l M
  let value := fun {d k : Nat} (t : finiteTerm (Fin k) (label T))
    (slot : Fin k → Fin d) =>
    YesMetaZFC.SetTheory.Internal.st_term_m I t (fun i => .bound (slot i).succ.succ) (.bound 1) .newest
  let emptyFormula : {d : Nat} → Formula 0 (d + 1) :=
    fun {_} => pure (YesMetaZFC.SetTheory.Definitional.Project.Formula.isEmpty .newest)
  let witness := fun {n : Nat} (ψ : YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema n) =>
    pure (YesMetaZFC.SetTheory.Definitional.Formula.forallClosure n (.existsE ψ.code.erase))
  ∀ (code : Real X R θ real) (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (cardinal : M.IsUncountableCardinal I ω θ)
    (qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (atom B θ T Δ))
    (ext : YesMetaZFC.SetTheory.Extensional qM.model)
    (constructible : truth (pure YesMetaZFC.SetTheory.Axioms.vl_axiom.formula))
    (row : Name F → term B θ T → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (eqBound : ∀ a b, entry a b E₀ → M.mem a F ∧ M.mem b F)
    (readEq : ∀ {a b s t}, row a s → row b t →
      (entry a.val b.val E₀ ↔ atom B θ T Δ false s t))
    (readMem : ∀ {a b s t}, row a s → row b t →
      (entry a.val b.val R₀ ↔ atom B θ T Δ true s t))
    (quotientWf : WellFounded qM.model.mem)
    (src : YesMetaZFC.SetTheory.Internal.Smdl_d I c X R)
    (repr : qM.model.Domain → Name X) (reprOnto : Function.Surjective repr)
    (reprMem : ∀ x y, qM.model.mem x y ↔ entry (repr x).val (repr y).val R)
    (nameRead : ∀ i : Name θ, (repr (qM.term (.gen (.inr i)))).val = i.val)
    (nameOrdinal : ∀ i : Name θ, qM.model.IsOrdinal (qM.term (.gen (.inr i))))
    (nameOrder : ∀ i k : Name θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k))))
    (nameCofinal : ∀ x : qM.model.Domain, qM.model.IsOrdinal x →
      ∃ i : Name θ, qM.model.mem x (qM.term (.gen (.inr i))))
    (empty : ∀ x, ¬ M.mem x B) (uX : M.mem u X)
    (rawEmpty : ∀ x, M.mem x X → ¬ entry x u R)
    (ind : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B u θ)
    (codes : YesMetaZFC.SetTheory.Internal.Scode_d I ω Labels)
    (labels : M.IsCartesianProduct I T Labels ω)
    (remarkable : ∀ {r n : Nat} (t : finiteTerm (Fin (r + (n + 1))) (label T)),
      let k := n + 1
      let left : Fin (r + k) → Fin (r + k + k) := fun i => i.castAdd k
      let right : Fin (r + k) → Fin (r + k + k) :=
        Fin.addCases (fun i => (i.castAdd k).castAdd k) (fun i => i.natAdd (r + k))
      let z := left ((0 : Fin k).natAdd r)
      truth (.existsE (.conj emptyFormula
        (.existsE (.conj (value t left) (.mem .newest (.bound z.succ.succ)))))) →
      truth (.existsE (.conj emptyFormula (.existsE (.conj (value t left) (value t right)))))),
    ∃ a q Q S U f g f₀ κ H E d P,
      YesMetaZFC.SetTheory.InnerModel.J_d a U ∧
      (∀ k, truth (witness (YesMetaZFC.SetTheory.InnerModel.jc_rud_s k))) ∧
      truth (witness YesMetaZFC.SetTheory.InnerModel.jc_cover_s) ∧
      YesMetaZFC.SetTheory.Internal.Qt_map_d F E₀ q Q ∧
      YesMetaZFC.SetTheory.Wc_iso_d Q S U f ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d F U g ∧
      (∀ v x, entry v x g ↔ ∃ b, entry v b q ∧ entry b x f) ∧
      YesMetaZFC.SetTheory.Wc_iso_d X R U f₀ ∧ M.IsSetBijectionFromTo I E θ H ∧
      M.IsCofinalSubset H κ ∧ (∀ x, M.mem x κ ↔ M.mem x U ∧ M.IsOrdinal x) ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d U P ∧ Real U P H real ∧
      ∃ nu : Nonempty (Name U), ∃ j : qM.model.Domain → (stage U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, qM.model.mem x y ↔ M.mem (j x).val (j y).val) ∧
        (∀ x, entry (repr x).val (j x).val f₀) ∧
        (∀ a s, row a s → entry a.val (j (qM.term s)).val g) ∧
        (∀ i x, entry i x E ↔ ∃ hi : M.mem i θ, (j (qM.term (.gen (.inr ⟨i, hi⟩)))).val = x) ∧
        ∃ (e : L.Domain → L.Domain) (crit : L.Domain) (gen : OrdinalName → L.Domain)
          (B' T' J' Δ' : M.Domain),
          B' = B ∧ T' = T ∧
          (∀ {J Q}, YesMetaZFC.SetTheory.Fseq_space_d I ω B Q →
            M.IsCartesianProduct I J T Q → YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B u θ J Δ →
            J' = J ∧ Δ' = Δ) ∧
          YesMetaZFC.SetTheory.Pe_d e ∧ M.IsOrdinal crit.val ∧ M.mem crit.val (e crit).val ∧
          (∀ v : L.Domain, M.mem v.val crit.val → e v = v) ∧
          (∀ i, M.IsOrdinal (gen i).val) ∧
          (∀ i k, M.mem i.val k.val → M.mem (gen i).val (gen k).val) ∧
          (∀ v : L.Domain, M.IsOrdinal v.val → ∃ i, M.mem v.val (gen i).val) ∧
          (∀ i k, M.SuccessorOf k.val i.val → e (gen i) = gen k) ∧
          (∀ {n : Nat} (φ : Formula 0 n), φ.FreeClosed →
            ∀ s : Fin n → OrdinalName, (∀ i k, i < k → M.mem (s i).val (s k).val) → ∀ z : L.Domain,
            truth φ ↔ YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
              YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
              (⟨fun i => gen (s i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L n) φ) ∧
          (∀ (h : L.Domain → L.Domain), YesMetaZFC.SetTheory.Pe_d h →
            (∀ i k, M.SuccessorOf k.val i.val → h (gen i) = gen k) → h = e) ∧
          ∀ (x : L.Domain) (γ : M.Domain), M.IsOrdinal γ →
            ∃ (α V E₁ : M.Domain) (card : M.IsUncountableCardinal I ω α)
              (inh : Nonempty (Name V))
              (p : YesMetaZFC.SetTheory.Internal.Bl_model_m (atom B' α T' Δ'))
              (collapse : p.model.Domain → Name V),
              let genAt := fun i : Name α => collapse (p.term (.gen (.inr i)))
              let point := fun i : Name α => gen ⟨i.val, card.1.1.mem i.property⟩
              M.mem γ α ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d α V ∧
              Function.Injective collapse ∧ Function.Surjective collapse ∧
              (∀ v w, p.model.mem v w ↔ M.mem (collapse v).val (collapse w).val) ∧
              M.IsNormalOrdinalSequence I E₁ α ∧
              (∀ i v, entry i v E₁ ↔ M.mem i α ∧ ∃ h : M.IsOrdinal i, (gen ⟨i, h⟩).val = v) ∧
              (∀ i : Name α, (point i).val = (genAt i).val) ∧
              ∃ (y : (stage V inh).Domain) (b : List (Name α))
                (t : finiteTerm (Fin b.length) (label T')) (φ : Formula 0 (b.length + 1)),
                y.val = x.val ∧ b.Pairwise (fun i j => M.mem i.val j.val) ∧
                collapse (p.term (t.subst (fun i => .gen (.inr (b.get i))))) = y ∧
                (∀ i : Fin b.length, entry (b.get i).val (point (b.get i)).val E₁) ∧ φ.FreeClosed ∧
                YesMetaZFC.SetTheory.Internal.St_unique_d φ (fun _ => y) (fun i => genAt (b.get i)) y ∧
                YesMetaZFC.SetTheory.Internal.St_unique_d φ (fun _ => x) (fun i => point (b.get i)) x := by
  intro M ZC ω θ B T Δ real X R c u Labels F E₀ R₀
  dsimp only
  intro code hw wf cardinal qM ext constructible row decode encode eqBound readEq readMem
    quotientWf src repr reprOnto reprMem nameRead nameOrdinal nameOrder nameCofinal empty uX rawEmpty
    ind codes labels remarkable
  obtain ⟨a, q, Q, S, U, f, g, f₀, κ, H, E, d, P, layer, bits, quot, iso, valueFn, graph, sourceIso,
    enumeration, cofinal, height, target, _, codeU, nu, j, bij, mem, reads, rows, names,
    source, shift, sameReal, _, _, sameLabels, sameBlueprint, _, _, unique⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d.remarkable_full_l_of_internal_em_l
      (ZC := ZC) code hw wf cardinal qM ext constructible row decode encode eqBound readEq readMem
      quotientWf src repr reprOnto reprMem nameRead nameOrdinal nameOrder nameCofinal empty uX rawEmpty
      ind codes labels remarkable
  have sameBase : source.B = B :=
    (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC).1.eq_of_same_members source.B B
      (fun x => iff_of_false (source.empty x) (empty x))
  refine ⟨a, q, Q, S, U, f, g, f₀, κ, H, E, d, P, layer, bits.1, bits.2, quot, iso, valueFn,
    graph, sourceIso, enumeration, cofinal, height, target, codeU, nu, j, bij, mem, reads, rows, names,
    shift.map, shift.critical, shift.generator, source.B, source.T, source.J, source.Δ,
    sameBase, sameLabels, (fun params tasks bp => sameBlueprint params tasks bp),
    shift.elementary, shift.critical_ordinal, shift.critical_move, shift.critical_fixed,
    shift.generator_ordinal, shift.generator_increasing, shift.generator_cofinal, shift.successor, ?_, unique, ?_⟩
  · intro n φ closed s inc z
    simpa only [sameReal] using shift.truth φ closed s inc z
  · intro x γ ord
    obtain ⟨index, y, b, t, φ, above, same, sorted, value, graphRows, _, closed, inStage, inL⟩ :=
      shift.generator_hull_above_l wf x ord
    let jensenStage := shift.stages index
    refine ⟨index.val, jensenStage.U, jensenStage.generator_graph, index.property, jensenStage.nonempty, jensenStage.quotient,
      jensenStage.collapse, above, jensenStage.layer, jensenStage.injective, jensenStage.onto, jensenStage.member, jensenStage.generator_graph_normal,
      shift.generator_graph_read_l index, ?_, y, b, t, φ, congrArg Subtype.val same,
      sorted, value, graphRows, closed, inStage, inL⟩
    intro i
    exact congrArg Subtype.val (shift.generator_read index i)
