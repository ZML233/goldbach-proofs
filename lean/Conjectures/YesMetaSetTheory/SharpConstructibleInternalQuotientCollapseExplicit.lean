import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientRelation
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.BlueprintInternalCollapse
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientImage
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientCollapseImage
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.PureFormulaCollapseAbsoluteness

theorem Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let J := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.InnerModel.l_model_kp_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z))
  let member := fun (N : YesMetaZFC.SetTheory.Structure) => N.mem
  let entry := fun (N : YesMetaZFC.SetTheory.Structure) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := N)
  let quotientRelation := fun (N : YesMetaZFC.SetTheory.Structure) (R q S : N.Domain) =>
    (∀ p, member N p S → ∃ c d, YesMetaZFC.SetTheory.KPair_d N p c d) ∧
    ∀ c d, entry N c d S ↔ ∃ a b, entry N a c q ∧ entry N b d q ∧ entry N a b R
  let collapseIso := fun (N : YesMetaZFC.SetTheory.Structure) (A R B F : N.Domain) =>
    N.TransitiveSet B ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d A B F ∧
    (∀ x, member N x B → ∃ a, member N a A ∧ entry N a x F) ∧
    (∀ a, member N a A → ∀ b, member N b A → ∀ x, member N x B →
      entry N a x F → entry N b x F → a = b) ∧
    (∀ a, member N a A → ∀ b, member N b A → ∀ x, member N x B → ∀ y, member N y B →
      entry N a x F → entry N b y F → (entry N a b R ↔ member N x y))
  ∀ {Γ : Type _} {atom : Bool → Γ → Γ → Prop}
    (Q : YesMetaZFC.SetTheory.Internal.Bl_model_m atom) (ext : YesMetaZFC.SetTheory.Extensional Q.model)
    {F E₀ R₀ : L.Domain} {E R : M.Domain}
    (eqInner : L.IsSetRelationOn J E₀ F) (memInner : L.IsSetRelationOn J R₀ F)
    (eqOuter : M.IsSetRelationOn I E F.val) (memOuter : M.IsSetRelationOn I R F.val)
    (eqQuery : ∀ a b : L.Domain, member L a F → member L b F →
      (entry L a b E₀ ↔ entry M a.val b.val E))
    (memQuery : ∀ a b : L.Domain, member L a F → member L b F →
      (entry L a b R₀ ↔ entry M a.val b.val R))
    (row : {a // member M a F.val} → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (readEq : ∀ {a b s t}, row a s → row b t → (entry M a.val b.val E ↔ atom false s t))
    (readMem : ∀ {a b s t}, row a s → row b t → (entry M a.val b.val R ↔ atom true s t))
    (wf : YesMetaZFC.SetTheory.Wf_rel_d F.val R),
    E₀.val = E ∧ R₀.val = R ∧
    (∀ a c : L.Domain, YesMetaZFC.SetTheory.Internal.Qt_class_d F E₀ a c ↔
      YesMetaZFC.SetTheory.Internal.Qt_class_d F.val E a.val c.val) ∧
    YesMetaZFC.SetTheory.Internal.Qt_equiv_d F E₀ ∧ YesMetaZFC.SetTheory.Internal.Qt_equiv_d F.val E ∧
    ∃ q C S U f g : L.Domain,
      YesMetaZFC.SetTheory.Internal.Qt_map_d F E₀ q C ∧ quotientRelation L R₀ q S ∧
      collapseIso L C S U f ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d F U g ∧
      (∀ a x, entry L a x g ↔ ∃ c, entry L a c q ∧ entry L c x f) ∧
      YesMetaZFC.SetTheory.Internal.Qt_map_d F.val E q.val C.val ∧ quotientRelation M R q.val S.val ∧
      collapseIso M C.val S.val U.val f.val ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d F.val U.val g.val ∧
      (∀ a x, entry M a x g.val ↔ ∃ c, entry M a c q.val ∧ entry M c x f.val) ∧
      ∃ nu : Nonempty {x // member M x U.val},
      let target := YesMetaZFC.SetTheory.InnerModel.rt_model_l U.val nu
      ∃ j : Q.model.Domain → target.Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, member Q.model x y ↔ member target (j x) (j y)) ∧
        ∀ a s, row a s → entry M a.val (j (Q.term s)).val g.val := by
  intro M Z
  dsimp only
  intro Γ atom Q ext F E₀ R₀ E R eqInner memInner eqOuter memOuter eqQuery memQuery
    row decode encode readEq readMem wf
  obtain ⟨sameE, sameR, classes, equiv₀, equiv, q, C, S, U, f, g, quot₀, rel₀, iso₀, fn₀,
    graph₀, quot, rel, iso, fn, graph, readings⟩ :=
    YesMetaZFC.SetTheory.Internal.Bl_model_m.internal_collapse_constructible_l Z Q ext
      eqInner memInner eqOuter memOuter eqQuery memQuery row decode encode readEq readMem wf
  exact ⟨sameE, sameR, classes, equiv₀, equiv, q, C, S, U, f, g, quot₀,
    ⟨rel₀.pairs, rel₀.entries⟩,
    ⟨iso₀.transitive, iso₀.function, iso₀.onto, iso₀.injective, iso₀.member⟩,
    fn₀, graph₀, quot, ⟨rel.pairs, rel.entries⟩,
    ⟨iso.transitive, iso.function, iso.onto, iso.injective, iso.member⟩,
    fn, graph, readings⟩
