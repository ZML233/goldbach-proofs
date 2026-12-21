import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.BlueprintInternalCollapse
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientCollapseImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model

/-! # 同一实际项集上零锐锋商及坍塌的绝对性 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- On the same actual term carrier, two complete pairwise query readings
identify the equivalence classes and the quotient relation. The collapse and
the term-value graph are built in (l_model_l (ZF.models_kpi_l Z)) and read the original ambient EM terms. -/
theoremₛ Bl_model_m.internal_collapse_constructible_l
    {Γ : Type u} {atom : Bool → Γ → Γ → Prop} (Q : Bl_model_m atom)
    (ext : Extensional Q.model) {F E₀ R₀ : ((l_model_l (ZF.models_kpi_l Z))).Domain} {E R : M.Domain}
    (eqInner : ((l_model_l (ZF.models_kpi_l Z))).IsSetRelationOn (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E₀ F)
    (memInner : ((l_model_l (ZF.models_kpi_l Z))).IsSetRelationOn (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) R₀ F)
    (eqOuter : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) E F.val)
    (memOuter : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R F.val)
    (eqQuery : ∀ a b : ((l_model_l (ZF.models_kpi_l Z))).Domain, ((l_model_l (ZF.models_kpi_l Z))).mem a F → ((l_model_l (ZF.models_kpi_l Z))).mem b F →
      (Rd_entry_d a b E₀ ↔ Rd_entry_d a.val b.val E))
    (memQuery : ∀ a b : ((l_model_l (ZF.models_kpi_l Z))).Domain, ((l_model_l (ZF.models_kpi_l Z))).mem a F → ((l_model_l (ZF.models_kpi_l Z))).mem b F →
      (Rd_entry_d a b R₀ ↔ Rd_entry_d a.val b.val R))
    (row : {a // M.mem a F.val} → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (readEq : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val E ↔ atom false s t))
    (readMem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val R ↔ atom true s t))
    (wf : Wf_rel_d F.val R) :
    E₀.val = E ∧ R₀.val = R ∧
    (∀ a c : ((l_model_l (ZF.models_kpi_l Z))).Domain, Qt_class_d F E₀ a c ↔ Qt_class_d F.val E a.val c.val) ∧
    Qt_equiv_d F E₀ ∧ Qt_equiv_d F.val E ∧
    ∃ q C S U f g : ((l_model_l (ZF.models_kpi_l Z))).Domain,
      Qt_map_d F E₀ q C ∧ Qt_relation_d R₀ q S ∧ Wc_iso_d C S U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ c, Rd_entry_d a c q ∧ Rd_entry_d c x f) ∧
      Qt_map_d F.val E q.val C.val ∧ Qt_relation_d R q.val S.val ∧
      Wc_iso_d C.val S.val U.val f.val ∧ Fn0_d F.val U.val g.val ∧
      (∀ a x, Rd_entry_d a x g.val ↔ ∃ c, Rd_entry_d a c q.val ∧ Rd_entry_d c x f.val) ∧
      ∃ nu : Nonempty {x // M.mem x U.val},
      ∃ j : Q.model.Domain → (rt_model_l U.val nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, Q.model.mem x y ↔ (rt_model_l U.val nu).mem (j x) (j y)) ∧
        ∀ a s, row a s → Rd_entry_d a.val (j (Q.term s)).val g.val := by
  let ZL := l_model_zf_l Z
  let e : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have full (a : ((l_model_l (ZF.models_kpi_l Z))).Domain) (y : M.Domain) :
      M.mem y (e a) ↔ ∃ x, ((l_model_l (ZF.models_kpi_l Z))).mem x a ∧ e x = y :=
    ⟨fun hy => ⟨⟨y, l_transitive_l (ZF.models_kpi_l Z) a.property hy⟩, hy, rfl⟩,
      fun ⟨_, hx, eq⟩ => eq ▸ hx⟩
  have sameE : E₀.val = E := quotient_query_relation_eq_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) e inj full eqInner eqOuter eqQuery
  have sameR : R₀.val = R := quotient_query_relation_eq_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) e inj full memInner memOuter memQuery
  have classes (a c : ((l_model_l (ZF.models_kpi_l Z))).Domain) : Qt_class_d F E₀ a c ↔ Qt_class_d F.val E a.val c.val := by
    have common : Qt_class_d F E₀ a c ↔ Qt_class_d F.val E₀.val a.val c.val :=
      qt_class_image_iff_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) e inj full
    exact common.trans (by rw [sameE])
  obtain_dep ⟨q, C, S, U, f, g, equiv, quot, relation, iso, fn, graph, readings⟩ :=
    Q.internal_collapse_relation_l Z ext row decode encode eqOuter.2 readEq readMem wf
  have equivImage : Qt_equiv_d F.val E₀.val := sameE.symm ▸ equiv
  have equiv₀ : Qt_equiv_d F E₀ := qt_equiv_reflect_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) e inj full equivImage
  have quot' : Qt_map_d F.val E₀.val q C := sameE.symm ▸ quot
  have relation' : Qt_relation_d R₀.val q S := sameR.symm ▸ relation
  obtain_dep ⟨q₀, C₀, S₀, U₀, f₀, g₀, quot₀, relation₀, iso₀, fn₀, graph₀,
      eqQ, eqC, eqS, eqU, eqF, eqG⟩ :=
    quotient_collapse_preimage_l ZL Z e inj full quot' relation' iso fn graph
  change q₀.val = q at eqQ
  change C₀.val = C at eqC
  change S₀.val = S at eqS
  change U₀.val = U at eqU
  change f₀.val = f at eqF
  change g₀.val = g at eqG
  refine ⟨sameE, sameR, classes, equiv₀, equiv, q₀, C₀, S₀, U₀, f₀, g₀,
    quot₀, relation₀, iso₀, fn₀, graph₀, ?_⟩
  rw [eqQ, eqC, eqS, eqU, eqF, eqG]
  exact ⟨quot, relation, iso, fn, graph, readings⟩

end YesMetaZFC.SetTheory.Internal
