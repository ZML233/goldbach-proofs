import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.BlueprintInternalCollapse
import YesMetaZFC.SetTheory.InnerModel.Condensation.Collapse
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.TransitiveConstructibility
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.PureFormulaSentence

/-! # Recognizing the original term model's Jensen collapse -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The pure membership translation of the native constructibility sentence. -/
noncomputable def sharp_vl_sentence_m : Formula 0 0 :=
  source_core_l Axioms.vl_axiom.formula

/-- The original real's constructibility sentence is true precisely when the
    presented term model satisfies the native sentence. -/
theoremₛ Sharp_pure_real_d.vl_iff_l
    {N : Structure.{u}} {ω c X R H real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (names : M.MemberSubset H X) (cover : M.MemberSubset ω H)
    (repr : N.Domain → {x // M.mem x X}) (onto : Function.Surjective repr)
    (mem : ∀ x y, N.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R) :
    Sharp_formula_truth_d Z ω real sharp_vl_sentence_m ↔
      N.SatisfiesSentence Axioms.vl_axiom := by
  let s := Axioms.vl_axiom
  obtain ⟨z⟩ := N.nonempty
  let ρ : Env N 0 := ⟨Fin.elim0, fun _ => z⟩
  have read : Sharp_formula_truth_d Z ω real sharp_vl_sentence_m ↔ Formula.satisfies ρ s.formula :=
    (code.sentence_truth_l Z hw model names cover repr onto mem sharp_vl_sentence_m
      (source_core_closed_l s.formula s.freeClosed) ρ).trans (source_core_sat_l s.formula ρ)
  refine read.trans ⟨?_, ?_⟩
  · intro h
    apply (Structure.satisfiesSentence_iff N s).mpr
    intro f
    let τ : Env N 0 := ⟨Fin.elim0, f⟩
    exact (Formula.closed_env_l s.formula s.freeClosed (ρ := ρ) (η := τ) rfl).mp h
  · intro h
    exact (Structure.satisfiesSentence_iff N s).mp h ρ.free

/-- Close the existential query over its finitely many arguments and expand its atoms. -/
noncomputable def sharp_jensen_witness_sentence_m {n : Nat} (ψ : Delta0UnarySchema n) : Formula 0 0 :=
  source_core_l (Formula.forallClosure n (.existsE ψ.code.erase))

private theoremₛ sharp_jensen_witness_closed_l {n : Nat} (ψ : Delta0UnarySchema n) :
    (sharp_jensen_witness_sentence_m ψ).FreeClosed :=
  source_core_closed_l _ ((Definitional.Formula.freeClosed_forallClosure
    (show Formula 1 n from .existsE ψ.code.erase)).mpr ψ.code.closed)

/-- The closed rudimentary witness sentences and the microlevel witness sentence
    are true in the original decoded real. -/
noncomputable def Sharp_jensen_sentence_bits_d (ω real : M.Domain) : Prop :=
  (∀ k : Rd_sym, Sharp_formula_truth_d Z ω real (sharp_jensen_witness_sentence_m (jc_rud_s k))) ∧
    Sharp_formula_truth_d Z ω real (sharp_jensen_witness_sentence_m jc_cover_s)

private theoremₛ sharp_jensen_witness_sentence_l {N : Structure.{u}} {n : Nat}
    (ψ : Delta0UnarySchema n) (z : N.Domain)
    (total : ∀ η : Env N n, ∃ y, ψ.toUnarySchema.denote η y) :
    (Definitional.Semantics.satisfies Semantics.interpretation) (⟨Fin.elim0, fun _ => z⟩ : Env N 0) (sharp_jensen_witness_sentence_m ψ) := by
  let sentence : Definitional.ClosedFormula coreSignature 1 n := .existsE ψ.code
  let ρ : Env N 0 := ⟨Fin.elim0, fun _ => z⟩
  apply (source_core_sat_l (Formula.forallClosure n sentence.erase) ρ).mpr
  apply (Formula.satisfies_forallClosure_iff ρ.free sentence.erase).mpr
  intro v
  exact (Definitional.ClosedFormula.denote_iff sentence ⟨v, ρ.free⟩).mp (total ⟨v, ρ.free⟩)

/-- Record the original real's Jensen witness sentences by transporting the
    actual witnesses from the collapse through the original term model. -/
theoremₛ Sharp_pure_real_d.jensen_sentence_bits_l
    {N : Structure.{u}} {ω c X R H real a U : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (names : M.MemberSubset H X) (cover : M.MemberSubset ω H)
    (repr : N.Domain → {x // M.mem x X}) (reprOnto : Function.Surjective repr)
    (reprMem : ∀ x y, N.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R)
    (layer : J_d a U) {nu : Nonempty {x // M.mem x U}}
    (j : N.Domain → (rt_model_l U nu).Domain) (onto : Function.Surjective j)
    (mem : ∀ x y, N.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) :
    Sharp_jensen_sentence_bits_d Z ω real := by
  let K := ZF.models_kpi_l Z
  obtain ⟨z⟩ := N.nonempty
  let ρ : Env N 0 := ⟨Fin.elim0, fun _ => z⟩
  let τ : Env (rt_model_l U nu) 0 := ⟨Fin.elim0, fun _ => j z⟩
  have bit {n : Nat} (ψ : Delta0UnarySchema n)
      (total : ∀ η : Env (rt_model_l U nu) n, ∃ y, ψ.toUnarySchema.denote η y) :
      Sharp_formula_truth_d Z ω real (sharp_jensen_witness_sentence_m ψ) := by
    let φ := sharp_jensen_witness_sentence_m ψ
    have closed := sharp_jensen_witness_closed_l ψ
    have truth : (Definitional.Semantics.satisfies Semantics.interpretation) τ φ := sharp_jensen_witness_sentence_l ψ (j z) total
    have same : (image_env_l j ρ).bound = τ.bound := funext fun i => Fin.elim0 i
    have moved :=
      (pure_raise_sat_l φ ρ).symm.trans
        ((formula_image_l j onto mem (pure_raise_m φ) ρ).trans
          ((pure_raise_sat_l φ (image_env_l j ρ)).trans (pure_closed_env_l φ closed same)))
    exact (code.sentence_truth_l Z hw model names cover repr reprOnto reprMem φ closed ρ).mpr
      (moved.mpr truth)
  have tr := jh_value_transitive_l K layer.2
  have rud := jh_value_closed_l K layer.1 layer.2
  exact ⟨fun k => bit (jc_rud_s k) (jc_rud_total_l (ZF.modelsKP Z) tr rud nu k),
    bit jc_cover_s (jc_cover_total_l K layer.1 layer.2 nu)⟩

/-- Well-foundedness of the original term quotient gives the internal minimal-element
    condition on the row relation through its actual membership readback. -/
theoremₛ sharp_em_rows_well_founded_l {Γ : Type u} {atom : Bool → Γ → Γ → Prop}
    {F R : M.Domain} (qM : Bl_model_m atom) (row : {a // M.mem a F} → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s)
    (read_mem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val R ↔ atom true s t))
    (wf : WellFounded qM.model.mem) : Wf_rel_d F R := by
  classical
  let term (a : {a // M.mem a F}) := Classical.choose (decode a)
  have read (a : {a // M.mem a F}) : row a (term a) := Classical.choose_spec (decode a)
  let value (a : {a // M.mem a F}) := qM.term (term a)
  have well : WellFounded (fun a b : {a // M.mem a F} => Rd_entry_d a.val b.val R) := by
    apply Subrelation.wf _ (InvImage.wf value wf)
    intro a b edge
    exact (qM.mem_iff (term a) (term b)).mpr ((read_mem (read a) (read b)).mp edge)
  intro Y sub nonempty
  have minimum (a : {a // M.mem a F}) :
      M.mem a.val Y → ∃ y, M.mem y Y ∧ ∀ b, M.mem b Y → ¬ Rd_entry_d b y R := by
    induction a using well.induction with
    | h a ih =>
      intro aY
      by_cases prev : ∃ b, M.mem b Y ∧ Rd_entry_d b a.val R
      · obtain_dep ⟨b, bY, ba⟩ := prev
        exact ih ⟨b, sub b bY⟩ ba bY
      · exact ⟨a.val, aY, fun b bY ba => prev ⟨b, bY, ba⟩⟩
  obtain ⟨a, aY⟩ := nonempty
  exact minimum ⟨a, sub a aY⟩ aY

include Z in
/-- Collapse the original two-sided term rows and recognize the carrier using
    the original quotient's native constructibility sentence. -/
theoremₛ sharp_em_internal_jensen_collapse_l
    {Γ : Type u} {atom : Bool → Γ → Γ → Prop} {F E R : M.Domain}
    (qM : Bl_model_m atom) (vl : qM.model.SatisfiesSentence Axioms.vl_axiom)
    (ext : Extensional qM.model) (row : {a // M.mem a F} → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (eq_bound : ∀ a b, Rd_entry_d a b E → M.mem a F ∧ M.mem b F)
    (read_eq : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val E ↔ atom false s t))
    (read_mem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val R ↔ atom true s t))
    (wf : Wf_rel_d F R) :
    ∃ a q C S U f g, J_d a U ∧ Qt_map_d F E q C ∧ Wc_iso_d C S U f ∧ Fn0_d F U g ∧
      (∀ d x, Rd_entry_d d x g ↔ ∃ b, Rd_entry_d d b q ∧ Rd_entry_d b x f) ∧
      ∃ nu : Nonempty {x // M.mem x U},
      ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
        ∀ d s, row d s → Rd_entry_d d.val (j (qM.term s)).val g := by
  obtain_dep ⟨q, C, S, U, f, g, quot, iso, fn, graph, nu, j, bij, mem, reads⟩ :=
    qM.internal_collapse_l Z ext row decode encode eq_bound read_eq read_mem wf
  let s := Axioms.vl_axiom
  obtain ⟨z⟩ := qM.model.nonempty
  let ρ : Env qM.model 0 := ⟨Fin.elim0, fun _ => z⟩
  have truth := (Structure.satisfiesSentence_iff _ s).mp vl ρ.free
  have moved := (formula_image_l j bij.2 mem s.formula ρ).mp truth
  have target : (rt_model_l U nu).SatisfiesSentence s := by
    apply (Structure.satisfiesSentence_iff _ s).mpr
    intro free
    let τ : Env (rt_model_l U nu) 0 := ⟨Fin.elim0, free⟩
    have same : (image_env_l j ρ).bound = τ.bound := funext fun i => Fin.elim0 i
    exact (Formula.closed_env_l s.formula s.freeClosed same).mp moved
  obtain_dep ⟨a, layer⟩ := rt_jensen_of_vl_l Z nu iso.transitive target
  exact ⟨a, q, C, S, U, f, g, layer, quot, iso, fn, graph, nu, j, bij, mem, reads⟩

end YesMetaZFC.SetTheory.InnerModel
