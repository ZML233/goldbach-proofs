import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CriticalPoint
import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.MeasuredJensenUltrapowerFactor

theorem Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalIndex := {i : M.Domain // M.IsOrdinal i}
  let Name := fun U : M.Domain => {v : M.Domain // M.mem v U}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ (a X B c R D H E T J Δ real : M.Domain)
    (hw : M.IsOmega ω) (cardinal : M.IsCardinal I κ) (aboveOmega : M.mem ω κ)
    (sourceLayer : YesMetaZFC.SetTheory.InnerModel.J_d a X) (ordinals : M.MemberSubset κ X)
    (empty : ∀ v, ¬ M.mem v B) (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ D) (large : M.mem H D)
    (enumeration : M.IsSetBijectionFromTo I E κ H) (increasing : M.IsIncreasingOrdinalSequence I E κ)
    (indiscernible : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H)
    (weak : ∃ C S Q F, YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T Q F)
    (family : ∃ C Q S P T' A F, YesMetaZFC.SetTheory.Internal.Mc_family_d Kp ω κ c X B B C Q S P T' J A F)
    (blueprint : YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B B H J Δ)
    (code : YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H real)
    (wf : WellFounded M.mem) (height : ∀ v, M.mem v κ ↔ M.mem v X ∧ M.IsOrdinal v),
    ∃ (j : L.Domain → L.Domain) (k P : L.Domain) (μ : M.Domain)
      (g : ordinalIndex → L.Domain),
      YesMetaZFC.SetTheory.Pe_d j ∧ M.IsOrdinal k.val ∧ L.mem k (j k) ∧
      (∀ v : L.Domain, L.mem v k → j v = v) ∧
      L.IsPowerSetOf P k ∧
      (∀ A : L.Domain, M.mem A.val μ ↔ L.mem A P ∧ L.mem k (j A)) ∧
      YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d k.val P.val μ ∧
      ∀ X : L.Domain,
        let Rep := {f : L.Domain // YesMetaZFC.SetTheory.InnerModel.Fn0_d k X f}
        let row := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := L)
        let large := fun (f h : Rep) (r : L.Domain → L.Domain → Prop) =>
          ∃ A : L.Domain, M.mem A.val μ ∧ ∀ i : L.Domain, L.mem i A ↔
            L.mem i k ∧ ∃ x y : L.Domain, row i x f.val ∧ row i y h.val ∧ r x y
        ∃ (eqv : Setoid Rep) (rel : Quotient eqv → Quotient eqv → Prop)
          (factor : Quotient eqv → L.Domain) (cst : ∀ x : L.Domain, L.mem x X → Quotient eqv),
          (∀ f h : Rep, eqv.r f h ↔ large f h Eq) ∧
          (∀ f h : Rep, rel (Quotient.mk eqv f) (Quotient.mk eqv h) ↔ large f h L.mem) ∧
          (∀ f : Rep, row k (factor (Quotient.mk eqv f)) (j f.val)) ∧
          WellFounded rel ∧ Function.Injective factor ∧
          (∀ q, L.mem (factor q) (j X)) ∧
          (∀ p q, rel p q ↔ L.mem (factor p) (factor q)) ∧
          (∀ x (inside : L.mem x X), factor (cst x inside) = j x) ∧
          ∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n), φ.FreeClosed →
            ∀ a : Fin n → ordinalIndex,
              (∀ i i', i < i' → M.mem (a i).val (a i').val) →
              ∀ inside : ∀ i, L.mem (g (a i)) X,
                ∀ z : L.Domain,
                  YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real φ ↔
                    YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
                      YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
                      (⟨fun i => factor (cst (g (a i)) (inside i)), fun _ => z⟩ :
                        YesMetaZFC.SetTheory.Env L n) φ := by
  intro M ZC ω κ
  dsimp only
  intro a X B c R D H E T J Δ real hw cardinal aboveOmega sourceLayer ordinals empty sourceModel
    measure large enumeration increasing indiscernible weak family blueprint code wf height
  let source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ := {
    a := a
    X := X
    B := B
    c := c
    R := R
    U := D
    H := H
    E := E
    T := T
    J := J
    Δ := Δ
    real := real
    omega := hw
    cardinal := cardinal
    above := aboveOmega
    layer := sourceLayer
    ordinals := ordinals
    empty := empty
    src := sourceModel
    measure := measure
    large := large
    enumeration := enumeration
    increasing := increasing
    indiscernible := indiscernible
    weak := weak
    family := family
    blueprint := blueprint
    code := code
  }
  obtain ⟨shift⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m.full_l_successor_l ZC source wf height
  obtain ⟨d, ultra, wellFounded, _, truth⟩ := shift.derived_ultrapower_factor_l wf
  refine ⟨shift.map, shift.critical, d.power, d.measure, shift.generator, shift.elementary,
    shift.critical_ordinal, shift.critical_move, shift.critical_fixed, d.power_spec, d.read, ultra, ?_⟩
  intro X
  refine ⟨d.ultrapowerSetoid X, d.ultrapowerMem, d.seedFactor,
    fun x inside => d.constantClass x inside, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun f => d.seed_value_entry_l f, wellFounded X, d.seed_factor_injective_l X,
    fun q => d.seed_factor_bound_l q, fun p q => d.seed_factor_mem_l p q,
    fun x inside => d.seed_factor_constant_l x inside, ?_⟩
  intro n φ closed a increasing inside z
  obtain ⟨Y, cover, reads⟩ := truth φ closed a increasing
  have h := reads z
  simp only [YesMetaZFC.SetTheory.InnerModel.SharpDerivedLMeasure_m.seed_factor_constant_l] at h ⊢
  exact h
