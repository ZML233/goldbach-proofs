import YesMetaZFC.SetTheory.Card.Aleph.Recursion
import Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness.DevlinPureRealExtensionality
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenGenerators
import Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness.MeasuredJensenGenerators

/-! # Devlin V.2.10 for the reals read from actual sources on full L -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC) {ω : M.Domain}

/-- Use exactly the positive finite-index Alephs in Devlin's comparison. -/
private theoremₛ sharp_finite_positive_alephs_l (hw : M.IsOmega ω) (n : Nat) :
    ∃ a : Fin n → ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), ∀ i j, i < j → M.mem (a i).val (a j).val := by
  obtain_dep ⟨indices, numbered⟩ := wt_collect_l (fun i : Fin n => num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (i.val + 1))
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  have ord (i : Fin n) : M.IsOrdinal (indices i) :=
    ow.mem (num_mem_l (ZFC.models_zf_l ZC).1 hw (numbered i))
  obtain_dep ⟨a, aleph⟩ := wt_collect_l (fun i : Fin n => by
    obtain ⟨value, isAleph, _⟩ := ZF.aleph_existsUnique (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (ord i)
    exact show ∃ x, M.IsAlephNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (indices i) x from ⟨value, isAleph⟩)
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  have zeroAleph : M.IsAlephNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω zero ω := (ZF.aleph_zero_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) nz).mpr rfl
  have wc := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw
  have grows := ZF.aleph_isIncreasingOnOrdinals (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) wc
  have card (i : Fin n) : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (a i) :=
    ⟨ZF.aleph_isCardinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) wc (ord i) (aleph i),
      grows zero (indices i) (Structure.IsOrdinal.of_no_members nz) (ord i)
        (num_lt_l (ZFC.models_zf_l ZC).1 nz (numbered i) (Nat.zero_lt_succ _)) ω (a i) zeroAleph (aleph i)⟩
  refine ⟨fun i => ⟨a i, card i⟩, ?_⟩
  intro i j ij
  have smaller : i.val < j.val := ij
  exact grows (indices i) (indices j) (ord i) (ord j)
    (num_lt_l (ZFC.models_zf_l ZC).1 (numbered i) (numbered j) (Nat.succ_lt_succ smaller)) (a i) (a j) (aleph i) (aleph j)

/-- Both full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) truth readers use the same tuple since their actual generators
    agree at every uncountable cardinal index. -/
private theoremₛ sharp_full_l_formula_truth_eq_l {D₀ D₁ : M.Domain}
    (hw : M.IsOmega ω) (g₀ g₁ : ({a : M.Domain // M.IsOrdinal a}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain)
    (agrees : ∀ a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), g₀ ⟨a.val, a.property.1.1⟩ = g₁ ⟨a.val, a.property.1.1⟩)
    (read₀ : ∀ {d : Nat} (φ : Formula 0 d), φ.FreeClosed → ∀ a : Fin d → ({a : M.Domain // M.IsOrdinal a}),
      (∀ i j, i < j → M.mem (a i).val (a j).val) → ∀ z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain,
      Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω D₀ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => g₀ (a i), fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d) φ)
    (read₁ : ∀ {d : Nat} (φ : Formula 0 d), φ.FreeClosed → ∀ a : Fin d → ({a : M.Domain // M.IsOrdinal a}),
      (∀ i j, i < j → M.mem (a i).val (a j).val) → ∀ z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain,
      Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω D₁ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => g₁ (a i), fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d) φ)
    {d : Nat} (φ : Formula 0 d) (closed : φ.FreeClosed) :
    Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω D₀ φ ↔ Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω D₁ φ := by
  obtain_dep ⟨a, grows⟩ := sharp_finite_positive_alephs_l ZC hw d
  let indices (i : Fin d) : ({a : M.Domain // M.IsOrdinal a}) := ⟨(a i).val, (a i).property.1.1⟩
  let z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨ω, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))⟩
  let ρ₀ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d := ⟨fun i => g₀ (indices i), fun _ => z⟩
  let ρ₁ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d := ⟨fun i => g₁ (indices i), fun _ => z⟩
  have left : Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω D₀ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ₀ φ := read₀ φ closed indices grows z
  have right : Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω D₁ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ₁ φ := read₁ φ closed indices grows z
  have same : ρ₀.bound = ρ₁.bound := funext fun i => agrees (a i)
  exact left.trans ((pure_closed_env_l φ closed (ρ := ρ₀) (η := ρ₁) same).trans right.symm)

/-- The two remarkable reals returned by independent cofinal condensations
    agree as sets. Each shift reads the code of its own original source. -/
theoremₛ sharp_devlin_cofinal_real_unique_l {κ₀ κ₁ : M.Domain}
    (left : Sharp_remarkable_source_m ZC ω κ₀) (right : Sharp_remarkable_source_m ZC ω κ₁)
    (leftShift : Sharp_remarkable_l_shift_m ZC left) (rightShift : Sharp_remarkable_l_shift_m ZC right)
    (wf : WellFounded M.mem) : left.real = right.real := by
  refine sharp_pure_real_eq_of_formula_truth_l (ZFC.models_zf_l ZC) left.omega wf left.code right.code left.src right.src
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) left.layer.2) (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) right.layer.2)
    left.inside right.inside left.weak.point right.weak.point left.indiscernible right.indiscernible
    left.cover right.cover left.enumeration right.enumeration left.increasing right.increasing ?_
  intro d φ closed
  exact sharp_full_l_formula_truth_eq_l ZC left.omega leftShift.generator rightShift.generator
    (fun a => Subtype.ext ((leftShift.generator_cardinal_fixed_l a).trans
      (rightShift.generator_cardinal_fixed_l a).symm)) leftShift.truth rightShift.truth φ closed

/-- The code from the original condensation and the code from a normal
    measure agree by the same full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) comparison. -/
theoremₛ sharp_devlin_cofinal_measurable_real_eq_l {κ₀ κ₁ : M.Domain}
    (left : Sharp_remarkable_source_m ZC ω κ₀) (right : Sharp_measurable_source_m ZC ω κ₁)
    (leftShift : Sharp_remarkable_l_shift_m ZC left) (rightShift : Sharp_measurable_l_shift_m ZC right)
    (wf : WellFounded M.mem) : left.real = right.real := by
  obtain_dep ⟨_, _, _, _, weak⟩ := right.weak
  have sub : M.MemberSubset right.H right.X := fun x hx =>
    right.ordinals x (right.measure.ultra.1.1 right.H right.large x hx)
  have cover : M.MemberSubset ω κ₁ := right.cardinal.1.transitive ω right.above
  refine sharp_pure_real_eq_of_formula_truth_l (ZFC.models_zf_l ZC) left.omega wf left.code right.code left.src right.src
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) left.layer.2) (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) right.layer.2)
    left.inside sub left.weak.point weak.point left.indiscernible right.indiscernible
    left.cover cover left.enumeration right.enumeration.1.1 left.increasing right.increasing ?_
  intro d φ closed
  exact sharp_full_l_formula_truth_eq_l ZC left.omega leftShift.generator rightShift.generator
    (fun a => Subtype.ext ((leftShift.generator_cardinal_fixed_l a).trans
      (rightShift.generator_cardinal_fixed_l a).symm)) leftShift.truth rightShift.truth φ closed

end YesMetaZFC.SetTheory.InnerModel
