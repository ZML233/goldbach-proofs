import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CommonHaarTranslate.lean
section
open MeasureTheory Set
open scoped ENNReal
namespace Green17
namespace PrefixHitting

 
theorem map_add_prod_leftInvariant {A G : Type*} [MeasurableSpace A]
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure G) [SFinite ν] [ν.IsAddLeftInvariant]
    (T : A → G) (hT : Measurable T) :
    (μ.prod ν).map (fun z : A × G => T z.1 + z.2) = ν := by
  ext s hs
  have hmap : Measurable (fun z : A × G => T z.1 + z.2) :=
    (hT.comp measurable_fst).add measurable_snd
  rw [Measure.map_apply hmap hs, Measure.prod_apply (hs.preimage hmap)]
  have h (x : A) : ν ((fun y : G => (x,y)) ⁻¹' ((fun z : A × G => T z.1 + z.2) ⁻¹' s)) = ν s :=
    measure_preimage_add ν (T x) s
  simp [h]

end PrefixHitting
end Green17
end

-- Green17/NeighborhoodSupport.lean
section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting

def chargesNeighborhoods {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (a : A) : Prop :=
  ∀ U : Set A, IsOpen U → a ∈ U → 0 < μ U

theorem chargesNeighborhoods_of_openPos {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsOpenPosMeasure] (a : A) : chargesNeighborhoods μ a :=
  fun U hU ha => hU.measure_pos μ ⟨a,ha⟩

theorem chargesNeighborhoods_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) (f : A → B) (hm : Measurable f) (hf : Continuous f)
    (a : A) (ha : chargesNeighborhoods μ a) :
    chargesNeighborhoods (μ.map f) (f a) := by
  intro V hV hv
  rw [Measure.map_apply hm hV.measurableSet]
  exact ha _ (hV.preimage hf) hv

theorem chargesNeighborhoods_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] (a : A) (b : B)
    (ha : chargesNeighborhoods μ a) (hb : chargesNeighborhoods ν b) :
    chargesNeighborhoods (μ.prod ν) (a,b) := by
  intro U hU hmem
  have hU' : U ∈ 𝓝 (a,b) := hU.mem_nhds hmem
  rw [nhds_prod_eq] at hU'
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hU'
  obtain ⟨s',hs's,hs'o,hs'a⟩ := mem_nhds_iff.mp hs
  obtain ⟨t',ht't,ht'o,ht'b⟩ := mem_nhds_iff.mp ht
  have hsub : s' ×ˢ t' ⊆ U := (Set.prod_mono hs's ht't).trans hst
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (ha s' hs'o hs'a).ne' (hb t' ht'o ht'b).ne'

theorem triple_zero_neighborhood {G : Type*} [Zero G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure (G × G × G)) (hν : chargesNeighborhoods ν (0,0,0)) :
    ∀ V : Set G, IsOpen V → 0 ∈ V → 0 < ν (V ×ˢ (V ×ˢ V)) :=
  fun _ hV hv => hν _ (hV.prod (hV.prod hV)) ⟨hv,hv,hv⟩

end PrefixHitting
end Green17
end

-- Green17/PhaseSplit.lean
section
namespace Green17

 
theorem exists_phase_retraction {B : Type*} [AddCommGroup B]
    (E : AddSubgroup B) [DivisibleBy E ℤ] :
    ∃ r : B →+ E, r.comp E.subtype = AddMonoidHom.id E := by
  exact (Module.Baer.of_divisible E).extension_property_addMonoidHom
    E.subtype Subtype.val_injective (AddMonoidHom.id E)

 
theorem phase_complement_mem_ker {B : Type*} [AddCommGroup B]
    {E : AddSubgroup B} (r : B →+ E) (hr : r.comp E.subtype = AddMonoidHom.id E)
    (x : B) : x - (r x : B) ∈ r.ker := by
  have h : r (r x : B) = r x := DFunLike.congr_fun hr (r x)
  simp [AddMonoidHom.mem_ker, map_sub, h]

 
theorem phase_relation_eq_zero {B : Type*} [AddCommGroup B]
    {E : AddSubgroup B} (r : B →+ E) (hr : r.comp E.subtype = AddMonoidHom.id E)
    {x : B} (hE : x ∈ E) (hK : x ∈ r.ker) : x = 0 := by
  have h : r x = (⟨x, hE⟩ : E) := DFunLike.congr_fun hr ⟨x, hE⟩
  exact congrArg Subtype.val (h.symm.trans (AddMonoidHom.mem_ker.mp hK))

 
theorem diagonal_phase_relation {Sg B : Type*} [AddCommGroup B]
    (S : Set (Sg × Sg × Sg)) (a b c : Sg → B)
    (hdiag : ∀ x, (x, x, x) ∈ S)
    (hrel : ∀ p ∈ S, a p.1 + b p.2.1 + c p.2.2 = 0) :
    a + b + c = 0 := by
  funext x
  exact hrel (x, x, x) (hdiag x)

end Green17
end

-- Green17/PhaseHaarMoments.lean
section
open MeasureTheory
namespace Green17.PhaseHaar

theorem integral_circleCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (χ : G →* Circle) :
    (∫ x, ((χ x : Circle) : ℂ) ∂μ) = @ite ℂ (χ = 1) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp
  · have hn : ∃ g, χ g ≠ 1 := by
      by_contra! h
      exact hχ (MonoidHom.ext h)
    obtain ⟨g,hg⟩ := hn
    simp only [ite_eq_right hχ]
    have hf : (fun x => ((χ (g * x) : Circle) : ℂ)) =
        (fun x => (χ g : ℂ) * (χ x : ℂ)) := by
      funext x
      simp
    have hh := MeasureTheory.integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) g
    rw [hf, integral_const_mul] at hh
    have he : (χ g : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hg (Circle.coe_eq_one.mp h))
    apply (mul_eq_zero.mp _).resolve_left he
    rw [sub_mul, one_mul, hh, sub_self]

end Green17.PhaseHaar
end

-- Green17/PhaseMomentUniqueness.lean
section
open MeasureTheory BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar

section
variable {X A : Type*} [TopologicalSpace X] [Group A]
variable (φ : A →* (X → Circle)) (hφ : ∀ a, Continuous (φ a))

 
noncomputable def circleCoordinate (a : A) : X →ᵇ ℂ where
  toFun x := φ a x
  continuous_toFun := continuous_subtype_val.comp (hφ a)
  map_bounded' := ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simpa only [Circle.norm_coe] using (show (1:ℝ)+1 ≤ 2 from le_of_eq (by ring)))⟩

@[simp] theorem circleCoordinate_apply (a : A) (x : X) :
    circleCoordinate φ hφ a x = (φ a x : ℂ) := rfl

private noncomputable def circleCoordinates : A →* (X →ᵇ ℂ) where
  toFun := circleCoordinate φ hφ
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

private noncomputable def circleAlgebra : MonoidAlgebra ℂ A →ₐ[ℂ] (X →ᵇ ℂ) :=
  MonoidAlgebra.lift ℂ (X →ᵇ ℂ) A (circleCoordinates φ hφ)

private theorem circleAlgebra_apply (w : MonoidAlgebra ℂ A) (x : X) :
    circleAlgebra φ hφ w x = w.coeff.sum (fun a z => z * (φ a x : ℂ)) := by
  simp [circleAlgebra, circleCoordinates, MonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]

private theorem star_mem_circleAlgebra_range {f : X →ᵇ ℂ}
    (hf : f ∈ (circleAlgebra φ hφ).range) : star f ∈ (circleAlgebra φ hφ).range := by
  obtain ⟨w,rfl⟩ := hf
  let z := w.map (starRingEnd ℂ).toAddMonoidHom
  let e : A ↪ A := ⟨Inv.inv, inv_injective⟩
  refine ⟨.ofCoeff <| z.coeff.embDomain e,?_⟩
  ext x
  simp [circleAlgebra_apply,Finsupp.sum_embDomain,z,Finsupp.sum_mapRange_index,e,
    -Circle.coe_inv, Circle.coe_inv_eq_conj]

private noncomputable def circlePolynomials : StarSubalgebra ℂ (X →ᵇ ℂ) where
  toSubalgebra := (circleAlgebra φ hφ).range
  star_mem' := star_mem_circleAlgebra_range φ hφ

private theorem circleCoordinate_mem (a : A) :
    circleCoordinate φ hφ a ∈ circlePolynomials φ hφ := by
  refine ⟨.single a 1,?_⟩
  ext x
  simp [circleAlgebra_apply]

include hφ in

 
theorem measure_ext_of_circle_moments [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hsep : ∀ x y : X, x ≠ y → ∃ a, φ a x ≠ φ a y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, (∫ x, (φ a x : ℂ) ∂μ) = ∫ x, (φ a x : ℂ) ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := circlePolynomials φ hφ)
  · intro x y hne
    obtain ⟨a, ha⟩ := hsep x y hne
    use circleCoordinate φ hφ a
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨circleCoordinate φ hφ a,circleCoordinate_mem φ hφ a,rfl⟩,
      fun he => ha (Circle.coe_injective he)⟩
  · intro g hg
    change g ∈ (circleAlgebra φ hφ).range at hg
    obtain ⟨w,hw⟩ := hg
    rw [← hw]
    change (∫ x, circleAlgebra φ hφ w x ∂μ) = ∫ x, circleAlgebra φ hφ w x ∂ν
    simp only [circleAlgebra_apply]
    have hs (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x, w.coeff.sum (fun a z => z * (φ a x : ℂ)) ∂ρ) =
          w.coeff.sum (fun a z => ∫ x, z * (φ a x : ℂ) ∂ρ) :=
      integral_finsetSum _ (fun a _ => ((circleCoordinate φ hφ a).integrable ρ).const_mul _)
    rw [hs μ,hs ν]
    exact Finset.sum_congr rfl (fun a _ => by simp [integral_const_mul,h])

end

end Green17.PhaseHaar
end

-- Green17/PhaseCharacterSeparation.lean
section
namespace Green17.PhaseHaar

theorem exists_character_ne_zero {A : Type*} [AddCommGroup A] (x : A) (hx : x ≠ 0) :
    ∃ f : A →+ UnitAddCircle, f x ≠ 0 := by
  let m := addOrderOf x
  let t : ℝ := if m = 0 then 1/2 else 1/(m : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    by_cases hm : m = 0
    · norm_num [t,hm]
    · have hm1 : m ≠ 1 := fun he => hx (by have h := addOrderOf_nsmul_eq_zero x; rw [show addOrderOf x = 1 from he, one_nsmul] at h; exact h)
      have hgt : 1 < m := by omega
      have hreal : (1 : ℝ) < m := by exact_mod_cast hgt
      simp only [t,ite_eq_right hm,Set.mem_Ico]
      exact ⟨by positivity,(div_lt_one (by linarith)).mpr hreal⟩
  have ht0 : t ≠ 0 := by
    unfold t
    split <;> positivity
  have htz : (t : UnitAddCircle) ≠ 0 := fun h =>
    ht0 ((AddCircle.coe_eq_zero_iff_of_mem_Ico ht).mp h)
  have hmt : (m : ℤ) • (t : UnitAddCircle) = 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1,?_⟩
      simp [t,hm,zsmul_eq_mul,hz]
  let H := AddSubgroup.zmultiples x
  let e : ℤ →+ H := (zmultiplesHom A x).codRestrict H (fun n => ⟨n,rfl⟩)
  have he : Function.Surjective e := by
    rintro ⟨y,n,rfl⟩
    exact ⟨n,rfl⟩
  let g : ℤ →+ UnitAddCircle := zmultiplesHom UnitAddCircle (t : UnitAddCircle)
  have hk : e.ker ≤ g.ker := by
    intro n hn
    have hnx : n • x = 0 := congrArg Subtype.val hn
    obtain ⟨j,hj⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hnx
    change n • (t : UnitAddCircle) = 0
    rw [show n = (m : ℤ) * j from hj, mul_comm, mul_smul, hmt, smul_zero]
  let h := e.liftOfSurjective he ⟨g,hk⟩
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    H.subtype Subtype.val_injective h
  refine ⟨f,?_⟩
  have hf1 := DFunLike.congr_fun hf (e 1)
  have hl : h (e 1) = g 1 := by simp [h]
  have h1 : ((e 1 : H) : A) = x := one_zsmul _ 
  change f ((e 1 : H) : A) = h (e 1) at hf1
  rw [h1,hl] at hf1
  exact hf1.trans_ne (by simpa [g] using htz)

theorem exists_quotient_character_separating {A : Type*} [AddCommGroup A]
    (R : AddSubgroup A) {x : A} (hx : x ∉ R) :
    ∃ f : A →+ UnitAddCircle, (∀ r ∈ R, f r = 0) ∧ f x ≠ 0 := by
  have hx' : (x : A ⧸ R) ≠ 0 := fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨f,hf⟩ := exists_character_ne_zero (x : A ⧸ R) hx'
  refine ⟨f.comp (QuotientAddGroup.mk' R), ?_, hf⟩
  intro r hr
  change f (r : A ⧸ R) = 0
  rw [(QuotientAddGroup.eq_zero_iff r).mpr hr,map_zero]

end Green17.PhaseHaar
end

-- Green17/PhaseEnergy.lean
section
open Filter
open scoped BigOperators

namespace Green17

abbrev ScalarPhaseArray (N : ℕ → ℕ) := (n : ℕ) → Fin (N n) → AddCircle (1 : ℝ)

noncomputable def scalarPhaseEnergy {N : ℕ → ℕ} (v : ScalarPhaseArray N) (n : ℕ) : ℝ :=
  ∑ i, ‖v n i‖ ^ 2

 
noncomputable def boundedPhaseSubgroup (N : ℕ → ℕ) (U : Filter ℕ) :
    AddSubgroup (ScalarPhaseArray N) := {
  carrier := {v | ∃ M : ℝ, ∀ᶠ n in U, scalarPhaseEnergy v n ≤ M},
  zero_mem' := ⟨0, Filter.Eventually.of_forall (by intro n; simp [scalarPhaseEnergy])⟩,
  neg_mem' := by
    rintro v ⟨M, hM⟩
    exact ⟨M, hM.mono (by intro n hn; simpa [scalarPhaseEnergy] using hn)⟩, add_mem' := by
    rintro v w ⟨M, hM⟩ ⟨K, hK⟩
    refine ⟨2 * (M + K), (hM.and hK).mono ?_⟩
    rintro n ⟨hv, hw⟩
    calc
      scalarPhaseEnergy (v + w) n ≤ ∑ i, (2 * (‖v n i‖ ^ 2 + ‖w n i‖ ^ 2)) := by
        unfold scalarPhaseEnergy
        apply Finset.sum_le_sum
        intro i _
        change ‖v n i + w n i‖ ^ 2 ≤ _
        have h := norm_add_le (v n i) (w n i)
        have hs := mul_self_le_mul_self (norm_nonneg _) h
        nlinarith [sq_nonneg (‖v n i‖ - ‖w n i‖)]
      _ = 2 * (scalarPhaseEnergy v n + scalarPhaseEnergy w n) := by
        unfold scalarPhaseEnergy
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
}
 
theorem exists_circle_root_norm_le (x : AddCircle (1 : ℝ)) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : AddCircle (1 : ℝ), m • y = x ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨a⟩ := x
  change ∃ y : AddCircle (1 : ℝ), m • y = (a : AddCircle (1 : ℝ)) ∧
    ‖y‖ ≤ ‖(a : AddCircle (1 : ℝ))‖
  let b : ℝ := a - (round a : ℝ)
  have hmc : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨(↑(b / (m : ℝ)) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hmc]
    simp [b]
  · calc
      ‖(↑(b / (m : ℝ)) : AddCircle (1 : ℝ))‖ ≤ ‖b / (m : ℝ)‖ :=
        QuotientAddGroup.norm_mk_le_norm
      _ ≤ |b| := by
        rw [Real.norm_eq_abs, abs_div]
        have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        exact div_le_self (abs_nonneg _) h
      _ = ‖(a : AddCircle (1 : ℝ))‖ := by
        simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]

 
noncomputable abbrev boundedPhase_divisible (N : ℕ → ℕ) (U : Filter ℕ) :
    DivisibleBy (boundedPhaseSubgroup N U) ℤ := by
  classical
  have hr : ∀ x : boundedPhaseSubgroup N U, ∀ m : ℤ, m ≠ 0 →
      ∃ y : boundedPhaseSubgroup N U, m • y = x := by
    intro x m hm
    let y : ScalarPhaseArray N := fun n i => Classical.choose
      (exists_circle_root_norm_le (x.val n i) m hm)
    have hy : ∀ n i, m • y n i = x.val n i ∧ ‖y n i‖ ≤ ‖x.val n i‖ :=
      fun n i => Classical.choose_spec (exists_circle_root_norm_le (x.val n i) m hm)
    obtain ⟨M, hM⟩ := x.property
    have hmem : y ∈ boundedPhaseSubgroup N U := by
      refine ⟨M, hM.mono ?_⟩
      intro n hn
      apply le_trans _ hn
      unfold scalarPhaseEnergy
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hy n i).2 2
    refine ⟨⟨y, hmem⟩, ?_⟩
    apply Subtype.ext
    funext n i
    exact (hy n i).1
  exact
    { div := fun x m => if hm : m = 0 then 0 else Classical.choose (hr x m hm)
      div_zero := by intro x; simp
      div_cancel := by
        intro m x hm
        simp only [dite_eq_right hm]
        exact Classical.choose_spec (hr x m hm) }

 
theorem exists_boundedPhase_retraction (N : ℕ → ℕ) (U : Filter ℕ) :
    ∃ r : ScalarPhaseArray N →+ boundedPhaseSubgroup N U,
      r.comp (boundedPhaseSubgroup N U).subtype =
        AddMonoidHom.id (boundedPhaseSubgroup N U) := by
  let _ := boundedPhase_divisible N U
  exact exists_phase_retraction _

end Green17
end

-- Green17/PhaseCompactDual.lean
section
open MeasureTheory Set
namespace Green17.PhaseHaar

variable {A : Type*} [AddCommGroup A]

 
def phaseDual (R : AddSubgroup A) : AddSubgroup (A → UnitAddCircle) := {
  carrier := {p | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)},
  zero_mem' := by simp, add_mem' := by
    rintro p q ⟨hp,hpR⟩ ⟨hq,hqR⟩
    exact ⟨fun a b => by simp [Pi.add_apply,hp,hq,add_add_add_comm],
      fun r hr => by simp [Pi.add_apply,hpR r hr,hqR r hr]⟩,
  neg_mem' := by
    rintro p ⟨hp,hpR⟩
    exact ⟨fun a b => by simp [Pi.neg_apply,hp,add_comm], fun r hr => by simp [Pi.neg_apply,hpR r hr]⟩
}
theorem phaseDual_isClosed (R : AddSubgroup A) : IsClosed (phaseDual R : Set (A → UnitAddCircle)) := by
  change IsClosed {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  have h : {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)} =
      (⋂ a : A, ⋂ b : A, {p | p (a+b) = p a + p b}) ∩
        (⋂ r : R, {p | p r = 0}) := by
    ext p
    simp
  rw [h]
  apply IsClosed.inter
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun r => isClosed_eq (continuous_apply (r : A)) continuous_const

noncomputable instance phaseDual_compact (R : AddSubgroup A) : CompactSpace (phaseDual R) := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isCompact_iff_compactSpace.mp (phaseDual_isClosed R).isCompact

noncomputable instance phaseDual_polish [Countable A] (R : AddSubgroup A) :
    PolishSpace (phaseDual R) := by
  let : PolishSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isClosedEmbedding.polishSpace
  exact (phaseDual_isClosed R).polishSpace

 
noncomputable def evalPhase (R : AddSubgroup A) (a : A) :
    Multiplicative (phaseDual R) →* Circle where
  toFun p := AddCircle.toCircle (p.toAdd.val a)
  map_one' := AddCircle.toCircle_zero
  map_mul' p q := AddCircle.toCircle_add (p.toAdd.val a) (q.toAdd.val a)

theorem evalPhase_eq_one_iff (R : AddSubgroup A) (a : A) :
    evalPhase R a = 1 ↔ a ∈ R := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨f,hf,hne⟩ := exists_quotient_character_separating R ha
    let p : phaseDual R := ⟨f,⟨f.map_add,hf⟩⟩
    have h0 : AddCircle.toCircle (f a) = 1 :=
      DFunLike.congr_fun h (Multiplicative.ofAdd p)
    apply hne
    exact AddCircle.injective_toCircle one_ne_zero (h0.trans AddCircle.toCircle_zero.symm)
  · intro ha
    apply MonoidHom.ext
    intro p
    change AddCircle.toCircle (p.toAdd.val a) = 1
    have h : p.toAdd.val a = 0 := p.toAdd.property.2 a ha
    simp [h]

theorem continuous_evalPhase (R : AddSubgroup A) (a : A) :
    Continuous (fun p : phaseDual R => AddCircle.toCircle (p.val a)) :=
  AddCircle.continuous_toCircle.comp ((continuous_apply a).comp continuous_subtype_val)

theorem phaseDual_separates (R : AddSubgroup A) :
    ∀ p q : phaseDual R, p ≠ q →
      ∃ a, AddCircle.toCircle (p.val a) ≠ AddCircle.toCircle (q.val a) := by
  intro p q hpq
  by_contra! h
  apply hpq
  exact Subtype.ext (funext fun a => AddCircle.injective_toCircle one_ne_zero (h a))

 
def pullbackPhase {B : Type*} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : phaseDual S →+ phaseDual R where
  toFun p := ⟨fun a => p.val (f a), ⟨fun a b => by
      change p.val (f (a+b)) = p.val (f a) + p.val (f b)
      rw [map_add,p.property.1],
      fun r hr => p.property.2 _ (hf r hr)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_pullbackPhase {B : Type*} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : Continuous (pullbackPhase R S f hf) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : phaseDual S => fun a : A => p.val (f a))
  exact continuous_pi (fun a => (continuous_apply (f a)).comp continuous_subtype_val)

 
theorem phaseDual_haar_moment (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    [MeasurableAdd₂ (phaseDual R)]
    (μ : Measure (phaseDual R)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
       @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases ha : a ∈ R
  · simp only [ite_eq_left ha]
    have he : (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) =
        fun _ => 1 := by funext p; simp [p.property.2 a ha]
    simp [he]
  · simp only [ite_eq_right ha]
    obtain ⟨f,hf,hne⟩ := exists_quotient_character_separating R ha
    let z : phaseDual R := ⟨f,⟨f.map_add,hf⟩⟩
    have hz : (AddCircle.toCircle (z.val a) : ℂ) ≠ 1 := by
      intro hz'
      apply hne
      exact AddCircle.injective_toCircle one_ne_zero
        ((Circle.coe_eq_one.mp hz').trans AddCircle.toCircle_zero.symm)
    let g (p : phaseDual R) : ℂ := AddCircle.toCircle (p.val a)
    change (∫ p, g p ∂μ) = 0
    have hmul : (fun p => g (z+p)) = fun p => g z * g p := by
      funext p
      exact congrArg (fun t : Circle => (t : ℂ)) (AddCircle.toCircle_add (z.val a) (p.val a))
    have hh := MeasureTheory.integral_add_left_eq_self (μ := μ) g z
    rw [hmul,integral_const_mul] at hh
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hz)
    rw [sub_mul,one_mul,hh,sub_self]

theorem phaseDual_measure_ext [Countable A] (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    {μ ν : Measure (phaseDual R)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      ∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂ν) : μ = ν := by
  let φ : Multiplicative A →* (phaseDual R → Circle) := {
    toFun := fun a p => AddCircle.toCircle (p.val a.toAdd)
    map_one' := by
      funext p
      exact congrArg _ (p.property.2 0 R.zero_mem) |>.trans AddCircle.toCircle_zero
    map_mul' := by
      intro a b
      funext p
      change AddCircle.toCircle (p.val (a.toAdd+b.toAdd)) = _
      rw [p.property.1, AddCircle.toCircle_add]
      rfl }
  exact measure_ext_of_circle_moments φ (fun a => continuous_evalPhase R a.toAdd)
    (phaseDual_separates R) h

end Green17.PhaseHaar
end

-- Green17/PhaseDecay.lean
section
open Filter
open scoped BigOperators Topology

namespace Green17

 
theorem energy_tendsto_atTop_of_not_bounded {N : ℕ → ℕ} (U : Ultrafilter ℕ)
    (v : ScalarPhaseArray N) (h : v ∉ boundedPhaseSubgroup N U) :
    Tendsto (scalarPhaseEnergy v) (U : Filter ℕ) atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have hnot : ¬ (∀ᶠ n in (U : Filter ℕ), scalarPhaseEnergy v n ≤ C) :=
    fun hC => h ⟨C, hC⟩
  exact (Ultrafilter.eventually_not.2 hnot).mono fun _ hx => (lt_of_not_ge hx).le

 
theorem norm_prod_le_exp_neg_deficit {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∏ i ∈ s, z i‖ ≤ Real.exp (-(∑ i ∈ s, (1 - ‖z i‖))) := by
  rw [Complex.norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact norm_nonneg (z i)
  · intro i _
    simpa only [neg_sub, sub_add_cancel] using Real.add_one_le_exp (‖z i‖ - 1)

 
theorem product_tendsto_zero_of_deficit_tendsto_atTop (U : Filter ℕ) (N : ℕ → ℕ)
    (z : (n : ℕ) → Fin (N n) → ℂ)
    (h : Tendsto (fun n => ∑ i, (1 - ‖z n i‖)) U atTop) :
    Tendsto (fun n => ∏ i, z n i) U (𝓝 0) := by
  apply squeeze_zero_norm
  · intro n
    exact norm_prod_le_exp_neg_deficit Finset.univ (z n)
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

end Green17
end

-- Green17/PhaseHaarLaw.lean
section
open MeasureTheory Set TopologicalSpace
namespace Green17.PhaseHaar

variable {A : Type*} [AddCommGroup A] [Countable A]

instance phaseDual_measurable (R : AddSubgroup A) : MeasurableSpace (phaseDual R) :=
  borel (phaseDual R)

instance phaseDual_borel (R : AddSubgroup A) : BorelSpace (phaseDual R) := ⟨rfl⟩

variable (R : AddSubgroup A)

 
def dualFullCompact : PositiveCompacts (phaseDual R) :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

noncomputable def phaseHaar : Measure (phaseDual R) :=
  Measure.addHaarMeasure (dualFullCompact R)

instance phaseHaar_prob : IsProbabilityMeasure (phaseHaar R) := by
  refine ⟨?_⟩
  exact Measure.addHaarMeasure_self (K₀ := dualFullCompact R)

instance phaseHaar_invariant : (phaseHaar R).IsAddLeftInvariant := by
  unfold phaseHaar
  infer_instance

instance phaseHaar_isHaar : (phaseHaar R).IsAddHaarMeasure := by
  unfold phaseHaar
  infer_instance

omit [Countable A] in
theorem phaseHaar_charges_zero : PrefixHitting.chargesNeighborhoods (phaseHaar R) 0 :=
  PrefixHitting.chargesNeighborhoods_of_openPos _ _

theorem phaseHaar_moment (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(phaseHaar R)) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 :=
  phaseDual_haar_moment R _ a

theorem eq_phaseHaar_of_moments (μ : Measure (phaseDual R)) [IsFiniteMeasure μ]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0) : μ = phaseHaar R :=
  phaseDual_measure_ext R (fun a => (h a).trans (phaseHaar_moment R a).symm)

theorem map_pullbackPhase_haar {B : Type*} [AddCommGroup B] [Countable B]
    (S : AddSubgroup B) (f : A →+ B) (hf : ∀ r ∈ R, f r ∈ S)
    (hpre : ∀ a, f a ∈ S ↔ a ∈ R) :
    (phaseHaar S).map (pullbackPhase R S f hf) = phaseHaar R := by
  have hm := (continuous_pullbackPhase R S f hf).measurable
  have : IsProbabilityMeasure ((phaseHaar S).map (pullbackPhase R S f hf)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply eq_phaseHaar_of_moments
  intro a
  have hg : Measurable (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) :=
    (continuous_subtype_val.comp (continuous_evalPhase R a)).measurable
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  change (∫ p, (AddCircle.toCircle (p.val (f a)) : ℂ) ∂(phaseHaar S)) = _
  rw [phaseHaar_moment]
  by_cases ha : a ∈ R
  · simp only [ite_eq_left ha,ite_eq_left ((hpre a).mpr ha)]
  · simp only [ite_eq_right ha,ite_eq_right ((hpre a).not.mpr ha)]

end Green17.PhaseHaar
end

-- Green17/PhaseHaarLimit.lean
section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar

variable {A : Type*} [AddCommGroup A] [Countable A]

noncomputable def phaseProbability (R : AddSubgroup A) :
    ProbabilityMeasure (phaseDual R) :=
  ⟨phaseHaar R,inferInstance⟩

noncomputable def phaseTest (R : AddSubgroup A) (a : A) :
    phaseDual R →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => AddCircle.toCircle (p.val a),
      continuous_subtype_val.comp (continuous_evalPhase R a)⟩

omit [Countable A] in
@[simp] theorem phaseTest_apply (R : AddSubgroup A) (a : A) (p : phaseDual R) :
    phaseTest R a p = (AddCircle.toCircle (p.val a) : ℂ) := rfl

theorem tendsto_phaseHaar_of_resonance_moments {ι : Type*} (U : Ultrafilter ι)
    (R : AddSubgroup A) (ν : ι → ProbabilityMeasure (phaseDual R))
    (h : ∀ a : A, Tendsto (fun i => ∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(ν i).val)
      (U : Filter ι) (𝓝 (@ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0))) :
    Tendsto ν (U : Filter ι) (𝓝 (phaseProbability R)) := by
  let p := (U.map ν).lim
  have hp : Tendsto ν (U : Filter ι) (𝓝 p) := (U.map ν).le_nhds_lim
  have : IsProbabilityMeasure p.val := p.prop
  have he : p = phaseProbability R := by
    apply Subtype.ext
    apply eq_phaseHaar_of_moments R
    intro a
    have hj := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      hp (phaseTest R a)
    simp only [phaseTest_apply] at hj
    exact tendsto_nhds_unique hj (h a)
  rw [← he]
  exact hp

end Green17.PhaseHaar
end

-- Green17/PhaseMixedUniqueness.lean
section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal
namespace Green17.PhaseHaar

variable {A E : Type*} [AddCommGroup A] [Countable A]
variable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
variable (R : AddSubgroup A)

omit [Countable A] [HasOuterApproxClosed E] in
private theorem weighted_phase_integral {L : Type*} [RCLike L]
    (μ : Measure (phaseDual R × E)) (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (f : phaseDual R →ᵇ L) :
    (∫ x, f x ∂((μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst)) =
      ∫ z, (g z.2) • f z.1 ∂μ := by
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hm : Measurable (fun z : phaseDual R × E => ENNReal.ofReal (g z.2)) :=
    (g.continuous.measurable.comp measurable_snd).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hg z.2)]

omit [HasOuterApproxClosed E] in
theorem phaseWeighted_measure_ext
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ a : A, (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) :
    (μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst =
      (ν.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst := by
  let m (ρ : Measure (phaseDual R × E)) :=
    (ρ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst
  have fin (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] :
      IsFiniteMeasure (m ρ) := by
    have hi : Integrable (fun z : phaseDual R × E => g z.2) ρ :=
      (g.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable ρ
    have : IsFiniteMeasure (ρ.withDensity (fun z => ENNReal.ofReal (g z.2))) :=
      isFiniteMeasure_withDensity_ofReal hi.2
    exact ⟨by dsimp only [m]; rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ];
              exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (m μ) := fin μ
  have : IsFiniteMeasure (m ν) := fin ν
  change m μ = m ν
  apply phaseDual_measure_ext R
  intro a
  simp only [m,← phaseTest_apply R a]
  rw [weighted_phase_integral R μ g hg,weighted_phase_integral R ν g hg]
  exact h a

theorem phaseMixed_measure_ext [HasOuterApproxClosed (phaseDual R)]
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : A) (g : E →ᵇ ℝ),
      (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) : μ = ν := by
  have hpos (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) (f : phaseDual R →ᵇ ℝ) :
      (∫ z, g z.2 * f z.1 ∂μ) = ∫ z, g z.2 * f z.1 ∂ν := by
    have hmap := phaseWeighted_measure_ext R μ ν g hg (fun a => h a g)
    have h' := congrArg (fun ρ => ∫ x, f x ∂ρ) hmap
    change (∫ x, f x ∂((μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst)) =
      ∫ x, f x ∂((ν.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst) at h'
    rw [weighted_phase_integral R μ g hg,weighted_phase_integral R ν g hg] at h'
    exact h'
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  let c := BoundedContinuousFunction.const E ‖g‖
  have hc : ∀ x, 0 ≤ c x := fun _ => by change 0 ≤ ‖g‖; exact norm_nonneg _
  have hgc : ∀ x, 0 ≤ (g+c) x := fun x => by
    change 0 ≤ g x + ‖g‖
    linarith [neg_norm_le_apply g x]
  have he (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] :
      (∫ z, (g+c) z.2 * f z.1 ∂ρ) =
      (∫ z, g z.2 * f z.1 ∂ρ) + (∫ z, c z.2 * f z.1 ∂ρ) := by
    simp only [BoundedContinuousFunction.add_apply,add_mul]
    have hi (w : E →ᵇ ℝ) : Integrable (fun z : phaseDual R × E => w z.2 * f z.1) ρ :=
      ((w.compContinuous ⟨Prod.snd,continuous_snd⟩) *
        (f.compContinuous ⟨Prod.fst,continuous_fst⟩)).integrable ρ
    exact integral_add (hi g) (hi c)
  have h1 := hpos (g+c) hgc f
  rw [he μ,he ν,hpos c hc f,add_right_cancel_iff] at h1
  simpa only [mul_comm] using h1

omit [HasOuterApproxClosed E] in
 
theorem phaseMixed_limit_moment
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (a : A) (g : E →ᵇ ℝ)
    (hzero : a ∉ R →
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    (∫ z, g z.2 • phaseTest R a z.1 ∂ξ.val) =
    ∫ z, g z.2 • phaseTest R a z.1 ∂((phaseHaar R).prod (ξ.val.map Prod.snd)) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have he :
      (∫ z, g z.2 • phaseTest R a z.1 ∂((phaseHaar R).prod (ξ.val.map Prod.snd))) =
      (∫ v, phaseTest R a v ∂(phaseHaar R)) * (∫ z, (g z.2 : ℂ) ∂ξ.val) := by
    simp_rw [Complex.real_smul, mul_comm ((g _) : ℂ)]
    rw [integral_prod_mul (fun v => phaseTest R a v) (fun y => (g y : ℂ))]
    rw [integral_map measurable_snd.aemeasurable]
    exact ((Complex.continuous_ofReal.comp g.continuous).measurable).aestronglyMeasurable
  rw [he]
  simp only [phaseTest_apply,phaseHaar_moment]
  by_cases ha : a ∈ R
  · simp only [ite_eq_left ha,one_mul]
    have hp (p : phaseDual R) : p.val a = 0 := p.property.2 a ha
    simp [hp,Complex.real_smul]
  · simp only [ite_eq_right ha,zero_mul]
    let G : (phaseDual R × E) →ᵇ ℂ :=
      (g.comp Complex.ofReal RCLike.lipschitzWith_ofReal).compContinuous ⟨Prod.snd,continuous_snd⟩ *
        (phaseTest R a).compContinuous ⟨Prod.fst,continuous_fst⟩
    have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hξ G
    have hg (z : phaseDual R × E) : G z = g z.2 • phaseTest R a z.1 := by
      simp [G,Complex.real_smul]
    simp only [hg] at hG
    have hh := tendsto_nhds_unique hG (hzero ha)
    calc
      _ = (∫ (z : phaseDual R × E), (g z.2) • phaseTest R a z.1 ∂ξ.val) :=
        integral_congr_ae (Eventually.of_forall fun z =>
          congrArg (fun w : ℂ => (g z.2) • w) (phaseTest_apply R a z.1).symm)
      _ = 0 := hh

 
theorem phaseMixed_limit_independent [HasOuterApproxClosed (phaseDual R)]
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (hzero : ∀ a : A, a ∉ R → ∀ g : E →ᵇ ℝ,
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    ξ.val = (phaseHaar R).prod (ξ.val.map Prod.snd) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact phaseMixed_measure_ext R _ _ (fun a g => phaseMixed_limit_moment R ξs ξ hξ a g
    (fun ha => hzero a ha g))

end Green17.PhaseHaar
end
