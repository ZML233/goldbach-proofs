import Conjectures.BrownianBuriedPoints.InfiniteArms.Projection
import Conjectures.BrownianBuriedPoints.InfiniteArms.Cut

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit
noncomputable section

private abbrev J := ↥I_unit
private abbrev Paths (n : ℕ) := Fin n → C(J, ℂ)

private def code {n : ℕ} (S : Set ℂ) (r : ℝ) (γ : Paths n) :=
  (∀ i, ‖γ i 0‖ = r ∧ ‖γ i 1‖ = 1/2 ∧ ∀ t, γ i t ∈ S) ∧
    ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))

private lemma coded {r : ℝ} (hr : r < 1/2) (S : Set ℂ) (n : ℕ) :
    cross r (1/2) n S ↔ ∃ γ : Paths n, code S r γ := by
  constructor
  · rintro ⟨γ,hγ,hd⟩
    refine ⟨fun i => ⟨_,(hγ i).1.domRestrict⟩,fun i =>
      ⟨onSphere.mp (hγ i).2.2.2.1,onSphere.mp (hγ i).2.2.2.2,fun t => (hγ i).2.2.1 t.2⟩,?_⟩
    intro i j hij
    have h := hd i j hij
    rw [image_eq_range,image_eq_range] at h
    exact h
  rintro ⟨γ,hγ,hd⟩
  let g := fun i => (γ i) ∘ projIcc 0 1 zero_le_one
  have hc (i) : ContinuousOn (g i) I_unit :=
    ((γ i).continuous.comp continuous_projIcc).continuousOn
  have h0 (i) : ‖g i 0‖ = r := by
    rw [show g i 0 = γ i 0 by simp [g]]
    exact (hγ i).1
  have h1 (i) : ‖g i 1‖ = 1/2 := by
    rw [show g i 1 = γ i 1 by simp [g]]
    exact (hγ i).2.1
  choose η hη hi hsub hη0 hη1 using fun i => exists_inj_arc_of_path (hc i)
    (fun he => hr.ne ((h0 i).symm.trans ((congrArg norm he).trans (h1 i))))
  have hsub' (i) : η i '' I_unit ⊆ range (γ i) :=
    (hsub i).trans (by rintro _ ⟨t,_,rfl⟩; exact ⟨_,rfl⟩)
  refine ⟨η,fun i => ⟨hη i,hi i,?_,onSphere.mpr (by rw [hη0,h0]),
    onSphere.mpr (by rw [hη1,h1])⟩,fun i j hij => (hd i j hij).mono (hsub' _) (hsub' _)⟩
  intro t ht
  obtain ⟨u,hu⟩ := hsub' i (mem_image_of_mem (η i) ht)
  exact hu ▸ (hγ i).2.2 u

private lemma closedTrace {Y : Type*} [TopologicalSpace Y]
    {g : Y → Ω} {t : Y → ℝ≥0} {z : Y → ℂ} (hg : Continuous g) (ht : Continuous t)
    (hz : Continuous z) : IsClosed {y | z y ∈ T (g y) (t y)} := by
  let A := {p : Y × J | X (g p.1) ((t p.1 : ℝ)*p.2.val) = z p.1}
  have h : IsClosed A := isClosed_eq (continuous_X_uncurry.comp
    ((hg.comp continuous_fst).prodMk (show Continuous (fun p : Y × J =>
      (t p.1 : ℝ)*p.2.val) by fun_prop))) (hz.comp continuous_fst)
  have he : {y | z y ∈ T (g y) (t y)} = Prod.fst '' A := by
    ext y
    constructor
    · rintro ⟨s,hs,he⟩
      by_cases h0 : (t y : ℝ) = 0
      · have hs0 : s = 0 := le_antisymm (hs.2.trans_eq h0) hs.1
        refine ⟨(y,0),?_,rfl⟩
        change X (g y) ((t y:ℝ)*0) = z y
        rwa [mul_zero,← hs0]
      have hp := lt_of_le_of_ne (t y).2 (Ne.symm h0)
      refine ⟨(y,⟨s/t y,div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2⟩),?_,rfl⟩
      change X (g y) ((t y:ℝ)*(s/t y)) = z y
      rwa [mul_div_cancel₀ _ h0]
    · rintro ⟨⟨y,u⟩,hu,rfl⟩
      exact ⟨(t y:ℝ)*u,⟨mul_nonneg (t y).2 u.2.1,
        mul_le_of_le_one_right (t y).2 u.2.2⟩,hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

private lemma openDisj {Y : Type*} [TopologicalSpace Y]
    {g h : Y → C(J,ℂ)} (hg : Continuous g) (hh : Continuous h) :
    IsOpen {y | Disjoint (range (g y)) (range (h y))} := by
  let A := {p : Y × (J × J) | g p.1 p.2.1 = h p.1 p.2.2}
  have hc : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have he : {y | Disjoint (range (g y)) (range (h y))} = (Prod.fst '' A)ᶜ := by
    ext y
    constructor
    · rintro hd ⟨⟨y,u,v⟩,he,rfl⟩
      exact disjoint_left.mp hd ⟨u,he⟩ ⟨v,rfl⟩
    · intro hn
      apply disjoint_left.mpr
      rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
      exact hn ⟨(y,u,v),hv.symm,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

lemma measurable_arms (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℝ} (hr : r < 1/2)
    (n : ℕ) : NullMeasurableSet (arms r n) μ := by
  let A := {p : Ω × (ℝ≥0 × Paths n) |
    p.2.1 = first (rim 1) 0 p.1 ∧ code (T p.1 p.2.1) r p.2.2}
  have hm : MeasurableSet A := by
    unfold A code
    rw [ofPred_and,ofPred_and]
    refine (measurableSet_eq_fun (by fun_prop)
      ((first_meas (rim_closed 1) 0).comp measurable_fst)).inter (MeasurableSet.inter ?_ ?_)
    · rw [ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      rw [ofPred_and,ofPred_and,ofPred_forall]
      exact (isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
        ((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
          (isClosed_iInter fun t => closedTrace continuous_fst continuous_snd.fst
            (by fun_prop)).measurableSet)
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => (openDisj (by fun_prop) (by fun_prop)).measurableSet
  have he : arms r n = {f | ∃ y, (f,y) ∈ A} := by
    ext f
    change cross r (1/2) n (T f (stop f)) ↔ ∃ y : ℝ≥0 × Paths n,
      y.1 = first (rim 1) 0 f ∧ code (T f y.1) r y.2
    rw [coded hr,← first_stop]
    exact ⟨fun ⟨γ,h⟩ => ⟨(_,γ),rfl,h⟩,by rintro ⟨⟨t,γ⟩,rfl,h⟩; exact ⟨γ,h⟩⟩
  rw [he]
  exact null_projection μ hm

lemma tail_limit (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℝ} (hr : r < 1/2) :
    Tendsto (fun n => μ.real (arms r n)) atTop (𝓝 (μ.real (allArms r))) := by
  rw [show allArms r = ⋂ n, arms r n by ext; simp [allArms]]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (measurable_arms μ hr) (arms_anti r) ⟨0,measure_ne_top _ _⟩)

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
