import Conjectures.BrownianBuriedPoints.InfiniteArms.Returns

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure F} [IsProbabilityMeasure P]
  {z w : ℂ} {a b s : ℝ}

def shiftOrigin (z : ℂ) (f : Ω) : Ω :=
  (⟨fun t => z.re + f.1 t,by fun_prop⟩,⟨fun t => z.im + f.2 t,by fun_prop⟩)

lemma shifted (z : ℂ) (f : Ω) (t : ℝ) : X (shiftOrigin z f) t = z + X f t := by
  simp only [X,shiftOrigin,ContinuousMap.coe_mk,Complex.ofReal_add,add_mul]
  rw [show (z.re:ℂ) + f.1 t.toNNReal + (z.im*Complex.I + f.2 t.toNNReal*Complex.I) =
    (z.re:ℂ) + z.im*Complex.I + (f.1 t.toNNReal + f.2 t.toNNReal*Complex.I) by ring,
    Complex.re_add_im]

lemma measurable_goal (μ : Measure Ω) [IsFiniteMeasure μ] (z : ℂ) (ha : a < 1/2) :
    NullMeasurableSet (goal z 1 a 2) μ := by
  have hm : Measurable (shiftOrigin z) := by
    apply Continuous.measurable
    unfold shiftOrigin
    apply Continuous.prodMk <;> apply ContinuousMap.continuous_of_continuous_uncurry <;>
      simp only [ContinuousMap.coe_mk] <;> fun_prop
  have he : goal z 1 a 2 = shiftOrigin z ⁻¹' arms a 2 := by
    rw [← goal_unit]
    ext f
    have h : times (rim 1) 0 (shiftOrigin z f) = times (rim 1) z f := by
      ext t; simp [times,shifted]
    have he : run 0 1 (shiftOrigin z f) = run z 1 f := by
      simp only [run,trace,first,h,shifted,zero_add]
    change cross _ _ _ _ ↔ cross _ _ _ (run 0 1 (shiftOrigin z f))
    rw [he]
  rw [he]
  exact (measurable_arms (μ.map (shiftOrigin z)) ha 2).preimage
    (MeasurePreserving.quasiMeasurePreserving ⟨hm,rfl⟩)

lemma upper_section {G : Ω × Ω → Ω} (law' : MeasurePreserving G (μ.prod μ) μ)
    {E A : Set Ω} (he : NullMeasurableSet E μ) (ha : MeasurableSet A)
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ᵐ f ∂μ, μ.real {g | G (f,g) ∈ E} ≤ p ∧
      (f ∉ A → ∀ᵐ g ∂μ, G (f,g) ∉ E)) :
    μ.real E ≤ μ.real A * p := by
  have hu := mixed_section law' Eᶜ Aᶜ (show 1-p ≤ 1 by linarith)
    (le_refl (μ.real Aᶜ)) (by
      filter_upwards [h] with f hf
      have h1 : 1 ≤ μ.real {g | G (f,g) ∈ E} + μ.real {g | G (f,g) ∈ Eᶜ} := by
        change 1 ≤ μ.real {g | G (f,g) ∈ E} + μ.real {g | G (f,g) ∈ E}ᶜ
        simpa only [union_compl_self,probReal_univ] using
          (measureReal_union_le (μ := μ) {g | G (f,g) ∈ E} {g | G (f,g) ∈ E}ᶜ)
      refine ⟨by linarith only [h1,hf.1],fun h' => ?_⟩
      rw [← probReal_univ (μ := μ)]
      exact outer_mono ((hf.2 h').mono fun _ hg _ => hg))
  rw [probReal_compl_eq_one_sub ha,probReal_compl_eq_one_sub₀ he] at hu
  linarith

lemma upper_unif {G : Ω × Ω → Ω} (law' : MeasurePreserving G (μ.prod μ) μ)
    {E : Set Ω} (he : NullMeasurableSet E μ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ᵐ f ∂μ, μ.real {g | G (f,g) ∈ E} ≤ p) : μ.real E ≤ p := by
  simpa using upper_section law' he MeasurableSet.univ hp
    (h.mono fun f hf => ⟨hf,fun hn => (hn (mem_univ f)).elim⟩)

lemma paste_goal {f g : Ω} (hf : X f 0 = 0) (hz : ‖z‖ < s)
    (_hh : f ∈ hits (rim s) z) (hs : s ≤ a) (ha : a < 1/2) (hg : X g 0 = 0)
    (hh' : g ∈ hits (rim 1) (z + X f (first (rim s) z f))) :
    paste (first (rim s) z f) f g ∈ goal z 1 a 2 ↔
      g ∈ goal (z + X f (first (rim s) z f)) 1 a 2 := by
  let t := first (rim s) z f
  have hs' : s < 1 := by linarith
  change cross a (1/2) 2 (run z 1 (paste t f g)) ↔ cross a (1/2) 2 (run (z + X f t) 1 g)
  rw [split_run (fun u hu => (before_rim hf hz u hu).trans hs') hg hh']
  refine ⟨fun h => h.clip le_rfl ha le_rfl ?_, fun h => h.mono subset_union_right⟩
  rintro x (⟨u,hu,rfl⟩ | hx) hle _
  · rcases hu.2.eq_or_lt with e|e
    · rw [e]; exact ⟨0,⟨le_rfl,NNReal.coe_nonneg _⟩,by dsimp only; rw [hg,add_zero]⟩
    exact ((before_rim hf hz _ ⟨hu.1,e⟩).not_ge (hs.trans hle)).elim
  exact hx

theorem goal_value (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ‖z‖ ≤ a) (ha : 0 < a) (ha' : a < 1/2) :
    (P.prod P).real (goal z 1 a 2) = (P.prod P).real (arms a 2) := by
  rcases hz.eq_or_lt with h|h
  · exact le_antisymm (suffix_le hB ha ha' h) (le_suffix hB ha ha' h)
  have hv : ∀ᵐ f ∂(P.prod P),
      (P.prod P).real {g | paste (first (rim a) z f) f g ∈ goal z 1 a 2} =
      (P.prod P).real (arms a 2) := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB h] with f hf hh
    let w := z + X f (first (rim a) z f)
    have hw : ‖w‖ = a := (first_mem (rim_closed _) hh).2
    refine Eq.trans ?_ (le_antisymm (suffix_le hB ha ha' hw) (le_suffix hB ha ha' hw))
    apply measureReal_congr
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,
      reach hB (show ‖w‖ < 1 by linarith)] with g hg hhit
    exact paste_goal hf h hh le_rfl ha' hg hhit
  exact le_antisymm (upper_unif (law hB h) (measurable_goal _ z ha') measureReal_nonneg
    (hv.mono fun _ he => he.le)) (uniform_section (law hB h) _ measureReal_nonneg
    (hv.mono fun _ he => he.ge))

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
