import Conjectures.Erdos.P114.M0244
import Conjectures.Erdos.P114.M0633
import Mathlib.MeasureTheory.Constructions.Polish.Basic
noncomputable section
open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal
namespace EHP
theorem imaginary_mobius_real_embedding (τ : ℝ) :
    MeasurableEmbedding (fun r : ℝ => mobius ((τ:ℂ)*I) (r:ℂ)) := by
  have hc : Continuous (fun r : ℝ => mobius ((τ:ℂ)*I) (r:ℂ)) :=
    Complex.continuous_ofReal.div
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
      (imaginary_mobius_real_no_pole τ)
  apply hc.measurableEmbedding
  intro r s he
  exact Complex.ofReal_injective ((mobius_injOn ((τ:ℂ)*I))
    (imaginary_mobius_real_no_pole τ r) (imaginary_mobius_real_no_pole τ s) he)
theorem inverse_moved_real_partition (p : ℂ[X]) (τ R : ℝ) (hR : 0 ≤ R) :
    μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ)))) =
      μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R))) +
      μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R))) +
      μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R)) := by
  let f : ℝ → ℂ := fun r => mobius ((τ:ℂ)*I) (r:ℂ)
  have hm : MeasurableEmbedding f := imaginary_mobius_real_embedding τ
  have hpart : (univ : Set ℝ) = (Icc (-R) R ∪ Ioi R) ∪ Iio (-R) := by
    ext r
    simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
    by_cases h : r < -R
    · exact Or.inr h
    · by_cases hr : r ≤ R
      · exact Or.inl (Or.inl ⟨le_of_not_gt h, hr⟩)
      · exact Or.inl (Or.inr (lt_of_not_ge hr))
  have hneg : f '' Iio (-R) =
      (fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R := by
    ext w
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨-r, by simpa using neg_lt_neg (mem_Iio.mp hr), ?_⟩
      simp only [f, Complex.ofReal_neg, neg_neg]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨-r, mem_Iio.mpr (neg_lt_neg (mem_Ioi.mp hr)), by simp [f]⟩
  have hc : MeasurableSet (p.eval ⁻¹' (f '' Icc (-R) R)) :=
    (hm.measurableSet_image.mpr measurableSet_Icc).preimage p.continuous.measurable
  have hp : MeasurableSet (p.eval ⁻¹' (f '' Ioi R)) :=
    (hm.measurableSet_image.mpr measurableSet_Ioi).preimage p.continuous.measurable
  have hn : MeasurableSet (p.eval ⁻¹' (f '' Iio (-R))) :=
    (hm.measurableSet_image.mpr measurableSet_Iio).preimage p.continuous.measurable
  have hcp : Disjoint (p.eval ⁻¹' (f '' Icc (-R) R)) (p.eval ⁻¹' (f '' Ioi R)) := by
    apply disjoint_left.mpr
    rintro z ⟨r, hr, he⟩ ⟨s, hs, hse⟩
    have hrs := hm.injective (he.trans hse.symm)
    subst s
    exact (not_lt_of_ge hr.2) hs
  have hcn : Disjoint ((p.eval ⁻¹' (f '' Icc (-R) R)) ∪
      (p.eval ⁻¹' (f '' Ioi R))) (p.eval ⁻¹' (f '' Iio (-R))) := by
    apply disjoint_left.mpr
    rintro z hz ⟨s, hs, he⟩
    rcases hz with ⟨r, hr, hre⟩ | ⟨r, hr, hre⟩
    · have hrs := hm.injective (hre.trans he.symm)
      subst s
      exact (not_lt_of_ge hr.1) hs
    · have hrs := hm.injective (hre.trans he.symm)
      subst s
      change R < r at hr
      change r < -R at hs
      linarith
  simp only [← image_comp]
  change μH[1] (p.eval ⁻¹' (f '' univ)) = _
  rw [hpart, image_union, image_union, preimage_union, preimage_union,
    measure_union hcn hn, measure_union hcp hp, hneg]
  rfl
theorem inverse_moved_real_length_finite (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (τ : ℝ) (hτ : 0 < τ) (S : Set ℝ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' S))) ≠ ⊤ := by
  have hh := inverse_moved_real_target_length_le p hp hn ((τ:ℂ)*I)
    (by simpa using hτ.ne') (Complex.ofReal '' S) (by rintro w ⟨r, hr, rfl⟩; simp)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
theorem inverse_moved_real_partition_toReal (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (τ R : ℝ) (hτ : 0 < τ) (hR : 0 ≤ R) :
    (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R)))).toReal +
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal +
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hc := inverse_moved_real_length_finite p hp hn τ hτ (Icc (-R) R)
  have ht := inverse_moved_real_length_finite p hp hn τ hτ (Ioi R)
  have hneg : (fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R ⊆
      mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ)) := by
    rintro w ⟨r, hr, rfl⟩
    exact ⟨(-r:ℂ), ⟨-r, mem_univ _, by simp⟩, rfl⟩
  have hnfin := ne_top_of_le_ne_top (inverse_moved_real_length_finite p hp hn τ hτ univ)
    (measure_mono (preimage_mono hneg))
  rw [inverse_moved_real_partition p τ R hR,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hc, ht⟩) hnfin,
    ENNReal.toReal_add hc ht]
end EHP
