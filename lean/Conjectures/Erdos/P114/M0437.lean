import Conjectures.Erdos.P114.M0425
noncomputable section
open Polynomial MeasureTheory Filter
open scoped ENNReal
namespace EHP
def conjugatePolynomial (p : ℂ[X]) : ℂ[X] := p.map (starRingEnd ℂ)
theorem conjugatePolynomial_monic (p : ℂ[X]) (hp : p.Monic) :
    (conjugatePolynomial p).Monic := hp.map (starRingEnd ℂ)
theorem conjugatePolynomial_natDegree (p : ℂ[X]) :
    (conjugatePolynomial p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (starRingEnd ℂ).injective p
theorem conjugatePolynomial_eval (p : ℂ[X]) (z : ℂ) :
    (conjugatePolynomial p).eval z = star (p.eval (star z)) := by
  simpa only [conjugatePolynomial, starRingEnd_apply, star_star] using
    (eval_map_apply (p := p) (starRingEnd ℂ) (star z))
theorem affineLineTruncation_conjugate (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) :
    affineLineTruncation (conjugatePolynomial p) (star w₀) (star u) R =
      (star : ℂ → ℂ) ⁻¹' affineLineTruncation p w₀ u R := by
  ext z
  simp only [affineLineTruncation, conjugatePolynomial_natDegree,
    Set.mem_preimage, Set.mem_image, conjugatePolynomial_eval]
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    have H := congrArg (star : ℂ → ℂ) he
    have htstar : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    simpa only [star_add, star_mul, star_star, htstar, mul_comm] using H
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    have H := congrArg (star : ℂ → ℂ) he
    have htstar : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    simpa only [star_add, star_mul, htstar, mul_comm] using H
theorem affineLineTruncation_length_conjugate (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) :
    μH[1] (affineLineTruncation (conjugatePolynomial p) (star w₀) (star u) R) =
      μH[1] (affineLineTruncation p w₀ u R) := by
  rw [affineLineTruncation_conjugate]
  have hi : Isometry (star : ℂ → ℂ) := Complex.isometry_conj
  have hs : Function.Surjective (star : ℂ → ℂ) := fun z => ⟨star z, star_star z⟩
  rw [hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp only [hs.range_eq, Set.inter_univ]
theorem affineLineDeficit_conjugate (p : ℂ[X]) (w₀ u : ℂ) :
    affineLineDeficit (conjugatePolynomial p) (star w₀) (star u) =
      affineLineDeficit p w₀ u := by
  simp only [affineLineDeficit, conjugatePolynomial_natDegree,
    affineLineTruncation_length_conjugate]
theorem affineLineTruncation_comp_translate (p : ℂ[X]) (b w₀ u : ℂ) (R : ℝ) :
    affineLineTruncation (p.comp (X + C b)) w₀ u R =
      (fun z : ℂ => z + b) ⁻¹' affineLineTruncation p w₀ u R := by
  ext z
  simp [affineLineTruncation, natDegree_comp_translate, eval_comp]
theorem affineLineTruncation_length_comp_translate (p : ℂ[X]) (b w₀ u : ℂ) (R : ℝ) :
    μH[1] (affineLineTruncation (p.comp (X + C b)) w₀ u R) =
      μH[1] (affineLineTruncation p w₀ u R) := by
  rw [affineLineTruncation_comp_translate]
  have hs : Function.Surjective (fun z : ℂ => z + b) := add_right_surjective b
  rw [(isometry_add_right b).hausdorffMeasure_preimage (Or.inr hs)]
  simp only [hs.range_eq, Set.inter_univ]
theorem affineLineDeficit_comp_translate (p : ℂ[X]) (b w₀ u : ℂ) :
    affineLineDeficit (p.comp (X + C b)) w₀ u = affineLineDeficit p w₀ u := by
  simp only [affineLineDeficit, natDegree_comp_translate,
    affineLineTruncation_length_comp_translate]
end EHP
