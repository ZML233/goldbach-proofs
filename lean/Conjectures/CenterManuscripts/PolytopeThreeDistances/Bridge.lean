import Mathlib
import Conjectures.CenterManuscripts.PolytopeThreeDistances.QBase

noncomputable section

namespace ELVThree

def euclidEquivOfFinrank (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (d : ℕ) (h : Module.finrank ℝ E = d) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr h)).repr

theorem map_by_linearIsometry {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} (f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (p₀ : I → E) (D : Finset ℝ) (k : ℕ)
    (hinj : Function.Injective p₀)
    (hspan : affineSpan ℝ (Set.range p₀) = ⊤)
    (hext : (convexHull ℝ (Set.range p₀)).extremePoints ℝ = Set.range p₀)
    (htop : IsTop p₀ D k)
    (hchi : (largeGraph p₀ D).chromaticNumber = ↑(2 * k + 2 : ℕ)) :
    ∃ p : I → EuclideanSpace ℝ (Fin d), Function.Injective p ∧
      affineSpan ℝ (Set.range p) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      IsTop p D k ∧
      (∀ i j, (largeGraph p D).Adj i j ↔ i ≠ j ∧ dist (p i) (p j) ∈ D) ∧
      (largeGraph p D).chromaticNumber = ↑(2 * k + 2 : ℕ) ∧
      (∀ i j, (largeGraph p D).Adj i j ↔ (largeGraph p₀ D).Adj i j) := by
  classical
  let p : I → EuclideanSpace ℝ (Fin d) := fun i => f (p₀ i)
  have hdist : ∀ i j, dist (p i) (p j) = dist (p₀ i) (p₀ j) := fun i j => f.isometry.dist_eq (p₀ i) (p₀ j)
  have hrange : Set.range p = (f : E → EuclideanSpace ℝ (Fin d)) '' Set.range p₀ := by
    ext y
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨p₀ i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨z, ⟨i, hzi⟩, rfl⟩
      exact ⟨i, by rw [← hzi]⟩
  have hinj' : Function.Injective p := f.injective.comp hinj
  have hspan' : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [hrange]
    exact AffineMap.span_eq_top_of_surjective f.toLinearMap.toAffineMap f.surjective hspan
  have hext' : (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
    have hch : (f : E → EuclideanSpace ℝ (Fin d)) '' convexHull ℝ (Set.range p₀) =
        convexHull ℝ ((f : E → EuclideanSpace ℝ (Fin d)) '' Set.range p₀) :=
      f.toLinearMap.image_convexHull (Set.range p₀)
    rw [hrange, ← hch]
    have h := image_extremePoints f.toLinearEquiv (convexHull ℝ (Set.range p₀))
    rw [hext] at h
    exact h.symm
  have htop' : IsTop p D k := by
    refine ⟨htop.1, ?_, ?_⟩
    · intro t ht
      obtain ⟨htpos, i, j, hij⟩ := htop.2.1 t ht
      exact ⟨htpos, i, j, by rw [hdist]; exact hij⟩
    · intro i j hni t ht
      rw [hdist] at hni ⊢
      exact htop.2.2 i j hni t ht
  have hgraph_eq : largeGraph p D = largeGraph p₀ D := by
    ext i j
    simp only [largeGraph]
    rw [hdist]
  refine ⟨p, hinj', hspan', hext', htop', ?_, ?_, ?_⟩
  · intro i j
    exact Iff.rfl
  · rw [hgraph_eq]
    exact hchi
  · intro i j
    rw [hgraph_eq]

end ELVThree
