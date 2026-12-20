import Conjectures.Erdos.P114.M1403
import Conjectures.Erdos.P114.M1411
open Inclusion MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def cubicGridCellCheck (n k j : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := gridErrorEnclosure n F G j
  cubicGridVertexCheck n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure j) bound &&
  cubicGridVertexCheck n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure (j + 1)) bound &&
  cubicGridVertexCheck n (k + 1) E₀ J₀ C₀ Z₀ (gridHeightEnclosure j) bound &&
  cubicGridVertexCheck n (k + 1) E₀ J₀ C₀ Z₀ (gridHeightEnclosure (j + 1)) bound
def certifiedCubicGridCells (n : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) :
    Finset (Fin 256 × Fin 256) :=
  Finset.univ.filter (fun i => cubicGridCellCheck n i.1 i.2 F G E₀ J₀ C₀ Z₀ = true)
theorem cubicGridCellCheck_sound (n k j : ℕ) (hn : 4 ≤ n) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hcheck : cubicGridCellCheck n k j F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (gridAngle k) (gridAngle (k + 1)),
      ∀ h ∈ Set.Icc (gridHeight j) (gridHeight (j + 1)),
        0 < cubicCoordinateTest n A B u θ h := by
  have H (k' j' : ℕ)
      (hc : cubicGridVertexCheck n k' E₀ J₀ C₀ Z₀ (gridHeightEnclosure j')
        (gridErrorEnclosure n F G j) = true) :
      uniformGridError n F G j < cubicCoordinateTest n A B u (gridAngle k') (gridHeight j') :=
    cubicGridVertexCheck_sound n k' (by omega) A B u hu _ _ E₀ J₀ C₀ Z₀ _ _
      hE₀ hJ₀ hC₀ hZ₀ (gridHeightEnclosure_correct j') (gridErrorEnclosure_correct n F G j) hc
  simp only [cubicGridCellCheck, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  exact cubicCoordinate_positive_on_grid_cell n k j A B u F G hn hu hF hG
    (H k j h₀₀) (H k (j + 1) h₀₁) (H (k + 1) j h₁₀) (H (k + 1) (j + 1) h₁₁)
set_option maxRecDepth 8192 in
theorem certifiedCubicGrid_area_bound (n : ℕ) (hn : 4 ≤ n) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A)) :
    ((certifiedCubicGridCells n F G E₀ J₀ C₀ Z₀).card : ℝ≥0∞) *
      ENNReal.ofReal (3 * Real.pi / 32768) ≤
        ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
          if 0 < cubicCoordinateTest n A B u θ h then (1 : ℝ≥0∞) else 0 := by
  apply uniformGrid_area_le_region
  intro i hi
  have hc : cubicGridCellCheck n i.1 i.2 F G E₀ J₀ C₀ Z₀ = true := by
    exact (Finset.mem_filter (p := fun i : Fin 256 × Fin 256 =>
      cubicGridCellCheck n i.1 i.2 F G E₀ J₀ C₀ Z₀ = true)
      (s := Finset.univ) (a := i)).mp hi |>.2
  exact cubicGridCellCheck_sound n i.1 i.2 hn A B u hu F G E₀ J₀ C₀ Z₀
    hF hG hE₀ hJ₀ hC₀ hZ₀ hc
theorem certifiedCubicGrid_affineDeficit_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 4 ≤ p.natDegree) (hc : IsCentered p) (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) :
    let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
    let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
    ‖A‖ ≤ (F : ℝ) → ‖B‖ ≤ (G : ℝ) →
    E₀.Contains u⁻¹ → J₀.Contains (u⁻¹ * A) → C₀.Contains (u⁻¹ * B) → Z₀.Contains (star A) →
    ((certifiedCubicGridCells p.natDegree F G E₀ J₀ C₀ Z₀).card : ℝ≥0∞) *
      ENNReal.ofReal (3 * Real.pi / 32768) ≤ ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  dsimp only
  intro hF hG hE hJ hC hZ
  exact (certifiedCubicGrid_area_bound p.natDegree hn _ _ u hu F G E₀ J₀ C₀ Z₀
    hF hG hE hJ hC hZ).trans (cubic_line_area_bound p hp hn hc w₀ u hu)
end EHP
