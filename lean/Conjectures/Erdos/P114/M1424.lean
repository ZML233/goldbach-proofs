import Conjectures.Erdos.P114.M1317
import Conjectures.Erdos.P114.M1416
open Inclusion
namespace EHP
def witnessExpGrid (T : ℕ → Interval Dyadic × Interval Dyadic) (k : ℕ) : ComplexDyadicInterval :=
  ⟨(T (k % 512)).2, (T (k % 512)).1⟩
theorem witnessExpGrid_correct (T : ℕ → Interval Dyadic × Interval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (k : ℕ) :
    (witnessExpGrid T k).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) :=
  complex_exp_from_trigWitness k (T (k % 512)) (hT _ (Nat.mod_lt _ (by norm_num)))
theorem witnessExpGrid_pow_correct (T : ℕ → Interval Dyadic × Interval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (j k : ℕ) :
    (witnessExpGrid T (j * k)).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) ^ j) := by
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) =
      ((((j * k : ℕ) : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact witnessExpGrid_correct T hT (j * k)
def witnessGridVertexCheck (T : ℕ → Interval Dyadic × Interval Dyadic)
    (n k : ℕ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) (height bound : Interval Dyadic) : Bool :=
  let E := E₀.mul (witnessExpGrid T (n * k))
  let J := J₀.mul (witnessExpGrid T ((n - 2) * k))
  let C := C₀.mul (witnessExpGrid T ((n - 3) * k))
  let Z := Z₀.mul (witnessExpGrid T (2 * k))
  cubicVertexCheck E.re E.im J.im Z.re Z.im C.im height bound
theorem witnessGridVertexCheck_sound (T : ℕ → Interval Dyadic × Interval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k : ℕ) (hn : 3 ≤ n)
    (A B u : ℂ) (hu : ‖u‖ = 1) (h m : ℝ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : Interval Dyadic) (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hh : h ∈ height) (hm : 27 * m ∈ bound)
    (hcheck : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ height bound = true) :
    m < cubicCoordinateTest n A B u (gridAngle k) h := by
  let θ := gridAngle k
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow (j : ℕ) : (witnessExpGrid T (j * k)).Contains (v ^ j) :=
    witnessExpGrid_pow_correct T hT j k
  have hE := E₀.mul_correct _ u⁻¹ (v ^ n) hE₀ (hpow n)
  have hJ := J₀.mul_correct _ (u⁻¹ * A) (v ^ (n - 2)) hJ₀ (hpow (n - 2))
  have hC := C₀.mul_correct _ (u⁻¹ * B) (v ^ (n - 3)) hC₀ (hpow (n - 3))
  have hZ := Z₀.mul_correct _ (star A) (v ^ 2) hZ₀ (hpow 2)
  have heq : (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 :=
    cubicCoordinate_product n (by omega) A u v hu (Complex.norm_exp_ofReal_mul_I θ)
  rw [← heq] at hZ
  exact cubicVertexCheck_sound _ _ _ _ m _ _ _ _ _ _ _ _
    hE.1 hE.2 hJ.2 hZ.1 hZ.2 hC.2 hh hm hcheck
def witnessRectangleCheck (T : ℕ → Interval Dyadic × Interval Dyadic)
    (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound
theorem witnessRectangleCheck_sound (T : ℕ → Interval Dyadic × Interval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k₀ k₁ j₀ j₁ : ℕ) (hn : 4 ≤ n)
    (hk : k₀ ≤ k₁) (hj : j₀ ≤ j₁) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE : E₀.Contains u⁻¹) (hJ : J₀.Contains (u⁻¹ * A))
    (hC : C₀.Contains (u⁻¹ * B)) (hZ : Z₀.Contains (star A))
    (hcheck : witnessRectangleCheck T n k₀ k₁ j₀ j₁ F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (gridAngle k₀) (gridAngle k₁),
      ∀ h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁), 0 < cubicCoordinateTest n A B u θ h := by
  let e : ℝ := gridRectangleError n k₀ k₁ j₀ j₁ F G
  have hm : 27 * e ∈ IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60 := by
    simpa only [e, Rat.cast_mul, Rat.cast_ofNat] using
      IntervalDyadicReal.ratCast_mem (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  have H (k j : ℕ) (ht : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure j)
      (IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60) = true) :
      e < cubicCoordinateTest n A B u (gridAngle k) (gridHeight j) :=
    witnessGridVertexCheck_sound T hT n k (by omega) A B u hu _ e _ _ _ _ _ _
      hE hJ hC hZ (gridHeightEnclosure_correct j) hm ht
  simp only [witnessRectangleCheck, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  have hθ : gridAngle k₀ ≤ gridAngle k₁ := by
    unfold gridAngle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le) (by norm_num)
  have hh : gridHeight j₀ ≤ gridHeight j₁ := by
    unfold gridHeight
    have H : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    linarith
  have hv : (0 : ℝ) ≤ gridRectangleDistance j₀ j₁ := by
    simp only [gridRectangleDistance, Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (gridRectangleRadius j₀ j₁) (gridRectangleDistance j₀ j₁)
    (gridAngle k₀) (gridAngle k₁) (gridHeight j₀) (gridHeight j₁) e
    hn hu hF hG hv hθ hh (gridRectangle_height_bounds j₀ j₁)
    (gridRectangleError_bounds n k₀ k₁ j₀ j₁ F G
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hF))
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hG)))
    (H _ _ h₀₀) (H _ _ h₀₁) (H _ _ h₁₀) (H _ _ h₁₁)
end EHP
