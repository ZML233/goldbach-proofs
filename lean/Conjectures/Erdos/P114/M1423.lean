import Conjectures.Erdos.P114.M1416
open Inclusion MeasureTheory
open scoped ENNReal
namespace EHP
structure GridRectangle where
  k₀ : ℕ
  k₁ : ℕ
  j₀ : ℕ
  j₁ : ℕ
  deriving DecidableEq, Repr
def GridRectangle.valid (r : GridRectangle) : Prop :=
  r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256
instance (r : GridRectangle) : Decidable r.valid := inferInstanceAs (Decidable
  (r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256))
def GridRectangle.separated (r s : GridRectangle) : Prop :=
  r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀
instance (r s : GridRectangle) : Decidable (r.separated s) := inferInstanceAs (Decidable
  (r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀))
def GridRectangle.areaUnits (r : GridRectangle) : ℕ := (r.k₁ - r.k₀) * (r.j₁ - r.j₀)
theorem gridAngle_mono : Monotone gridAngle := by
  intro i j hij
  unfold gridAngle
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) (by norm_num)
theorem gridHeight_mono : Monotone gridHeight := by
  intro i j hij
  unfold gridHeight
  have H : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith
theorem gridRectangle_disjoint (r s : GridRectangle) (h : r.separated s) :
    Disjoint ((Set.Ioo (gridAngle r.k₀) (gridAngle r.k₁)) ×ˢ
      (Set.Ioo (gridHeight r.j₀) (gridHeight r.j₁)))
      ((Set.Ioo (gridAngle s.k₀) (gridAngle s.k₁)) ×ˢ
        (Set.Ioo (gridHeight s.j₀) (gridHeight s.j₁))) := by
  apply Set.disjoint_left.mpr
  rintro ⟨θ, h'⟩ hr hs
  rcases h with h | h | h | h
  · exact (not_lt_of_ge (gridAngle_mono h)) (hs.1.1.trans hr.1.2)
  · exact (not_lt_of_ge (gridAngle_mono h)) (hr.1.1.trans hs.1.2)
  · exact (not_lt_of_ge (gridHeight_mono h)) (hs.2.1.trans hr.2.2)
  · exact (not_lt_of_ge (gridHeight_mono h)) (hr.2.1.trans hs.2.2)
theorem gridRectangle_area (r : GridRectangle) (hr : r.valid) :
    ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀) =
        (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
  have hθ : 0 ≤ gridAngle r.k₁ - gridAngle r.k₀ := sub_nonneg.mpr (gridAngle_mono hr.1.le)
  rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r.areaUnits)]
  congr 1
  simp only [gridAngle, gridHeight, GridRectangle.areaUnits, Nat.cast_mul,
    Nat.cast_sub hr.1.le, Nat.cast_sub hr.2.2.1.le]
  ring
theorem gridRectangles_area_le_region (I : Finset GridRectangle)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hF : ∀ r ∈ I, ∀ θ ∈ Set.Icc (gridAngle r.k₀) (gridAngle r.k₁),
      ∀ h ∈ Set.Icc (gridHeight r.j₀) (gridHeight r.j₁), F θ h) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  have H := rectangle_area_le_region I (fun r => gridAngle r.k₀) (fun r => gridAngle r.k₁)
    (fun r => gridHeight r.j₀) (fun r => gridHeight r.j₁) F
    (fun r hr => ⟨by unfold gridAngle; positivity,
      by simpa only [gridAngle, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (256 : ℝ) ≠ 0)]
        using gridAngle_mono (hvalid r hr).2.1⟩)
    (fun r hr s hs hne => gridRectangle_disjoint r s (hsep r hr s hs hne))
    (fun r hr θ hθ h hh => hF r hr θ ⟨hθ.1.le, hθ.2.le⟩ h ⟨hh.1.le, hh.2.le⟩)
  have he : (∑ r ∈ I, ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀)) =
      ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
    calc
      _ = ∑ r ∈ I, (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) :=
        Finset.sum_congr rfl (fun r hr => gridRectangle_area r (hvalid r hr))
      _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]
  rwa [he] at H
end EHP
