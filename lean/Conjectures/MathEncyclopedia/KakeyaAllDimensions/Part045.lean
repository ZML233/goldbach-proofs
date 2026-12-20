import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part034

noncomputable section WrapFile1145
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicTestSubmodule (Ω P : Set (CellCoordinates m)) :
    Submodule ℝ (CellCoordinates m → ℝ) :=
  { carrier := {u | ContDiff ℝ ∞ u ∧ (∀ x ∉ Ω, u x = 0) ∧
      ∀ p ∈ P, ∀ x, u (x + p) = u x}
    zero_mem' := ⟨contDiff_const, by simp, by simp⟩
    , add_mem' := by
      intro u v hu hv
      exact ⟨hu.1.add hv.1, by intro x hx; simp [hu.2.1 x hx, hv.2.1 x hx],
        by intro p hp x; simp only [Pi.add_apply, hu.2.2 p hp, hv.2.2 p hp]⟩
    smul_mem' := by
      intro c u hu
      exact ⟨hu.1.const_smul c, by intro x hx; simp [hu.2.1 x hx],
        by intro p hp x; simp only [Pi.smul_apply, hu.2.2 p hp]⟩ }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev PeriodicTests (Ω P : Set (CellCoordinates m)) := periodicTestSubmodule Ω P

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicTest_contDiff {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ ∞ (u : CellCoordinates m → ℝ) := u.property.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicTest_contDiff_one {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ 1 (u : CellCoordinates m → ℝ) := u.property.1.of_le (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def testValueMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b u (periodicTest_contDiff u).continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def testGradientMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp (CellVectors m) 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b (cellGradient u)
    (continuous_cellGradient (periodicTest_contDiff_one u))
  map_add' u v := by
    exact cellGradientToL2_add a b (periodicTest_contDiff_one u) (periodicTest_contDiff_one v)
  map_smul' c u := by
    exact cellGradientToL2_smul a b c (periodicTest_contDiff_one u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem testValueMap_poincare (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicTests Ω P) :
    ‖testValueMap a b Ω P u‖ ≤ (2 * (b j-a j)) * ‖testGradientMap a b Ω P u‖ := by
  apply cell_poincare_gradient a b hab j (periodicTest_contDiff_one u)
  intro y hy
  exact u.property.2.1 _ (hface y hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev PeriodicH10 (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :=
  GradientCompletion (testGradientMap a b Ω P)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicTestEmbedding (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] PeriodicH10 a b Ω P := testGradient (testGradientMap a b Ω P)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicValue (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) :=
  completedValue (testGradientMap a b Ω P) (testValueMap a b Ω P)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicValue_test (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicTests Ω P) :
    periodicValue a b Ω P (periodicTestEmbedding a b Ω P u) = testValueMap a b Ω P u :=
  completedValue_testGradient _ _ (testValueMap_poincare a b hab Ω P j hface) u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_periodicValue_le (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicH10 a b Ω P) :
    ‖periodicValue a b Ω P u‖ ≤ (2 * (b j-a j)) * ‖u‖ :=
  norm_completedValue_le _ _ (testValueMap_poincare a b hab Ω P j hface) u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem denseRange_periodicTestEmbedding (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m)) : DenseRange (periodicTestEmbedding a b Ω P) :=
  denseRange_testGradient _

end OAI.Analysis.PDE.Variational
end
end WrapFile1145

noncomputable section WrapFile1146
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_integration_by_parts (a b : CellCoordinates m) (hab : a ≤ b)
    (j : Fin (m+1)) {u φ : CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      φ (j.insertNth (a j) y) = 0 ∧ φ (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, fderiv ℝ φ x (Pi.single j 1) * u x) =
      -(∫ x in Icc a b, φ x * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m+1) → CellCoordinates m → ℝ := fun i x ↦ if i=j then u x else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i=j
    · simpa [F, hi] using hu
    · simpa [F, hi] using (contDiff_const : ContDiff ℝ 1 (fun _ : CellCoordinates m ↦ (0:ℝ)))
  have h := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF hφ (by
    intro i y hy
    by_cases hi : i=j
    · subst i
      simp [(hface y hy).1, (hface y hy).2]
    · simp [F, hi])
  have hd (x : CellCoordinates m) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = fderiv ℝ u x (Pi.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp [F]
    · intro i _ hi
      simp [F, hi]
    · simp
  simp_rw [hd] at h
  have hf (x : CellCoordinates m) :
      (∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) =
        fderiv ℝ φ x (Pi.single j 1) * u x := by simp [F]
  simp_rw [hf] at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_cellToL2_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f)
    (g : Lp H 2 (volume.restrict (Icc a b))) :
    inner ℝ (cellToL2 a b f hf) g = ∫ x in Icc a b, inner ℝ (f x) (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_continuous_cell a b hf).coeFn_toLp] with x hx
  simp only [cellToL2]
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_cellToL2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f g : CellCoordinates m → H)
    (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (cellToL2 a b f hf) (cellToL2 a b g hg) =
      ∫ x in Icc a b, inner ℝ (f x) (g x) := by
  rw [inner_cellToL2_left]
  apply integral_congr_ae
  filter_upwards [(memLp_continuous_cell a b hg).coeFn_toLp] with x hx
  simp only [cellToL2]
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) : CellVectors m := φ x • EuclideanSpace.single j 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_coordinateTestVector (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : Continuous φ) : Continuous (coordinateTestVector j φ) :=
  hφ.smul continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem inner_coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) (v : CellVectors m) :
    inner ℝ (coordinateTestVector j φ x) v = φ x * v j := by
  rw [coordinateTestVector, real_inner_smul_left]
  simp [EuclideanSpace.inner_single_left]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicValue_weak_derivative (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicH10 a b Ω P) (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      φ (j.insertNth (a j) y) = 0 ∧ φ (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, fderiv ℝ φ x (Pi.single j 1) * periodicValue a b Ω P u x) =
      -(∫ x in Icc a b, φ x * (u.val x) j) := by
  let dφ := cellToL2 a b (fun x ↦ fderiv ℝ φ x (Pi.single j 1))
    (OAI.Analysis.PDE.Green.continuous_directional hφ (Pi.single j 1))
  let vφ := cellToL2 a b (coordinateTestVector j φ)
    (continuous_coordinateTestVector j hφ.continuous)
  have htest (v : PeriodicTests Ω P) :
      inner ℝ dφ (testValueMap a b Ω P v) = -inner ℝ vφ (testGradientMap a b Ω P v) := by
    change inner ℝ dφ (cellToL2 a b (v : CellCoordinates m → ℝ)
      (periodicTest_contDiff v).continuous) =
      -inner ℝ vφ (cellToL2 a b (cellGradient v)
        (continuous_cellGradient (periodicTest_contDiff_one v)))
    dsimp [dφ, vφ]
    rw [inner_cellToL2, inner_cellToL2]
    simp only [inner_coordinateTestVector, cellGradient_apply,
      RCLike.inner_apply, conj_trivial]
    simpa only [mul_comm] using cell_integration_by_parts a b hab j
      (periodicTest_contDiff_one v) hφ hface
  have h := completedValue_pairing (testGradientMap a b Ω P) (testValueMap a b Ω P)
    (testValueMap_poincare a b hab Ω P k hΩ) (innerSL ℝ dφ) (-(innerSL ℝ vφ)) htest u
  change inner ℝ dφ (periodicValue a b Ω P u) = -inner ℝ vφ u.val at h
  dsimp [dφ, vφ] at h
  rw [inner_cellToL2_left, inner_cellToL2_left] at h
  simpa only [inner_coordinateTestVector, RCLike.inner_apply, conj_trivial, mul_comm] using h

end OAI.Analysis.PDE.Variational
end
end WrapFile1146

noncomputable section WrapFile1154
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellInterior (a b : CellCoordinates m) : Set (CellCoordinates m) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellZeroExtension {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    CellCoordinates m → H := (Icc a b).indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_cellZeroExtension {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (cellZeroExtension a b f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellInterior_test_face_zero (a b : CellCoordinates m)
    {φ : CellCoordinates m → ℝ} (hφ : tsupport φ ⊆ cellInterior a b)
    (j : Fin (m+1)) (y : Fin m → ℝ) :
    φ (j.insertNth (a j) y) = 0 ∧ φ (j.insertNth (b j) y) = 0 := by
  constructor
  · by_contra hx
    have h := hφ (subset_tsupport _ hx) j
    simpa only [Fin.insertNth_apply_same, lt_self_iff_false] using h.1
  · by_contra hx
    have h := hφ (subset_tsupport _ hx) j
    simpa only [Fin.insertNth_apply_same, lt_self_iff_false] using h.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mul_cellZeroExtension (a b : CellCoordinates m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (g : CellCoordinates m → ℝ) :
    (∫ x, g x * cellZeroExtension a b f x) = ∫ x in Icc a b, g x * f x := by
  have h : (fun x ↦ g x * cellZeroExtension a b f x) =
      (Icc a b).indicator (fun x ↦ g x * f x) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [cellZeroExtension, hx]
  rw [h, integral_indicator measurableSet_Icc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_coordinate_cellZeroExtension (a b : CellCoordinates m)
    (f : Lp (CellVectors m) 2 (volume.restrict (Icc a b)))
    (g : CellCoordinates m → ℝ) (j : Fin (m+1)) :
    (∫ x, g x * (cellZeroExtension a b f x) j) = ∫ x in Icc a b, g x * (f x) j := by
  have h : (fun x ↦ g x * (cellZeroExtension a b f x) j) =
      (Icc a b).indicator (fun x ↦ g x * (f x) j) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [cellZeroExtension, hx]
  rw [h, integral_indicator measurableSet_Icc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellZeroExtension_weak_derivative (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicH10 a b Ω P) (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ cellInterior a b) :
    (∫ x, fderiv ℝ φ x (Pi.single j 1) * cellZeroExtension a b (periodicValue a b Ω P u) x) =
      -(∫ x, φ x * (cellZeroExtension a b u.val x) j) := by
  rw [integral_mul_cellZeroExtension, integral_coordinate_cellZeroExtension]
  exact periodicValue_weak_derivative a b hab Ω P k hΩ u j hφ
    (fun y _ ↦ cellInterior_test_face_zero a b hs j y)

end OAI.Analysis.PDE.Variational
end
end WrapFile1154

noncomputable section WrapFile1193
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCoercive_flip (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    IsCoercive B.flip := by
  obtain ⟨C, hC, h⟩ := hB
  exact ⟨C, hC, h⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def laxMilgramSolution (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) : V :=
  hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm l)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laxMilgramSolution_eq (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) (v : V) : B (laxMilgramSolution B hB l) v = l v := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  simp [laxMilgramSolution, InnerProductSpace.toDual_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laxMilgramSolution_unique (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) {u : V} (hu : ∀ v, B u v = l v) :
    u = laxMilgramSolution B hB l := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [hB.continuousLinearEquivOfBilin_apply,
    hB.continuousLinearEquivOfBilin_apply, hu, laxMilgramSolution_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_unique_bilinear_solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (l : V →L[ℝ] ℝ) : ∃! u, ∀ v, B u v = l v :=
  ⟨laxMilgramSolution B hB l, laxMilgramSolution_eq B hB l,
    fun _ h ↦ laxMilgramSolution_unique B hB l h⟩

end Hilbert

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicEnergy (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (B : Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ) :
    PeriodicH10 a b Ω P →L[ℝ] PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  B.bilinearComp (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
    (testGradientMap a b Ω P).range.topologicalClosure.subtypeL

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicEnergy_isCoercive (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (B : Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ)
    (hB : IsCoercive B) : IsCoercive (periodicEnergy a b Ω P B) := by
  obtain ⟨C, hC, h⟩ := hB
  exact ⟨C, hC, fun u ↦ h u.val⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicLoad (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (periodicValue a b Ω P)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicLoad_eq_integral (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (v : PeriodicH10 a b Ω P) :
    periodicLoad a b Ω P f v = ∫ x in Icc a b, f x * periodicValue a b Ω P v x := by
  change inner ℝ f (periodicValue a b Ω P v) = _
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicEnergy_coefficient (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M)
    (u v : PeriodicH10 a b Ω P) :
    periodicEnergy a b Ω P (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM).flip u v =
      ∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x)) :=
  OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral A hA hM hAM v.val u.val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_unique_periodic_weak_solution (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃! u : PeriodicH10 a b Ω P, ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x := by
  let B := (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM).flip
  have hB : IsCoercive B := isCoercive_flip _
    (OAI.Analysis.PDE.Dirichlet.coefficientEnergy_isCoercive A hA hM hAM hlam hell)
  have h := exists_unique_bilinear_solution (periodicEnergy a b Ω P B)
    (periodicEnergy_isCoercive a b Ω P B hB) (periodicLoad a b Ω P f)
  simpa only [B, periodicEnergy_coefficient, periodicLoad_eq_integral] using h

end OAI.Analysis.PDE.Variational
end
end WrapFile1193

noncomputable section WrapFile1155
open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinatePeriodShift (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    (J → ℤ) →+ CellCoordinates m where
  toFun z i := if hi : i ∈ J then (z ⟨i,hi⟩ : ℝ) * L i else 0
  map_zero' := by ext i; simp
  map_add' z w := by
    ext i
    by_cases hi : i∈J <;> simp [hi, add_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coordinatePeriodShift_apply (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (z : J → ℤ) (i : J) :
    coordinatePeriodShift J L z i = (z i : ℝ) * L i := by
  simp [coordinatePeriodShift, i.property]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_coordinatePeriodShift_norm (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (hL : ∀ i∈J, 0<L i) (R : ℝ) :
    {z : J → ℤ | ‖coordinatePeriodShift J L z‖ ≤ R}.Finite := by
  let N : J → ℤ := fun i ↦ ⌈R / L i⌉
  have hf : (Set.Icc (fun i : J ↦ -(N i)) N).Finite := Set.finite_Icc _ _
  apply hf.subset
  intro z hz
  have hboth (i : J) : -(N i) ≤ z i ∧ z i ≤ N i := by
    have hn := (norm_le_pi_norm (coordinatePeriodShift J L z) i.val).trans hz
    rw [coordinatePeriodShift_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hL i i.property)] at hn
    have hdiv : |(z i : ℝ)| ≤ R / L i := (le_div_iff₀ (hL i i.property)).mpr hn
    have hceil : R / L i ≤ (N i : ℝ) := Int.le_ceil _
    have hu : (z i : ℝ) ≤ (N i : ℝ) := (le_abs_self _).trans (hdiv.trans hceil)
    have hl : (-(N i) : ℝ) ≤ (z i : ℝ) := by
      have := neg_le_abs (z i : ℝ)
      linarith
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  exact ⟨fun i ↦ (hboth i).1, fun i ↦ (hboth i).2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinatePeriodSet (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    Set (CellCoordinates m) := Set.range (coordinatePeriodShift J L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_translate_off_cell (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    {φ : CellCoordinates m → ℝ} (hs : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) (z : J → ℤ) (hz : z≠0) :
    φ (x + coordinatePeriodShift J (b-a) z) = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, z i≠0 := by
    by_contra h
    apply hz
    ext i
    simpa using not_exists.mp h i
  have hy := hs (subset_tsupport _ hne) i
  simp only [Pi.add_apply, coordinatePeriodShift_apply, Pi.sub_apply] at hy
  have hai := hx.1 i
  have hbi := hx.2 i
  have hlen := hL i i.property
  rcases (show z i ≤ -1 ∨ 1 ≤ z i by omega) with hneg | hpos
  · have hzR : (z i : ℝ) ≤ -1 := by exact_mod_cast hneg
    nlinarith [mul_le_mul_of_nonneg_right hzR (sub_nonneg.mpr hlen.le)]
  · have hzR : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hpos
    nlinarith [mul_le_mul_of_nonneg_right hzR (sub_nonneg.mpr hlen.le)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinatePeriodization_eq (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    {φ : CellCoordinates m → ℝ} (hs : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) :
    discretePeriodization (coordinatePeriodShift J (b-a)) φ x = φ x :=
  discretePeriodization_eq_self _ _ _ (coordinate_translate_off_cell J a b hL hs hx)

end OAI.Analysis.PDE.Variational
end
end WrapFile1155

noncomputable section WrapFile1156
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_cellInterior (a b : CellCoordinates m) : IsOpen (cellInterior a b) := by
  change IsOpen {x : CellCoordinates m | ∀ i, a i < x i ∧ x i < b i}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellInterior_subset_Icc (a b : CellCoordinates m) : cellInterior a b ⊆ Icc a b := by
  intro x hx
  exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2.le⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_cellInterior (a b : CellCoordinates m) :
    ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ cellInterior a b := by
  have h : cellInterior a b =ᵐ[volume] Icc a b := by
    simpa only [cellInterior, Set.pi, Set.mem_univ, forall_const, volume_pi, Set.mem_Ioo] using
      (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (m+1) ↦ (volume : Measure ℝ))
        (f := a) (g := b))
  rw [Measure.restrict_congr_set h.symm]
  exact ae_restrict_mem (isOpen_cellInterior a b).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodizedTest (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : PeriodicTests Ω (coordinatePeriodSet J (b-a)) := by
  refine ⟨discretePeriodization (coordinatePeriodShift J (b-a)) φ, ?_, ?_, ?_⟩
  · exact contDiff_discretePeriodization _
      (finite_coordinatePeriodShift_norm J (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))) hφ hc
  · intro x hx
    have hzero (z : J → ℤ) : φ (x + coordinatePeriodShift J (b-a) z) = 0 := by
      by_contra hne
      exact hx (hΩ z x (hs (subset_tsupport _ hne)))
    change (∑' z, φ (x + coordinatePeriodShift J (b-a) z)) = 0
    simp only [hzero, tsum_zero]
  · rintro p ⟨z, rfl⟩ x
    exact discretePeriodization_add _ _ z x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizedTest_eq (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hcell : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) :
    (periodizedTest J a b hL Ω hΩ φ hφ hc hs).val x = φ x :=
  coordinatePeriodization_eq J a b hL hcell hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizedTest_gradient_eq (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hcell : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈cellInterior a b) :
    cellGradient (periodizedTest J a b hL Ω hΩ φ hφ hc hs) x = cellGradient φ x := by
  have heq : (periodizedTest J a b hL Ω hΩ φ hφ hc hs : CellCoordinates m → ℝ) =ᶠ[𝓝 x] φ := by
    filter_upwards [(isOpen_cellInterior a b).mem_nhds hx] with y hy
    exact periodizedTest_eq J a b hL Ω hΩ φ hφ hc hs hcell (cellInterior_subset_Icc a b hy)
  ext i
  simp only [cellGradient_apply, heq.fderiv_eq]

end OAI.Analysis.PDE.Variational
end
end WrapFile1156

noncomputable section WrapFile1194
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_test (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (u : PeriodicH10 a b Ω P)
    (hu : ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x)
    (φ : PeriodicTests Ω P) :
    (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
      ∫ x in Icc a b, f x * φ.val x := by
  have h := hu (periodicTestEmbedding a b Ω P φ)
  rw [periodicValue_test a b hab Ω P k hΩ φ] at h
  have hg : (fun x ↦ testGradientMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)]
      cellGradient φ := (memLp_continuous_cell a b
        (continuous_cellGradient (periodicTest_contDiff_one φ))).coeFn_toLp
  have hv : (fun x ↦ testValueMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)]
      (φ : CellCoordinates m → ℝ) :=
    (memLp_continuous_cell a b (periodicTest_contDiff φ).continuous).coeFn_toLp
  calc
    _ = ∫ x in Icc a b,
        inner ℝ ((periodicTestEmbedding a b Ω P φ).val x) (A x (u.val x)) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      change inner ℝ _ _ = inner ℝ (testGradientMap a b Ω P φ x) _
      rw [hx]
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_bound (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (_ : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (u : PeriodicH10 a b Ω P)
    (hu : ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x) :
    lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  have henergy : lam * ‖u‖^2 ≤ ‖f‖ * ((2 * (b k-a k)) * ‖u‖) := by
    calc
      _ ≤ OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM u.val u.val :=
        OAI.Analysis.PDE.Dirichlet.coefficientEnergy_lower_bound A hA hM hAM hell u.val
      _ = inner ℝ f (periodicValue a b Ω P u) := by
        rw [OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral, hu u, L2.inner_def]
        congr 1
        funext x
        simp [RCLike.inner_apply, mul_comm]
      _ ≤ ‖f‖ * ‖periodicValue a b Ω P u‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_periodicValue_le a b hab Ω P k hΩ u) (norm_nonneg _)
  by_cases hz : ‖u‖=0
  · rw [hz, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hab k))) (norm_nonneg _)
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz))).mp
    nlinarith [henergy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_weak_solution (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω P,
      (∀ φ : PeriodicTests Ω P,
        (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
          ∫ x in Icc a b, f x * φ.val x) ∧
      lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  obtain ⟨u, hu, _⟩ := exists_unique_periodic_weak_solution a b Ω P A hA hM hAM hlam hell f
  exact ⟨u, periodic_weak_solution_test a b hab Ω P k hΩ A f u hu,
    periodic_weak_solution_bound a b hab Ω P k hΩ A hA hM hAM hlam hell f u hu⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1194

noncomputable section WrapFile1196
open Set Filter MeasureTheory
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellZeroExtension_add (a b : CellCoordinates m)
    (f g : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtension a b (f+g) =ᵐ[volume] cellZeroExtension a b f + cellZeroExtension a b g := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add f g)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa [cellZeroExtension, hxc] using hx hxc
  · simp [cellZeroExtension, hxc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellZeroExtension_smul (a b : CellCoordinates m) (c : ℝ)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtension a b (c • f) =ᵐ[volume] c • cellZeroExtension a b f := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c f)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa [cellZeroExtension, hxc] using hx hxc
  · simp [cellZeroExtension, hxc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellZeroExtensionLinear (a b : CellCoordinates m) :
    Lp H 2 (volume.restrict (Icc a b)) →ₗ[ℝ] Lp H 2 (volume : Measure (CellCoordinates m)) where
  toFun f := (memLp_cellZeroExtension a b f).toLp (cellZeroExtension a b f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (cellZeroExtension_add a b f g)
  map_smul' c f := by
    change _ = c • (memLp_cellZeroExtension a b f).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (cellZeroExtension_smul a b c f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_cellZeroExtensionLinear (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : ‖cellZeroExtensionLinear a b f‖ = ‖f‖ := by
  change ‖(memLp_cellZeroExtension a b f).toLp (cellZeroExtension a b f)‖ = ‖f‖
  rw [Lp.norm_toLp, cellZeroExtension, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    Lp.norm_def]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellZeroExtensionL2 (a b : CellCoordinates m) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume : Measure (CellCoordinates m)) :=
  (cellZeroExtensionLinear a b).mkContinuous 1 (fun f ↦ by
    rw [norm_cellZeroExtensionLinear, one_mul])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellZeroExtensionL2_ae (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtensionL2 a b f =ᵐ[volume] cellZeroExtension a b f :=
  (memLp_cellZeroExtension a b f).coeFn_toLp

end OAI.Analysis.PDE.Variational
end
end WrapFile1196

noncomputable section WrapFile1157
open Set MeasureTheory
open scoped Pointwise
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev CoordinatePeriodGroup (J : Finset (Fin (m+1))) (L : CellCoordinates m) :=
  ↥(coordinatePeriodShift J L).range

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicStrip (J : Finset (Fin (m+1))) (a L : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i∈J, a i ≤ x i ∧ x i < a i + L i}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_periodicStrip (J : Finset (Fin (m+1)))
    (a L : CellCoordinates m) : MeasurableSet (periodicStrip J a L) := by
  simp only [periodicStrip, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unique_integer_shift (a x L : ℝ) (hL : 0<L) :
    ∃! k : ℤ, a ≤ (k:ℝ)*L+x ∧ (k:ℝ)*L+x < a+L := by
  refine ⟨-⌊(x-a)/L⌋, ?_, ?_⟩
  · have h₀ := Int.floor_le ((x-a)/L)
    have h₁ := Int.lt_floor_add_one ((x-a)/L)
    have heq : (x-a)/L*L = x-a := div_mul_cancel₀ _ hL.ne'
    have h₂ := mul_le_mul_of_nonneg_right h₀ hL.le
    have h₃ := mul_lt_mul_of_pos_right h₁ hL
    simp only [Int.cast_neg]
    constructor <;> nlinarith
  · intro k hk
    have heq : (x-a)/L*L = x-a := div_mul_cancel₀ _ hL.ne'
    have hf : ⌊(x-a)/L⌋ = -k := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_neg]
      constructor
      · apply (mul_le_mul_iff_left₀ hL).mp
        nlinarith [hk.1]
      · apply (mul_lt_mul_iff_left₀ hL).mp
        nlinarith [hk.2]
    omega

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isAddFundamentalDomain_periodicStrip (J : Finset (Fin (m+1)))
    (a L : CellCoordinates m) (hL : ∀ i∈J, 0<L i) :
    IsAddFundamentalDomain (CoordinatePeriodGroup J L) (periodicStrip J a L) volume := by
  apply IsAddFundamentalDomain.mk' (measurableSet_periodicStrip J a L).nullMeasurableSet
  intro x
  let z : J → ℤ := fun i ↦ (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose
  have hz (i : J) : a i ≤ (z i:ℝ)*L i+x i ∧ (z i:ℝ)*L i+x i<a i+L i :=
    (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose_spec.1
  refine ⟨⟨coordinatePeriodShift J L z, z, rfl⟩, ?_, ?_⟩
  · intro i hi
    change a i ≤ (coordinatePeriodShift J L z + x) i ∧
      (coordinatePeriodShift J L z + x) i < a i+L i
    simp only [Pi.add_apply]
    rw [show coordinatePeriodShift J L z i = (z ⟨i,hi⟩:ℝ)*L i from
      coordinatePeriodShift_apply J L z ⟨i,hi⟩]
    exact hz ⟨i,hi⟩
  · rintro ⟨g, w, rfl⟩ hg
    have hw : w = z := by
      funext i
      apply (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose_spec.2
      specialize hg i i.property
      change a i ≤ (coordinatePeriodShift J L w + x) i ∧
        (coordinatePeriodShift J L w + x) i < a i+L i at hg
      simpa only [Pi.add_apply, coordinatePeriodShift_apply] using hg
    apply Subtype.ext
    exact congrArg (coordinatePeriodShift J L) hw

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicStrip_integral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a c L : CellCoordinates m) (hL : ∀ i∈J, 0<L i)
    (f : CellCoordinates m → H)
    (hf : ∀ z x, f (x+coordinatePeriodShift J L z)=f x) :
    (∫ x in periodicStrip J a L, f x) = ∫ x in periodicStrip J c L, f x := by
  have hcount : (Set.range (coordinatePeriodShift J L)).Countable := Set.countable_range _
  let : Countable (CoordinatePeriodGroup J L) := hcount.to_subtype
  let : VAddInvariantMeasure (CoordinatePeriodGroup J L) (CellCoordinates m) volume :=
    ⟨fun g s _ ↦ measure_preimage_add _ _ _⟩
  apply (isAddFundamentalDomain_periodicStrip J a L hL).setIntegral_eq
    (isAddFundamentalDomain_periodicStrip J c L hL)
  rintro ⟨g, z, rfl⟩ x
  change f (coordinatePeriodShift J L z+x)=f x
  simpa only [add_comm] using hf z x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transverseBox (J : Finset (Fin (m+1))) (a b : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i, i∉J → a i≤x i ∧ x i≤b i}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_transverseBox (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) : MeasurableSet (transverseBox J a b) := by
  simp only [transverseBox, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transverseBox_add_shift (J : Finset (Fin (m+1)))
    (a b L : CellCoordinates m) (z : J→ℤ) (x : CellCoordinates m) :
    x+coordinatePeriodShift J L z ∈ transverseBox J a b ↔ x∈transverseBox J a b := by
  have hz (i : Fin (m+1)) (hi : i∉J) : coordinatePeriodShift J L z i=0 := by
    change (if hi : i∈J then (z ⟨i,hi⟩:ℝ)*L i else 0)=0
    simp only [dite_eq_right hi]
  simp only [transverseBox, Set.mem_ofPred_eq, Pi.add_apply]
  constructor <;> intro h i hi <;> simpa only [hz i hi, add_zero] using h i hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transverseBox_inter_periodicStrip_ae (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) :
    transverseBox J a b ∩ periodicStrip J a (b-a) =ᵐ[volume] Icc a b := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (ae_cellInterior a b)
  filter_upwards [h] with x hx
  constructor
  · intro hmem
    constructor <;> intro i <;> by_cases hi : i∈J
    · exact (hmem.2 i hi).1
    · exact (hmem.1 i hi).1
    · have := (hmem.2 i hi).2; simp only [Pi.sub_apply] at this; linarith
    · exact (hmem.1 i hi).2
  · intro hmem
    refine ⟨fun i hi ↦ ⟨hmem.1 i,hmem.2 i⟩, ?_⟩
    intro i hi
    exact ⟨hmem.1 i, by simpa only [Pi.sub_apply, add_sub_cancel] using (hx hmem i).2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_transverseBox_indicator_strip {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (f : CellCoordinates m→H) :
    (∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x) =
      ∫ x in Icc a b, f x := by
  rw [integral_indicator (measurableSet_transverseBox J a b),
    Measure.restrict_restrict (measurableSet_transverseBox J a b),
    Measure.restrict_congr_set (transverseBox_inter_periodicStrip_ae J a b)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_cell_integral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→H)
    (hf : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    (∫ x in Icc a b, f x) = ∫ x in Icc c d, f x := by
  have ht : transverseBox J c d=transverseBox J a b := by
    ext x
    constructor <;> intro hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
  have hp (z : J→ℤ) (x : CellCoordinates m) :
      (transverseBox J a b).indicator f (x+coordinatePeriodShift J (b-a) z)=
        (transverseBox J a b).indicator f x := by
    have hm := transverseBox_add_shift J a b (b-a) z x
    by_cases hx : x∈transverseBox J a b
    · simp only [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), hf]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  calc
    _ = ∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x :=
      (integral_transverseBox_indicator_strip J a b f).symm
    _ = ∫ x in periodicStrip J c (b-a), (transverseBox J a b).indicator f x :=
      periodicStrip_integral_eq J a c (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)) _ hp
    _ = _ := by
      rw [← hlen, ← ht]
      exact integral_transverseBox_indicator_strip J c d f

end OAI.Analysis.PDE.Variational
end
end WrapFile1157

noncomputable section WrapFile1158
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicStrip_lintegral_eq
    (J : Finset (Fin (m+1))) (a c L : CellCoordinates m) (hL : ∀ i∈J, 0<L i)
    (f : CellCoordinates m → ℝ≥0∞)
    (hf : ∀ z x, f (x+coordinatePeriodShift J L z)=f x) :
    (∫⁻ x in periodicStrip J a L, f x) = ∫⁻ x in periodicStrip J c L, f x := by
  have hcount : (Set.range (coordinatePeriodShift J L)).Countable := Set.countable_range _
  let : Countable (CoordinatePeriodGroup J L) := hcount.to_subtype
  let : VAddInvariantMeasure (CoordinatePeriodGroup J L) (CellCoordinates m) volume :=
    ⟨fun g s _ ↦ measure_preimage_add _ _ _⟩
  apply (isAddFundamentalDomain_periodicStrip J a L hL).setLIntegral_eq
    (isAddFundamentalDomain_periodicStrip J c L hL) f
  rintro ⟨g, z, rfl⟩ x
  change f (coordinatePeriodShift J L z+x)=f x
  simpa only [add_comm] using hf z x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_transverseBox_indicator_strip
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (f : CellCoordinates m→ℝ≥0∞) :
    (∫⁻ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x) =
      ∫⁻ x in Icc a b, f x := by
  rw [lintegral_indicator (measurableSet_transverseBox J a b),
    Measure.restrict_restrict (measurableSet_transverseBox J a b),
    Measure.restrict_congr_set (transverseBox_inter_periodicStrip_ae J a b)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_cell_lintegral_eq
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→ℝ≥0∞)
    (hf : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    (∫⁻ x in Icc a b, f x) = ∫⁻ x in Icc c d, f x := by
  have ht : transverseBox J c d=transverseBox J a b := by
    ext x
    constructor <;> intro hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
  have hp (z : J→ℤ) (x : CellCoordinates m) :
      (transverseBox J a b).indicator f (x+coordinatePeriodShift J (b-a) z)=
        (transverseBox J a b).indicator f x := by
    have hm := transverseBox_add_shift J a b (b-a) z x
    by_cases hx : x∈transverseBox J a b
    · simp only [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), hf]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  calc
    _ = ∫⁻ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x :=
      (lintegral_transverseBox_indicator_strip J a b f).symm
    _ = ∫⁻ x in periodicStrip J c (b-a), (transverseBox J a b).indicator f x :=
      periodicStrip_lintegral_eq J a c (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)) _ hp
    _ = _ := by
      rw [← hlen, ← ht]
      exact lintegral_transverseBox_indicator_strip J c d f

end OAI.Analysis.PDE.Variational
end
end WrapFile1158

noncomputable section WrapFile1161
open Set MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_periodic {u : CellCoordinates m→ℝ} {p : CellCoordinates m}
    (h : ∀ x, u (x+p)=u x) (x : CellCoordinates m) :
    cellGradient u (x+p)=cellGradient u x := by
  have heq : (fun x ↦ u (x+p))=u := funext h
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := x) p
  rw [heq] at hd
  ext i
  simp only [cellGradient_apply, hd]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_testGradientMap_cell_eq
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (u : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    ‖testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u‖ =
      ‖testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u‖ := by
  have hs : ‖testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u‖^2 =
      ‖testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u‖^2 := by
    change ‖cellToL2 c d (cellGradient u) (continuous_cellGradient (periodicTest_contDiff_one u))‖^2 =
      ‖cellToL2 a b (cellGradient u) (continuous_cellGradient (periodicTest_contDiff_one u))‖^2
    rw [norm_sq_cellToL2, norm_sq_cellToL2]
    apply (periodic_cell_integral_eq J a b c d hL hlen ha hb _ _).symm
    intro z x
    rw [cellGradient_periodic (u.property.2.2 _ ⟨z,rfl⟩)]
  nlinarith [norm_nonneg (testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u),
    norm_nonneg (testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicCellIsometry
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)) ≃ₗᵢ[ℝ]
      PeriodicH10 c d Ω (coordinatePeriodSet J (b-a)) :=
  completionIsometry _ _ (norm_testGradientMap_cell_eq J a b c d hL hlen ha hb Ω)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem periodicCellIsometry_test
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (u : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    periodicCellIsometry J a b c d hL hlen ha hb Ω (periodicTestEmbedding a b Ω _ u)=
      periodicTestEmbedding c d Ω _ u := by
  apply completionIsometry_test

end OAI.Analysis.PDE.Variational
end
end WrapFile1161

noncomputable section WrapFile1159
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateWrap (J : Finset (Fin (m+1))) (a L : CellCoordinates m)
    (x : CellCoordinates m) : CellCoordinates m :=
  fun i ↦ if i∈J then x i-(⌊(x i-a i)/L i⌋:ℝ)*L i else x i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_coordinateWrap (J : Finset (Fin (m+1))) (a L : CellCoordinates m) :
    Measurable (coordinateWrap J a L) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i∈J
  · simp only [coordinateWrap,ite_eq_left hi]
    fun_prop
  · simpa only [coordinateWrap,ite_eq_right hi] using measurable_pi_apply i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateWrap_eq_add_shift (J : Finset (Fin (m+1))) (a L x : CellCoordinates m) :
    coordinateWrap J a L x =
      x+coordinatePeriodShift J L (fun i ↦ -⌊(x i-a i)/L i⌋) := by
  ext i
  by_cases hi : i∈J
  · change (if i∈J then _ else _) = x i+(if hi : i∈J then _ else _)
    simp [hi, sub_eq_add_neg]
  · change (if i∈J then _ else _) = x i+(if hi : i∈J then _ else _)
    simp [hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateWrap_periodic (J : Finset (Fin (m+1))) (a L : CellCoordinates m)
    (hL : ∀ i∈J, 0<L i) (z : J→ℤ) (x : CellCoordinates m) :
    coordinateWrap J a L (x+coordinatePeriodShift J L z)=coordinateWrap J a L x := by
  ext i
  by_cases hi : i∈J
  · have hLi := (hL i hi).ne'
    have hs : coordinatePeriodShift J L z i=(z ⟨i,hi⟩:ℝ)*L i :=
      coordinatePeriodShift_apply J L z ⟨i,hi⟩
    simp only [coordinateWrap,ite_eq_left hi,Pi.add_apply,hs]
    have heq : (x i+(z ⟨i,hi⟩:ℝ)*L i-a i)/L i = (x i-a i)/L i+(z ⟨i,hi⟩:ℝ) := by
      field_simp
      ring
    rw [heq,Int.floor_add_intCast,Int.cast_add]
    ring
  · have hs : coordinatePeriodShift J L z i=0 := by
      change (if hi : i∈J then _ else _)=0
      simp [hi]
    simp only [coordinateWrap,ite_eq_right hi,Pi.add_apply,hs,add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateWrap_eq_self (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) {x : CellCoordinates m} (hx : x∈cellInterior a b) :
    coordinateWrap J a (b-a) x=x := by
  ext i
  by_cases hi : i∈J
  · have hLi : 0<b i-a i := sub_pos.mpr (hL i hi)
    have hf : ⌊(x i-a i)/(b i-a i)⌋=0 := by
      apply Int.floor_eq_zero_iff.mpr
      refine ⟨div_nonneg (sub_nonneg.mpr (hx i).1.le) hLi.le, ?_⟩
      apply (div_lt_one hLi).mpr
      linarith [(hx i).2]
    simp only [coordinateWrap,ite_eq_left hi,Pi.sub_apply,hf,Int.cast_zero,zero_mul,sub_zero]
  · simp only [coordinateWrap,ite_eq_right hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateWrap_ae_eq_self (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) :
    coordinateWrap J a (b-a) =ᵐ[volume.restrict (Icc a b)] id := by
  filter_upwards [ae_cellInterior a b] with x hx
  exact coordinateWrap_eq_self J a b hL hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_coordinateWrap
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    MeasurePreserving (coordinateWrap J a (b-a))
      (volume.restrict (Icc c d)) (volume.restrict (Icc a b)) := by
  refine ⟨measurable_coordinateWrap J a (b-a), ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_coordinateWrap J a (b-a)) hs]
  have hperiod (z : J→ℤ) (x : CellCoordinates m) :
      s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) (x+coordinatePeriodShift J (b-a) z)) =
        s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) x) := by
    rw [coordinateWrap_periodic J a (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))]
  have heq := periodic_cell_lintegral_eq J a b c d hL hlen ha hb
    (fun x ↦ s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) x)) hperiod
  have href : (∫⁻ x in Icc a b, s.indicator (fun _ ↦ (1:ℝ≥0∞))
      (coordinateWrap J a (b-a) x)) = (volume.restrict (Icc a b)) s := by
    calc
      _ = ∫⁻ x in Icc a b, s.indicator (fun _ ↦ (1:ℝ≥0∞)) x := by
        apply lintegral_congr_ae
        filter_upwards [coordinateWrap_ae_eq_self J a b hL] with x hx
        rw [hx]; rfl
      _ = _ := by rw [lintegral_indicator hs]; simp
  rw [href] at heq
  rw [heq]
  change (volume.restrict (Icc c d)) ((coordinateWrap J a (b-a)) ⁻¹' s) = _
  rw [← lintegral_indicator_one ((measurable_coordinateWrap J a (b-a)) hs)]
  congr 1

end OAI.Analysis.PDE.Variational
end
end WrapFile1159

noncomputable section WrapFile1162
open Set Filter MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : CellCoordinates m→H :=
  f ∘ coordinateWrap J a (b-a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stronglyMeasurable_periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    StronglyMeasurable (periodicRepresentative J a b f) :=
  (Lp.stronglyMeasurable f).comp_measurable (measurable_coordinateWrap J a (b-a))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_periodic {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) (z : J→ℤ) (x : CellCoordinates m) :
    periodicRepresentative J a b f (x+coordinatePeriodShift J (b-a) z)=
      periodicRepresentative J a b f x := by
  simp only [periodicRepresentative,Function.comp_apply,
    coordinateWrap_periodic J a (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicCellPullback {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume.restrict (Icc c d)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (coordinateWrap J a (b-a))
    (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellPullback_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    periodicCellPullback J a b c d hL hlen ha hb f =ᵐ[volume.restrict (Icc c d)]
      periodicRepresentative J a b f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellPullback_continuous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→H) (hf : Continuous f)
    (hp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    periodicCellPullback J a b c d hL hlen ha hb (cellToL2 a b f hf)=cellToL2 c d f hf := by
  apply Lp.ext
  have hmap := measurePreserving_coordinateWrap J a b c d hL hlen ha hb
  filter_upwards [periodicCellPullback_ae J a b c d hL hlen ha hb (cellToL2 a b f hf),
    hmap.quasiMeasurePreserving.ae (memLp_continuous_cell a b hf).coeFn_toLp,
    (memLp_continuous_cell c d hf).coeFn_toLp] with x hx hy hz
  rw [hx]
  change cellToL2 c d f hf x=f x at hz
  rw [hz]
  change cellToL2 a b f hf (coordinateWrap J a (b-a) x)=f x
  change cellToL2 a b f hf (coordinateWrap J a (b-a) x)=f (coordinateWrap J a (b-a) x) at hy
  rw [hy,coordinateWrap_eq_add_shift,hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellIsometry_gradient_pullback
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    (periodicCellIsometry J a b c d hL hlen ha hb Ω u).val =
      periodicCellPullback J a b c d hL hlen ha hb u.val := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let B := periodicCellPullback (H := CellVectors m) J a b c d hL hlen ha hb
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    (continuous_subtype_val.comp T.continuous) (B.continuous.comp continuous_subtype_val)
    (funext fun φ ↦ by
      simp only [Function.comp_apply]
      change (periodicCellIsometry J a b c d hL hlen ha hb Ω
        (periodicTestEmbedding a b Ω _ φ)).val = _
      rw [periodicCellIsometry_test]
      exact (periodicCellPullback_continuous J a b c d hL hlen ha hb
        (cellGradient φ) (continuous_cellGradient (periodicTest_contDiff_one φ))
        (fun z x ↦ cellGradient_periodic (φ.property.2.2 _ ⟨z,rfl⟩) x)).symm)
  exact congrFun heq u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellIsometry_value_pullback
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hcd : c≤d)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (hface' : ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    periodicValue c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u) =
      periodicCellPullback J a b c d hL hlen ha hb (periodicValue a b Ω _ u) := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let B := periodicCellPullback (H := ℝ) J a b c d hL hlen ha hb
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    ((periodicValue c d Ω _).continuous.comp T.continuous)
    (B.continuous.comp (periodicValue a b Ω _).continuous)
    (funext fun φ ↦ by
      simp only [Function.comp_apply]
      change periodicValue c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω
        (periodicTestEmbedding a b Ω _ φ)) = _
      rw [periodicCellIsometry_test,periodicValue_test c d hcd Ω _ k hface',
        periodicValue_test a b hab Ω _ k hface]
      exact (periodicCellPullback_continuous J a b c d hL hlen ha hb φ.val
        (periodicTest_contDiff φ).continuous (fun z x ↦ φ.property.2.2 _ ⟨z,rfl⟩ x)).symm)
  exact congrFun heq u

end OAI.Analysis.PDE.Variational
end
end WrapFile1162

noncomputable section WrapFile1163
open Set
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinatePeriodShift_not_mem (J : Finset (Fin (m+1))) (L : CellCoordinates m)
    (z : J→ℤ) {i : Fin (m+1)} (hi : i∉J) : coordinatePeriodShift J L z i=0 := by
  change (if hi : i∈J then (z ⟨i,hi⟩:ℝ)*L i else 0)=0
  simp [hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_translate_in_cell (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (x : CellCoordinates m) (hx : x∈transverseBox J a b) :
    ∃ z : J→ℤ, x+coordinatePeriodShift J (b-a) z ∈ Icc a b := by
  let z : J→ℤ := fun i ↦
    (unique_integer_shift (a i) (x i) (b i-a i) (sub_pos.mpr (hL i i.property))).choose
  have hz (i : J) : a i ≤ (z i:ℝ)*(b i-a i)+x i ∧
      (z i:ℝ)*(b i-a i)+x i<a i+(b i-a i) :=
    (unique_integer_shift (a i) (x i) (b i-a i) (sub_pos.mpr (hL i i.property))).choose_spec.1
  refine ⟨z, ?_, ?_⟩ <;> intro i <;> by_cases hi : i∈J
  · simpa only [Pi.add_apply, coordinatePeriodShift_apply J (b-a) z ⟨i,hi⟩,
      Pi.sub_apply, add_comm] using (hz ⟨i,hi⟩).1
  · simpa only [Pi.add_apply, coordinatePeriodShift_not_mem J (b-a) z hi, add_zero] using (hx i hi).1
  · have h := (hz ⟨i,hi⟩).2.le
    simpa only [Pi.add_apply, coordinatePeriodShift_apply J (b-a) z ⟨i,hi⟩,
      Pi.sub_apply, add_sub_cancel, add_comm] using h
  · simpa only [Pi.add_apply, coordinatePeriodShift_not_mem J (b-a) z hi, add_zero] using (hx i hi).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_translate_mem_iff (J : Finset (Fin (m+1))) (L : CellCoordinates m)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J L z ∈ Ω → x∈Ω)
    (z : J→ℤ) (x : CellCoordinates m) :
    x+coordinatePeriodShift J L z ∈ Ω ↔ x∈Ω := by
  refine ⟨hΩ z x, ?_⟩
  intro hx
  apply hΩ (-z) (x+coordinatePeriodShift J L z)
  simpa only [map_neg, add_neg_cancel_right] using hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem face_condition_shifted_cell (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hL : ∀ i∈J, a i<b i)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z ∈ Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω) :
    ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω := by
  intro y hy hyo
  let x : CellCoordinates m := k.insertNth (d k) y
  have hx : x∈transverseBox J a b := by
    intro i hi
    by_cases hik : i=k
    · subst i
      simp only [x, Fin.insertNth_apply_same, hb k hk]
      exact ⟨hab k,le_rfl⟩
    · obtain ⟨j,rfl⟩ := i.exists_succAbove_eq hik
      simpa only [x, Fin.insertNth_apply_succAbove, Function.comp_apply, ha _ hi, hb _ hi] using
        And.intro (hy.1 j) (hy.2 j)
  obtain ⟨z,hz⟩ := exists_translate_in_cell J a b hL x hx
  let w := x+coordinatePeriodShift J (b-a) z
  have hwk : w k=b k := by
    simp [w,x,coordinatePeriodShift_not_mem J (b-a) z hk,hb k hk]
  have hy' : (fun i ↦ w (k.succAbove i)) ∈ Icc (a∘k.succAbove) (b∘k.succAbove) :=
    ⟨fun i ↦ hz.1 _,fun i ↦ hz.2 _⟩
  have hw : w∈Ω := (coordinate_translate_mem_iff J (b-a) Ω hΩ z x).mpr hyo
  apply hface _ hy'
  convert hw using 1
  ext i
  by_cases hi : i=k
  · subst i
    simpa using hwk.symm
  · obtain ⟨j,rfl⟩ := i.exists_succAbove_eq hi
    simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_centered_periodic_cell (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hab : a≤b) (hL : ∀ i∈J, a i<b i) (x : CellCoordinates m)
    (hx : ∀ i, i∉J → a i<x i ∧ x i<b i) :
    ∃ c d : CellCoordinates m, c≤d ∧ d-c=b-a ∧
      (∀ i, i∉J → c i=a i) ∧ (∀ i, i∉J → d i=b i) ∧ x∈cellInterior c d := by
  let c : CellCoordinates m := fun i ↦ if i∈J then x i-(b i-a i)/2 else a i
  let d : CellCoordinates m := fun i ↦ if i∈J then x i+(b i-a i)/2 else b i
  refine ⟨c,d,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i∈J
    · simp only [c,d,ite_eq_left hi]
      have := hL i hi
      linarith
    · simpa only [c,d,ite_eq_right hi] using hab i
  · ext i
    by_cases hi : i∈J <;> simp [c,d,hi]
  · intro i hi; simp only [c,ite_eq_right hi]
  · intro i hi; simp only [d,ite_eq_right hi]
  · intro i
    by_cases hi : i∈J
    · simp only [c,d,ite_eq_left hi]
      have := hL i hi
      constructor <;> linarith
    · simpa only [c,d,ite_eq_right hi] using hx i hi

end OAI.Analysis.PDE.Variational
end
end WrapFile1163

noncomputable section WrapFile1164
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transverseInterior (J : Finset (Fin (m+1))) (a b : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i, i∉J → a i<x i ∧ x i<b i}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_periodicRepresentative_cell {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (periodicRepresentative J a b f) 2 (volume.restrict (Icc c d)) :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locallyIntegrableOn_periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (f : Lp H 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn (periodicRepresentative J a b f) (transverseInterior J a b) volume := by
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  let : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    ⟨by simpa using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Icc c d) < ⊤)⟩
  refine ⟨Icc c d, ?_, ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset ((isOpen_cellInterior c d).mem_nhds hxc)
      (cellInterior_subset_Icc c d))
  · exact (memLp_periodicRepresentative_cell J a b c d hL hlen ha hb f).integrable (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_periodicFlux_cell
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M : ℝ} (hAM : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤M)
    (g : Lp (CellVectors m) 2 (volume.restrict (Icc a b))) :
    MemLp (fun x ↦ A x (periodicRepresentative J a b g x)) 2 (volume.restrict (Icc c d)) := by
  apply MemLp.ae_eq ?_ (OAI.Analysis.PDE.Dirichlet.coefficient_memLp A hA hAM
    (periodicCellPullback J a b c d hL hlen ha hb g))
  filter_upwards [periodicCellPullback_ae J a b c d hL hlen ha hb g] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locallyIntegrableOn_periodicFlux
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M : ℝ} (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M)
    (g : Lp (CellVectors m) 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn (fun x ↦ A x (periodicRepresentative J a b g x))
      (transverseInterior J a b) volume := by
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  let : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    ⟨by simpa using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Icc c d) < ⊤)⟩
  refine ⟨Icc c d, ?_, ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset ((isOpen_cellInterior c d).mem_nhds hxc)
      (cellInterior_subset_Icc c d))
  · exact (memLp_periodicFlux_cell J a b c d hL hlen ha hb A hA.restrict
      (ae_restrict_of_ae hAM) g).integrable (by norm_num)

end OAI.Analysis.PDE.Variational
end
end WrapFile1164

noncomputable section WrapFile0463
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_insertNth_fixed {m : ℕ} (i : Fin (m + 1)) (t : ℝ) :
    Continuous (fun y : Fin m → ℝ => (i.insertNth t y : Fin (m + 1) → ℝ)) := by
  apply continuous_pi
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => t))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simpa using (continuous_apply k : Continuous (fun x : Fin m → ℝ => x k))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boxBoundaryNorm {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
  ∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ‖F i (i.insertNth (b i) y)‖) +
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ‖F i (i.insertNth (a i) y)‖)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_integral_mul_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f φ : E → ℝ} (hf : Integrable f μ) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x, φ x * f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  apply norm_integral_le_of_norm_le hf.norm
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg (f x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem box_boundary_product_norm_le {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (hF : ∀ i, Continuous (F i)) {φ : (Fin (m + 1) → ℝ) → ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y)) -
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y))‖ ≤ boxBoundaryNorm a b F := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sub_le _ _).trans
  exact add_le_add
    (norm_integral_mul_le ((hF i).comp (continuous_insertNth_fixed i (b i))).integrableOn_Icc
      (fun y => hφ _))
    (norm_integral_mul_le ((hF i).comp (continuous_insertNth_fixed i (a i))).integrableOn_Icc
      (fun y => hφ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_normal_derivative_box_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφnorm : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x‖ ≤
      boxBoundaryNorm a b F + ∫ x in Icc a b, ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ := by
  have hdiv : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hnormal : Continuous (fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_directional hφ (Pi.single i 1)).mul (hF i).continuous)
  have hleft : Continuous (fun x => φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    hφ.continuous.mul hdiv
  have hp (i : Fin (m + 1)) : ContDiff ℝ 1 (fun x => φ x * F i x) := hφ.mul (hF i)
  have hdp : Continuous (fun x => ∑ i,
      fderiv ℝ (fun y => φ y * F i y) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hp i) (Pi.single i 1))
  have he := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => φ x * F i x) (fun i => fderiv ℝ (fun x => φ x * F i x))
    ∅ Set.countable_empty (fun i => (hp i).continuous.continuousOn)
    (fun x _ i => ((hp i).differentiable (by norm_num) x).hasFDerivAt)
    hdp.integrableOn_Icc
  simp_rw [product_divergence (fun i => Pi.single i 1) F hF hφ] at he
  rw [integral_add hleft.integrableOn_Icc hnormal.integrableOn_Icc] at he
  have hbnd := box_boundary_product_norm_le a b F (fun i => (hF i).continuous) hφnorm
  have hbulk := norm_integral_mul_le (μ := volume.restrict (Icc a b))
    hdiv.integrableOn_Icc hφnorm
  have hsum : (∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) =
      (∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y))) -
      ∫ x in Icc a b, φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1) := by linarith
  rw [hsum]
  exact (norm_sub_le _ _).trans (add_le_add hbnd hbulk)

end OAI.Analysis.PDE.Green
end
end WrapFile0463

noncomputable section WrapFile0464
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalCutoffWeight (r : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_nonneg (r : ℝ) (k : ℕ) : 0 ≤ normalCutoffWeight r k :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_normalCutoffWeight (k : ℕ) : Continuous (fun r => normalCutoffWeight r k) :=
  continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
    (by norm_num)).comp (continuous_const.mul continuous_id))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_mul (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r = -transitionSlope (-((k : ℝ) + 1) * r) := by
  unfold normalCutoffWeight transitionSlope
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transitionSlope_nonneg (t : ℝ) : 0 ≤ transitionSlope t := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg ht Real.smoothTransition.monotone.deriv_nonneg
  · rw [transitionSlope_zero_nonpos (le_of_not_ge ht)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_mul_norm (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * ‖r‖ = transitionSlope (-((k : ℝ) + 1) * r) := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ := by
      rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg r k)]
    _ = _ := by
      rw [normalCutoffWeight_mul, norm_neg, Real.norm_of_nonneg (transitionSlope_nonneg _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_square_bound {C : ℝ}
    (hC : ∀ t, ‖transitionSlope t‖ ≤ C) (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r ^ 2 ≤ C * ‖r‖ := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ * ‖r‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalCutoffWeight_nonneg r k)]
      rw [mul_assoc, ← pow_two, sq_abs]
    _ = ‖transitionSlope (-((k : ℝ) + 1) * r)‖ * ‖r‖ := by
      rw [normalCutoffWeight_mul, norm_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg r)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_integral_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hmin : ∀ x ∈ Icc a b, c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      (boxBoundaryNorm a b F + (∫ x in Icc a b,
        ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖) + C * ∫ x in Icc a b, ‖r x‖) / c := by
  let g := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_directional hr (Pi.single i 1)).mul (hF i).continuous)
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr.continuous
  have hwg : Continuous (fun x => normalCutoffWeight (r x) k * g x) := hw.mul hg
  have hwr : Continuous (fun x => normalCutoffWeight (r x) k * r x ^ 2) :=
    hw.mul (hr.continuous.pow 2)
  have hchi : ∀ x, ‖boundaryCutoff (r x) k‖ ≤ 1 := by
    intro x
    rw [boundaryCutoff, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hbnd := integral_normal_derivative_box_bound a b hab F hF
    (contDiff_boundaryCutoff hr k) hchi
  have hnormal (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
        -(normalCutoffWeight (r x) k * g x) := by
    simp_rw [fderiv_boundaryCutoff hr]
    unfold normalCutoffWeight g
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hnormal] at hbnd
  rw [integral_neg, norm_neg] at hbnd
  have hgb : (∫ x in Icc a b, normalCutoffWeight (r x) k * g x) ≤
      boxBoundaryNorm a b F + ∫ x in Icc a b,
        ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ :=
    (le_abs_self _).trans hbnd
  have hrb : (∫ x in Icc a b, normalCutoffWeight (r x) k * r x ^ 2) ≤
      C * ∫ x in Icc a b, ‖r x‖ := by
    rw [← integral_const_mul]
    apply integral_mono (hw.mul (hr.continuous.pow 2)).integrableOn_Icc
      (continuous_const.mul hr.continuous.norm).integrableOn_Icc
    exact fun x => normalCutoffWeight_square_bound hC (r x) k
  have hmain : (∫ x in Icc a b, c * normalCutoffWeight (r x) k) ≤
      ∫ x in Icc a b,
        normalCutoffWeight (r x) k * g x + normalCutoffWeight (r x) k * r x ^ 2 := by
    apply setIntegral_mono_on (continuous_const.mul hw).integrableOn_Icc
      ((hw.mul hg).add (hw.mul (hr.continuous.pow 2))).integrableOn_Icc measurableSet_Icc
    intro x hx
    have hh := mul_le_mul_of_nonneg_left (hmin x hx) (normalCutoffWeight_nonneg (r x) k)
    change c * normalCutoffWeight (r x) k ≤
      normalCutoffWeight (r x) k * g x + normalCutoffWeight (r x) k * r x ^ 2
    change normalCutoffWeight (r x) k * c ≤ normalCutoffWeight (r x) k * (g x + r x ^ 2) at hh
    nlinarith
  rw [integral_const_mul, integral_add hwg.integrableOn_Icc hwr.integrableOn_Icc] at hmain
  apply (le_div_iff₀ hc).2
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearForm_nonzero_coordinate {m : ℕ}
    (L : (Fin m → ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ i, L (Pi.single i 1) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply hL
  ext x
  change L x = 0
  have hx : x = ∑ i : Fin m, (x i) • (Pi.single i 1 : Fin m → ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx, map_sum]
  simp [hn]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearForm_sum_square_pos {m : ℕ}
    (L : (Fin m → ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    0 < ∑ i, (L (Pi.single i 1)) ^ 2 := by
  obtain ⟨i, hi⟩ := linearForm_nonzero_coordinate L hL
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (L (Pi.single j 1))) (Finset.mem_univ i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_normalCutoffWeight_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤ M := by
  let F := fun (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) =>
    fderiv ℝ r x (Pi.single i 1)
  have hF (i : Fin (m + 1)) : ContDiff ℝ 1 (F i) :=
    (hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hg : Continuous (fun x => (∑ i, F i x ^ 2) + r x ^ 2) :=
    (continuous_finsetSum _ (fun i _ => (hF i).continuous.pow 2)).add (hr.continuous.pow 2)
  have hpos : ∀ x ∈ Icc a b, 0 < (∑ i, F i x ^ 2) + r x ^ 2 := by
    intro x hx
    have hn : 0 ≤ ∑ i, F i x ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    by_cases hz : r x = 0
    · have hp := linearForm_sum_square_pos (fderiv ℝ r x) (hrne x hx hz)
      dsimp only [F] at *
      nlinarith [sq_nonneg (r x)]
    · nlinarith [sq_pos_of_ne_zero hz]
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_forall_le' hg.continuousOn hpos
  obtain ⟨C, _, hC⟩ := exists_transitionSlope_bound
  let M := (boxBoundaryNorm a b F + (∫ x in Icc a b,
      ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖) + C * ∫ x in Icc a b, ‖r x‖) / c
  refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
  apply le_trans (normalCutoffWeight_integral_bound a b hab F hF
    (hr.of_le (by norm_num)) hc hC (fun x hx => ?_) k) (le_max_left _ _)
  simpa only [F, pow_two] using hmin x hx

end OAI.Analysis.PDE.Green
end
end WrapFile0464

noncomputable section WrapFile0465
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boxVolume {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∫ _x in Icc a b, (1 : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boxBoundaryVolume {m : ℕ} (a b : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), (boxVolume (a ∘ i.succAbove) (b ∘ i.succAbove) +
    boxVolume (a ∘ i.succAbove) (b ∘ i.succAbove))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_le_boxVolume {m : ℕ} (a b : Fin m → ℝ)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) {L : ℝ}
    (hL : ∀ x ∈ Icc a b, ‖f x‖ ≤ L) :
    (∫ x in Icc a b, ‖f x‖) ≤ L * boxVolume a b := by
  unfold boxVolume
  rw [← integral_const_mul]
  apply setIntegral_mono_on hf.norm.integrableOn_Icc
    (continuous_const : Continuous (fun _ : Fin m → ℝ => L * 1)).integrableOn_Icc measurableSet_Icc
  intro x hx
  simpa only [mul_one] using hL x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boxBoundaryNorm_le_boxBoundaryVolume {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, Continuous (F i))
    {L : ℝ} (hL : ∀ i x, x ∈ Icc a b → ‖F i x‖ ≤ L) :
    boxBoundaryNorm a b F ≤ L * boxBoundaryVolume a b := by
  unfold boxBoundaryNorm boxBoundaryVolume
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_add]
  apply add_le_add
  · apply integral_norm_le_boxVolume _ _ ((hF i).comp (continuous_insertNth_fixed i (b i)))
    intro y hy
    apply hL
    exact Fin.insertNth_mem_Icc.2 ⟨⟨hab i, le_rfl⟩, hy⟩
  · apply integral_norm_le_boxVolume _ _ ((hF i).comp (continuous_insertNth_fixed i (a i)))
    intro y hy
    apply hL
    exact Fin.insertNth_mem_Icc.2 ⟨⟨le_rfl, hab i⟩, hy⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_integral_bound_explicit {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C L D R : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hmin : ∀ x ∈ Icc a b, c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (hL : ∀ i x, x ∈ Icc a b → ‖F i x‖ ≤ L)
    (hD : ∀ x ∈ Icc a b, ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ D)
    (hR : ∀ x ∈ Icc a b, ‖r x‖ ≤ R) (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      (L * boxBoundaryVolume a b + D * boxVolume a b + C * R * boxVolume a b) / c := by
  have hC0 : 0 ≤ C := (norm_nonneg (transitionSlope 0)).trans (hC 0)
  have hfield := boxBoundaryNorm_le_boxBoundaryVolume a b hab F
    (fun i => (hF i).continuous) hL
  have hdiv := integral_norm_le_boxVolume a b
    (continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))) hD
  have hdef := integral_norm_le_boxVolume a b hr.continuous hR
  apply (normalCutoffWeight_integral_bound a b hab F hF hr hc hC hmin k).trans
  apply div_le_div_of_nonneg_right _ hc.le
  nlinarith [mul_le_mul_of_nonneg_left hdef hC0]

end OAI.Analysis.PDE.Green
end
end WrapFile0465

noncomputable section WrapFile0466
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem implicit_boundary_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ} {B : ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ B + C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair,
      ImplicitFunctionData.prodFun_apply, hbase] using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : ‖q (R y)‖ ≤ B := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  have hqdiff : dist (q y) (q (R y)) ≤
      (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
    (hLV.dist_le_mul _ hy _ hRy).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  have htri : ‖q y‖ ≤ dist (q y) (q (R y)) + ‖q (R y)‖ := by
    simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (q y - q (R y)) (q (R y))
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_boundary_local_bound {r q : E → ℝ} {x : E} {B : ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ y, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B := by
    apply Filter.Eventually.of_forall
    intro y hy
    apply hz y
    change r y = r x at hy
    exact hy.trans hrx
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_boundary_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero

omit [NormedSpace ℝ E] [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_boundary_local_bound {K : Set E} (hK : IsCompact K) {q r : E → ℝ} {B : ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ B + C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ B + C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property)
      (fun z _ => hC z z.property) hx
  exact hxy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_boundary_compact_bound {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    (hz : ∀ y, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ B + C * ‖r y‖ := by
  apply compact_boundary_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · exact regular_boundary_local_bound hr hq (hrne x hx hrx) hrx hz
  · obtain ⟨C, hC, hc⟩ := nonzero_local_bound hr.continuous hq.continuous hrx
    refine ⟨C, hC, hc.mono (fun y hy => ?_)⟩
    linarith

end OAI.Analysis.PDE.Green
end
end WrapFile0466

noncomputable section WrapFile0467
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def CompatibleBoxFaces {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (r : (Fin (m + 1) → ℝ) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
    (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
    (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_divergence_formula {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, boundaryCutoff (r x) k * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      ∫ x in Icc a b, normalCutoffWeight (r x) k *
        ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x := by
  have hg := integral_product_divergence_box a b hab F hF (contDiff_boundaryCutoff hr k) (by
    intro i y hy
    rcases hface i y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
      simp
    · rw [h1, h2]
      simp)
  have hflux (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
        -(normalCutoffWeight (r x) k * ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) := by
    simp_rw [fderiv_boundaryCutoff hr]
    unfold normalCutoffWeight
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hflux, integral_neg, neg_neg] using hg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_flux_bound {m : ℕ} (a b : Fin (m + 1) → ℝ)
    {r q : (Fin (m + 1) → ℝ) → ℝ} (hr : Continuous r)
    {ε C M : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ x ∈ Icc a b, ‖q x‖ ≤ ε + C * ‖r x‖)
    (hM : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤ M) (k : ℕ) :
    ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ε * M + ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C := by
  have hw : Continuous (fun x => ε * normalCutoffWeight (r x) k) :=
    continuous_const.mul ((continuous_normalCutoffWeight k).comp hr)
  have hs : Continuous (fun x => transitionSlope (-((k : ℝ) + 1) * r x) * C) :=
    (continuous_transitionSlope.comp (continuous_const.mul hr)).mul continuous_const
  have hbound : ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ∫ x in Icc a b, ε * normalCutoffWeight (r x) k +
        transitionSlope (-((k : ℝ) + 1) * r x) * C := by
    apply norm_integral_le_of_norm_le (hw.add hs).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg (r x) k)]
    calc
      _ ≤ normalCutoffWeight (r x) k * (ε + C * ‖r x‖) :=
        mul_le_mul_of_nonneg_left (hq x hx) (normalCutoffWeight_nonneg (r x) k)
      _ = _ := by
        dsimp only [Pi.add_apply]
        rw [← normalCutoffWeight_mul_norm]
        ring
  rw [integral_add hw.integrableOn_Icc hs.integrableOn_Icc, integral_const_mul] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (hM k) hε) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_small_normal_divergence_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ),
      (∀ i, ContDiff ℝ 1 (F i)) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x, r x = 0 → ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤ ε) →
      CompatibleBoxFaces a b r F →
      ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * M := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_normalCutoffWeight_bound a b hab hr hrne
  refine ⟨M, hM0, ?_⟩
  intro F hF ε hε hnormal hface
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  obtain ⟨C, _, hC⟩ := regular_boundary_compact_bound isCompact_Icc hε
    (hr.of_le (by norm_num)) hq hrne hnormal
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hnorm : Tendsto (fun k : ℕ => ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖)
      atTop (𝓝 ‖∫ x in (Icc a b) ∩ {x | r x < 0}, divF x‖) := by
    simpa only [divF, cutoff_divergence_formula a b hab F hF
      (hr.of_le (by norm_num)) hface] using ht.norm
  have hres := integral_transitionSlope_tendsto_zero (μ := volume) (S := Icc a b)
    hr.continuous (continuous_const : Continuous (fun _ : Fin (m + 1) → ℝ => C)).integrableOn_Icc
  have hright : Tendsto (fun k : ℕ => ε * M +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * M)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  exact le_of_tendsto_of_tendsto' hnorm hright
    (fun k => normalCutoffWeight_flux_bound a b hr.continuous hε hC hM k)

end OAI.Analysis.PDE.Green
end
end WrapFile0467

noncomputable section WrapFile0886
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondJetToRealMatrixLinear {m s : ℕ} :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →ₗ[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toFun D := fun i j ↦ D (coordinateVector i) (coordinateVector j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondJetToRealMatrixCLM {m s : ℕ} :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toLinearMap := secondJetToRealMatrixLinear
  cont := by
    change Continuous (fun D : CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ ↦
      fun i j ↦ D (coordinateVector i) (coordinateVector j))
    fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondJetToQuaternionCLM {m s : ℕ} (e : Fin s → Q) :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m) (Fin m) Q :=
  (hessianMatrixCLM e).comp secondJetToRealMatrixCLM

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionHessianField {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q) :
    OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap K (Matrix (Fin m) (Fin m) Q) α :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (secondJetToQuaternionCLM e)).comp OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessianField_eq {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f) ⟨x, hΩK hx⟩ =
      quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f ⟨x, hΩK hx⟩
    (coordinateVector i) (coordinateVector j)) = _
  rw [← (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ f hx).2]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0886
