import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part043
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045

noncomputable section WrapFile1195
open Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_compact_test (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ ψ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * ψ.val x)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω ∩ cellInterior a b) :
    (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
      ∫ x in Icc a b, f x * φ x := by
  have hsΩ : tsupport φ ⊆ Ω := fun x hx ↦ (hs hx).1
  have hsc : tsupport φ ⊆ cellInterior a b := fun x hx ↦ (hs hx).2
  let ψ := periodizedTest J a b hL Ω hΩ φ hφ hc hsΩ
  calc
    _ = ∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x)) := by
      apply integral_congr_ae
      filter_upwards [ae_cellInterior a b] with x hx
      rw [show cellGradient ψ x = cellGradient φ x from
        periodizedTest_gradient_eq J a b hL Ω hΩ φ hφ hc hsΩ hsc hx]
    _ = _ := hu ψ
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      change f x * ψ.val x = f x * φ x
      rw [show ψ.val x = φ x from periodizedTest_eq J a b hL Ω hΩ φ hφ hc hsΩ hsc hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) : CellCoordinates m → CellVectors m :=
  cellZeroExtension a b (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) : MemLp (coefficientCellFlux a b Ω P A hA hM hAM u) 2 volume :=
  memLp_cellZeroExtension a b _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientCellFlux_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) :
    coefficientCellFlux a b Ω P A hA hM hAM u =ᵐ[volume]
      (fun x ↦ A x (cellZeroExtension a b u.val x)) := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp
    (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM_ae A hA hM hAM u.val)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa only [coefficientCellFlux, cellZeroExtension, indicator_of_mem hxc] using hx hxc
  · simp [coefficientCellFlux, cellZeroExtension, hxc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) (w : CellCoordinates m → CellVectors m) :
    (∫ x, inner ℝ (coefficientCellFlux a b Ω P A hA hM hAM u x) (w x)) =
      ∫ x in Icc a b, inner ℝ (A x (u.val x)) (w x) := by
  have hpoint : (fun x ↦ inner ℝ (coefficientCellFlux a b Ω P A hA hM hAM u x) (w x)) =
      (Icc a b).indicator
        (fun x ↦ inner ℝ (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val x) (w x)) := by
    funext x
    by_cases hx : x∈Icc a b <;> simp [coefficientCellFlux, cellZeroExtension, hx]
  rw [hpoint, integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [OAI.Analysis.PDE.Dirichlet.coefficientLpCLM_ae A hA hM hAM u.val] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientCellFlux_localEquation (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ ψ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * ψ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω ∩ cellInterior a b)
      (coefficientCellFlux a b Ω (coordinatePeriodSet J (b-a)) A hA hM hAM u)
      (cellZeroExtension a b f) := by
  intro φ hφ hc hs
  rw [integral_coefficientCellFlux]
  calc
    _ = ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
      congr 1
      funext x
      exact real_inner_comm _ _
    _ = ∫ x in Icc a b, f x * φ x :=
      periodic_weak_solution_compact_test J a b hL Ω hΩ A f u hu φ hφ hc hs
    _ = _ := by
      simpa only [mul_comm] using (integral_mul_cellZeroExtension a b f φ).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_local_weak_solution (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hab : a≤b) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hlam : 0<lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)),
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω ∩ cellInterior a b)
        (coefficientCellFlux a b Ω (coordinatePeriodSet J (b-a)) A hA hM hAM u)
        (cellZeroExtension a b f) ∧
      lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  obtain ⟨u, hu, hb⟩ := exists_periodic_weak_solution a b hab Ω
    (coordinatePeriodSet J (b-a)) k hface A hA hM hAM hlam hell f
  exact ⟨u, coefficientCellFlux_localEquation J a b hL Ω hΩ A hA hM hAM f u hu, hb⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1195

noncomputable section WrapFile1225
open Set MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem testGradientMap_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (φ : PeriodicTests Ω P) :
    (fun x ↦ testGradientMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)] cellGradient φ :=
  (memLp_continuous_cell a b (continuous_cellGradient (periodicTest_contDiff_one φ))).coeFn_toLp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def testCoefficientPairing (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ : PeriodicTests Ω P) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM (testGradientMap a b Ω P φ)).comp
    (testGradientMap a b Ω P).range.topologicalClosure.subtypeL

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem testCoefficientPairing_eq (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ : PeriodicTests Ω P) (u : PeriodicH10 a b Ω P) :
    testCoefficientPairing a b Ω P A hA hM hAM φ u =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
  calc
    _ = OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM (testGradientMap a b Ω P φ) u.val := rfl
    _ = ∫ x in Icc a b, inner ℝ (testGradientMap a b Ω P φ x) (A x (u.val x)) :=
      OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral A hA hM hAM _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [testGradientMap_ae a b Ω P φ] with x hx
      rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem testCoefficientPairing_test (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ ψ : PeriodicTests Ω P) :
    testCoefficientPairing a b Ω P A hA hM hAM φ (periodicTestEmbedding a b Ω P ψ) =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (cellGradient ψ x)) := by
  rw [testCoefficientPairing_eq]
  apply integral_congr_ae
  filter_upwards [testGradientMap_ae a b Ω P ψ] with x hx
  change inner ℝ (cellGradient φ x) (A x (testGradientMap a b Ω P ψ x)) = _
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellIsometry_pairing
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    (∫ x in Icc c d, inner ℝ (cellGradient φ x)
      (A x ((periodicCellIsometry J a b c d hL hlen ha hb Ω u).val x))) =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let F := testCoefficientPairing c d Ω _ A hAc hN hAN φ
  let G := testCoefficientPairing a b Ω _ A hAa hM hAM φ
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    (F.continuous.comp T.continuous) G.continuous (funext fun ψ ↦ by
      simp only [Function.comp_apply]
      change testCoefficientPairing c d Ω _ A hAc hN hAN φ
        (periodicCellIsometry J a b c d hL hlen ha hb Ω (periodicTestEmbedding a b Ω _ ψ)) =
        testCoefficientPairing a b Ω _ A hAa hM hAM φ (periodicTestEmbedding a b Ω _ ψ)
      rw [periodicCellIsometry_test, testCoefficientPairing_test, testCoefficientPairing_test]
      apply (periodic_cell_integral_eq J a b c d hL hlen ha hb _ _).symm
      intro z x
      rw [hAp, cellGradient_periodic (φ.property.2.2 _ ⟨z,rfl⟩),
        cellGradient_periodic (ψ.property.2.2 _ ⟨z,rfl⟩)])
  have hu := congrFun heq u
  change testCoefficientPairing c d Ω _ A hAc hN hAN φ (T u) =
    testCoefficientPairing a b Ω _ A hAa hM hAM φ u at hu
  simpa only [testCoefficientPairing_eq] using hu

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellIsometry_weak_test
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : CellCoordinates m→ℝ) (hfp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x)
    (φ : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    (∫ x in Icc c d, inner ℝ (cellGradient φ x)
      (A x ((periodicCellIsometry J a b c d hL hlen ha hb Ω u).val x))) =
      ∫ x in Icc c d, f x*φ.val x := by
  rw [periodicCellIsometry_pairing J a b c d hL hlen ha hb Ω A hAa hAc hM hN hAM hAN hAp,
    hu φ]
  apply periodic_cell_integral_eq J a b c d hL hlen ha hb
  intro z x
  rw [hfp, φ.property.2.2 _ ⟨z,rfl⟩]

end OAI.Analysis.PDE.Variational
end
end WrapFile1225

noncomputable section WrapFile1197
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicH1Pair (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] OAI.Analysis.PDE.Weak.H1Pair m :=
  ((cellZeroExtensionL2 a b).comp (periodicValue a b Ω P)).prod
    ((cellZeroExtensionL2 a b).comp (testGradientMap a b Ω P).range.topologicalClosure.subtypeL)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicH1Pair_value_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω P) :
    (periodicH1Pair a b Ω P u).1 =ᵐ[volume] cellZeroExtension a b (periodicValue a b Ω P u) :=
  cellZeroExtensionL2_ae a b _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicH1Pair_gradient_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω P) :
    (periodicH1Pair a b Ω P u).2 =ᵐ[volume] cellZeroExtension a b u.val :=
  cellZeroExtensionL2_ae a b _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellZeroExtension_cellToL2 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    cellZeroExtensionL2 a b (cellToL2 a b f hf) =ᵐ[volume] (Icc a b).indicator f := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (memLp_continuous_cell a b hf).coeFn_toLp
  filter_upwards [cellZeroExtensionL2_ae a b (cellToL2 a b f hf), h] with x hx hy
  rw [hx]
  by_cases hxc : x∈Icc a b
  · simpa only [cellZeroExtension, indicator_of_mem hxc, cellToL2] using hy hxc
  · simp [cellZeroExtension, hxc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicH1Pair_test_value_ae (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicTests Ω P) :
    (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)).1 =ᵐ[volume]
      (Icc a b).indicator u.val := by
  change cellZeroExtensionL2 a b (periodicValue a b Ω P (periodicTestEmbedding a b Ω P u)) =ᵐ[volume] _
  rw [periodicValue_test a b hab Ω P k hface]
  exact cellZeroExtension_cellToL2 a b u.val (periodicTest_contDiff u).continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicH1Pair_test_gradient_ae (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m)) (u : PeriodicTests Ω P) :
    (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)).2 =ᵐ[volume]
      (Icc a b).indicator (cellGradient u.val) :=
  cellZeroExtension_cellToL2 a b _ (continuous_cellGradient (periodicTest_contDiff_one u))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_zero_off_tsupport {η : CellCoordinates m → ℝ} {x : CellCoordinates m}
    (hx : x∉tsupport η) : cellGradient η x = 0 := by
  ext i
  simp [cellGradient_apply, fderiv_of_notMem_tsupport ℝ hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_periodicH1Pair_test (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η ⊆ Icc a b)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (u : PeriodicTests Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)) =
      OAI.Analysis.PDE.Weak.smoothH1Pair (fun x ↦ η x * u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_value_ae η (hη.of_le (by simp)) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)),
      periodicH1Pair_test_value_ae a b hab Ω P k hface u,
      OAI.Analysis.PDE.Weak.smoothH1Pair_value_ae (fun x ↦ η x*u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right]
      with x hx hy hz
    rw [hx, hy, hz]
    by_cases hxc : x∈Icc a b
    · simp [hxc]
    · have he : η x=0 := by
        by_contra hne
        exact hxc (hcell (subset_tsupport _ hne))
      simp [hxc, he]
  · apply Lp.ext
    filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_gradient_ae η (hη.of_le (by simp)) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)),
      periodicH1Pair_test_value_ae a b hab Ω P k hface u,
      periodicH1Pair_test_gradient_ae a b Ω P u,
      OAI.Analysis.PDE.Weak.smoothH1Pair_gradient_ae (fun x ↦ η x*u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right]
      with x hx hy hz hw
    rw [hx, hy, hz, hw,
      OAI.Analysis.PDE.Weak.cellGradient_mul (hη.differentiable (by simp)) ((periodicTest_contDiff u).differentiable (by simp))]
    by_cases hxc : x∈Icc a b
    · simp [hxc]
    · have hout : x∉tsupport η := fun h ↦ hxc (hcell h)
      have he : η x=0 := by
        by_contra hne
        exact hout (subset_tsupport _ hne)
      simp [hxc, he, cellGradient_zero_off_tsupport hout]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_periodicH1Pair_mem_H1Zero (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η ⊆ Icc a b)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    {Ω' : Set (CellCoordinates m)} (hΩ' : tsupport η ⊆ Ω') (u : PeriodicH10 a b Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK (periodicH1Pair a b Ω P u) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω' := by
  have hclosed : IsClosed {v : PeriodicH10 a b Ω P |
      OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK (periodicH1Pair a b Ω P v) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω'} :=
    isClosed_closure.preimage ((OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK).continuous.comp
      (periodicH1Pair a b Ω P).continuous)
  apply closure_minimal (s := Set.range (periodicTestEmbedding a b Ω P)) ?_ hclosed
    (denseRange_periodicTestEmbedding a b Ω P u)
  rintro v ⟨t, rfl⟩
  change OAI.Analysis.PDE.Weak.cutoffH1Pair η _ hM hK (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P t)) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω'
  rw [cutoff_periodicH1Pair_test a b hab Ω P k hface η hη hc hcell hM hK t]
  apply OAI.Analysis.PDE.Weak.smoothH1Pair_mem_H1Zero
  exact fun x hx ↦ hΩ' (tsupport_mul_subset_left hx)

end OAI.Analysis.PDE.Variational
end
end WrapFile1197

noncomputable section WrapFile1198
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakEquation_congr_on {Ω Ω' : Set (CellCoordinates m)}
    {H H' : CellCoordinates m → CellVectors m} {f f' : CellCoordinates m → ℝ}
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f) (hsub : Ω'⊆Ω)
    (hH : ∀ᵐ x ∂volume, x∈Ω' → H' x=H x)
    (hf : ∀ᵐ x ∂volume, x∈Ω' → f' x=f x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω' H' f' := by
  intro φ hφ hc hs
  calc
    _ = ∫ x, inner ℝ (H x) (cellGradient φ x) := by
      apply integral_congr_ae
      filter_upwards [hH] with x hx
      by_cases hxo : x∈Ω'
      · rw [hx hxo]
      · have ht : x∉tsupport φ := fun ht ↦ hxo (hs ht)
        rw [cellGradient_zero_off_tsupport ht]
        simp
    _ = ∫ x, f x * φ x := hweak φ hφ hc (hs.trans hsub)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      by_cases hxo : x∈Ω'
      · rw [hx hxo]
      · have hzero : φ x=0 := by
          by_contra hne
          exact hxo (hs (subset_tsupport _ hne))
        simp only [hzero, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_eq_zero_of_eq_one {Ω : Set (CellCoordinates m)} (hΩ : IsOpen Ω)
    {η : CellCoordinates m → ℝ} (hη : ∀ x∈Ω, η x=1)
    {x : CellCoordinates m} (hx : x∈Ω) : cellGradient η x=0 := by
  have heq : η =ᶠ[𝓝 x] (fun _ ↦ (1:ℝ)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hη y hy
  ext i
  simp only [cellGradient_apply, heq.fderiv_eq, WithLp.ofLp_zero, Pi.zero_apply]
  exact congrArg (fun L : CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1))
    (hasFDerivAt_const (c := (1:ℝ)) x).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffH1Pair_eq_on (Ω : Set (CellCoordinates m)) (hΩ : IsOpen Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (hone : ∀ x∈Ω, η x=1) (p : OAI.Analysis.PDE.Weak.H1Pair m) :
    ∀ᵐ x ∂volume, x∈Ω →
      (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).1 x=p.1 x ∧
      (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).2 x=p.2 x := by
  filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_value_ae η hη hM hK p,
    OAI.Analysis.PDE.Weak.cutoffH1Pair_gradient_ae η hη hM hK p] with x hv hg
  intro hx
  rw [hv, hg, hone x hx, cellGradient_eq_zero_of_eq_one hΩ hone hx]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakEquation_cutoff {Ω Ω' : Set (CellCoordinates m)} (hΩ' : IsOpen Ω')
    (hsub : Ω'⊆Ω) (p : OAI.Analysis.PDE.Weak.H1Pair m)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : CellCoordinates m → ℝ)
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (hone : ∀ x∈Ω', η x=1) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω'
      (fun x ↦ A x ((OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).2 x)) f := by
  apply weakEquation_congr_on hweak hsub
  · filter_upwards [cutoffH1Pair_eq_on Ω' hΩ' η hη hM hK hone p] with x hx
    intro hxo
    rw [(hx hxo).2]
  · exact Filter.Eventually.of_forall fun _ _ ↦ rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicH1Pair_equation {a b : CellCoordinates m} {Ω P : Set (CellCoordinates m)}
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) (f : CellCoordinates m → ℝ)
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior a b)
      (coefficientCellFlux a b Ω P A hA hM hAM u) f) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior a b)
      (fun x ↦ A x ((periodicH1Pair a b Ω P u).2 x)) f := by
  apply weakEquation_congr_on hweak Subset.rfl
  · filter_upwards [periodicH1Pair_gradient_ae a b Ω P u,
      coefficientCellFlux_ae a b Ω P A hA hM hAM u] with x hx hy
    intro _
    rw [hx, hy]
  · exact Filter.Eventually.of_forall fun _ _ ↦ rfl

end OAI.Analysis.PDE.Variational
end
end WrapFile1198

noncomputable section WrapFile1224
open Set Filter MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_test_pairing {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} (hH : LocallyIntegrableOn H Ω volume)
    (φ : CellCoordinates m→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x ↦ inner ℝ (H x) (cellGradient φ x)) volume := by
  have hi := hH.integrableOn_compact_subset hs hc
  have hg : Continuous (cellGradient φ) := continuous_cellGradient (hφ.of_le (by simp))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hon : IntegrableOn (fun x ↦ inner ℝ (H x) (cellGradient φ x)) (tsupport φ) := by
    have hgm : AEStronglyMeasurable (cellGradient φ) (volume.restrict (tsupport φ)) :=
      hg.aestronglyMeasurable
    have him : AEStronglyMeasurable (fun x ↦ inner ℝ (H x) (cellGradient φ x))
        (volume.restrict (tsupport φ)) :=
      AEStronglyMeasurable.inner (𝕜 := ℝ) hi.aestronglyMeasurable hgm
    apply (hi.norm.mul_const C).mono' him
    filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  by_contra hnot
  exact hx (by simp [cellGradient_zero_off_tsupport hnot])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_test_load {Ω : Set (CellCoordinates m)}
    {f : CellCoordinates m→ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (φ : CellCoordinates m→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x ↦ f x*φ x) volume := by
  have hi := hf.integrableOn_compact_subset hs hc
  have hon := hi.mul_continuousOn hφ.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  exact subset_tsupport φ ((mul_ne_zero_iff.mp hx).2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_sum {ι : Type*} [Fintype ι]
    (ψ : ι→CellCoordinates m→ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i)) (x : CellCoordinates m) :
    cellGradient (fun y ↦ ∑ i, ψ i y) x = ∑ i, cellGradient (ψ i) x := by
  ext j
  simp only [cellGradient_apply, fderiv_fun_sum (fun i _ ↦ hψ i x)]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakEquation_of_open_cover {ι : Type*} {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} {f : CellCoordinates m→ℝ}
    (hH : LocallyIntegrableOn H Ω volume) (hf : LocallyIntegrableOn f Ω volume)
    (U : ι→Set (CellCoordinates m)) (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, U i⊆Ω) (hcover : Ω⊆⋃ i,U i)
    (hweak : ∀ i, OAI.Analysis.PDE.Weak.WeakDivergenceEquation (U i) H f) : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f := by
  classical
  intro φ hφ hc hs
  obtain ⟨s,ψ,hψ,heq⟩ := smooth_test_decomposition U hU φ hφ hc (hs.trans hcover)
  have hgrad (x : CellCoordinates m) : cellGradient φ x=∑ i, cellGradient (ψ i) x := by
    rw [heq]
    exact cellGradient_sum ψ (fun i ↦ (hψ i).1.differentiable (by simp)) x
  have hi (i : s) : Integrable (fun x ↦ inner ℝ (H x) (cellGradient (ψ i) x)) volume :=
    integrable_test_pairing hH _ (hψ i).1 (hψ i).2.1 ((hψ i).2.2.trans (hsub i))
  have hj (i : s) : Integrable (fun x ↦ f x*ψ i x) volume :=
    integrable_test_load hf _ (hψ i).1.continuous (hψ i).2.1 ((hψ i).2.2.trans (hsub i))
  calc
    _ = ∫ x, ∑ i:s, inner ℝ (H x) (cellGradient (ψ i) x) := by
      congr 1
      funext x
      rw [hgrad]
      exact inner_sum Finset.univ (fun i:s ↦ cellGradient (ψ i) x) (H x)
    _ = ∑ i:s, ∫ x, inner ℝ (H x) (cellGradient (ψ i) x) :=
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hi i)
    _ = ∑ i:s, ∫ x, f x*ψ i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact hweak i _ (hψ i).1 (hψ i).2.1 (hψ i).2.2
    _ = ∫ x, ∑ i:s, f x*ψ i x := (MeasureTheory.integral_finsetSum _ (fun i _ ↦ hj i)).symm
    _ = _ := by
      congr 1
      funext x
      rw [← Finset.mul_sum,← congrFun heq x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakEquation_of_local {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} {f : CellCoordinates m→ℝ}
    (hH : LocallyIntegrableOn H Ω volume) (hf : LocallyIntegrableOn f Ω volume)
    (hloc : ∀ x∈Ω, ∃ U, IsOpen U ∧ x∈U ∧ U⊆Ω ∧ OAI.Analysis.PDE.Weak.WeakDivergenceEquation U H f) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f := by
  choose U hU hmem hsub hweak using fun x:Ω ↦ hloc x x.property
  apply weakEquation_of_open_cover hH hf U hU hsub _ hweak
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1224

noncomputable section WrapFile1226
open Set Filter MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_equation_on_cell
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : CellCoordinates m→ℝ) (hf : MemLp f 2 (volume.restrict (Icc c d)))
    (hfp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior c d)
      (fun x ↦ A x (periodicRepresentative J a b u.val x)) f := by
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  have hv : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc c d, inner ℝ (cellGradient φ x) (A x (v.val x))) =
        ∫ x in Icc c d, hf.toLp f x*φ.val x := by
    intro φ
    rw [periodicCellIsometry_weak_test J a b c d hL hlen ha hb Ω A hAa hAc hM hN
      hAM hAN hAp f hfp u hu]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hLc : ∀ i∈J, c i<d i := by
    intro i hi
    have heq := congrFun hlen i
    simp only [Pi.sub_apply] at heq
    linarith [hL i hi]
  have hΩc : ∀ z x, x+coordinatePeriodShift J (d-c) z∈Ω → x∈Ω := by
    simpa only [hlen] using hΩ
  have hloc : ∀ (w : PeriodicH10 c d Ω (coordinatePeriodSet J (b-a))),
      (∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
        (∫ x in Icc c d, inner ℝ (cellGradient φ x) (A x (w.val x))) =
          ∫ x in Icc c d, hf.toLp f x * φ.val x) →
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior c d)
        (coefficientCellFlux c d Ω (coordinatePeriodSet J (b-a)) A hAc hN hAN w)
        (cellZeroExtension c d (hf.toLp f)) := by
    rw [← hlen]
    exact coefficientCellFlux_localEquation J c d hLc Ω hΩc A hAc hN hAN (hf.toLp f)
  apply weakEquation_congr_on (hloc v hv) Subset.rfl
  · have hvg : v.val =ᵐ[volume.restrict (Icc c d)] periodicRepresentative J a b u.val := by
      dsimp only [v]
      rw [periodicCellIsometry_gradient_pullback]
      exact periodicCellPullback_ae J a b c d hL hlen ha hb u.val
    have hvg' := (ae_restrict_iff' measurableSet_Icc).mp hvg
    filter_upwards [hvg',coefficientCellFlux_ae c d Ω (coordinatePeriodSet J (b-a)) A hAc hN hAN v]
      with x hx hflux
    intro hxo
    have hxc := cellInterior_subset_Icc c d hxo.2
    rw [hflux]
    simp only [cellZeroExtension,indicator_of_mem hxc,hx hxc]
  · have hfc := (ae_restrict_iff' measurableSet_Icc).mp hf.coeFn_toLp
    filter_upwards [hfc] with x hx
    intro hxo
    have hxc := cellInterior_subset_Icc c d hxo.2
    simp only [cellZeroExtension,indicator_of_mem hxc]
    exact (hx hxc).symm

end OAI.Analysis.PDE.Variational
end
end WrapFile1226

noncomputable section WrapFile1227
open Set Filter MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_equation_global
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M : ℝ} (hM : 0≤M)
    (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (periodicRepresentative J a b u.val x))
      (periodicRepresentative J a b f) := by
  have hload : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, periodicRepresentative J a b f x*φ.val x := by
    intro φ
    rw [hu φ]
    apply integral_congr_ae
    filter_upwards [coordinateWrap_ae_eq_self J a b hL] with x hx
    simp only [periodicRepresentative,Function.comp_apply,hx,id_eq]
  apply weakEquation_of_local
    ((locallyIntegrableOn_periodicFlux J a b hab hL A hA hAM u.val).mono_set htrans)
    ((locallyIntegrableOn_periodicRepresentative J a b hab hL f).mono_set htrans)
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  refine ⟨Ω∩cellInterior c d,hopen.inter (isOpen_cellInterior c d),⟨hx,hxc⟩,inter_subset_left,?_⟩
  exact periodicRepresentative_equation_on_cell J a b c d hL hlen ha hb Ω hΩ A
    hA.restrict hA.restrict hM hM (ae_restrict_of_ae hAM) (ae_restrict_of_ae hAM) hAp
    (periodicRepresentative J a b f)
    (memLp_periodicRepresentative_cell J a b c d hL hlen ha hb f)
    (periodicRepresentative_periodic J a b hL f) u hload

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_periodic_weak_solution
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M lam : ℝ} (hM : 0≤M)
    (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M) (hlam : 0<lam)
    (hell : ∀ᵐ x ∂volume, ∀ v : CellVectors m, lam*‖v‖^2 ≤ inner ℝ v (A x v))
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)),
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (periodicRepresentative J a b u.val x))
        (periodicRepresentative J a b f) ∧
      lam*‖u‖≤(2*(b k-a k))*‖f‖ := by
  obtain ⟨u,hu,hbound⟩ := exists_periodic_weak_solution a b hab Ω (coordinatePeriodSet J (b-a))
    k hface A hA.restrict hM (ae_restrict_of_ae hAM) hlam (ae_restrict_of_ae hell) f
  exact ⟨u,periodicRepresentative_equation_global J a b hab hL Ω hopen htrans hΩ A hA hM
    hAM hAp f u hu,hbound⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1227

noncomputable section WrapFile1228
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicH1Pair_shifted_ae
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hcd : c≤d)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (hface' : ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    ∀ᵐ x ∂volume, x∈Icc c d →
      (periodicH1Pair c d Ω (coordinatePeriodSet J (b-a))
        (periodicCellIsometry J a b c d hL hlen ha hb Ω u)).1 x =
          periodicRepresentative J a b (periodicValue a b Ω _ u) x ∧
      (periodicH1Pair c d Ω (coordinatePeriodSet J (b-a))
        (periodicCellIsometry J a b c d hL hlen ha hb Ω u)).2 x =
          periodicRepresentative J a b u.val x := by
  have hv := periodicCellPullback_ae J a b c d hL hlen ha hb (periodicValue a b Ω _ u)
  have hg := periodicCellPullback_ae J a b c d hL hlen ha hb u.val
  rw [← periodicCellIsometry_value_pullback J a b c d hab hcd hL hlen ha hb Ω k hface hface' u] at hv
  rw [← periodicCellIsometry_gradient_pullback J a b c d hL hlen ha hb Ω u] at hg
  have hv' := (ae_restrict_iff' measurableSet_Icc).mp hv
  have hg' := (ae_restrict_iff' measurableSet_Icc).mp hg
  filter_upwards [hv', hg',
    periodicH1Pair_value_ae c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u),
    periodicH1Pair_gradient_ae c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u)]
      with x hx hy hz hw
  intro hxc
  simp only [hz, hw, cellZeroExtension, indicator_of_mem hxc]
  exact ⟨hx hxc, hy hxc⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_locally_H1
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (x : CellCoordinates m) (hx : x∈Ω) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m),
      IsOpen U ∧ x∈U ∧ U⊆Ω ∧ q∈OAI.Analysis.PDE.Weak.H1Zero univ ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y := by
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  have hface' := face_condition_shifted_cell J a b c d hab hL ha hb Ω hΩ k hk hface
  obtain ⟨η,U,hU,hxU,hsub,hη,hc,hs,hbounds,hone⟩ :=
    OAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau (hopen.inter (isOpen_cellInterior c d)) ⟨hx,hxc⟩
  have hM : ∀ y, |η y|≤1 := fun y ↦ by rw [abs_of_nonneg (hbounds y).1]; exact (hbounds y).2
  have hgcont := continuous_cellGradient (hη.of_le (by simp))
  obtain ⟨K,hK⟩ := ((OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc).isCompact_range hgcont).isBounded.exists_norm_le
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  let p := periodicH1Pair c d Ω (coordinatePeriodSet J (b-a)) v
  let q := OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM (fun y ↦ hK _ ⟨y,rfl⟩) p
  refine ⟨U,q,hU,hxU,hsub.trans inter_subset_left,?_,?_⟩
  · exact cutoff_periodicH1Pair_mem_H1Zero c d hcd Ω _ k hface' η hη hc
      (fun y hy ↦ cellInterior_subset_Icc c d (hs hy).2) hM (fun y ↦ hK _ ⟨y,rfl⟩)
      (subset_univ _) v
  · filter_upwards [cutoffH1Pair_eq_on U hU η (hη.of_le (by simp)) hM
      (fun y ↦ hK _ ⟨y,rfl⟩) hone p,
      periodicH1Pair_shifted_ae J a b c d hab hcd hL hlen ha hb Ω k hface hface' u]
        with y hy hz
    intro hyU
    exact ⟨(hy hyU).1.trans (hz (cellInterior_subset_Icc c d (hsub hyU).2)).1,
      (hy hyU).2.trans (hz (cellInterior_subset_Icc c d (hsub hyU).2)).2⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1228

noncomputable section WrapFile1229
open Set Filter MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicCellL2Extension_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    ∀ᵐ x ∂volume, x∈Icc c d →
      cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f) x =
        periodicRepresentative J a b f x := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp
    (periodicCellPullback_ae J a b c d hL hlen ha hb f)
  filter_upwards [h, cellZeroExtensionL2_ae c d
    (periodicCellPullback J a b c d hL hlen ha hb f)] with x hx hy
  intro hxc
  simpa only [hy, cellZeroExtension, indicator_of_mem hxc] using hx hxc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_local_H1_equation
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω
      (fun y ↦ A y (periodicRepresentative J a b u.val y))
      (periodicRepresentative J a b f))
    (x : CellCoordinates m) (hx : x∈Ω) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m)
      (F : Lp ℝ 2 (volume : Measure (CellCoordinates m))),
      IsOpen U ∧ x∈U ∧ U⊆Ω ∧ q∈OAI.Analysis.PDE.Weak.H1Zero univ ∧
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation U (fun y ↦ A y (q.2 y)) F ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y ∧
        F y=periodicRepresentative J a b f y := by
  obtain ⟨V,q,hV,hxV,hVΩ,hq,hqe⟩ := periodicRepresentative_locally_H1
    J a b hab hL Ω hopen htrans hΩ k hk hface u x hx
  obtain ⟨c,d,_,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  let F := cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f)
  have hFe : ∀ᵐ y ∂volume, y∈Icc c d → F y=periodicRepresentative J a b f y :=
    periodicCellL2Extension_ae J a b c d hL hlen ha hb f
  refine ⟨V∩cellInterior c d,q,F,hV.inter (isOpen_cellInterior c d),⟨hxV,hxc⟩,
    inter_subset_left.trans hVΩ,hq,?_,?_⟩
  · apply weakEquation_congr_on hweak (inter_subset_left.trans hVΩ)
    · filter_upwards [hqe] with y hy
      intro hyU
      rw [(hy hyU.1).2]
    · filter_upwards [hFe] with y hy
      intro hyU
      exact hy (cellInterior_subset_Icc c d hyU.2)
  · filter_upwards [hqe,hFe] with y hy hz
    intro hyU
    exact ⟨(hy hyU.1).1,(hy hyU.1).2,hz (cellInterior_subset_Icc c d hyU.2)⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1229

noncomputable section WrapFile1191
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ellipticExtension (A : X → E →L[ℝ] E) (θ : X → ℝ) (lam : ℝ) (x : X) : E →L[ℝ] E :=
  θ x • A x + (1 - θ x) • (lam • ContinuousLinearMap.id ℝ E)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticExtension_eq {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (lam : ℝ) {x : X} (hx : θ x = 1) : ellipticExtension A θ lam x = A x := by
  simp [ellipticExtension, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_ellipticExtension {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (hA : ContDiff ℝ 1 A) (hθ : ContDiff ℝ 1 θ) (lam : ℝ) :
    ContDiff ℝ 1 (ellipticExtension A θ lam) :=
  (hθ.smul hA).add ((contDiff_const.sub hθ).smul contDiff_const)

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticExtension_elliptic {A : X → E →L[ℝ] E} {θ : X → ℝ}
    {Ω : Set X} {lam : ℝ} (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hs : tsupport θ ⊆ Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z) :
    ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (ellipticExtension A θ lam x z) z := by
  intro x z
  by_cases hx : θ x = 0
  · simp [ellipticExtension, hx, real_inner_smul_left]
  · have hAx := hell x (hs (subset_tsupport θ hx)) z
    have hm := mul_le_mul_of_nonneg_left hAx (hθ x).1
    simp only [ellipticExtension, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticExtension_bounded_C1 [CompleteSpace E] {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (hA : ContDiff ℝ 1 A) (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ) (lam : ℝ) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
      (∀ x, ‖ellipticExtension A θ lam x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (ellipticExtension A θ lam) x‖ ≤ D) := by
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (X →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let C : E →L[ℝ] E := lam • ContinuousLinearMap.id ℝ E
  let B : X → E →L[ℝ] E := fun x ↦ θ x • (A x - C)
  have hB : ContDiff ℝ 1 B := hθ.smul (hA.sub contDiff_const)
  have hBs : HasCompactSupport B := hs.smul_right
  obtain ⟨M, hM⟩ := (hBs.isCompact_range hB.continuous).isBounded.exists_norm_le
  have hDBs : HasCompactSupport (fderiv ℝ B) := hBs.fderiv (𝕜 := ℝ)
  have hDBc : Continuous (fderiv ℝ B) := hB.continuous_fderiv one_ne_zero
  have hDBnorm : Continuous (fun x ↦ ‖fderiv ℝ B x‖) := hDBc.norm
  obtain ⟨D, hD⟩ := (hDBs.norm.isCompact_range hDBnorm).bddAbove
  have hM0 : 0 ≤ M := (norm_nonneg (B 0)).trans (hM _ (mem_range_self 0))
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ B 0)).trans (hD (mem_range_self 0))
  have he : ellipticExtension A θ lam = fun x ↦ C + B x := by
    funext x
    dsimp [ellipticExtension, C, B]
    module
  refine ⟨‖C‖ + M, D, by positivity, hD0, ?_, ?_⟩
  · intro x
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hM _ (mem_range_self x)))
  · intro x
    rw [he]
    have hd := (((hB.differentiable one_ne_zero) x).hasFDerivAt.const_add C).fderiv
    rw [hd]
    exact hD (mem_range_self x)

end OAI.Analysis.PDE.Weak
end
end WrapFile1191

noncomputable section WrapFile1199
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_weak_gradient_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθs : HasCompactSupport θ)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hθsub : tsupport θ ⊆ Ω)
    (hθone : ∀ x ∈ U, θ x = 1)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηsub : tsupport η ⊆ U)
    (hηone : ∀ x ∈ V, η x = 1) (j : Fin (m + 1)) :
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 g := by
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ 1 B := contDiff_ellipticExtension hA (hθ.of_le (by simp)) lam
  obtain ⟨M, D, hM0, hD0, hBM, hBD⟩ :=
    ellipticExtension_bounded_C1 hA (hθ.of_le (by simp)) hθs lam
  have hBe : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B x z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hweakB : WeakDivergenceEquation U
      (fieldMultiplierCLM B hB.continuous.aestronglyMeasurable (Eventually.of_forall hBM) p.2) f := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hweak hUΩ
    · filter_upwards [fieldMultiplierCLM_ae B hB.continuous.aestronglyMeasurable
        (Eventually.of_forall hBM) p.2] with x hx
      intro hxu
      rw [hx, show B x = A x from ellipticExtension_eq lam (hθone x hxu)]
    · exact Eventually.of_forall fun _ _ ↦ rfl
  have hηg := hasCompactSupport_cellGradient hηs
  obtain ⟨K, hK⟩ := (hηg.isCompact_range
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))).isBounded.exists_norm_le
  have hK' : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K := fun x ↦ hK _ (mem_range_self x)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  have hηd := hηs.fderiv (𝕜 := ℝ)
  obtain ⟨L, hL⟩ := (hηd.isCompact_range
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hL' : ∀ x, ‖fderiv ℝ η x‖ ≤ L := fun x ↦ hL _ (mem_range_self x)
  obtain ⟨g, _, hg⟩ := interior_weak_gradient_derivative B hB hlam hM0 hD0 hK0 hBM hBD hBe
    p hp f hU hweakB η hη hηs hηM hK' hL' hηsub j
  exact ⟨g, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative.cutoff_eq_one volume hη.continuous hηM hηone hg⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1199

noncomputable section WrapFile1201
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_H2_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 g := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  obtain ⟨η, V, hV, hxV, hVU, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hU hxU
  refine ⟨V, hV, hxV, hVU.trans hUΩ, ?_⟩
  intro j
  exact local_weak_gradient_derivative A hA hlam hU hUΩ hell p hp f hweak
    θ hθ hθs hθrange hθsub hθone η hη hηs
    (fun y ↦ by rw [abs_of_nonneg (hηrange y).1]; exact (hηrange y).2)
    hηsub hηone j

end OAI.Analysis.PDE.Weak
end
end WrapFile1201

noncomputable section WrapFile1187
noncomputable section
open Set MeasureTheory
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotientL2_vectorProduct (g : X → E) (hg : Continuous g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, ‖differenceQuotient v h g x‖ ≤ L) (u : Lp ℝ 2 μ) :
    differenceQuotientL2 μ v h (vectorProductL2 g hg hM u) =
      vectorProductL2 g hg hM (differenceQuotientL2 μ v h u) +
        vectorProductL2 (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
          hL (translateL2 μ (h • v) u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (vectorProductL2_ae g hg hM u)
  filter_upwards [coe_differenceQuotientL2 μ v h (vectorProductL2 g hg hM u),
    vectorProductL2_ae g hg hM u, ht,
    Lp.coeFn_add (vectorProductL2 g hg hM (differenceQuotientL2 μ v h u))
      (vectorProductL2 (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
        hL (translateL2 μ (h • v) u)),
    vectorProductL2_ae g hg hM (differenceQuotientL2 μ v h u),
    vectorProductL2_ae (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
      hL (translateL2 μ (h • v) u), coe_differenceQuotientL2 μ v h u,
    coe_translateL2 μ (h • v) u] with x hx hy hz hw ha hb hc hd
  rw [hx, hw]
  simp only [Pi.add_apply, ha, hb, hc, hd, differenceQuotient, hy, hz]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotientL2_vectorProduct_le
    (g : X → E) (hg : Continuous g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, ‖differenceQuotient v h g x‖ ≤ L) (u : Lp ℝ 2 μ) :
    ‖differenceQuotientL2 μ v h (vectorProductL2 g hg hM u)‖ ≤
      M * ‖differenceQuotientL2 μ v h u‖ + L * ‖u‖ := by
  rw [differenceQuotientL2_vectorProduct μ g hg hM v h hL u]
  have hb := norm_vectorProductL2_le (differenceQuotient v h g)
    (continuous_differenceQuotient v h hg) hL (translateL2 μ (h • v) u)
  rw [norm_translateL2] at hb
  exact (norm_add_le _ _).trans
    (add_le_add (norm_vectorProductL2_le g hg hM _) hb)

variable [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ X] [μ.IsAddRightInvariant] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_vectorProductL2 (g : X → E) (hg : Continuous g)
    (hs : HasCompactSupport g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    Integrable (vectorProductL2 g hg hM u : X → E) μ := by
  have hu : IntegrableOn (vectorProductL2 g hg hM u : X → E) (tsupport g) μ := by
    have : IsFiniteMeasure (μ.restrict (tsupport g)) :=
      ⟨by simpa using hs.isCompact.measure_lt_top (μ := μ)⟩
    exact ((Lp.memLp (vectorProductL2 g hg hM u)).restrict (tsupport g)).integrable (by norm_num)
  have he : (vectorProductL2 g hg hM u : X → E) =ᵐ[μ]
      (tsupport g).indicator (vectorProductL2 g hg hM u : X → E) := by
    filter_upwards [vectorProductL2_ae g hg hM u] with x hx
    by_cases hxs : x ∈ tsupport g
    · simp [hxs]
    · rw [indicator_of_notMem hxs, hx, image_eq_zero_of_notMem_tsupport hxs, smul_zero]
  exact (hu.integrable_indicator isClosed_closure.measurableSet).congr he.symm

end OAI.Analysis.PDE.Weak
end
end WrapFile1187

noncomputable section WrapFile1186
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_H1_derivative_of_difference_bounds
    (p : H1Pair m) (hp0 : Integrable (p.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ))
    (hp1 : Integrable (p.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m))
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hadm : ∀ n, differenceH1Pair v (s n) p ∈ H1Zero Ω)
    {C0 C1 : ℝ}
    (h0 : ∀ n, ‖differenceQuotientL2 volume v (s n) p.1‖ ≤ C0)
    (h1 : ∀ n, ‖differenceQuotientL2 volume v (s n) p.2‖ ≤ C1) :
    ∃ q : H1Pair m, q ∈ H1Zero Ω ∧
      HasWeakDirectionalDerivative volume v p.1 q.1 ∧
      HasWeakDirectionalDerivative volume v p.2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ _
  let e : H1Hilbert m ≃L[ℝ] H1Pair m := h1HilbertEquiv
  let u : ℕ → H1Hilbert m := fun n ↦ e.symm (differenceH1Pair v (s n) p)
  have hu (n : ℕ) : u n ∈ h1ZeroHilbertSubmodule Ω := by
    change e (e.symm (differenceH1Pair v (s n) p)) ∈ h1ZeroSubmodule Ω
    rw [e.apply_symm_apply]
    exact hadm n
  have hb (n : ℕ) : ‖u n‖ ≤ ‖e.symm.toContinuousLinearMap‖ * max C0 C1 := by
    refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change max ‖differenceQuotientL2 volume v (s n) p.1‖
      ‖differenceQuotientL2 volume v (s n) p.2‖ ≤ max C0 C1
    exact max_le_max (h0 n) (h1 n)
  obtain ⟨g, hg, -, hlimit⟩ := exists_weak_limit_in_submodule
    (h1ZeroHilbertSubmodule Ω) (isClosed_h1ZeroHilbertSubmodule Ω) u hu hb
  refine ⟨e g, hg, ?_, ?_⟩
  · apply hasWeakDerivative_of_difference_limits volume p.1 (e g).1 hp0 v hs hs0
    intro w l hl
    let φ : H1Hilbert m →L[ℝ] ℝ := (innerSL ℝ w).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap)
    have hφ (n : ℕ) : φ (u n) = inner ℝ (differenceQuotientL2 volume v (s n) p.1) w := by
      change inner ℝ w (e (e.symm (differenceH1Pair v (s n) p))).1 = _
      rw [e.apply_symm_apply]
      exact real_inner_comm _ _
    have he := hlimit φ l (by simpa only [hφ] using hl)
    change inner ℝ w (e g).1 = l at he
    simpa only [real_inner_comm] using he
  · apply hasWeakDerivative_of_difference_limits volume p.2 (e g).2 hp1 v hs hs0
    intro w l hl
    let φ : H1Hilbert m →L[ℝ] ℝ := (innerSL ℝ w).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap)
    have hφ (n : ℕ) : φ (u n) = inner ℝ (differenceQuotientL2 volume v (s n) p.2) w := by
      change inner ℝ w (e (e.symm (differenceH1Pair v (s n) p))).2 = _
      rw [e.apply_symm_apply]
      exact real_inner_comm _ _
    have he := hlimit φ l (by simpa only [hφ] using hl)
    change inner ℝ w (e g).2 = l at he
    simpa only [real_inner_comm] using he

end OAI.Analysis.PDE.Weak
end
end WrapFile1186

noncomputable section WrapFile1188
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_H1_derivative_cutoff_of_weighted_difference_bounds
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {M K L J C : ℝ} (hM : ∀ x, |η x| ≤ M)
    (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hL : ∀ n x, |differenceQuotient (Pi.single j 1) (s n) η x| ≤ L)
    (hJ : ∀ n x, ‖differenceQuotient (Pi.single j 1) (s n) (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J)
    (hC : ∀ n, ‖cutoffL2 η hη.continuous hM
      (differenceQuotientL2 volume (Pi.single j 1) (s n) p.2)‖ ≤ C) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hM hK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hM hK p).2 q.2 := by
  let pη := cutoffH1Pair η (hη.of_le (by simp)) hM hK p
  have hpη : pη ∈ H1Zero univ :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hM hK (subset_univ _)
  have hv0 : Integrable (pη.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :=
    integrable_cutoffL2 volume η hη.continuous hηs hM p.1
  have hv1 : Integrable (pη.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) := by
    have ha := integrable_cutoffL2 volume η hη.continuous hηs hM p.2
    have hb := integrable_vectorProductL2 volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))
      (hasCompactSupport_cellGradient hηs) hK p.1
    exact (ha.add hb).congr (Lp.coeFn_add _ _).symm
  apply exists_H1_derivative_of_difference_bounds pη hv0 hv1 (Pi.single j 1) hs hs0
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference hpη _ _ (subset_refl _) (subset_univ _))
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference_bound hpη j (hs0 n))
  intro n
  change ‖differenceQuotientL2 volume (Pi.single j 1) (s n)
    (cutoffL2 η hη.continuous hM p.2 +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp))) hK p.1)‖ ≤
    (C + L * ‖p.2‖) + (K * ‖p.2‖ + J * ‖p.1‖)
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hM
      (Pi.single j 1) (s n) (hL n) p.2).trans (add_le_add (hC n) le_rfl)
  · apply (norm_differenceQuotientL2_vectorProduct_le volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp))) hK
      (Pi.single j 1) (s n) (hJ n) p.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j (hs0 n))
        ((norm_nonneg _).trans (hK 0))) le_rfl

end OAI.Analysis.PDE.Weak
end
end WrapFile1188

noncomputable section WrapFile1278
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_H1_tangential_derivative_cutoff
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {M K L J C : ℝ} (hM : ∀ x, |η x| ≤ M)
    (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hL : ∀ n x, |differenceQuotient (Pi.single j 1) (s n) η x| ≤ L)
    (hJ : ∀ n x, ‖differenceQuotient (Pi.single j 1) (s n) (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J)
    (hC : ∀ n, ‖cutoffL2 η hη.continuous hM
      (differenceQuotientL2 volume (Pi.single j 1) (s n) p.2)‖ ≤ C) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hM hK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hM hK p).2 q.2 := by
  let pη := cutoffH1Pair η (hη.of_le (by simp)) hM hK p
  have hpη : pη ∈ H1Zero {x | 0 < ℓ x} :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hM hK inter_subset_right
  have hv0 : Integrable (pη.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :=
    integrable_cutoffL2 volume η hη.continuous hηs hM p.1
  have hv1 : Integrable (pη.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) := by
    have ha := integrable_cutoffL2 volume η hη.continuous hηs hM p.2
    have hb := integrable_vectorProductL2 volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))
      (hasCompactSupport_cellGradient hηs) hK p.1
    exact (ha.add hb).congr (Lp.coeFn_add _ _).symm
  apply exists_H1_derivative_of_difference_bounds pη hv0 hv1 (Pi.single j 1) hs hs0
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hpη (Pi.single j 1) htangent (s n))
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference_bound hpη j (hs0 n))
  intro n
  change ‖differenceQuotientL2 volume (Pi.single j 1) (s n)
    (cutoffL2 η hη.continuous hM p.2 +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp))) hK p.1)‖ ≤
    (C + L * ‖p.2‖) + (K * ‖p.2‖ + J * ‖p.1‖)
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hM
      (Pi.single j 1) (s n) (hL n) p.2).trans (add_le_add (hC n) le_rfl)
  · apply (norm_differenceQuotientL2_vectorProduct_le volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp))) hK
      (Pi.single j 1) (s n) (hJ n) p.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j (hs0 n))
        ((norm_nonneg _).trans (hK 0))) le_rfl

end OAI.Analysis.PDE.Weak
end
end WrapFile1278

noncomputable section WrapFile1189
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cellGradient {m : ℕ} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (OAI.Analysis.PDE.Variational.cellGradient η) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ η x (Pi.single i 1))
  exact (hη.fderiv_right (by simp)).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cellGradient_derivative_bound {m : ℕ} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x, ‖fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J := by
  have hg := contDiff_cellGradient hη
  have hgs := hasCompactSupport_cellGradient hs
  obtain ⟨J, hJ⟩ := ((hgs.fderiv (𝕜 := ℝ)).isCompact_range
    (hg.continuous_fderiv (by simp))).isBounded.exists_norm_le
  have hJ' : ∀ x, ‖fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J := fun x ↦ hJ _ (mem_range_self x)
  exact ⟨J, (norm_nonneg _).trans (hJ' 0), hJ'⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1189

noncomputable section WrapFile1190
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_H1_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L) (hsub : tsupport η ⊆ Ω)
    (j : Fin (m + 1)) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p).2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hΩ hsub v hv.le
  obtain ⟨J, -, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by simp)
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_H1_derivative_cutoff_of_weighted_difference_bounds p hp η hη hs
    hηM hηK j hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by simp)) v x (hsn n) (fun t _ ↦ hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (OAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ ↦ hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ ↦ hDA _)
    have henergy := interior_difference_energy A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]

end OAI.Analysis.PDE.Weak
end
end WrapFile1190

noncomputable section WrapFile1202
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_H1_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hV : IsOpen V)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθs : HasCompactSupport θ)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hθsub : tsupport θ ⊆ Ω)
    (hθone : ∀ x ∈ U, θ x = 1)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηsub : tsupport η ⊆ U)
    (hηone : ∀ x ∈ V, η x = 1) (j : Fin (m + 1)) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.1 q.1 ∧
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 q.2 := by
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ 1 B := contDiff_ellipticExtension hA (hθ.of_le (by simp)) lam
  obtain ⟨M, D, hM0, hD0, hBM, hBD⟩ :=
    ellipticExtension_bounded_C1 hA (hθ.of_le (by simp)) hθs lam
  have hBe : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B x z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hweakB : WeakDivergenceEquation U
      (fieldMultiplierCLM B hB.continuous.aestronglyMeasurable (Eventually.of_forall hBM) p.2) f := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hweak hUΩ
    · filter_upwards [fieldMultiplierCLM_ae B hB.continuous.aestronglyMeasurable
        (Eventually.of_forall hBM) p.2] with x hx
      intro hxu
      rw [hx, show B x = A x from ellipticExtension_eq lam (hθone x hxu)]
    · exact Eventually.of_forall fun _ _ ↦ rfl
  obtain ⟨K, hK⟩ := ((hasCompactSupport_cellGradient hηs).isCompact_range
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))).isBounded.exists_norm_le
  have hK' : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K := fun x ↦ hK _ (mem_range_self x)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  obtain ⟨L, hL⟩ := ((hηs.fderiv (𝕜 := ℝ)).isCompact_range
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hL' : ∀ x, ‖fderiv ℝ η x‖ ≤ L := fun x ↦ hL _ (mem_range_self x)
  obtain ⟨q, hq, hq0, hq1⟩ := interior_H1_derivative B hB hlam hM0 hD0 hK0 hBM hBD hBe
    p hp f hU hweakB η hη hηs hηM hK' hL' hηsub j
  have he := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on V hV η (hη.of_le (by simp)) hηM hK' hηone p
  refine ⟨q, hq, ?_, ?_⟩
  · apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hq0.on
    · filter_upwards [he] with x hx
      exact fun hxs ↦ (hx hxs).1
    · exact Eventually.of_forall fun _ _ ↦ rfl
  · apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hq1.on
    · filter_upwards [he] with x hx
      exact fun hxs ↦ (hx hxs).2
    · exact Eventually.of_forall fun _ _ ↦ rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_H1_derivatives_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∀ j : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.1 q.1 ∧
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 q.2 := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  obtain ⟨η, V, hV, hxV, hVU, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hU hxU
  refine ⟨V, hV, hxV, hVU.trans hUΩ, ?_⟩
  intro j
  exact local_H1_derivative A hA hlam hU hUΩ hV hell p hp f hweak
    θ hθ hθs hθrange hθsub hθone η hη hηs
    (fun y ↦ by rw [abs_of_nonneg (hηrange y).1]; exact (hηrange y).2)
    hηsub hηone j

end OAI.Analysis.PDE.Weak
end
end WrapFile1202

noncomputable section WrapFile1204
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateDerivative (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) (i : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellCoordinates m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def iteratedCoordinateDerivative : List (Fin (m + 1)) →
    (OAI.Analysis.PDE.Variational.CellCoordinates m → E) → OAI.Analysis.PDE.Variational.CellCoordinates m → E
  | [], f => f
  | i :: α, f => coordinateDerivative (iteratedCoordinateDerivative α f) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedCoordinateDerivative_append (α β : List (Fin (m + 1)))
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) :
    iteratedCoordinateDerivative (α ++ β) f =
      iteratedCoordinateDerivative α (iteratedCoordinateDerivative β f) := by
  induction α with
  | nil => rfl
  | cons i α ih => simp only [List.cons_append, iteratedCoordinateDerivative, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_coordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin (m + 1)) : ContDiff ℝ ∞ (coordinateDerivative f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_iteratedCoordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (α : List (Fin (m + 1))) :
    ContDiff ℝ ∞ (iteratedCoordinateDerivative α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact contDiff_coordinateDerivative ih i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_iteratedCoordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : HasCompactSupport f) (α : List (Fin (m + 1))) :
    HasCompactSupport (iteratedCoordinateDerivative α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact ih.fderiv_apply ℝ (Pi.single i 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SmoothBounded (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖iteratedCoordinateDerivative α f x‖ ≤ C

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothBounded.bound {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : SmoothBounded f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := hf.2 []

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothBounded.coordPartial {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) (i : Fin (m + 1)) : SmoothBounded (coordinateDerivative f i) := by
  refine ⟨contDiff_coordinateDerivative hf.1 i, ?_⟩
  intro α
  simpa only [iteratedCoordinateDerivative_append, iteratedCoordinateDerivative] using hf.2 (α ++ [i])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothBounded_of_hasCompactSupport {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : SmoothBounded f := by
  refine ⟨hf, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := ((hasCompactSupport_iteratedCoordinateDerivative hs α).isCompact_range
    (contDiff_iteratedCoordinateDerivative hf α).continuous).isBounded.exists_norm_le
  exact ⟨C, fun x ↦ hC _ (mem_range_self x)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothBounded_const (c : E) : SmoothBounded (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ c) := by
  refine ⟨contDiff_const, ?_⟩
  have hc (α : List (Fin (m + 1))) : ∃ b : E,
      iteratedCoordinateDerivative α (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ c) = fun _ ↦ b := by
    induction α with
    | nil => exact ⟨c, rfl⟩
    | cons i α ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨0, ?_⟩
      simp only [iteratedCoordinateDerivative, hb]
      funext x
      exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] E ↦ L (Pi.single i 1))
        (hasFDerivAt_const (𝕜 := ℝ) (c := b) x).fderiv
  intro α
  obtain ⟨b, hb⟩ := hc α
  exact ⟨‖b‖, fun x ↦ by rw [hb]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedCoordinateDerivative_add {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : List (Fin (m + 1))) :
    iteratedCoordinateDerivative α (f + g) =
      iteratedCoordinateDerivative α f + iteratedCoordinateDerivative α g := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedCoordinateDerivative, ih]
    funext x
    exact congrArg (fun L ↦ L (Pi.single i 1))
      (((contDiff_iteratedCoordinateDerivative hf α).differentiable (by simp) x).hasFDerivAt.add
        ((contDiff_iteratedCoordinateDerivative hg α).differentiable (by simp) x).hasFDerivAt).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothBounded.add {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) (hg : SmoothBounded g) : SmoothBounded (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  obtain ⟨D, hD⟩ := hg.2 α
  refine ⟨C + D, ?_⟩
  intro x
  rw [iteratedCoordinateDerivative_add hf.1 hg.1]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))

end OAI.Analysis.PDE.Weak
end
end WrapFile1204

noncomputable section WrapFile1283
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedCoordinateDerivative_map (L : E →L[ℝ] F)
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    (α : List (Fin (m + 1))) :
    iteratedCoordinateDerivative α (fun x => L (f x)) =
      fun x => L (iteratedCoordinateDerivative α f x) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedCoordinateDerivative, ih]
    funext x
    have hd := L.hasFDerivAt.comp x
      ((contDiff_iteratedCoordinateDerivative hf α).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T => T (Pi.single i 1)) hd.fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothBounded.map (L : E →L[ℝ] F) {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) : SmoothBounded (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  refine ⟨‖L‖ * C, ?_⟩
  intro x
  rw [iteratedCoordinateDerivative_map L hf.1]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothBounded_of_eq_const_off_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : E)
    (he : ∀ x ∉ K, f x = c) : SmoothBounded f := by
  have hs : HasCompactSupport (fun x => f x - c) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  have hb := (smoothBounded_of_hasCompactSupport (hf.sub contDiff_const) hs).add
    (smoothBounded_const c)
  have heq : ((fun x => f x - c) + fun x => c) = f := by
    funext x
    simp only [Pi.add_apply, sub_add_cancel]
  rwa [heq] at hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothBounded_inv_of_eq_const_off_compact
    {a : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (ha : ContDiff ℝ ∞ a) (hne : ∀ x, a x ≠ 0)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : ℝ)
    (he : ∀ x ∉ K, a x = c) : SmoothBounded (fun x => (a x)⁻¹) := by
  exact smoothBounded_of_eq_const_off_compact (ha.inv hne) hK c⁻¹
    (fun x hx => congrArg Inv.inv (he x hx))

end OAI.Analysis.PDE.Weak
end
end WrapFile1283

noncomputable section WrapFile1213
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticExtension_smoothBounded {m : ℕ}
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    {θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (lam : ℝ) : SmoothBounded (ellipticExtension A θ lam) := by
  let : NormedAddCommGroup (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    ContinuousLinearMap.toNormedSpace
  let C := lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m := fun x ↦ θ x • (A x - C)
  have hB : ContDiff ℝ ∞ B := hθ.smul (hA.sub contDiff_const)
  have hBs : HasCompactSupport B := hs.smul_right
  have heq : ellipticExtension A θ lam = (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ C) + B := by
    funext x
    change θ x • A x + (1 - θ x) • (lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)) =
      C + θ x • (A x - C)
    change θ x • A x + (1 - θ x) • C = C + θ x • (A x - C)
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [heq]
  exact (smoothBounded_const (m := m) C).add (smoothBounded_of_hasCompactSupport hB hBs)

end OAI.Analysis.PDE.Weak
end
end WrapFile1213

noncomputable section WrapFile1290
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fderiv_bound_of_eq_const_off_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : E)
    (he : ∀ x ∉ K, f x = c) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ D := by
  have hs : HasCompactSupport (fun x => f x - c) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  have hdiff : ContDiff ℝ 1 (fun x => f x - c) := (hf.sub contDiff_const).of_le (by simp)
  obtain ⟨D, hD⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hdiff.continuous_fderiv one_ne_zero)
  have heq (x) : fderiv ℝ (fun x => f x - c) x = fderiv ℝ f x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.sub_const c).fderiv
  refine ⟨D, (norm_nonneg _).trans (hD 0), ?_⟩
  intro x
  simpa only [heq] using hD x

end OAI.Analysis.PDE.Weak
end
end WrapFile1290

noncomputable section WrapFile1143
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_operator_apply_subset (A : X → E →L[ℝ] F) (φ : X → E) :
    tsupport (fun x ↦ A x (φ x)) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hnot
  apply hx
  change A x (φ x) = 0
  rw [image_eq_zero_of_notMem_tsupport hnot, map_zero]

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_operator_apply (A : X → E →L[ℝ] F) {φ : X → E}
    (hs : HasCompactSupport φ) : HasCompactSupport (fun x ↦ A x (φ x)) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_operator_apply_subset A φ)

omit [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_inner_compact_test (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (u : Lp E 2 μ) {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (u x) (φ x)) μ := by
  have hp : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hs
  apply (L2.integrable_inner (𝕜 := ℝ) u (hp.toLp φ)).congr
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]

omit [SecondCountableTopology X] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.operator_apply
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hsub
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsub : tsupport B ⊆ Ω := (tsupport_operator_apply_subset _ φ).trans hsub
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D :=
    hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := by
    exact ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith

omit [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.operator_apply_memLp
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    {u g : X → E} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  have hd' : HasWeakDirectionalDerivativeOn μ Ω v (hu.toLp u) (hg.toLp g) := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hd
    · filter_upwards [hu.coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [hg.coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ
    (hd'.operator_apply μ A hA (hu.toLp u) (hg.toLp g))
  · filter_upwards [hu.coeFn_toLp] with x hx
    exact fun _ ↦ congrArg (A x) hx
  · filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    intro _
    rw [hx, hy]

end OAI.Analysis.PDE.Weak
end
end WrapFile1143

noncomputable section WrapFile1166
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivative.test_of_compact_support
    {v : X} {u g : X → V} (h : HasWeakDirectionalDerivative μ v u g)
    {K : Set X} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hg : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    {φ : X → V} (hφ : ContDiff ℝ 1 φ) :
    (∫ x, inner ℝ (g x) (φ x) ∂μ) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  let χ : ContDiffBump (0 : X) := ⟨R, R + 1, hR, by linarith⟩
  let ψ : X → V := fun x ↦ χ x • φ x
  have hψ : ContDiff ℝ 1 ψ := χ.contDiff.smul hφ
  have hψs : HasCompactSupport ψ := χ.hasCompactSupport.smul_right
  have hlocal (x : X) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] φ := by
    have hb : x ∈ Metric.ball (0 : X) χ.rIn := by
      simpa only [Metric.mem_ball, dist_zero_right, χ] using hRK x hx
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hb] with y hy
    simp only [ψ, hy, Pi.one_apply, one_smul]
  have hleft : (∫ x, inner ℝ (g x) (ψ x) ∂μ) =
      ∫ x, inner ℝ (g x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases hxK : x ∈ K
    · rw [(hlocal x hxK).eq_of_nhds]
    · simp only [hx hxK, inner_zero_left]
  have hright : (∫ x, inner ℝ (u x) (fderiv ℝ ψ x v) ∂μ) =
      ∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [(hlocal x hxK).fderiv_eq]
    · simp only [hx hxK, inner_zero_left]
  rw [← hleft, ← hright]
  exact h ψ hψ hψs

end OAI.Analysis.PDE.Weak
end
end WrapFile1166

noncomputable section WrapFile1174
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak

variable {X Y V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivative.comp_measurePreserving_equiv
    {μ : Measure X} {ν : Measure Y} (e : X ≃L[ℝ] Y)
    (he : MeasurePreserving e μ ν) {v : X} {u g : Y → V}
    (h : HasWeakDirectionalDerivative ν (e v) u g) :
    HasWeakDirectionalDerivative μ v (u ∘ e) (g ∘ e) := by
  intro φ hφ hφs
  let ψ : Y → V := φ ∘ e.symm
  have hψ : ContDiff ℝ 1 ψ := hφ.comp e.symm.contDiff
  have hψs : HasCompactSupport ψ := hφs.comp_homeomorph e.symm.toHomeomorph
  have hd (y : Y) : fderiv ℝ ψ y (e v) = fderiv ℝ φ (e.symm y) v := by
    have hder := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp y
      e.symm.toContinuousLinearMap.hasFDerivAt
    have hder' : HasFDerivAt ψ
        ((fderiv ℝ φ (e.symm y)).comp e.symm.toContinuousLinearMap) y := hder
    rw [hder'.fderiv]
    simp
  have htest := h ψ hψ hψs
  have hleft := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ inner ℝ (g y) (ψ y))
  have hright := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ inner ℝ (u y) (fderiv ℝ ψ y (e v)))
  rw [← hleft, ← hright] at htest
  simpa only [hd, ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using htest

end OAI.Analysis.PDE.Weak
end
end WrapFile1174
