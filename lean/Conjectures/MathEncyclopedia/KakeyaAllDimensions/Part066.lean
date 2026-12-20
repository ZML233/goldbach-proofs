import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part055
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058

noncomputable section WrapFile1238
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.scalar_component
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hd : HasWeakDirectionalDerivativeOn volume Ω v u g) (j : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume Ω v (fun x => u x j) (fun x => g x j) := by
  intro φ hφ hs hΩ
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hd.component j φ hφ hs hΩ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.mixed_weak_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (i k : Fin (m + 1))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hg : MemLp g 2 volume)
    (hd : HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 g) :
    HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => p.2 x i) (fun x => g x k) := by
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _
    (memLp_cell_component (Lp.memLp p.2) i) (memLp_cell_component hg k)
  intro φ hφ hs hsub
  have he := hd.component k φ (hφ.of_le (by simp)) hs hsub
  rw [OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_pairing hp i k φ (hφ.of_le (by simp)) hs] at he
  exact he

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.scalar_mul
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {Ω : Set X} {w : X}
    (a : X → ℝ) (ha : ContDiff ℝ 1 a) {u g : X → ℝ}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => a x * u x)
      (fun x => a x * g x + fderiv ℝ a x w * u x) := by
  let A : X → ℝ →L[ℝ] ℝ := fun x => a x • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ 1 A := ha.smul contDiff_const
  have hDA (x : X) : fderiv ℝ A x w = fderiv ℝ a x w • ContinuousLinearMap.id ℝ ℝ := by
    exact congrArg (fun L => L w)
      ((ha.differentiable one_ne_zero x).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv
  have he := hd.operator_apply_memLp μ A hA hu hg
  simpa only [hDA, A, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using he

end OAI.Analysis.PDE.Weak
end
end WrapFile1238

noncomputable section WrapFile1239
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_bounded_scalar_mul {a u : X → ℝ} (ha : Continuous a)
    (hu : MemLp u 2 μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x => a x * u x) 2 μ := by
  apply hu.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with x
  change ‖a x * u x‖ ≤ C * ‖u x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

omit [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.scalar_identity
    {Ω : Set X} {w : X} {u g : X → ℝ}
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g)
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hd φ hφ hs hsub

omit [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.scalar_sub
    {Ω : Set X} {w : X} {u v g h : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g)
    (he : HasWeakDirectionalDerivativeOn μ Ω w v h) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => u x - v x) (fun x => g x - h x) := by
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  have hDφ2 : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ w)
  have hd' := hd.scalar_identity μ φ hφ hs hsub
  have he' := he.scalar_identity μ φ hφ hs hsub
  have hl : (∫ x, (g x - h x) * φ x ∂μ) =
      (∫ x, g x * φ x ∂μ) - ∫ x, h x * φ x ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub (hg.integrable_mul hφ2) (hh.integrable_mul hφ2)
  have hr : (∫ x, (u x - v x) * fderiv ℝ φ x w ∂μ) =
      (∫ x, u x * fderiv ℝ φ x w ∂μ) - ∫ x, v x * fderiv ℝ φ x w ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub (hu.integrable_mul hDφ2) (hv.integrable_mul hDφ2)
  have hf : (∫ x, (g x - h x) * φ x ∂μ) = -(∫ x, (u x - v x) * fderiv ℝ φ x w ∂μ) := by
    rw [hl, hr, hd', he']
    ring
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hf

omit [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.scalar_finset_sum
    {ι : Type*} (s : Finset ι) {Ω : Set X} {w : X} (u g : ι → X → ℝ)
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (hd : ∀ i ∈ s, HasWeakDirectionalDerivativeOn μ Ω w (u i) (g i)) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, g i x) := by
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  have hDφ2 : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ w)
  have he : (∫ x, (∑ i ∈ s, g i x) * φ x ∂μ) =
      -(∫ x, (∑ i ∈ s, u i x) * fderiv ℝ φ x w ∂μ) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum s (f := fun i x => g i x * φ x) (fun i hi => (hg i hi).integrable_mul hφ2),
      integral_finsetSum s (f := fun i x => u i x * fderiv ℝ φ x w)
        (fun i hi => (hu i hi).integrable_mul hDφ2), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => (hd i hi).scalar_identity μ φ hφ hs hsub)
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using he

end OAI.Analysis.PDE.Weak
end
end WrapFile1239

noncomputable section WrapFile1272
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_recovery_of_flux_decomposition
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ht : ∀ i, MemLp (t i) 2 volume)
    (hpartial : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1)
      (fun x => H x i) (t i))
    (a u K v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hK : MemLp K 2 volume) (hv : MemLp v 2 volume)
    (hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K v)
    (hdecomp : ∀ x, H x k = a x * u x + K x)
    {M N : ℝ} (hDa : ∀ x, ‖fderiv ℝ a x (Pi.single k 1)‖ ≤ M)
    (hInv : ∀ x, ‖(a x)⁻¹‖ ≤ N) :
    ∃ g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, MemLp g 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) u g := by
  let q : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => -f x - ∑ i ∈ Finset.univ.erase k, t i x
  obtain ⟨hq, hqweak⟩ := hweak.normal_flux_derivative hH hf k t ht (by
    intro i hi φ hφ hs hsub
    exact (hpartial i hi).scalar_identity volume φ (hφ.of_le (by simp)) hs hsub)
  have hDq : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => H x k) q :=
    hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _ (memLp_cell_component hH k) hq _ hqweak
  have hsub := hDq.scalar_sub volume (memLp_cell_component hH k) hK hq hv hDK
  have hau : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => a x * u x) (fun x => q x - v x) := by
    apply hsub.congr_on volume
    · filter_upwards with x
      intro _
      rw [hdecomp]
      ring
    · filter_upwards with x
      intro _
      rfl
  let g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
  have hDac : Continuous (fun x => fderiv ℝ a x (Pi.single k 1)) :=
    ((ha.of_le (by simp) : ContDiff ℝ 1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnum : MemLp (fun x => q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) 2 volume :=
    (hq.sub hv).sub (memLp_bounded_scalar_mul volume hDac hu hDa)
  have hg : MemLp g 2 volume := by
    have h := memLp_bounded_scalar_mul volume (ha.continuous.inv₀ hane) hnum hInv
    simpa only [g, div_eq_mul_inv, Pi.inv_apply, mul_comm] using h
  refine ⟨g, hg, ?_⟩
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ u g hu hg
  exact weak_division_identity (Pi.single k 1) a u (fun x => q x - v x) ha hane hu (hq.sub hv)
    (fun φ hφ hs hsub => hau.scalar_identity volume φ (hφ.of_le (by simp)) hs hsub)

end OAI.Analysis.PDE.Weak
end
end WrapFile1272

noncomputable section WrapFile1240
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.of_scalar_components
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {w : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hd : ∀ j, HasWeakDirectionalDerivativeOn volume Ω w (fun x => u x j) (fun x => g x j)) :
    HasWeakDirectionalDerivativeOn volume Ω w u g := by
  intro φ hφ hs hsub
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let pr (j : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e
  have hpr (j) (z : OAI.Analysis.PDE.Variational.CellVectors m) : pr j z = z j := rfl
  have hc (j) : ContDiff ℝ 1 (fun x => φ x j) := (pr j).contDiff.comp hφ
  have hcs (j) : HasCompactSupport (fun x => φ x j) := hs.comp_left (map_zero (pr j))
  have hcsub (j) : tsupport (fun x => φ x j) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hsub
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp only [hz, PiLp.zero_apply])
  have hDc (j) (x) : fderiv ℝ (fun y => φ y j) x w = (fderiv ℝ φ x w) j := by
    have h := ((pr j).hasFDerivAt.comp x (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    exact congrArg (fun L => L w) h
  have hp2 (j) : MemLp (fun x => φ x j) 2 volume := (hc j).continuous.memLp_of_hasCompactSupport (hcs j)
  have hdp2 (j) : MemLp (fun x => (fderiv ℝ φ x w) j) 2 volume := by
    simp_rw [← hDc]
    exact (((hc j).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hcs j).fderiv_apply ℝ w)
  have hiL (j) : Integrable (fun x => g x j * φ x j) := (memLp_cell_component hg j).integrable_mul (hp2 j)
  have hiR (j) : Integrable (fun x => u x j * (fderiv ℝ φ x w) j) :=
    (memLp_cell_component hu j).integrable_mul (hdp2 j)
  have hinner (v z : OAI.Analysis.PDE.Variational.CellVectors m) : inner ℝ v z = ∑ j, v j * z j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ (f := fun j x => g x j * φ x j) (fun j _ => hiL j),
    integral_finsetSum Finset.univ (f := fun j x => u x j * (fderiv ℝ φ x w) j)
      (fun j _ => hiR j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [hDc] using (hd j).scalar_identity volume (fun x => φ x j) (hc j) (hcs j) (hcsub j)

end OAI.Analysis.PDE.Weak
end
end WrapFile1240

noncomputable section WrapFile1273
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.normal_diagonal_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    ∃ G : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => p.2 x k) G := by
  have hU (j) : MemLp (fun x => p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hG (i j) : MemLp (fun x => g i x j) 2 volume := memLp_cell_component (hg i) j
  have hDa (i j l) : Continuous (fun x => fderiv ℝ (a i j) x (Pi.single l 1)) :=
    (((ha i j).of_le (by simp) : ContDiff ℝ 1 (a i j)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hprod (i j) : MemLp (fun x => a i j x * p.2 x j) 2 volume :=
    memLp_bounded_scalar_mul volume (ha i j).continuous (hU j) (hM i j)
  let t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun i x =>
    ∑ j, (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
  have ht (i) : MemLp (t i) 2 volume := by
    apply memLp_finsetSum
    intro j _
    exact (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
      (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i))
  have hpartial (i) (hi : i ≠ k) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (fun x => H x i) (t i) := by
    have hh := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume Finset.univ
      (fun j x => a i j x * p.2 x j)
      (fun j x => a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
      (fun j _ => hprod i j)
      (fun j _ => (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
        (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i)))
      (fun j _ => ((hd i hi).scalar_component j).scalar_mul volume (a i j)
        ((ha i j).of_le (by simp)) (hU j) (hG i j))
    apply hh.congr_on volume
    · filter_upwards with x
      intro _
      exact (hcoef x i).symm
    · filter_upwards with x
      intro _
      rfl
  let K : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k, a k j x * p.2 x j
  let V : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k,
    (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j)
  have hK : MemLp K 2 volume := memLp_finsetSum _ (fun j _ => hprod k j)
  have hV : MemLp V 2 volume := memLp_finsetSum _ (fun j _ =>
    (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
      (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k)))
  have hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K V := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume (Finset.univ.erase k)
    · intro j _
      exact hprod k j
    · intro j _
      exact (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
        (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k))
    · intro j hj
      exact (OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j)
        (hd j (Finset.mem_erase.mp hj).1)).scalar_mul volume (a k j)
          ((ha k j).of_le (by simp)) (hU j) (hG j k)
  apply normal_recovery_of_flux_decomposition hΩ hweak hH hf k t ht hpartial
    (a k k) (fun x => p.2 x k) K V (ha k k)
    (fun x => ne_of_gt (hlam.trans_le (hpos x))) (hU k) hK hV hDK
  · intro x
    rw [hcoef]
    exact (Finset.sum_erase_add Finset.univ (fun j => a k j x * p.2 x j)
      (Finset.mem_univ k)).symm.trans (add_comm _ _)
  · exact hD k k k
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlam.trans_le (hpos x)))]
    exact inv_anti₀ hlam (hpos x)

end OAI.Analysis.PDE.Weak
end
end WrapFile1273

noncomputable section WrapFile1241
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realOperatorEntry (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (i j : Fin (m + 1)) : ℝ := A (EuclideanSpace.single j 1) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realOperatorEntry_norm_le (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (i j) :
    ‖realOperatorEntry A i j‖ ≤ ‖A‖ := by
  exact (PiLp.norm_apply_le _ i).trans (by simpa using A.le_opNorm (EuclideanSpace.single j 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realOperatorEntry_apply (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i) :
    A v i = ∑ j, realOperatorEntry A i j * v j := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  change pr (∑ j, A (v j • EuclideanSpace.single j 1)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, pr, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, realOperatorEntry, mul_comm]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realOperatorEntry_diagonal_lower (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) {lam : ℝ}
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A z) z) (k) :
    lam ≤ realOperatorEntry A k k := by
  simpa [realOperatorEntry, EuclideanSpace.inner_single_right] using hell (EuclideanSpace.single k 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_realOperatorEntry
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (i j) :
    ContDiff ℝ n (fun x => realOperatorEntry (A x) i j) := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact pr.contDiff.comp (hA.clm_apply contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_realOperatorEntry
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) (i j) (x v : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    fderiv ℝ (fun y => realOperatorEntry (A y) i j) x v =
      realOperatorEntry (fderiv ℝ A x v) i j := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  have h := (pr.hasFDerivAt.comp x
    ((hA.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j 1) x))).fderiv
  change fderiv ℝ (fun y => realOperatorEntry (A y) i j) x = _ at h
  simpa [realOperatorEntry, pr] using congrArg (fun L => L v) h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realOperatorEntry_derivative_norm_le
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) (i j l) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    ‖fderiv ℝ (fun y => realOperatorEntry (A y) i j) x (Pi.single l 1)‖ ≤ ‖fderiv ℝ A x‖ := by
  rw [fderiv_realOperatorEntry A hA]
  exact (realOperatorEntry_norm_le _ i j).trans
    (by simpa [Pi.norm_single] using (fderiv ℝ A x).le_opNorm (Pi.single l 1))

end OAI.Analysis.PDE.Weak
end
end WrapFile1241

noncomputable section WrapFile1281
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_recovery_formula
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ht : ∀ i, MemLp (t i) 2 volume)
    (hpartial : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1)
      (fun x => H x i) (t i))
    (a u K v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hK : MemLp K 2 volume) (hv : MemLp v 2 volume)
    (hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K v)
    (hdecomp : ∀ x, H x k = a x * u x + K x)
    {M N : ℝ} (hDa : ∀ x, ‖fderiv ℝ a x (Pi.single k 1)‖ ≤ M)
    (hInv : ∀ x, ‖(a x)⁻¹‖ ≤ N) :
    let g := fun x => (-f x - ∑ i ∈ Finset.univ.erase k, t i x -
      v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
    MemLp g 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) u g := by
  let q : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => -f x - ∑ i ∈ Finset.univ.erase k, t i x
  obtain ⟨hq, hqweak⟩ := hweak.normal_flux_derivative hH hf k t ht (by
    intro i hi φ hφ hs hsub
    exact (hpartial i hi).scalar_identity volume φ (hφ.of_le (by simp)) hs hsub)
  have hDq : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => H x k) q :=
    hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _ (memLp_cell_component hH k) hq _ hqweak
  have hsub := hDq.scalar_sub volume (memLp_cell_component hH k) hK hq hv hDK
  have hau : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => a x * u x) (fun x => q x - v x) := by
    apply hsub.congr_on volume
    · filter_upwards with x
      intro _
      rw [hdecomp]
      ring
    · filter_upwards with x
      intro _
      rfl
  let g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
  have hDac : Continuous (fun x => fderiv ℝ a x (Pi.single k 1)) :=
    ((ha.of_le (by simp) : ContDiff ℝ 1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnum : MemLp (fun x => q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) 2 volume :=
    (hq.sub hv).sub (memLp_bounded_scalar_mul volume hDac hu hDa)
  have hg : MemLp g 2 volume := by
    have h := memLp_bounded_scalar_mul volume (ha.continuous.inv₀ hane) hnum hInv
    simpa only [g, div_eq_mul_inv, Pi.inv_apply, mul_comm] using h
  refine ⟨hg, ?_⟩
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ u g hu hg
  exact weak_division_identity (Pi.single k 1) a u (fun x => q x - v x) ha hane hu (hq.sub hv)
    (fun φ hφ hs hsub => hau.scalar_identity volume φ (hφ.of_le (by simp)) hs hsub)

end OAI.Analysis.PDE.Weak
end
end WrapFile1281

noncomputable section WrapFile1274
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.normal_gradient_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    ∃ G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m, MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) p.2 G := by
  obtain ⟨G, hG, hGD⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_diagonal_derivative hΩ hp k a ha hlam hM hD hpos
    H hH hcoef f hf hweak g hg hd
  let W : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun x => WithLp.toLp 2 (fun j => if j = k then G x else g j x k)
  have hW : MemLp W 2 volume := by
    apply MemLp.of_eval_piLp
    intro j
    by_cases hj : j = k
    · subst j
      simpa [W] using hG
    · simpa [W, hj] using memLp_cell_component (hg j) k
  refine ⟨W, hW, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.of_scalar_components (Lp.memLp p.2) hW ?_⟩
  intro j
  by_cases hj : j = k
  · subst j
    simpa [W] using hGD
  · simpa [W, hj] using
      OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j) (hd j hj)

end OAI.Analysis.PDE.Weak
end
end WrapFile1274

noncomputable section WrapFile1282
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.normal_diagonal_formula
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    let G := fun x =>
      (-f x -
        ∑ i ∈ Finset.univ.erase k, ∑ j,
          (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) -
        ∑ j ∈ Finset.univ.erase k,
          (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j) -
        fderiv ℝ (a k k) x (Pi.single k 1) * p.2 x k) / a k k x
    MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => p.2 x k) G := by
  have hU (j) : MemLp (fun x => p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hG (i j) : MemLp (fun x => g i x j) 2 volume := memLp_cell_component (hg i) j
  have hDa (i j l) : Continuous (fun x => fderiv ℝ (a i j) x (Pi.single l 1)) :=
    (((ha i j).of_le (by simp) : ContDiff ℝ 1 (a i j)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hprod (i j) : MemLp (fun x => a i j x * p.2 x j) 2 volume :=
    memLp_bounded_scalar_mul volume (ha i j).continuous (hU j) (hM i j)
  let t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun i x =>
    ∑ j, (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
  have ht (i) : MemLp (t i) 2 volume := by
    apply memLp_finsetSum
    intro j _
    exact (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
      (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i))
  have hpartial (i) (hi : i ≠ k) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (fun x => H x i) (t i) := by
    have hh := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume Finset.univ
      (fun j x => a i j x * p.2 x j)
      (fun j x => a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
      (fun j _ => hprod i j)
      (fun j _ => (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
        (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i)))
      (fun j _ => ((hd i hi).scalar_component j).scalar_mul volume (a i j)
        ((ha i j).of_le (by simp)) (hU j) (hG i j))
    apply hh.congr_on volume
    · filter_upwards with x
      intro _
      exact (hcoef x i).symm
    · filter_upwards with x
      intro _
      rfl
  let K : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k, a k j x * p.2 x j
  let V : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k,
    (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j)
  have hK : MemLp K 2 volume := memLp_finsetSum _ (fun j _ => hprod k j)
  have hV : MemLp V 2 volume := memLp_finsetSum _ (fun j _ =>
    (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
      (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k)))
  have hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K V := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume (Finset.univ.erase k)
    · intro j _
      exact hprod k j
    · intro j _
      exact (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
        (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k))
    · intro j hj
      exact (OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j)
        (hd j (Finset.mem_erase.mp hj).1)).scalar_mul volume (a k j)
          ((ha k j).of_le (by simp)) (hU j) (hG j k)
  apply normal_recovery_formula hΩ hweak hH hf k t ht hpartial
    (a k k) (fun x => p.2 x k) K V (ha k k)
    (fun x => ne_of_gt (hlam.trans_le (hpos x))) (hU k) hK hV hDK
  · intro x
    rw [hcoef]
    exact (Finset.sum_erase_add Finset.univ (fun j => a k j x * p.2 x j)
      (Finset.mem_univ k)).symm.trans (add_comm _ _)
  · exact hD k k k
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlam.trans_le (hpos x)))]
    exact inv_anti₀ hlam (hpos x)

end OAI.Analysis.PDE.Weak
end
end WrapFile1282

noncomputable section WrapFile1277
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_halfspace_gradient_weak_derivatives_on_plateau
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < x k} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) (hone : ∀ x ∈ V, η x = 1) (hVU : V ⊆ U) :
    ∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g := by
  let ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have htan : ∀ j, ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      j ≠ k → HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
    intro j
    by_cases hj : j = k
    · exact ⟨0, fun h => False.elim (h hj)⟩
    · obtain ⟨g, _, hg⟩ := local_halfspace_tangential_weak_gradient_derivative ℓ A (hA.of_le (by simp))
        hlam hΛ hD hK hAM hDA hell p hp f hU hweak η hη hs hsub hηM hηK hηL j
        (by simp [ℓ, Ne.symm hj])
      exact ⟨g, fun _ => hg⟩
  choose g hg using htan
  let Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := {x | 0 < x k} ∩ V
  have hΩ : IsOpen Ω := (isOpen_lt (continuous_const : Continuous fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m => (0 : ℝ)) (continuous_apply k)).inter hV
  have hder (j) (hj : j ≠ k) : HasWeakDirectionalDerivativeOn volume Ω (Pi.single j 1) p.2 (g j) :=
    (hg j hj).cutoff_eq_one volume hη.continuous hηM (fun x (hx : x ∈ Ω) => hone x hx.2)
  let H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m := fun x => A x (p.2 x)
  have hH : MemLp H 2 volume :=
    fieldMultiplier_memLp A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2
  have hweakH : WeakDivergenceEquation Ω H f := by
    have he := hweak.congr_ae
      (fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2)
      Filter.EventuallyEq.rfl
    exact fun φ hφ hs hsub => he φ hφ hs (fun x hx => ⟨(hsub hx).1, hVU (hsub hx).2⟩)
  obtain ⟨G, hG, hGD⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_gradient_derivative hΩ hp k
    (fun i j x => realOperatorEntry (A x) i j)
    (fun i j => contDiff_realOperatorEntry A hA i j) hlam
    (fun i j x => (realOperatorEntry_norm_le (A x) i j).trans (hAM x))
    (fun i j l x => (realOperatorEntry_derivative_norm_le A (hA.of_le (by simp)) i j l x).trans (hDA x))
    (fun x => realOperatorEntry_diagonal_lower (A x) (hell x) k)
    H hH (fun x i => realOperatorEntry_apply (A x) (p.2 x) i) f (Lp.memLp f) hweakH
    (fun j => g j) (fun j => Lp.memLp (g j)) hder
  intro j
  by_cases hj : j = k
  · subst j
    refine ⟨hG.toLp G, ?_⟩
    apply hGD.congr_on volume (Eventually.of_forall (fun _ _ => rfl))
    filter_upwards [hG.coeFn_toLp] with x hx
    exact fun _ => hx.symm
  · exact ⟨g j, hder j hj⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1277

noncomputable section WrapFile1288
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.scalar_unique
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u g h : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdg : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (hdh : HasWeakDirectionalDerivativeOn volume Ω v u h) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x = h x := by
  have hl : LocallyIntegrableOn (fun x => g x - h x) Ω volume :=
    ((hg.sub hh).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
  · filter_upwards [hz] with x hx
    exact fun hxs => sub_eq_zero.mp (hx hxs)
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have eg := hdg.scalar_identity volume φ (hφ.of_le (by simp)) hs hsub
  have eh := hdh.scalar_identity volume φ (hφ.of_le (by simp)) hs hsub
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (μ := volume) (f := fun x => φ x * g x)
    (g := fun x => φ x * h x) (hφ2.integrable_mul hg) (hφ2.integrable_mul hh)]
  have eg' : (∫ x, φ x * g x) = -(∫ x, u x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using eg
  have eh' : (∫ x, φ x * h x) = -(∫ x, u x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using eh
  rw [eg', eh', sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.vector_unique
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u g h : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdg : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (hdh : HasWeakDirectionalDerivativeOn volume Ω v u h) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x = h x := by
  have hc (j : Fin (m + 1)) := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_unique hΩ
    (memLp_cell_component hg j) (memLp_cell_component hh j)
    (hdg.scalar_component j) (hdh.scalar_component j)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  intro hxs
  ext j
  exact hx j hxs

end OAI.Analysis.PDE.Weak
end
end WrapFile1288

noncomputable section WrapFile1287
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothBounded_realOperatorEntry
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    (hA : SmoothBounded A) (i j : Fin (m+1)) :
    SmoothBounded (fun x => realOperatorEntry (A x) i j) := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let ev : (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
    ContinuousLinearMap.apply ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (EuclideanSpace.single j 1)
  exact hA.map (pr.comp ev)

end OAI.Analysis.PDE.Weak
end
end WrapFile1287

noncomputable section WrapFile1242
noncomputable section
open Set
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousLinearForm_exists_pivot (g : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ k : Fin (m+1), g (Pi.single k 1) ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hg
  ext y
  have hy : y = ∑ j, y j • Pi.single j 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hy, map_sum]
  simp only [map_smul, hn, smul_zero, Finset.sum_const_zero, zero_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_coordinate_normalizer (g : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (k : Fin (m+1)) (L : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m),
      ∀ y, (L y) k = -g y := by
  obtain ⟨k, hk⟩ := continuousLinearForm_exists_pivot g hg
  let e : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single k 1
  let p : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    ContinuousLinearMap.id ℝ _ + (-g - p).smulRight e
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    ContinuousLinearMap.id ℝ _ + ((g e)⁻¹ • (-p - g)).smulRight e
  have hA (y) : A y = y + (-g y - y k) • e := rfl
  have hB (y) : B y = y + ((g e)⁻¹ * (-y k - g y)) • e := rfl
  have he : e k = 1 := by simp [e]
  have hge : g e ≠ 0 := hk
  have hab (y) : A (B y) = y := by
    rw [hA, hB]
    simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, he, mul_one]
    have hc : - (g y + (g e)⁻¹ * (-y k - g y) * g e) -
        (y k + (g e)⁻¹ * (-y k - g y)) = -((g e)⁻¹ * (-y k - g y)) := by
      field_simp
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  have hba (y) : B (A y) = y := by
    rw [hB, hA]
    simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, he, mul_one]
    have hc : (g e)⁻¹ * (-(y k + (-g y - y k)) -
        (g y + (-g y - y k) * g e)) = -(-g y - y k) := by
      field_simp
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  let L : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    { toLinearEquiv :=
        { toLinearMap := A.toLinearMap
          invFun := B
          left_inv := hba
          right_inv := hab }
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  refine ⟨k, L, ?_⟩
  intro y
  change (A y) k = -g y
  rw [hA]
  simp only [Pi.add_apply, Pi.smul_apply, he, smul_eq_mul, mul_one]
  ring

end OAI.Analysis.PDE.Weak
end
end WrapFile1242

noncomputable section WrapFile1243
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Elliptic

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_boundary_chart
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (k : Fin (m+1)) (U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m),
      IsOpen U ∧ IsOpen V ∧ Bornology.IsBounded U ∧ Bornology.IsBounded V ∧
      0 ∈ U ∧ x ∈ V ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧ P x = 0 ∧
      MapsTo G U V ∧ MapsTo P V U ∧
      (∀ y ∈ U, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) ∧
      (∀ y ∈ U, r (G y) - r x = -y k) := by
  let g := fderiv ℝ r x
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp (OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hreg) 1
  let P₀ := OAI.Analysis.PDE.Elliptic.flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := OAI.Analysis.PDE.Elliptic.contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := OAI.Analysis.PDE.Elliptic.flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellCoordinates m)) x :=
    OAI.Analysis.PDE.Elliptic.hasFDerivAt_flatteningMap (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀, R, V, hG₀, hR, hV, hVb, hxV, hG₀0, hG₀V, hP₀U, hPG, hGP⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  obtain ⟨k, L, hL⟩ := exists_coordinate_normalizer g hreg
  let U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := L.symm ⁻¹' ball 0 R
  let G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m := fun y => G₀ (L.symm y)
  let P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m := fun z => L (P₀ z)
  have hUb : Bornology.IsBounded U := by
    apply ((isCompact_closedBall (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) R).image L.continuous).isBounded.subset
    intro y hy
    exact ⟨L.symm y, ball_subset_closedBall hy, L.apply_symm_apply y⟩
  refine ⟨k, U, V, G, P, isOpen_ball.preimage L.symm.continuous, hV, hUb, hVb,
    ?_, hxV, hG₀.comp L.symm.contDiff, L.contDiff.comp hP₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [U]
    rw [mem_preimage, map_zero]
    exact mem_ball_self hR
  · simpa only [G, map_zero] using hG₀0
  · simp only [P, hP₀x, map_zero]
  · exact fun y hy => hG₀V hy
  · intro z hz
    dsimp only [P, U]
    rw [mem_preimage, L.symm_apply_apply]
    exact hP₀U hz
  · intro y hy
    dsimp only [P, G]
    rw [hPG _ hy, L.apply_symm_apply]
  · intro z hz
    dsimp only [G, P]
    rw [L.symm_apply_apply, hGP _ hz]
  · intro y hy
    have he : g (P₀ (G₀ (L.symm y))) = r (G y) - r x :=
      OAI.Analysis.PDE.Elliptic.flatteningMap_level r x g w hw (G₀ (L.symm y))
    rw [hPG _ hy] at he
    have hn := hL (L.symm y)
    rw [L.apply_symm_apply] at hn
    linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1243

noncomputable section WrapFile1176
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]

omit [SecondCountableTopology X] [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.add_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hw : HasWeakDirectionalDerivativeOn μ Ω v w z) :
    HasWeakDirectionalDerivativeOn μ Ω v (u + w : Lp E 2 μ) (g + z : Lp E 2 μ) := by
  have hraw : HasWeakDirectionalDerivativeOn μ Ω v
      (fun x ↦ u x + w x) (fun x ↦ g x + z x) := by
    intro φ hφ hs hsub
    have hD : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDs := hs.fderiv_apply ℝ v
    have hi1 := integrable_inner_compact_test μ g hφ.continuous hs
    have hi2 := integrable_inner_compact_test μ z hφ.continuous hs
    have hi3 := integrable_inner_compact_test μ u hD hDs
    have hi4 := integrable_inner_compact_test μ w hD hDs
    simp_rw [inner_add_left]
    rw [integral_add hi1 hi2, integral_add hi3 hi4, hu φ hφ hs hsub, hw φ hφ hs hsub]
    ring
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hraw
  · filter_upwards [Lp.coeFn_add u w] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_add g z] with x hx
    exact fun _ ↦ hx.symm

omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.neg_Lp
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (-u : Lp E 2 μ) (-g : Lp E 2 μ) := by
  have hraw : HasWeakDirectionalDerivativeOn μ Ω v
      (fun x ↦ -u x) (fun x ↦ -g x) := by
    intro φ hφ hs hsub
    simp_rw [inner_neg_left, integral_neg]
    rw [hu φ hφ hs hsub]
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hraw
  · filter_upwards [Lp.coeFn_neg u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_neg g] with x hx
    exact fun _ ↦ hx.symm

omit [SecondCountableTopology X] [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.sub_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hw : HasWeakDirectionalDerivativeOn μ Ω v w z) :
    HasWeakDirectionalDerivativeOn μ Ω v (u - w : Lp E 2 μ) (g - z : Lp E 2 μ) := by
  simpa only [sub_eq_add_neg] using hu.add_Lp μ (hw.neg_Lp μ)

omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.zero_Lp (Ω : Set X) (v : X) :
    HasWeakDirectionalDerivativeOn μ Ω v (0 : Lp E 2 μ) (0 : Lp E 2 μ) := by
  have hz : HasWeakDirectionalDerivativeOn μ Ω v (fun _ : X ↦ (0 : E)) (fun _ ↦ 0) := by
    intro φ hφ hs hsub
    simp
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hz
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm

omit [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.map_Lp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g) (L : E →L[ℝ] F) :
    HasWeakDirectionalDerivativeOn μ Ω v (L.compLp u) (L.compLp g) := by
  have hr := hu.operator_apply μ (fun _ ↦ L) contDiff_const u g
  have hc (x : X) : fderiv ℝ (fun _ : X ↦ L) x = 0 :=
    (hasFDerivAt_const (c := L) x).fderiv
  have hr' : HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ L (u x)) (fun x ↦ L (g x)) := by
    simpa only [hc, zero_apply, add_zero] using hr
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hr'
  · filter_upwards [L.coeFn_compLp u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [L.coeFn_compLp g] with x hx
    exact fun _ ↦ hx.symm

end OAI.Analysis.PDE.Weak
end
end WrapFile1176

noncomputable section WrapFile1203
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def WeakRegularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, _ => True
  | k + 1, u => ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u g ∧ WeakRegularity Ω k g

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def H1Regularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : ℕ → H1Pair m → Prop
  | 0, _ => True
  | k + 1, p => ∀ i : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.1 q.1 ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 q.2 ∧ H1Regularity Ω k q

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.mono_domain {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {k : ℕ} {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hsub : Ω' ⊆ Ω) : WeakRegularity Ω' k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd.mono volume hsub, ih hg⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.pred {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω (k + 1) u) : WeakRegularity Ω k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd, ih hg⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.congr_on {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = w x) :
    WeakRegularity Ω k w := by
  cases k with
  | zero => trivial
  | succ k =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd.congr_on volume heq (Eventually.of_forall fun _ _ ↦ rfl), hg⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.add {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hw : WeakRegularity Ω k w) :
    WeakRegularity Ω k (u + w) := by
  induction k generalizing u w with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    obtain ⟨z, he, hz⟩ := hw i
    exact ⟨g + z, hd.add_Lp volume he, ih hg hz⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.neg {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) : WeakRegularity Ω k (-u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨-g, hd.neg_Lp volume, ih hg⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.sub {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hw : WeakRegularity Ω k w) :
    WeakRegularity Ω k (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    WeakRegularity Ω k (0 : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    intro i
    exact ⟨0, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.zero_Lp volume Ω (Pi.single i 1), ih⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (u : ι → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hu : ∀ i ∈ s, WeakRegularity Ω k (u i)) : WeakRegularity Ω k (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OAI.Analysis.PDE.Weak.WeakRegularity.zero (E := E) Ω k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.map
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (L : E →L[ℝ] F) :
    WeakRegularity Ω k (L.compLp u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨L.compLp g, hd.map_Lp volume L, ih hg⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Regularity.mono_domain {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {k : ℕ} {p : H1Pair m} (hp : H1Regularity Ω k p) (hsub : Ω' ⊆ Ω) :
    H1Regularity Ω' k p := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, hq, hdv, hdg, hr⟩ := hp i
    exact ⟨q, hq, hdv.mono volume hsub, hdg.mono volume hsub, ih hr⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Regularity.value {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} {p : H1Pair m}
    (hp : H1Regularity Ω k p) : WeakRegularity Ω k p.1 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, hdv, -, hr⟩ := hp i
    exact ⟨q.1, hdv, ih hr⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Regularity.gradient {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} {p : H1Pair m}
    (hp : H1Regularity Ω k p) : WeakRegularity Ω k p.2 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, -, hdg, hr⟩ := hp i
    exact ⟨q.2, hdg, ih hr⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1203

noncomputable section WrapFile1205
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.operator_mul
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : SmoothBounded A)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    WeakRegularity Ω k
      (fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi : SmoothBounded (coordinateDerivative A i) := hA.coordPartial i
    obtain ⟨D, hD⟩ := hAi.bound
    let ag := fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := hd.operator_apply volume A (hA.1.of_le (by simp)) u g
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.1.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hD)

end OAI.Analysis.PDE.Weak
end
end WrapFile1205

noncomputable section WrapFile1284
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def FunctionWeakRegularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ∃ U : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
    (∀ᵐ x ∂volume, x ∈ Ω → u x = U x) ∧ WeakRegularity Ω k U

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.function {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : WeakRegularity Ω k u) :
    FunctionWeakRegularity Ω k u := ⟨u, Eventually.of_forall (fun _ _ => rfl), hu⟩

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.congr_on {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (he : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x) : FunctionWeakRegularity Ω k v := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨U, ?_, hr⟩
  filter_upwards [hU, he] with x hx hy
  exact fun hxs => (hy hxs).symm.trans (hx hxs)

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.toLp {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (hm : MemLp u 2 volume) :
    WeakRegularity Ω k (hm.toLp u) := by
  obtain ⟨U, hU, hr⟩ := hu
  apply hr.congr_on
  filter_upwards [hU, hm.coeFn_toLp] with x hx hy
  exact fun hxs => (hx hxs).symm.trans hy.symm

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.mono_domain {Ω V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (hs : V ⊆ Ω) :
    FunctionWeakRegularity V k u := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨U, ?_, hr.mono_domain hs⟩
  filter_upwards [hU] with x hx
  exact fun hxs => hx (hs hxs)

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.add {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (hv : FunctionWeakRegularity Ω k v) : FunctionWeakRegularity Ω k (fun x => u x + v x) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨V, hV, hs⟩ := hv
  refine ⟨U + V, ?_, hr.add hs⟩
  filter_upwards [hU, hV, Lp.coeFn_add U V] with x hx hy hz
  exact fun hxs => by rw [hx hxs, hy hxs, hz]; rfl

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.neg {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) :
    FunctionWeakRegularity Ω k (fun x => -u x) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨-U, ?_, hr.neg⟩
  filter_upwards [hU, Lp.coeFn_neg U] with x hx hy
  exact fun hxs => by rw [hx hxs, hy]; rfl

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.sub {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (hv : FunctionWeakRegularity Ω k v) : FunctionWeakRegularity Ω k (fun x => u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    FunctionWeakRegularity Ω k (fun _ => (0 : E)) := by
  refine ⟨0, ?_, OAI.Analysis.PDE.Weak.WeakRegularity.zero Ω k⟩
  filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))] with x hx
  exact fun _ => hx.symm

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} (u : ι → OAI.Analysis.PDE.Variational.CellCoordinates m → E)
    (hu : ∀ i ∈ s, FunctionWeakRegularity Ω k (u i)) :
    FunctionWeakRegularity Ω k (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OAI.Analysis.PDE.Weak.FunctionWeakRegularity.zero (E := E) Ω k
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.map {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (L : E →L[ℝ] F) :
    FunctionWeakRegularity Ω k (fun x => L (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨L.compLp U, ?_, hr.map L⟩
  filter_upwards [hU, L.coeFn_compLp U] with x hx hy
  exact fun hxs => (congrArg L (hx hxs)).trans hy.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.operator_mul {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : SmoothBounded A) :
    FunctionWeakRegularity Ω k (fun x => A x (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨M, hM⟩ := hA.bound
  refine ⟨fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) U, ?_, hr.operator_mul A hA hM⟩
  filter_upwards [hU, fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) U] with x hx hy
  exact fun hxs => (congrArg (A x) (hx hxs)).trans hy.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.scalar_mul {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : FunctionWeakRegularity Ω k u)
    (a : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : SmoothBounded a) :
    FunctionWeakRegularity Ω k (fun x => a x * u x) := by
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have he := hu.operator_mul (fun x => L (a x)) (ha.map L)
  simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul] using he

end OAI.Analysis.PDE.Weak
end
end WrapFile1284

noncomputable section WrapFile1285
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.component {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hu : FunctionWeakRegularity Ω k u)
    (j : Fin (m + 1)) : FunctionWeakRegularity Ω k (fun x => u x j) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact hu.map ((ContinuousLinearMap.proj j).comp e)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem FunctionWeakRegularity.of_components {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hu : ∀ j, FunctionWeakRegularity Ω k (fun x => u x j)) :
    FunctionWeakRegularity Ω k u := by
  let L (j : Fin (m + 1)) : ℝ →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)
  have hh := OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum Finset.univ
    (fun j x => L j (u x j)) (fun j _ => (hu j).map (L j))
  apply hh.congr_on
  filter_upwards with x
  intro _
  change (∑ j, u x j • EuclideanSpace.single j 1) = u x
  ext j
  simp [Pi.single_apply]

end OAI.Analysis.PDE.Weak
end
end WrapFile1285

noncomputable section WrapFile1286
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.normal_gradient_regular
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1)) (N : ℕ)
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, SmoothBounded (a i j))
    (hinv : SmoothBounded (fun x => (a k k x)⁻¹))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i))
    (hpreg : FunctionWeakRegularity Ω N p.2) (hfreg : FunctionWeakRegularity Ω N f)
    (hgreg : ∀ i, i ≠ k → FunctionWeakRegularity Ω N (g i)) :
    ∃ G : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) p.2 G ∧
      WeakRegularity Ω N G := by
  let ν : Fin (m+1) := k
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (-f x -
      ∑ i ∈ Finset.univ.erase ν, ∑ j,
        (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) -
      ∑ j ∈ Finset.univ.erase ν,
        (a ν j x * g j x ν + fderiv ℝ (a ν j) x (Pi.single ν 1) * p.2 x j) -
      fderiv ℝ (a ν ν) x (Pi.single ν 1) * p.2 x ν) / a ν ν x
  obtain ⟨hB, hdB⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_diagonal_formula hΩ hp ν a (fun i j => (ha i j).1)
    hlam hM hD hpos H hH hcoef f hf hweak g hg hd
  have hpart (i j l) (hi : i ≠ ν) : FunctionWeakRegularity Ω N (fun x =>
      a i j x * g i x l + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) :=
    ((hgreg i hi).component l |>.scalar_mul (a i j) (ha i j)).add
      ((hpreg.component j).scalar_mul _ ((ha i j).coordPartial i))
  have ht : FunctionWeakRegularity Ω N (fun x => ∑ i ∈ Finset.univ.erase ν, ∑ j,
      (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)) := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro i hi
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro j _
    exact hpart i j j (Finset.mem_erase.mp hi).1
  have hv : FunctionWeakRegularity Ω N (fun x => ∑ j ∈ Finset.univ.erase ν,
      (a ν j x * g j x ν + fderiv ℝ (a ν j) x (Pi.single ν 1) * p.2 x j)) := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro j hj
    exact ((hgreg j (Finset.mem_erase.mp hj).1).component ν |>.scalar_mul (a ν j) (ha ν j)).add
      ((hpreg.component j).scalar_mul _ ((ha ν j).coordPartial ν))
  have hnum := ((hfreg.neg.sub ht).sub hv).sub
    ((hpreg.component ν).scalar_mul _ ((ha ν ν).coordPartial ν))
  have hBreg : FunctionWeakRegularity Ω N B := by
    have hh := hnum.scalar_mul (fun x => (a ν ν x)⁻¹) hinv
    simpa only [B, coordinateDerivative, div_eq_mul_inv, mul_comm] using hh
  let W : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun x => WithLp.toLp 2 (fun j => if j = ν then B x else g j x ν)
  have hW : MemLp W 2 volume := by
    apply MemLp.of_eval_piLp
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W, B, ν] using hB
    · simpa [W, hj] using memLp_cell_component (hg j) ν
  have hWreg : FunctionWeakRegularity Ω N W := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.of_components
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W] using hBreg
    · simpa [W, hj] using (hgreg j hj).component ν
  have hdW : HasWeakDirectionalDerivativeOn volume Ω (Pi.single ν 1) p.2 W := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.of_scalar_components (Lp.memLp p.2) hW
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W, B, ν] using hdB
    · simpa [W, hj] using OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j ν (g j) (hg j) (hd j hj)
  refine ⟨hW.toLp W, ?_, hWreg.toLp hW⟩
  apply hdW.congr_on volume (Eventually.of_forall fun _ _ => rfl)
  filter_upwards [hW.coeFn_toLp] with x hx
  exact fun _ => hx.symm

end OAI.Analysis.PDE.Weak
end
end WrapFile1286

noncomputable section WrapFile1294
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [SecondCountableTopology X] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.operator_apply_larger_domain
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω V : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hAs : tsupport A ⊆ V)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ (Ω ∩ V) v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hφΩ
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsubV : tsupport B ⊆ V := by
    apply Subset.trans ?_ hAs
    apply closure_minimal _ (isClosed_tsupport A)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero, zero_apply]
  have hBsubΩ : tsupport B ⊆ Ω := by
    apply Subset.trans ?_ hφΩ
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero]
  have hBsub : tsupport B ⊆ Ω ∩ V := fun x hx => ⟨hBsubΩ hx, hBsubV hx⟩
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D := hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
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
      inner ℝ (u x) (D x) := ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1294

noncomputable section WrapFile1206
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [SecondCountableTopology X] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.operator_apply_global
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hAs : tsupport A ⊆ Ω)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivative μ v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsub : tsupport B ⊆ Ω := by
    apply Subset.trans ?_ hAs
    apply closure_minimal _ (isClosed_tsupport A)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero, zero_apply]
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D := hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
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
      inner ℝ (u x) (D x) := ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1206

noncomputable section WrapFile1214
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_scalar_weak_derivative
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin (m + 1)) :
    HasWeakDirectionalDerivative volume (Pi.single j 1) f (coordinateDerivative f j) := by
  intro φ hφ hs
  simpa only [coordinateDerivative, RCLike.inner_apply, conj_trivial, mul_comm] using
    OAI.Analysis.PDE.Green.integral_directional_by_parts hφ hf hs (Pi.single j 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakRegularity_of_smooth_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    WeakRegularity Ω k ((hf.continuous.memLp_of_hasCompactSupport hs).toLp f) := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih =>
    intro j
    have hd := contDiff_coordinateDerivative hf j
    have hds : HasCompactSupport (coordinateDerivative f j) := hs.fderiv_apply ℝ _
    let g : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
      (hd.continuous.memLp_of_hasCompactSupport hds).toLp (coordinateDerivative f j)
    refine ⟨g, ?_, ih hd hds⟩
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume
      (smooth_scalar_weak_derivative (hf.of_le (by simp)) j).on
    · filter_upwards [(hf.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [(hd.continuous.memLp_of_hasCompactSupport hds).coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm

end OAI.Analysis.PDE.Weak
end
end WrapFile1214

noncomputable section WrapFile1295
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SupportedRegularityOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u g ∧
          SupportedRegularityOn Ω K k g

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SupportedRegularityOn.support {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularityOn Ω K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SupportedRegularityOn.add {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K k u) (hv : SupportedRegularityOn Ω K k v) :
    SupportedRegularityOn Ω K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.compact_operator_mul_on
    {Ω V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity (Ω ∩ V) k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hs : HasCompactSupport A) (hK : tsupport A ⊆ K) (hΩ : tsupport A ⊆ V)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    SupportedRegularityOn Ω K k
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero =>
    filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) u] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hM) u] with x hx
      intro hn
      rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi := contDiff_coordinateDerivative hA i
    have hAs : HasCompactSupport (coordinateDerivative A i) := hs.fderiv_apply ℝ _
    have hAsub : tsupport (coordinateDerivative A i) ⊆ tsupport A :=
      tsupport_fderiv_apply_subset ℝ _
    obtain ⟨D, hD⟩ := (smoothBounded_of_hasCompactSupport hAi hAs).bound
    let ag := fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := (hd.operator_apply_larger_domain volume A (hA.of_le (by simp)) hΩ u g)
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hs hK hΩ hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hAs
          (hAsub.trans hK) (hAsub.trans hΩ) hD)

end OAI.Analysis.PDE.Weak
end
end WrapFile1295

noncomputable section WrapFile1207
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SupportedRegularity (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume univ (Pi.single i 1) u g ∧
          SupportedRegularity K k g

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SupportedRegularity.support {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularity K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SupportedRegularity.add {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K k u) (hv : SupportedRegularity K k v) :
    SupportedRegularity K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakRegularity.compact_operator_mul
    {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hs : HasCompactSupport A) (hK : tsupport A ⊆ K) (hΩ : tsupport A ⊆ Ω)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    SupportedRegularity K k
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero =>
    filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) u] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hM) u] with x hx
      intro hn
      rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi := contDiff_coordinateDerivative hA i
    have hAs : HasCompactSupport (coordinateDerivative A i) := hs.fderiv_apply ℝ _
    have hAsub : tsupport (coordinateDerivative A i) ⊆ tsupport A :=
      tsupport_fderiv_apply_subset ℝ _
    obtain ⟨D, hD⟩ := (smoothBounded_of_hasCompactSupport hAi hAs).bound
    let ag := fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := (hd.operator_apply_global volume A (hA.of_le (by simp)) hΩ u g).on (Ω := univ)
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hs hK hΩ hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hAs
          (hAsub.trans hK) (hAsub.trans hΩ) hD)

end OAI.Analysis.PDE.Weak
end
end WrapFile1207

noncomputable section WrapFile1291
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.value_regular_of_gradient_regular
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m} (hp : p ∈ H1Zero Ω₀)
    {N : ℕ} (hgrad : WeakRegularity Ω N p.2) : WeakRegularity Ω (N + 1) p.1 := by
  intro j
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e
  refine ⟨pr.compLp p.2, ?_, hgrad.map pr⟩
  intro φ hφ hs hsub
  have he := OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j φ hφ hs
  have hleft : (∫ x, (pr.compLp p.2) x * φ x) = ∫ x, p.2 x j * φ x := by
    apply integral_congr_ae
    filter_upwards [pr.coeFn_compLp p.2] with x hx
    rw [hx]
    rfl
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hleft.trans he

end OAI.Analysis.PDE.Weak
end
end WrapFile1291

noncomputable section WrapFile1296
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def supportedDerivativeChoiceOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) := by
  classical
  exact if h : SupportedRegularityOn Ω K (k + 1) u then Classical.choose (h.2 i) else 0

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem supportedDerivativeChoiceOn_spec {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K (k + 1) u) (i : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u (supportedDerivativeChoiceOn Ω K k u i) ∧
      SupportedRegularityOn Ω K k (supportedDerivativeChoiceOn Ω K k u i) := by
  unfold supportedDerivativeChoiceOn
  rw [dite_eq_left hu]
  exact Classical.choose_spec (hu.2 i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def weakDerivativeWordOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
  | [] => u
  | i :: α => supportedDerivativeChoiceOn Ω K (k - (α.length + 1)) (weakDerivativeWordOn Ω K k u α) i

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakDerivativeWordOn_regular {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K k u) (α : List (Fin (m + 1))) (hα : α.length ≤ k) :
    SupportedRegularityOn Ω K (k - α.length) (weakDerivativeWordOn Ω K k u α) := by
  induction α with
  | nil => simpa only [weakDerivativeWordOn, List.length_nil, Nat.sub_zero] using hu
  | cons i α ih =>
    have hlt : α.length < k := hα
    have ht : α.length ≤ k := hlt.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    have hr := ih ht
    rw [heq] at hr
    exact (supportedDerivativeChoiceOn_spec hr i).2

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem supportedRegularityOn_derivative_family {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularityOn Ω K k u) :
    ∃ U : List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)), U [] = u ∧
      (∀ α, α.length ≤ k → ∀ᵐ x ∂volume, x ∉ K → U α x = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (U α) (U (i :: α))) := by
  refine ⟨weakDerivativeWordOn Ω K k u, rfl, ?_, ?_⟩
  · intro α hα
    exact (weakDerivativeWordOn_regular hu α hα).support
  · intro α hα i
    have hr := weakDerivativeWordOn_regular hu α hα.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    rw [heq] at hr
    have hd := (supportedDerivativeChoiceOn_spec hr i).1
    exact hd

end OAI.Analysis.PDE.Weak
end
end WrapFile1296

noncomputable section WrapFile1773
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_implicit_curve
    (Q : ℝ × X → Y) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (0,v₀)) (hzero : Q (0,v₀) = 0)
    (hder : ((fderiv ℝ Q (0,v₀)).comp (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible)
    {N : Set (ℝ × X)} (hN : N ∈ 𝓝 (0,v₀)) :
    ∃ v : ℝ → X, ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, (t,v t) ∈ N ∧ Q (t,v t) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v 0 := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v 0 = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun t => (t,v t)) (𝓝 0) (𝓝 (0,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with t ht he
  exact ⟨ht,he.trans hzero⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1773
