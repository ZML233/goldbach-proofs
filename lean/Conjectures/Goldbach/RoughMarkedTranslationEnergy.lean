import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Whole
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Absolute
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Bound
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Dyadic
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Signed

/- Continuous isometry and absolute and signed mass arguments by the Astra team.
   Energy and dyadic estimates by the Sol team. The marked decomposition pairs
   subsets with and without the marked coordinate, and then sums nonnegative
   integrals before recovering the signed result. -/
open MeasureTheory Finset HingeSpace QMark
open scoped Classical
local instance fibersRoughMarkedTranslationEnergy : MeasurableSpace HingeSpace.Ω := HingeSpace.fibers

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughMarkedTranslationEnergy : (by
  classical
  exact
    let lift := fun (k : ℕ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else 1 - ∑ j, y j
    let mass := fun (k : ℕ) (F : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k y
      if ∀ i, 0 < x i then F x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let D := Set.Icc (0:ℝ) 1
    ∀ (f g : ℝ → ℝ) (d : ℝ), 0 < d → d ≤ 1/25 → ContinuousOn f D →
      MeasureTheory.IntegrableOn g D →
      MeasureTheory.IntegrableOn (fun t => (g t)^2) D →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        f t - f s = ∫ u in Set.Icc s t, g u) →
    let U := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (∫ v in Set.Icc (∑ i ∈ J, x i) 1, f v)
    let h := fun t : ℝ => 1 / (t * Real.sqrt t)
    let b := fun t : ℝ => max (h t - h d) 0
    let W := fun (k : ℕ) (x : Fin (k+1) → ℝ) => h d + ∑ i, b (x i)
    let K := fun t : ℝ => ∫ v in Set.Icc 0 (1-t), (f (v+t) - f v)^2
    let E := ∫ t in D, (f t)^2
    let J := ∫ t in D, (g t)^2
    let R := fun t : ℝ => b t * K t / t
    let Q := h d * E + ∫ t in Set.Icc 0 d, R t
    let H := fun k => mass k (fun x => (U k x)^2 * W k x)
    let A := fun k => mass k (U k)
    (∀ k, MeasureTheory.Integrable (H k) ∧ MeasureTheory.Integrable (A k)) ∧
    MeasureTheory.IntegrableOn R (Set.Icc 0 d) ∧
    HasSum (fun k => ∫ y, H k y) Q ∧
    Q ≤ h d * E + 3 / 2 * Real.sqrt d * J ∧
    Summable (fun k => ∫ y, |A k y|) ∧
    HasSum (fun k => ∫ y, A k y) (f 0)) := by
  intro lift mass box f g d hd hd1 hf hg hg2 hft V h b W K E J R Q H A
  have he (k : ℕ) (y : Fin k → ℝ) (hx : ∀ i, 0 < up k 1 y i) :
      V k (up k 1 y) = U f k (up k 1 y) := by
    have hz := empty_diff k (∫ v in Set.Icc 0 1, f v)
    change (∑ L ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^L.card * (∫ v in Set.Icc (∑ i ∈ L, up k 1 y i) 1, f v)) = _
    rw [← zero_add (U f k (up k 1 y)), ← hz, U, ← sum_add_distrib]
    refine sum_congr rfl fun L _ => ?_
    have hr := subRange hx L
    rw [totalUp] at hr
    rw [← adjoining hf hr.1 hr.2 le_rfl]
    ring
  have hH : H = HH f d := by
    funext k y
    change HingeSpace.mass k 1 (fun x => (V k x)^2 * QMark.W d k x) y = _
    unfold HH HingeSpace.mass
    dsimp
    split_ifs with hx
    · rw [he k y hx]
    · rfl
  have hA : A = QMark.A f := by
    funext k y
    change HingeSpace.mass k 1 (V k) y = _
    unfold QMark.A HingeSpace.mass
    dsimp
    split_ifs with hx
    · rw [he k y hx]
    · rfl
  obtain ⟨hi, hb⟩ := energy hd hd1 hf hg hg2 hft
  obtain ⟨hh, hs⟩ := whole hf hd hd1 hi
  have ha := absolute hf hd hd1 hh (dyadic hd hd1)
  rw [hH,hA]
  exact ⟨fun k => ⟨(slices hh).1 k, (slices ha).1 k⟩, hi, hs, add_le_add_right hb _,
    (slices ha.abs).2.summable, signed hf ha⟩
