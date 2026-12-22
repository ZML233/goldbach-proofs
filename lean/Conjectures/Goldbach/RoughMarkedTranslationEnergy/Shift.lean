import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Core

noncomputable section
open Finset MeasureTheory HingeSpace Filter
open scoped Classical ENNReal Topology
namespace QMark

def delta (f : ℝ → ℝ) (t v : ℝ) := f v - f (v+t)

lemma cdelta {f : ℝ → ℝ} (hf : ContinuousOn f D) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (delta f t) (Set.Icc 0 (1-t)) := by
  unfold delta
  refine (hf.mono (Set.Icc_subset_Icc le_rfl (sub_le_self _ ht))).sub
    (hf.comp (f := fun v => v+t) (by fun_prop) ?_)
  intro x hx
  exact ⟨add_nonneg hx.1 ht, (le_sub_iff_add_le.mp hx.2)⟩

private lemma shiftPrim {f : ℝ → ℝ} (hf : ContinuousOn f D) {t z : ℝ}
    (ht : 0 ≤ t) (hz : z ∈ Set.Icc 0 (1-t)) :
    (∫ v in Set.Icc 0 z, delta f t v) =
    (∫ v in Set.Icc 0 z, f v) - (∫ v in Set.Icc t (t+z), f v) := by
  have hz1 := le_sub_iff_add_le.mp hz.2
  have hh : ContinuousOn (fun v => f (v+t)) (Set.Icc 0 z) :=
    hf.comp (f := fun v => v+t) (by fun_prop)
      (fun _ hx => ⟨add_nonneg hx.1 ht, (add_le_add_left hx.2 t).trans hz1⟩)
  have h0 : ContinuousOn f (Set.Icc 0 z) :=
    hf.mono (Set.Icc_subset_Icc le_rfl (hz.2.trans (sub_le_self _ ht)))
  unfold delta
  rw [integral_sub h0.integrableOn_Icc hh.integrableOn_Icc]
  congr 1
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hz.1, intervalIntegral.integral_comp_add_right,
    zero_add, add_comm z t, intervalIntegral.integral_of_le (le_add_of_nonneg_right hz.1)]

lemma diffU {f : ℝ → ℝ} (hf : ContinuousOn f D) (k : ℕ)
    (x : Fin (k+1) → ℝ) (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 < t)
    (hs : ∑ i, x i = 1 - t) :
    U f (k+1) (Fin.cons t x) = U (delta f t) k x := by
  have hu : (univ : Finset (Fin (k+2))) =
      insert 0 ((univ : Finset (Fin (k+1))).image Fin.succ) := by
    ext i
    cases i using Fin.cases <;> simp
  have h0 : (0 : Fin (k+2)) ∉ (univ : Finset (Fin (k+1))).image Fin.succ := by simp
  unfold U
  rw [hu, sum_powerset_insert h0, powerset_image,
    sum_image (image_injective (Fin.succ_injective (k+1))).injOn,
    sum_image (image_injective (Fin.succ_injective (k+1))).injOn, ← sum_add_distrib]
  have he := empty_diff k (∫ v in Set.Icc 0 t, f v)
  have e : (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (-(∫ v in Set.Icc 0 (∑ i ∈ J, x i), delta f t v))) =
      (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (-(∫ v in Set.Icc 0 (∑ i ∈ J, x i), delta f t v))) +
        ∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
          (-1:ℝ)^J.card * (∫ v in Set.Icc 0 t, f v) := by rw [he, add_zero]
  rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  have hj : (0 : Fin (k+2)) ∉ J.image Fin.succ := by simp
  have hr := subRange hx J
  rw [hs] at hr
  rw [sum_insert hj, card_insert_of_notMem hj, card_image_of_injective _ (Fin.succ_injective (k+1)),
    sum_image (Fin.succ_injective (k+1)).injOn, pow_succ, shiftPrim hf ht.le hr]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have ha := adjoining hf ht.le (le_add_of_nonneg_right hr.1)
    (show t + (∑ i ∈ J, x i) ≤ 1 by rw [add_comm]; exact le_sub_iff_add_le.mp hr.2)
  rw [← ha]
  ring

lemma consUp (k : ℕ) (t : ℝ) (y : Fin k → ℝ) :
    up (k+1) 1 (Fin.cons t y) = Fin.cons t (up k (1-t) y) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [up]
  | succ i =>
    simp only [Fin.cons_succ,up,Fin.val_succ,Nat.succ_lt_succ_iff]
    split_ifs with hi
    · change (Fin.cons t y : Fin (k+1) → ℝ) (Fin.succ (⟨i.val,hi⟩ : Fin k)) = _
      rw [Fin.cons_succ]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_succ,Fin.cons_zero]
      ring

end QMark
