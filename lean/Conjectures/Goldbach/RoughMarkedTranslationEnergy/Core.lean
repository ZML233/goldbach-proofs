import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Defs

noncomputable section
open Finset MeasureTheory HingeSpace Filter
open scoped Classical ENNReal Topology
namespace QMark

lemma totalUp {k : ℕ} (u : ℝ) (y : Fin k → ℝ) : ∑ i, up k u y i = u := by
  rw [Fin.sum_univ_castSucc]
  simp [up]

lemma subRange {k : ℕ} {x : Fin (k+1) → ℝ} (hx : ∀ i, 0 < x i)
    (J : Finset (Fin (k+1))) : (∑ i ∈ J, x i) ∈ Set.Icc 0 (∑ i, x i) :=
  ⟨sum_nonneg (fun i _ => (hx i).le),
   sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hx i).le⟩

lemma upMeas (k : ℕ) (u : ℝ) : Measurable (up k u) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [up]
  split <;> fun_prop

lemma massMeas {k : ℕ} {F : (Fin (k+1) → ℝ) → ℝ} (hF : Measurable F) :
    Measurable (mass k 1 F) := by
  have ht : MeasurableSet {y | ∀ i, 0 < up k 1 y i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp (upMeas _ _))
  apply Measurable.ite ht _ measurable_const
  exact (hF.comp (upMeas k 1)).div (measurable_const.mul
    (Finset.measurable_prod univ (f := fun (i : Fin (k+1)) (y : Fin k → ℝ) => up k 1 y i) fun i _ => (measurable_pi_apply i).comp (upMeas k 1)))

def cutU (f : ℝ → ℝ) (k : ℕ) (x : Fin (k+1) → ℝ) :=
  ∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
    (-1:ℝ)^J.card * (-(∫ v in Set.Icc 0 (min 1 (max 0 (∑ i ∈ J, x i))), f v))

lemma cutMeas {f : ℝ → ℝ} (hf : ContinuousOn f D) (k : ℕ) :
    Measurable (cutU f k) := by
  have ht : ContinuousOn (fun x => ∫ z in Set.Icc 0 x, f z) D :=
    intervalIntegral.continuousOn_primitive_Icc hf.integrableOn_Icc
  apply Continuous.measurable
  refine continuous_finsetSum _ fun J _ => continuous_const.mul (Continuous.neg ?_)
  exact ht.comp_continuous (f := fun x : Fin (k+1) → ℝ => min 1 (max 0 (∑ i ∈ J, x i)))
    (by fun_prop) fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma massCut (f : ℝ → ℝ) (k : ℕ) (F : (Fin (k+1) → ℝ) → ℝ → ℝ) :
    mass k 1 (fun x => F x (U f k x)) = mass k 1 (fun x => F x (cutU f k x)) := by
  funext y
  unfold mass
  dsimp
  split_ifs with hx
  · have eq : U f k (up k 1 y) = cutU f k (up k 1 y) := by
      apply sum_congr rfl
      intro J _
      have hj := subRange hx J
      rw [totalUp] at hj
      rw [max_eq_right hj.1,min_eq_right hj.2]
    rw [eq]
  · rfl

lemma Ameas {f : ℝ → ℝ} (hf : ContinuousOn f D) (k : ℕ) : Measurable (A f k) := by
  unfold A
  rw [massCut f k (fun _ z => z)]
  exact massMeas (cutMeas hf k)

lemma bmeas (d : ℝ) : Measurable (b d) := by unfold b h; fun_prop

lemma Wmeas (d : ℝ) (k : ℕ) : Measurable (W d k) :=
  measurable_const.add (Finset.measurable_sum univ (f := fun (i : Fin (k+1)) (x : Fin (k+1) → ℝ) => b d (x i)) fun i _ => (bmeas d).comp (measurable_pi_apply i))

lemma hpos {t : ℝ} (ht : 0 < t) : 0 < h t := by unfold h; positivity

lemma wpos {d : ℝ} (hd : 0 < d) (k : ℕ) (x : Fin (k+1) → ℝ) : 0 < W d k x :=
  lt_of_lt_of_le (hpos hd) (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _))

lemma massNN {k : ℕ} {u : ℝ} {F : (Fin (k+1) → ℝ) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (y : Fin k → ℝ) : 0 ≤ mass k u F y := by
  unfold mass
  dsimp
  split_ifs with hp
  · exact div_nonneg (hF _) (mul_nonneg (by positivity)
      (prod_nonneg fun i _ => (hp i).le))
  · exact le_rfl

lemma adjoining {f : ℝ → ℝ} (hf : ContinuousOn f D) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ v in Set.Icc 0 s, f v) + (∫ v in Set.Icc s t, f v) = ∫ v in Set.Icc 0 t, f v := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
    ← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le (hs.trans hst)]
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact (hf.mono (Set.Icc_subset_Icc le_rfl (hst.trans ht))).intervalIntegrable_of_Icc hs
  · exact (hf.mono (Set.Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst

end QMark
