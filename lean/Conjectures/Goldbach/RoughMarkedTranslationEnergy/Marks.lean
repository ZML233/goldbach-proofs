import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Slice

noncomputable section
open Finset MeasureTheory HingeSpace Filter
open scoped Classical ENNReal Topology
namespace QMark

lemma segInt {f : ℝ → ℝ} (hf : ContinuousOn f D) (d : ℝ) (k : ℕ) :
    ∑ i, mkVal f d (k+1) i = ∫⁻ t, part f d k t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hz (i : Fin (k+2)) : mkVal f d (k+1) i = mkVal f d (k+1) 0 :=
    (mkLast hf d _ i).trans (mkLast hf d _ 0).symm
  have hsum : ∑ i, mkVal f d (k+1) i =
      ENNReal.ofReal (((k+2 : ℕ) : ℝ)) * mkVal f d (k+1) 0 := by
    simp_rw [hz]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_natCast]
  let g := fun y => ENNReal.ofReal (marked f d (k+1) 0 y)
  have eq (q : ℝ × (Fin k → ℝ)) : ENNReal.ofReal (segment f d k q) =
      ENNReal.ofReal (((k+2 : ℕ) : ℝ)) * g (e.symm q) := by
    have hq : e.symm q = Fin.cons q.1 q.2 := Fin.insertNth_zero' q.1 q.2
    rw [hq, segment, ENNReal.ofReal_mul (by positivity)]
  have hv : mkVal f d (k+1) 0 = ∫⁻ q, g (e.symm q) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding g).symm
  have ht : (∫⁻ q, ENNReal.ofReal (segment f d k q)) = ∫⁻ t, part f d k t := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod _ (segMeas hf d k).ennreal_ofReal.aemeasurable
  rw [hsum, hv, ← ht]
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma segBase (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1/25) :
    ∑ i, mkVal f d 0 i = 0 := by
  apply sum_eq_zero
  intro i _
  have hz (y : Fin 0 → ℝ) : marked f d 0 i y = 0 := by
    have he : up 0 1 y i = 1 := by simp [up]
    simp [marked,mass,he,bzero hd (show d ≤ 1 by linarith)]
  simp [mkVal,hz]

lemma rNN (f : ℝ → ℝ) (d : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R f d t :=
  div_nonneg (mul_nonneg (le_max_right _ _) (integral_nonneg (fun _ => sq_nonneg _))) ht

lemma allMarks {f : ℝ → ℝ} (hf : ContinuousOn f D) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1/25) (hi : IntegrableOn (R f d) (Set.Icc 0 d)) :
    ∑' k, (∑ i, mkVal f d k i) = ENNReal.ofReal (∫ t in Set.Icc 0 d, R f d t) := by
  have hm (k : ℕ) : Measurable (part f d k) :=
    (segMeas hf d k).ennreal_ofReal.lintegral_prod_right'
  rw [tsum_eq_zero_add' CompleteLattice.summable,segBase f hd hd1,zero_add]
  simp_rw [segInt hf d]
  rw [← lintegral_tsum (fun k => (hm k).aemeasurable), integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hi.mono_set Set.Ioc_subset_Icc_self) _,
    ← lintegral_indicator measurableSet_Ioc]
  · apply lintegral_congr
    intro t
    by_cases ht : t ∈ Set.Ioc 0 d
    · rw [Set.indicator_of_mem ht, partSum hf hd1 t ht]
    · rw [Set.indicator_of_notMem ht]
      simp [part,segOff hd f _ ht]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using rNN f d ht.1.le

end QMark
