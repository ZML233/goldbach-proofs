import Mathlib

open MeasureTheory

section Helpers

private lemma sum_sq_div_two_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ j)) ≤ 12 := by
  have hident : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (((j : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ j)) =
      12 - (2 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 12) * ((1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [hident n]
  have hnonneg : 0 ≤ (2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * ((1 / 2 : ℝ) ^ n) := by positivity
  linarith

private lemma integral_Ioc_shift_sub {f : ℝ → ℝ} {T a : ℝ} (hT : 0 < T) (ha0 : 0 ≤ a) (haT : a ≤ T)
    (hf_int : IntegrableOn f (Set.Ioc 0 T)) (hf0 : ∀ t, t ≤ 0 → f t = 0) :
    (∫ t in Set.Ioc 0 T, f (t - a)) = ∫ t in Set.Ioc 0 (T - a), f t := by
  have hcomp : (∫ t in Set.Ioc 0 T, f (t - a)) = ∫ t in Set.Ioc (0 - a) (T - a), f t := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_sub_right_eq_self ((Set.Ioc (0 - a) (T - a)).indicator f) a]
    congr 1
    ext t
    simp only [Set.indicator, Set.mem_Ioc]
    by_cases h : 0 < t ∧ t ≤ T
    · have h' : 0 - a < t - a ∧ t - a ≤ T - a := ⟨by linarith, by linarith⟩
      simp [h, h']
    · have h' : ¬(0 - a < t - a ∧ t - a ≤ T - a) := fun ⟨h1, h2⟩ => h ⟨by linarith, by linarith⟩
      simp [h, h']
  rw [hcomp]
  have hunion : Set.Ioc (0 - a) (T - a) = Set.Ioc (0 - a) 0 ∪ Set.Ioc 0 (T - a) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Set.Ioc (0 - a) 0) (Set.Ioc 0 (T - a)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hint1 : IntegrableOn f (Set.Ioc (0 - a) 0) := by
    refine (integrableOn_zero (s := Set.Ioc (0 - a) 0)).congr_fun (fun t ht => ?_) measurableSet_Ioc
    exact (hf0 t ht.2).symm
  have hint2 : IntegrableOn f (Set.Ioc 0 (T - a)) :=
    hf_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith))
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have hzero : (∫ t in Set.Ioc (0 - a) 0, f t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hf0 t ht.2
  rw [hzero, zero_add]

end Helpers

theorem Conjectures.Bsd.ClosureCohomMeanScalar : (by classical exact (∀ {T J K : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (E p : ℕ → ℝ → ℝ),
    (∀ j, Measurable (E j)) →
    (∀ j t, E j t ≤ E (j + 2) t) →
    (∀ j t, E j t ∈ Set.Icc 0 J) →
    (∀ j t, t ≤ 0 → E j t = 0) →
    (∀ j, Monotone (p j)) →
    (∀ (j : ℕ) t, p j t ∈ Set.Icc 0 (K * ((j : ℝ) + 1) ^ 2)) →
    (∀ j t, t ≤ 0 → p j t = 0) →
    ∃ H : ℝ → ℝ, (∀ t, 0 ≤ H t) ∧ MeasureTheory.IntegrableOn H (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, H t) ≤ T * (2 * J + 12 * K) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)), ∀ n,
        ∑ j ∈ (Finset.range n),
          ((E (j + 2) (t - T * (1 / 2) ^ j / 8) - E j (t - T * (1 / 2) ^ j / 8)) +
            (p j (t - T * (1 / 2) ^ j / 8) - p j ((t - T * (1 / 2) ^ j / 8) - T * (1 / 2) ^ j))) ≤ H t)) := by
  classical
  intro T J K hT hK E p hE_meas hE_mono hE_Icc hE_zero hp_mono hp_Icc hp_zero
  have hJ0 : 0 ≤ J := (hE_Icc 0 0).1.trans (hE_Icc 0 0).2
  let a : ℕ → ℝ := fun j => T * (1 / 2 : ℝ) ^ j / 8
  let b : ℕ → ℝ := fun j => T * (1 / 2 : ℝ) ^ j
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j => by dsimp only [a]; positivity
  have ha_le : ∀ j, a j ≤ T := fun j => by
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [a]; nlinarith
  have ha_anti : ∀ j, a (j + 2) ≤ a j := fun j => by
    have hpow : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    dsimp only [a]; nlinarith
  let term : ℕ → ℝ → ℝ := fun j t =>
    (E (j + 2) (t - a j) - E j (t - a j)) + (p j (t - a j) - p j (t - a j - b j))
  have hterm_nonneg : ∀ j t, 0 ≤ term j t := fun j t => by
    have h1 : 0 ≤ E (j + 2) (t - a j) - E j (t - a j) := sub_nonneg.mpr (hE_mono j _)
    have h2 : 0 ≤ p j (t - a j) - p j (t - a j - b j) :=
      sub_nonneg.mpr (hp_mono j (by dsimp only [b]; linarith [show 0 ≤ T * (1 / 2 : ℝ) ^ j by positivity]))
    exact add_nonneg h1 h2
  have hterm_meas : ∀ j, Measurable (term j) := fun j => by
    have h1 : Measurable (fun t : ℝ => E (j + 2) (t - a j)) := (hE_meas (j + 2)).comp (measurable_id.sub_const _)
    have h2 : Measurable (fun t : ℝ => E j (t - a j)) := (hE_meas j).comp (measurable_id.sub_const _)
    have h3 : Measurable (fun t : ℝ => p j (t - a j)) := (hp_mono j).measurable.comp (measurable_id.sub_const _)
    have h4 : Measurable (fun t : ℝ => p j (t - a j - b j)) :=
      (hp_mono j).measurable.comp ((measurable_id.sub_const _).sub_const _)
    exact (h1.sub h2).add (h3.sub h4)
  let S : ℕ → ℝ → ℝ := fun n t => ∑ j ∈ Finset.range n, term j t
  let g : ℕ → ℝ → ENNReal := fun n t => ENNReal.ofReal (S n t)
  let G : ℝ → ENNReal := fun t => ⨆ n, g n t
  have hE_int : ∀ j, IntegrableOn (E j) (Set.Ioc 0 T) := fun j => by
    refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
      (hE_meas j).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc j t).1]
    exact (hE_Icc j t).2
  have hp_int : ∀ j, IntegrableOn (p j) (Set.Ioc 0 T) := fun j => by
    refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
      (hp_mono j).measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j t).1]
    exact (hp_Icc j t).2
  have hterm_int : ∀ j, IntegrableOn (term j) (Set.Ioc 0 T) := fun j => by
    have h1 : IntegrableOn (fun t => E (j + 2) (t - a j)) (Set.Ioc 0 T) := by
      refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
        ((hE_meas (j + 2)).comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc (j + 2) _).1]; exact (hE_Icc (j + 2) _).2
    have h2 : IntegrableOn (fun t => E j (t - a j)) (Set.Ioc 0 T) := by
      refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
        ((hE_meas j).comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc j _).1]; exact (hE_Icc j _).2
    have h3 : IntegrableOn (fun t => p j (t - a j)) (Set.Ioc 0 T) := by
      refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
        ((hp_mono j).measurable.comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j _).1]; exact (hp_Icc j _).2
    have h4 : IntegrableOn (fun t => p j (t - a j - b j)) (Set.Ioc 0 T) := by
      refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
        ((hp_mono j).measurable.comp ((measurable_id.sub_const _).sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j _).1]; exact (hp_Icc j _).2
    exact (h1.sub h2).add (h3.sub h4)
  -- Bound integral of S n on (0, T]
  have hS_int_le : ∀ n : ℕ, (∫ t in Set.Ioc 0 T, S n t) ≤ T * (2 * J + 12 * K) := by
    intro n
    have hE_part : (∑ j ∈ Finset.range n,
        ∫ t in Set.Ioc 0 T, (E (j + 2) (t - a j) - E j (t - a j))) ≤ 2 * J * T := by
      have hrewrite : ∀ j : ℕ,
          (∫ t in Set.Ioc 0 T, (E (j + 2) (t - a j) - E j (t - a j))) ≤
          (∫ t in Set.Ioc 0 (T - a (j + 2)), E (j + 2) t) - (∫ t in Set.Ioc 0 (T - a j), E j t) := by
        intro j
        have h1 : IntegrableOn (fun t => E (j + 2) (t - a j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
            ((hE_meas (j + 2)).comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc (j + 2) _).1]; exact (hE_Icc (j + 2) _).2
        have h2 : IntegrableOn (fun t => E j (t - a j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
            ((hE_meas j).comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc j _).1]; exact (hE_Icc j _).2
        rw [integral_sub h1 h2,
          integral_Ioc_shift_sub hT (ha_nonneg j) (ha_le j) (hE_int (j + 2)) (hE_zero (j + 2)),
          integral_Ioc_shift_sub hT (ha_nonneg j) (ha_le j) (hE_int j) (hE_zero j)]
        have hmono_int : (∫ t in Set.Ioc 0 (T - a j), E (j + 2) t) ≤
            ∫ t in Set.Ioc 0 (T - a (j + 2)), E (j + 2) t := by
          refine setIntegral_mono_set ((hE_int (j + 2)).mono_set (Set.Ioc_subset_Ioc_right (by linarith [ha_nonneg (j + 2)])))
            (ae_of_all _ fun t => (hE_Icc (j + 2) t).1)
            (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith [ha_anti j])))
        linarith
      let F : ℕ → ℝ := fun k => ∫ t in Set.Ioc 0 (T - a k), E k t
      have hF_nonneg : ∀ k, 0 ≤ F k := fun k =>
        setIntegral_nonneg measurableSet_Ioc fun t _ => (hE_Icc k t).1
      have hF_le : ∀ k, F k ≤ J * T := fun k => by
        calc F k ≤ ∫ _t in Set.Ioc 0 (T - a k), J :=
              setIntegral_mono_on ((hE_int k).mono_set (Set.Ioc_subset_Ioc_right (by linarith [ha_nonneg k])))
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                (fun t _ => (hE_Icc k t).2)
          _ = (T - a k) * J := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [ha_le k]), sub_zero]
          _ ≤ J * T := by nlinarith [ha_nonneg k]
      have htele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (F (j + 2) - F j) ≤ F k + F (k + 1) := by
        intro k
        induction k with
        | zero => simp; linarith [hF_nonneg 0, hF_nonneg 1]
        | succ k ih =>
          rw [Finset.sum_range_succ]
          linarith [hF_nonneg k]
      calc ∑ j ∈ Finset.range n, ∫ t in Set.Ioc 0 T, (E (j + 2) (t - a j) - E j (t - a j))
          ≤ ∑ j ∈ Finset.range n, (F (j + 2) - F j) := Finset.sum_le_sum fun j _ => hrewrite j
        _ ≤ F n + F (n + 1) := htele n
        _ ≤ J * T + J * T := add_le_add (hF_le n) (hF_le (n + 1))
        _ = 2 * J * T := by ring
    have hp_part : (∑ j ∈ Finset.range n,
        ∫ t in Set.Ioc 0 T, (p j (t - a j) - p j (t - a j - b j))) ≤ 12 * K * T := by
      have hp_term : ∀ j : ℕ,
          (∫ t in Set.Ioc 0 T, (p j (t - a j) - p j (t - a j - b j))) ≤
          K * ((j : ℝ) + 1) ^ 2 * b j := by
        intro j
        have h3 : IntegrableOn (fun t => p j (t - a j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
            ((hp_mono j).measurable.comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j _).1]; exact (hp_Icc j _).2
        have h4 : IntegrableOn (fun t => p j (t - a j - b j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
            ((hp_mono j).measurable.comp ((measurable_id.sub_const _).sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j _).1]; exact (hp_Icc j _).2
        rw [integral_sub h3 h4,
          integral_Ioc_shift_sub hT (ha_nonneg j) (ha_le j) (hp_int j) (hp_zero j)]
        have hshift2 : (∫ t in Set.Ioc 0 T, p j (t - a j - b j)) =
            ∫ t in Set.Ioc 0 (max 0 (T - a j - b j)), p j t := by
          by_cases hle : a j + b j ≤ T
          · rw [max_eq_right (by linarith)]
            have heq : (fun t => p j (t - a j - b j)) = fun t => p j (t - (a j + b j)) := by
              ext t; congr 1; ring
            rw [heq, integral_Ioc_shift_sub hT (by linarith [ha_nonneg j, show 0 ≤ b j by dsimp only [b]; positivity]) hle (hp_int j) (hp_zero j)]
            congr 1; ext t; simp [sub_sub]
          · push Not at hle
            rw [max_eq_left (by linarith), Set.Ioc_self, setIntegral_empty]
            refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hp_zero j _ (by linarith [ht.2])
        rw [hshift2]
        let c : ℝ := max 0 (T - a j - b j)
        have hc_le : c ≤ T - a j := max_le (by linarith [ha_le j]) (by dsimp only [b]; linarith [show 0 ≤ T * (1 / 2 : ℝ) ^ j by positivity])
        have hunion : Set.Ioc 0 (T - a j) = Set.Ioc 0 c ∪ Set.Ioc c (T - a j) :=
          (Set.Ioc_union_Ioc_eq_Ioc (le_max_left _ _) hc_le).symm
        have hdisj : Disjoint (Set.Ioc 0 c) (Set.Ioc c (T - a j)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hint_a : IntegrableOn (p j) (Set.Ioc 0 c) :=
          (hp_int j).mono_set (Set.Ioc_subset_Ioc_right (by linarith [ha_nonneg j]))
        have hint_b : IntegrableOn (p j) (Set.Ioc c (T - a j)) :=
          (hp_int j).mono_set (Set.Ioc_subset_Ioc (le_max_left _ _) (by linarith [ha_nonneg j]))
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_a hint_b, add_sub_cancel_left]
        calc (∫ t in Set.Ioc c (T - a j), p j t)
            ≤ ∫ _t in Set.Ioc c (T - a j), K * ((j : ℝ) + 1) ^ 2 :=
              setIntegral_mono_on hint_b (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                (fun t _ => (hp_Icc j t).2)
          _ = (T - a j - c) * (K * ((j : ℝ) + 1) ^ 2) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc_le]
          _ ≤ b j * (K * ((j : ℝ) + 1) ^ 2) := by
              have hlen : T - a j - c ≤ b j := by linarith [le_max_right 0 (T - a j - b j)]
              exact mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = K * ((j : ℝ) + 1) ^ 2 * b j := by ring
      calc ∑ j ∈ Finset.range n, ∫ t in Set.Ioc 0 T, (p j (t - a j) - p j (t - a j - b j))
          ≤ ∑ j ∈ Finset.range n, (K * ((j : ℝ) + 1) ^ 2 * b j) :=
            Finset.sum_le_sum fun j _ => hp_term j
        _ = K * T * ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [b]; ring
        _ ≤ K * T * 12 := mul_le_mul_of_nonneg_left (sum_sq_div_two_pow_le n) (by positivity)
        _ = 12 * K * T := by ring
    have hS_int_all : ∀ m, IntegrableOn (S m) (Set.Ioc 0 T) := by
      intro m
      induction m with
      | zero => simpa [S] using (integrableOn_zero (s := Set.Ioc 0 T))
      | succ m ih =>
        have heq : S (m + 1) = fun t => S m t + term m t := by ext t; simp [S, Finset.sum_range_succ]
        rw [heq]; exact ih.add (hterm_int m)
    have hsum_int : (∫ t in Set.Ioc 0 T, S n t) =
        (∑ j ∈ Finset.range n, ∫ t in Set.Ioc 0 T, (E (j + 2) (t - a j) - E j (t - a j))) +
        (∑ j ∈ Finset.range n, ∫ t in Set.Ioc 0 T, (p j (t - a j) - p j (t - a j - b j))) := by
      have hS_eq : ∀ m, (∫ t in Set.Ioc 0 T, S m t) = ∑ j ∈ Finset.range m, ∫ t in Set.Ioc 0 T, term j t := by
        intro m
        induction m with
        | zero => simp [S]
        | succ m ih =>
          have heq : S (m + 1) = fun t => S m t + term m t := by ext t; simp [S, Finset.sum_range_succ]
          rw [heq, integral_add (hS_int_all m) (hterm_int m), ih, Finset.sum_range_succ]
      rw [hS_eq n, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h12 : IntegrableOn (fun t => E (j + 2) (t - a j) - E j (t - a j)) (Set.Ioc 0 T) := by
        have h1 : IntegrableOn (fun t => E (j + 2) (t - a j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
            ((hE_meas (j + 2)).comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc (j + 2) _).1]; exact (hE_Icc (j + 2) _).2
        have h2 : IntegrableOn (fun t => E j (t - a j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := J) (hs := measure_Ioc_lt_top.ne))
            ((hE_meas j).comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_Icc j _).1]; exact (hE_Icc j _).2
        exact h1.sub h2
      have h34 : IntegrableOn (fun t => p j (t - a j) - p j (t - a j - b j)) (Set.Ioc 0 T) := by
        have h3 : IntegrableOn (fun t => p j (t - a j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
            ((hp_mono j).measurable.comp (measurable_id.sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j _).1]; exact (hp_Icc j _).2
        have h4 : IntegrableOn (fun t => p j (t - a j - b j)) (Set.Ioc 0 T) := by
          refine Integrable.mono' (integrableOn_const (C := K * ((j : ℝ) + 1) ^ 2) (hs := measure_Ioc_lt_top.ne))
            ((hp_mono j).measurable.comp ((measurable_id.sub_const _).sub_const _)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_Icc j _).1]; exact (hp_Icc j _).2
        exact h3.sub h4
      exact integral_add h12 h34
    rw [hsum_int]
    linarith
  have hg_mono : Monotone g := by
    intro m n hmn t
    refine ENNReal.ofReal_le_ofReal ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun j _ _ => hterm_nonneg j t
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    (Finset.measurable_sum _ fun j _ => hterm_meas j).ennreal_ofReal
  have hG_lint : (∫⁻ t in Set.Ioc 0 T, G t) ≤ ENNReal.ofReal (T * (2 * J + 12 * K)) := by
    have hmct := lintegral_iSup hg_meas hg_mono (μ := volume.restrict (Set.Ioc 0 T))
    change (∫⁻ t in Set.Ioc 0 T, ⨆ n, g n t) ≤ _
    rw [hmct]
    refine iSup_le fun n => ?_
    have hS_int : IntegrableOn (S n) (Set.Ioc 0 T) := by
      induction n with
      | zero => simpa [S] using (integrableOn_zero (s := Set.Ioc 0 T))
      | succ m ih =>
        have heq : S (m + 1) = fun t => S m t + term m t := by ext t; simp [S, Finset.sum_range_succ]
        rw [heq]; exact ih.add (hterm_int m)
    have hS_nn : ∀ t, 0 ≤ S n t := fun t => Finset.sum_nonneg fun j _ => hterm_nonneg j t
    rw [← ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all _ hS_nn)]
    exact ENNReal.ofReal_le_ofReal (hS_int_le n)
  have hG_lt_top : (∫⁻ t in Set.Ioc 0 T, G t) < ⊤ :=
    lt_of_le_of_lt hG_lint ENNReal.ofReal_lt_top
  let H : ℝ → ℝ := fun t => (G t).toReal
  have hH_meas : Measurable H := (Measurable.iSup hg_meas).ennreal_toReal
  have hH_nn : ∀ t, 0 ≤ H t := fun _ => ENNReal.toReal_nonneg
  have hG_ae_lt : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), G t < ⊤ :=
    ae_lt_top (Measurable.iSup hg_meas) hG_lt_top.ne
  have hH_int : IntegrableOn H (Set.Ioc 0 T) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hH_nn)]
    have hcongr : (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (H t)) = ∫⁻ t in Set.Ioc 0 T, G t := by
      refine lintegral_congr_ae ?_
      filter_upwards [hG_ae_lt] with t ht
      exact ENNReal.ofReal_toReal ht.ne
    rw [hcongr]
    exact hG_lt_top
  refine ⟨H, hH_nn, hH_int, ?_, ?_⟩
  · have hle : ENNReal.ofReal (∫ t in Set.Ioc 0 T, H t) ≤ ENNReal.ofReal (T * (2 * J + 12 * K)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn)]
      have hcongr : (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (H t)) = ∫⁻ t in Set.Ioc 0 T, G t := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG_ae_lt] with t ht
        exact ENNReal.ofReal_toReal ht.ne
      rw [hcongr]
      exact hG_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  · filter_upwards [hG_ae_lt] with t ht n
    have hle : g n t ≤ G t := le_iSup (fun k => g k t) n
    have h1 := ENNReal.toReal_mono ht.ne hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hterm_nonneg j t)] at h1
