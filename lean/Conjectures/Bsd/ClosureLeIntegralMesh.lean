import Mathlib

namespace BsdMeshAux

private lemma integral_mesh (x : ℕ → ℝ) {v : ℝ} (hv : 0 < v) (a : ℝ) :
    ∀ m : ℕ,
      MeasureTheory.IntegrableOn (fun t : ℝ => x ⌊(t - a) * v⌋₊)
        (Set.Ico a (a + (m : ℝ) / v)) ∧
      (∫ t in Set.Ico a (a + (m : ℝ) / v), x ⌊(t - a) * v⌋₊) =
        (∑ i ∈ Finset.range m, x i) / v := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : a ≤ a + (m : ℝ) / v := by
      have : 0 ≤ (m : ℝ) / v := div_nonneg (Nat.cast_nonneg _) hv.le
      linarith
    have h2 : a + (m : ℝ) / v ≤ a + ((m + 1 : ℕ) : ℝ) / v := by
      have : (m : ℝ) / v ≤ ((m : ℝ) + 1) / v := by
        exact div_le_div_of_nonneg_right (by linarith) hv.le
      push_cast
      linarith
    have hunion : Set.Ico a (a + ((m + 1 : ℕ) : ℝ) / v) =
        Set.Ico a (a + (m : ℝ) / v) ∪ Set.Ico (a + (m : ℝ) / v) (a + ((m + 1 : ℕ) : ℝ) / v) :=
      (Set.Ico_union_Ico_eq_Ico h1 h2).symm
    have hdisj : Disjoint (Set.Ico a (a + (m : ℝ) / v))
        (Set.Ico (a + (m : ℝ) / v) (a + ((m + 1 : ℕ) : ℝ) / v)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
    have hconst : Set.EqOn (fun t : ℝ => x ⌊(t - a) * v⌋₊) (fun _ => x m)
        (Set.Ico (a + (m : ℝ) / v) (a + ((m + 1 : ℕ) : ℝ) / v)) := by
      intro t ht
      have hge : (m : ℝ) ≤ (t - a) * v := by
        have ht1 : (m : ℝ) / v ≤ t - a := by linarith [ht.1]
        exact (div_le_iff₀ hv).mp ht1
      have hlt : (t - a) * v < (m : ℝ) + 1 := by
        have ht2 : t - a < ((m : ℝ) + 1) / v := by
          have := ht.2
          push_cast at this
          linarith
        exact (lt_div_iff₀ hv).mp ht2
      have hfl : ⌊(t - a) * v⌋₊ = m :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hge)).mpr ⟨hge, hlt⟩
      simp [hfl]
    have hint_step : MeasureTheory.IntegrableOn (fun t : ℝ => x ⌊(t - a) * v⌋₊)
        (Set.Ico (a + (m : ℝ) / v) (a + ((m + 1 : ℕ) : ℝ) / v)) :=
      (MeasureTheory.integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun hconst.symm
        measurableSet_Ico
    rw [hunion]
    constructor
    · exact ih.1.union hint_step
    · rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ico ih.1 hint_step, ih.2]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico hconst]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le h2]
      rw [Finset.sum_range_succ, add_div]
      push_cast
      have hv0 : v ≠ 0 := hv.ne'
      field_simp
      ring

end BsdMeshAux

theorem Conjectures.Bsd.ClosureLeIntegralMesh : (by classical exact ∀ (x : ℕ → ℕ → ℝ) {v : ℕ → ℝ}, (∀ n, 0 < v n) → ∀ (m : ℕ → ℕ) {a b : ℝ}, (∀ n, a + m n / v n = b) → ∀ {f : ℝ → ℝ}, MeasureTheory.IntegrableOn f (Set.Ico a b) → ∀ {c : ℕ → ℝ} {C : ℝ}, Filter.Tendsto c Filter.atTop (nhds C) → (∀ n, c n ≤ (∑ i ∈ Finset.range (m n), x n i) / v n) → (∀ t, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ i ≥ ⌊(t - a) * v n⌋₊, x n i ≤ f t + ε) → C ≤ ∫ t, f t ∂(MeasureTheory.volume.restrict (Set.Ico a b))) := by
  classical
  intro x v hv m a b hab f hf c C hc hcm hi
  let μ := MeasureTheory.volume.restrict (Set.Ico a b)
  let g : ℕ → ℝ → ℝ := fun n t => x n ⌊(t - a) * v n⌋₊
  have hgl : ∀ n : ℕ, MeasureTheory.Integrable (g n) μ ∧ c n ≤ ∫ t, g n t ∂μ := by
    intro n
    have hmesh := BsdMeshAux.integral_mesh (x n) (hv n) a (m n)
    rw [hab n] at hmesh
    exact ⟨hmesh.1, (hcm n).trans_eq hmesh.2.symm⟩
  let F : ℕ → ℝ → ℝ := fun n t => max (g n t) (f t)
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) μ := fun n => (hgl n).1.sup hf
  have h_top : ∀ᶠ n in Filter.atTop, ∀ t : ℝ, g n t ≤ f a + 1 := by
    filter_upwards [hi a 1 one_pos] with n hn t
    have h0 : ⌊(a - a) * v n⌋₊ = 0 := by simp
    rw [h0] at hn
    exact hn ⌊(t - a) * v n⌋₊ (Nat.zero_le _)
  have hbound_int : MeasureTheory.Integrable (fun t : ℝ => |f a + 1| + ‖f t‖) μ := by
    have : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by simp [μ]⟩
    exact (MeasureTheory.integrable_const _).add hf.norm
  have hF_lim : Filter.Tendsto (fun n => ∫ t, F n t ∂μ) Filter.atTop (nhds (∫ t, f t ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => |f a + 1| + ‖f t‖)
      (Filter.Eventually.of_forall fun n => (hF_int n).aestronglyMeasurable)
      ?_ hbound_int ?_
    · filter_upwards [h_top] with n hn
      refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_le]
      have h1 : f t ≤ F n t := le_max_right _ _
      have h2 : F n t ≤ max (f a + 1) (f t) := max_le_max_right _ (hn t)
      have h3 : -‖f t‖ ≤ f t := by rw [Real.norm_eq_abs]; exact neg_abs_le _
      have h4 : f t ≤ ‖f t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      have h5 : f a + 1 ≤ |f a + 1| := le_abs_self _
      constructor
      · linarith [abs_nonneg (f a + 1)]
      · exact h2.trans (max_le (by linarith [norm_nonneg (f t)]) (by linarith [abs_nonneg (f a + 1)]))
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hi t (ε / 2) (half_pos hε))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hgn : g n t ≤ f t + ε / 2 := hN n hn _ le_rfl
      have h1 : f t ≤ F n t := le_max_right _ _
      have h2 : F n t ≤ f t + ε / 2 := max_le hgn (by linarith)
      constructor <;> linarith
  refine le_of_tendsto_of_tendsto' hc hF_lim fun n => ?_
  exact (hgl n).2.trans (MeasureTheory.integral_mono (hgl n).1 (hF_int n) (fun t => le_max_left _ _))
