import Mathlib

theorem Conjectures.Bsd.ClosureLaplaceTsum : (by classical exact ∀ {ι : Type*} [Countable ι] {s w : ℝ} (hs : 1 < s) (f : ι → ℝ → ℝ) (b v : ι → ℝ), (∀ i : ι, Continuous (f i) ∧ MeasureTheory.IntegrableOn (fun x : ℝ => f i x * Real.exp (-s * x)) (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0 : ℝ), f i x * Real.exp (-s * x)) = v i / s ^ 2) → Summable b → (∀ i : ι, ∀ x : ℝ, |f i x| ≤ b i * Real.exp |x|) → HasSum v w → Continuous (fun x : ℝ => ∑' i : ι, f i x) ∧ MeasureTheory.IntegrableOn (fun x : ℝ => (∑' i : ι, f i x) * Real.exp (-s * x)) (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0 : ℝ), (∑' i : ι, f i x) * Real.exp (-s * x)) = w / s ^ 2) := by
  classical
  intro ι _ s w hs f b v hf hb hdom hv
  have hb_nonneg : ∀ i : ι, 0 ≤ b i := by
    intro i
    have h0 := hdom i 0
    simp only [abs_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hcont_div : Continuous (fun x : ℝ => ∑' i : ι, f i x / Real.exp |x|) := by
    refine continuous_tsum (fun i => (hf i).1.div (Real.continuous_exp.comp continuous_abs)
      (fun x => Real.exp_ne_zero _)) hb ?_
    intro i x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos |x|)]
    exact (div_le_iff₀ (Real.exp_pos |x|)).mpr (hdom i x)
  have hcont : Continuous (fun x : ℝ => ∑' i : ι, f i x) := by
    have heq : (fun x : ℝ => ∑' i : ι, f i x) =
        (fun x : ℝ => (∑' i : ι, f i x / Real.exp |x|) * Real.exp |x|) := by
      ext x
      rw [tsum_div_const, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
    rw [heq]
    exact hcont_div.mul (Real.continuous_exp.comp continuous_abs)
  have hsum_f : ∀ x : ℝ, Summable (fun i : ι => f i x) := by
    intro x
    refine Summable.of_norm_bounded (hb.mul_right (Real.exp |x|)) (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact hdom i x
  have hexp_int : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp ((1 - s) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hB_int : MeasureTheory.IntegrableOn
      (fun x : ℝ => ∑' i : ι, b i * Real.exp ((1 - s) * x)) (Set.Ioi 0) := by
    have heq : (fun x : ℝ => ∑' i : ι, b i * Real.exp ((1 - s) * x)) =
        (fun x : ℝ => (∑' i : ι, b i) * Real.exp ((1 - s) * x)) := by
      ext x
      exact tsum_mul_right
    rw [heq]
    exact hexp_int.const_mul (∑' i : ι, b i)
  have hterm_bound : ∀ i : ι, ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖f i x * Real.exp (-s * x)‖ ≤ b i * Real.exp ((1 - s) * x) := by
    intro i x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |f i x| * Real.exp (-s * x)
          ≤ (b i * Real.exp |x|) * Real.exp (-s * x) :=
            mul_le_mul_of_nonneg_right (hdom i x) (Real.exp_pos _).le
      _ = b i * Real.exp ((1 - s) * x) := by
            rw [abs_of_pos hx0, mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have htot_bound : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(∑' i : ι, f i x) * Real.exp (-s * x)‖ ≤ ∑' i : ι, b i * Real.exp ((1 - s) * x) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hnorm_sum : Summable (fun i : ι => ‖f i x‖) := (hsum_f x).norm
    have hts : |∑' i : ι, f i x| ≤ ∑' i : ι, b i * Real.exp |x| := by
      calc
        |∑' i : ι, f i x| = ‖∑' i : ι, f i x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' i : ι, ‖f i x‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' i : ι, b i * Real.exp |x| :=
            Summable.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs]; exact hdom i x)
              hnorm_sum (hb.mul_right (Real.exp |x|))
    calc
      |∑' i : ι, f i x| * Real.exp (-s * x)
          ≤ (∑' i : ι, b i * Real.exp |x|) * Real.exp (-s * x) :=
            mul_le_mul_of_nonneg_right hts (Real.exp_pos _).le
      _ = (∑' i : ι, b i) * Real.exp |x| * Real.exp (-s * x) := by rw [tsum_mul_right]
      _ = (∑' i : ι, b i) * Real.exp ((1 - s) * x) := by
            rw [abs_of_pos hx0, mul_assoc, ← Real.exp_add]
            congr 2
            ring
      _ = ∑' i : ι, b i * Real.exp ((1 - s) * x) := tsum_mul_right.symm
  have hint : MeasureTheory.IntegrableOn
      (fun x : ℝ => (∑' i : ι, f i x) * Real.exp (-s * x)) (Set.Ioi 0) := by
    refine hB_int.mono' ?_ ?_
    · exact (hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi htot_bound
  have hhas : HasSum (fun i : ι => ∫ x in Set.Ioi (0 : ℝ), f i x * Real.exp (-s * x))
      (∫ x in Set.Ioi (0 : ℝ), (∑' i : ι, f i x) * Real.exp (-s * x)) := by
    have h1 := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun i x => f i x * Real.exp (-s * x))
      (bound := fun i x => b i * Real.exp ((1 - s) * x))
      (fun i => ((hf i).1.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun i => MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (hterm_bound i))
      (Filter.Eventually.of_forall fun x => hb.mul_right (Real.exp ((1 - s) * x)))
      hB_int
      (Filter.Eventually.of_forall fun x => by
        have hfx := (hsum_f x).hasSum
        exact hfx.mul_right (Real.exp (-s * x)))
    exact h1
  have hhas_eq : HasSum (fun i : ι => v i / s ^ 2)
      (∫ x in Set.Ioi (0 : ℝ), (∑' i : ι, f i x) * Real.exp (-s * x)) := by
    convert hhas using 1
    ext i
    exact ((hf i).2.2).symm
  have hhas_v : HasSum (fun i : ι => v i / s ^ 2) (w / s ^ 2) := hv.div_const (s ^ 2)
  exact ⟨hcont, hint, hhas_eq.unique hhas_v⟩
