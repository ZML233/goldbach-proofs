import Mathlib

open MeasureTheory Filter

private lemma rampArea (a b c d y : ℝ) (hab : a < b) (hcd : c < d) :
    volume.real (Set.Ioo c d ∩ Set.Ioo (a-y) (b-y)) =
      max (b-c-y) 0 - max (b-d-y) 0 - max (a-c-y) 0 + max (a-d-y) 0 := by
  rw [Set.Ioo_inter_Ioo, Real.volume_real_Ioo]
  change max (min d (b-y) - max c (a-y)) 0 = _
  simp only [max_def, min_def]
  grind

private lemma rampSplit (x y t : ℝ) (ht : 0 ≤ t) :
    max (|x-y| - t) 0 = max (x-y-t) 0 + max (y-x-t) 0 := by
  rw [abs_eq_max_neg]
  simp only [max_def]
  grind

private lemma rampTotal (a b c d y : ℝ) (hab : a < b) (hcd : c < d) (hy : 0 ≤ y) :
    max (|b-c|-y) 0 - max (|b-d|-y) 0 - max (|a-c|-y) 0 + max (|a-d|-y) 0 =
    volume.real (Set.Ioo a b ∩ Set.Ioo (c-y) (d-y)) +
    volume.real (Set.Ioo c d ∩ Set.Ioo (a-y) (b-y)) := by
  rw [rampArea c d a b y hcd hab, rampArea a b c d y hab hcd]
  simp only [rampSplit _ _ _ hy]
  ring

theorem Conjectures.Bsd.ClosureRampsOverlap : (by
  classical
  exact
    ∀ (S : Set Nat.Primes) (h : Nat.Primes → ℕ → ℝ) (a b c d : ℝ), a < b → c < d →
      let l : Nat.Primes → ℝ := fun p => Real.log (p.val : ℝ)
      let U : Nat.Primes → ℕ → ℝ := fun p j =>
        l p * Real.exp (-((j : ℝ) * l p) / 2) * h p j
      let R : ℝ → ℝ := fun x => ∑' p : S, ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        U p.val j * max (|x| - (j : ℝ) * l p.val) 0
      let L : ℝ → ℝ := fun y =>
        MeasureTheory.volume.real (Set.Ioo a b ∩ Set.Ioo (c-y) (d-y)) +
        MeasureTheory.volume.real (Set.Ioo c d ∩ Set.Ioo (a-y) (b-y))
      ∀ᶠ T : Finset S in Filter.atTop,
        R (b-c) - R (b-d) - R (a-c) + R (a-d) =
          ∑ p ∈ T, ∑ j ∈ Finset.Icc (1 : ℕ) 2, U p.val j * L ((j : ℝ) * l p.val)) := by
  classical
  intro S h a b c d hab hcd l U R L
  have hlog (p : S) : 0 ≤ l p.val :=
    Real.log_nonneg (by exact_mod_cast p.val.property.one_le)
  have hfinite (x : ℝ) : ∀ᶠ T : Finset S in atTop,
      R x = ∑ p ∈ T, ∑ j ∈ Finset.Icc (1 : ℕ) 2, U p.val j *
        max (|x| - (j : ℝ) * l p.val) 0 := by
    obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp |x|)
    let v : S → ℕ := fun p => p.val.val
    have hv : Function.Injective v := fun _ _ h => Subtype.ext (Subtype.ext h)
    have h0 := (Set.finite_Iic N).preimage (f := v) hv.injOn
    filter_upwards [eventually_ge_atTop h0.toFinset] with T hT
    unfold R
    apply tsum_eq_sum
    intro p hp
    have hpN : N < v p := lt_of_not_ge fun h' => hp (hT (h0.mem_toFinset.mpr h'))
    have hlt : |x| < l p.val :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast p.val.property.pos)).mpr
        (hN.trans (by exact_mod_cast hpN))
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [max_eq_right (sub_nonpos.mpr (hlt.le.trans (le_mul_of_one_le_left (hlog p) hj1))),
      mul_zero]
  filter_upwards [hfinite (b-c), hfinite (b-d), hfinite (a-c), hfinite (a-d)] with T h1 h2 h3 h4
  rw [h1, h2, h3, h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold L
  rw [← mul_sub, ← mul_sub, ← mul_add,
    rampTotal _ _ _ _ _ hab hcd (mul_nonneg (Nat.cast_nonneg j) (hlog p))]
