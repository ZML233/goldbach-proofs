import Mathlib.RingTheory.MvPowerSeries.Substitution

theorem Conjectures.Bsd.ClosureTracksSubst : (by classical exact ∀ {σ R : Type*} [CommRing R] (r : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (a : σ → MvPowerSeries σ R) (ha : MvPowerSeries.HasSubst a), r 0 0 → (∀ {e e' d d' : σ →₀ ℕ}, r e d → r e' d' → r (e + e') (d + d')) → (∀ (i : σ) (d : σ →₀ ℕ), MvPowerSeries.coeff d (a i) ≠ 0 → r (Finsupp.single i 1) d) → ∀ (f : MvPowerSeries σ R) (d : σ →₀ ℕ), MvPowerSeries.coeff d ((MvPowerSeries.substAlgHom ha).toLinearMap f) ≠ 0 → ∃ e : σ →₀ ℕ, MvPowerSeries.coeff e f ≠ 0 ∧ r e d) := by
  classical
  intro σ R _ r a ha h0 hadd hs f d h
  change MvPowerSeries.coeff d (MvPowerSeries.substAlgHom ha f) ≠ 0 at h
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst ha] at h
  have H (e : σ →₀ ℕ) : ∀ d, MvPowerSeries.coeff d (e.prod fun i n => a i ^ n) ≠ 0 → r e d := by
    let P := fun (e : σ →₀ ℕ) (g : MvPowerSeries σ R) => ∀ d, MvPowerSeries.coeff d g ≠ 0 → r e d
    have hz : P 0 1 := by
      intro d hd
      by_cases hh : d = 0
      · exact hh.symm ▸ h0
      simp [MvPowerSeries.coeff_one, hh] at hd
    have hm {e e' : σ →₀ ℕ} {g g' : MvPowerSeries σ R} (u : P e g) (v : P e' g') :
        P (e+e') (g*g') := by
      intro d hd
      rw [MvPowerSeries.coeff_mul] at hd
      obtain ⟨⟨x,y⟩,hxy,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have he : x+y=d := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      rw [← he]
      exact hadd (u _ (left_ne_zero_of_mul hne)) (v _ (right_ne_zero_of_mul hne))
    change P e _
    induction e using Finsupp.induction_linear with
    | zero => simpa using hz
    | add e e' ih ih' =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
      exact hm ih ih'
    | single i n =>
      rw [Finsupp.prod_single_index (h := fun i (n : ℕ) => a i ^ n) (pow_zero _)]
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        rw [pow_succ, Finsupp.single_add]
        exact hm ih (hs i)
  by_contra! hh
  apply h
  apply finsum_eq_zero_of_forall_eq_zero
  intro e
  by_cases he : MvPowerSeries.coeff e f = 0
  · simp [he]
  by_cases hh' : MvPowerSeries.coeff d (e.prod fun i n => a i ^ n) = 0
  · rw [hh', smul_zero]
  exact (hh e he (H e d hh')).elim
