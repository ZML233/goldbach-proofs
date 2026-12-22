import Mathlib

open MvPowerSeries

private lemma ccZeroMono {σ τ R : Type*} [CommRing R] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) {e : σ →₀ ℕ} (he : e ≠ 0) :
    coeff 0 (e.prod fun i m => a i ^ m) = 0 := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr he
  rw [coeff_zero_eq_constantCoeff_apply, Finsupp.prod, map_prod]
  apply Finset.prod_eq_zero hi
  rw [map_pow, ha, zero_pow (Finsupp.mem_support_iff.mp hi)]

private lemma cSplitMono {σ τ R : Type*} [CommRing R] (a : σ → MvPowerSeries τ R)
    (e : σ →₀ ℕ) (i : σ) :
    ((Finsupp.single i 1 + e).prod fun j m => a j ^ m) =
      a i * e.prod fun j m => a j ^ m := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
    Finsupp.prod_single_index (h := fun j (m : ℕ) => a j ^ m) (pow_zero _), pow_one]

private lemma cEqMono {σ τ R : Type*} [CommRing R] {a b : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    {n : ℕ} (hab : ∀ i, ∀ d : τ →₀ ℕ, d.degree < n → coeff d (a i) = coeff d (b i))
    (d : τ →₀ ℕ) (hd : d.degree ≤ n) (e : σ →₀ ℕ)
    (he : ∀ i, e = Finsupp.single i 1 → d.degree < n) :
    coeff d (e.prod fun i m => a i ^ m) = coeff d (e.prod fun i m => b i ^ m) := by
  classical
  induction d using (measure (fun d : τ →₀ ℕ => d.degree)).wf.induction generalizing e with
  | h d ih =>
    by_cases hzero : e = 0
    · simp [hzero]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hzero
    have hie : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    obtain ⟨u, rfl⟩ := exists_add_of_le hie
    rw [cSplitMono, cSplitMono]
    by_cases hu : u = 0
    · simpa [hu] using hab i d (he i (by simp [hu]))
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨v, w⟩ hvw
    change coeff v _ * coeff w _ = coeff v _ * coeff w _
    have hsum : v + w = d := by simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hvw
    have hdeg : v.degree + w.degree = d.degree := by rw [← hsum, map_add]
    by_cases hv : v.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff v).mp hv, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, ha, hb, zero_mul, zero_mul]
    by_cases hw : w.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff w).mp hw, ccZeroMono ha hu, ccZeroMono hb hu, mul_zero, mul_zero]
    rw [hab i v (by omega), ih w (show w.degree < d.degree from by omega) (by omega) u
      (fun _ _ => by omega)]

theorem Conjectures.Bsd.ClosureCoeffSubstCongrGain : (by classical exact ∀ {σ τ R : Type*} [CommRing R] [Finite σ] {a b : σ → MvPowerSeries τ R}, (∀ i : σ, MvPowerSeries.constantCoeff (a i) = 0) → (∀ i : σ, MvPowerSeries.constantCoeff (b i) = 0) → ∀ (d : τ →₀ ℕ), (∀ (i : σ) (e : τ →₀ ℕ), Finsupp.degree e < Finsupp.degree d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i)) → ∀ (f : MvPowerSeries σ R), (∀ i : σ, MvPowerSeries.coeff (Finsupp.single i 1) f = 0) → MvPowerSeries.coeff d (MvPowerSeries.subst a f) = MvPowerSeries.coeff d (MvPowerSeries.subst b f)) := by
  classical
  intro σ τ R _ _ a b ha hb d hab f hf
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha),
      coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  apply finsum_congr
  intro e
  by_cases he : coeff e f = 0
  · simp [he]
  rw [cEqMono ha hb hab d le_rfl e (fun i hi => (he (hi ▸ hf i)).elim)]
