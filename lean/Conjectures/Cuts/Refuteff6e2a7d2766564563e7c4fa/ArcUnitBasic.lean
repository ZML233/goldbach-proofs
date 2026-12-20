import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBase

/-! Reduced residues and the normalization contributed by new prime divisors. -/

namespace GN06.Arc

open Finset GN06.ColumnGraph
noncomputable section

theorem mean_unitWeight (q : ℕ) [NeZero q] (A : ℕ → ℂ) :
    mean q (fun n => (unitWeight q n : ℂ) * A n) = unitMean q A := by
  have hu : (∑ u : (ZMod q)ˣ, A (u : ZMod q).val) =
      ∑ n ∈ (range q).filter (fun n => n.Coprime q), A n := by
    refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
    · intro a _ b _ hab
      exact Units.ext (ZMod.val_injective q hab)
    · intro n hn
      obtain ⟨hlt, hcop⟩ := mem_filter.mp hn
      exact ⟨ZMod.unitOfCoprime n hcop, mem_univ _,
        ZMod.val_natCast_of_lt (mem_range.mp hlt)⟩
  have hw : (∑ n ∈ range q, (unitWeight q n : ℂ) * A n) =
      (q : ℂ) / q.totient * ∑ n ∈ (range q).filter (fun n => n.Coprime q), A n := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold unitWeight
    by_cases h : n.Coprime q
    · rw [ite_eq_left h, ite_eq_left h]
      simp
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold mean unitMean
  rw [hu, hw]
  field_simp

/-- Prime divisors contributed by d and not already included in M. -/
def extra (M d : ℕ) : Finset ℕ :=
  d.primeFactors.filter fun p => ¬ p ∣ M

variable {M d r p n : ℕ}

theorem mem_extra : p ∈ extra M d ↔ p.Prime ∧ p ∣ d ∧ d ≠ 0 ∧ ¬p ∣ M := by
  simp only [extra, mem_filter, Nat.mem_primeFactors, and_assoc]

private theorem totient_real (a : ℕ) :
    (a.totient : ℝ) = a * ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ)) := by
  have ht := congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors a)
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv, one_div] using ht

theorem extra_factor (hM : 0 < M) (hd : 0 < d) :
    (M.totient : ℝ) / M * (((M * d : ℕ) : ℝ) / (M * d).totient) =
      ∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹ := by
  have hsplit : (M * d).primeFactors = M.primeFactors ∪ extra M d := by
    rw [Nat.primeFactors_mul hM.ne' hd.ne']
    ext p
    simp only [mem_union, extra, mem_filter]
    by_cases h : p ∣ M
    · by_cases hp : p ∈ d.primeFactors
      · have hpm := Nat.Prime.mem_primeFactors (Nat.prime_of_mem_primeFactors hp) h hM.ne'
        simp [hpm]
      · simp [hp]
    · simp [h]
  have hdis : Disjoint M.primeFactors (extra M d) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_extra.mp h₂).2.2.2 (Nat.dvd_of_mem_primeFactors h₁)
  have hpos (p : ℕ) (hp : p ∈ M.primeFactors) : 0 < 1 - 1 / (p : ℝ) := by
    have hv : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hv)).mpr hv)
  have hprod := (prod_pos hpos).ne'
  have hmc : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdc : ((M * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hM hd).ne'
  rw [totient_real, totient_real, hsplit, prod_union hdis, prod_inv_distrib]
  field_simp

private theorem coprime_extra_iff (hd : 0 < d) (hn : n.Coprime M) :
    n.Coprime (M * d) ↔ ∀ p ∈ extra M d, ¬ (p : ℤ) ∣ (n : ℤ) := by
  constructor
  · intro hc p hp hpn
    obtain ⟨hpr, hpd, _, _⟩ := mem_extra.mp hp
    have hv : p ∣ n := by exact_mod_cast hpn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hpr, hv, dvd_mul_of_dvd_right hpd M⟩) hc
  · intro hx
    by_contra hbad
    obtain ⟨p, hpr, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hm : ¬p ∣ M := fun h =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpr, hpn, h⟩) hn
    have he := mem_extra.mpr ⟨hpr, (hpr.dvd_mul.mp hpd).resolve_left hm, hd.ne', hm⟩
    exact hx p he (by exact_mod_cast hpn)

theorem unitWeight_progression (hM : 0 < M) (hd : 0 < d) (hr : r.Coprime M) (t : ℕ) :
    (M.totient : ℝ) / M * unitWeight (M * d) (r + M*t) =
      PrimeWeights.G (extra M d) ((r : ℤ) + (M : ℤ)*t) := by
  have hn := (Nat.coprime_add_mul_left_left r M t).mpr hr
  rw [← Int.natCast_mul, ← Int.natCast_add, unitWeight, PrimeWeights.G]
  by_cases hc : (r + M*t).Coprime (M*d)
  · rw [ite_eq_left hc, ite_eq_left ((coprime_extra_iff hd hn).mp hc)]
    exact extra_factor hM hd
  · rw [ite_eq_right hc, ite_eq_right (mt (coprime_extra_iff hd hn).mpr hc), mul_zero]

end
end GN06.Arc
