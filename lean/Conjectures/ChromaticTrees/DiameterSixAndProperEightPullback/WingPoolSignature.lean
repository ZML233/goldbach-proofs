module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.RationalX
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

section

public section


namespace DiameterSix
open Polynomial
open scoped BigOperators Polynomial
noncomputable section


abbrev clusterProfile (m : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range n, if j + 1 ∣ n then (m j : ℚ) else 0


theorem clusterProfile_injective : Function.Injective clusterProfile := by
  intro m m' h
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff (R := ℚ) (n + 1)) h
    simp only [clusterProfile, PowerSeries.coeff_mk, Finset.sum_range_succ,
      dvd_refl, if_true] at hc
    have hprev : (∑ j ∈ Finset.range n, if j + 1 ∣ n + 1 then (m j : ℚ) else 0) =
        (∑ j ∈ Finset.range n, if j + 1 ∣ n + 1 then (m' j : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [hprev] at hc
    exact_mod_cast add_left_cancel hc

private theorem clusterProfile_add (m m' : ℕ → ℕ) :
    clusterProfile (fun j => m j + m' j) = clusterProfile m + clusterProfile m' := by
  apply PowerSeries.ext
  intro n
  simp only [clusterProfile, map_add, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i + 1 ∣ n <;> simp [h]

private def clusterTerm (j : ℕ) : PowerSeries ℚ :=
  clusterProfile (fun i => if i = j then 1 else 0)

private theorem coeff_clusterTerm (j n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (clusterTerm j) = if n ≠ 0 ∧ j + 1 ∣ n then 1 else 0 := by
  rw [clusterTerm, clusterProfile, PowerSeries.coeff_mk]
  trans ∑ i ∈ Finset.range n, if i = j then (if i + 1 ∣ n then (1 : ℚ) else 0) else 0
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases hij : i = j <;> by_cases hd : i + 1 ∣ n <;> simp_all
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hd : j + 1 ∣ n
  · by_cases hn : n = 0
    · simp [hn]
    · have hj : j < n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      simp [hn, hj, hd]
  · simp [hd]


private theorem clusterTerm_mul (j : ℕ) :
    clusterTerm j * (1 - PowerSeries.X ^ (j+1)) = PowerSeries.X ^ (j+1) := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    coeff_clusterTerm, coeff_clusterTerm]
  by_cases hl : n < j + 1
  · have hc : ¬ (n ≠ 0 ∧ j + 1 ∣ n) :=
      fun ⟨hn, hd⟩ => (not_le.mpr hl) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    simp [hc, not_le.mpr hl, hl.ne]
  have hjle : j + 1 ≤ n := Nat.le_of_not_gt hl
  by_cases he : n = j + 1
  · subst n
    simp
  have hnn : n ≠ 0 := by omega
  have hdiff : n - (j + 1) ≠ 0 := by omega
  have hd : j + 1 ∣ n - (j + 1) ↔ j + 1 ∣ n :=
    Nat.dvd_sub_iff_left hjle (dvd_refl _)
  simp [he, hjle, hnn, hdiff, hd]

private theorem profile_eq_terms (s : Multiset ℕ) :
    clusterProfile (fun i => s.count i) = (s.map clusterTerm).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    apply PowerSeries.ext
    intro n
    simp [clusterProfile]
  | cons j s ih =>
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons]
    rw [clusterProfile_add, ih, add_comm]
    rfl


abbrev wingPoolSignature (s : Multiset ℕ) : RationalField :=
  (s.map (fun j => rationalX ^ (j+1) / (1 - rationalX ^ (j+1)))).sum

private abbrev SeriesField := FractionRing (PowerSeries ℚ)

private def seriesIncl : PowerSeries ℚ →+* SeriesField := algebraMap _ _

private def polynomialIncl : Polynomial ℚ →+* SeriesField :=
  seriesIncl.comp (Polynomial.coeToPowerSeries.ringHom (R := ℚ))

private theorem seriesIncl_injective : Function.Injective seriesIncl :=
  IsFractionRing.injective (PowerSeries ℚ) SeriesField

private theorem polynomialIncl_injective : Function.Injective polynomialIncl :=
  fun _ _ h => Polynomial.coe_injective (R := ℚ) (seriesIncl_injective h)

private def expandSignature : RationalField →+* SeriesField :=
  IsFractionRing.lift polynomialIncl_injective

private theorem expand_X : expandSignature rationalX = seriesIncl PowerSeries.X := by
  calc
    expandSignature rationalX = polynomialIncl (Polynomial.X : ℚ[X]) :=
      IsFractionRing.lift_algebraMap (K := RationalField) polynomialIncl_injective (Polynomial.X : ℚ[X])
    _ = _ := by simp [polynomialIncl]

private theorem signature_expansion (s : Multiset ℕ) :
    expandSignature (wingPoolSignature s) =
      seriesIncl (clusterProfile (fun j => s.count j)) := by
  rw [profile_eq_terms, wingPoolSignature, map_multiset_sum, map_multiset_sum,
    Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro j _
  change expandSignature (rationalX ^ (j+1) / (1 - rationalX ^ (j+1))) =
    seriesIncl (clusterTerm j)
  rw [map_div₀, map_sub, map_one, map_pow, expand_X]
  have hden : 1 - (seriesIncl PowerSeries.X) ^ (j+1) ≠ 0 := by
    intro h
    have hs : (1 - PowerSeries.X ^ (j+1) : PowerSeries ℚ) = 0 :=
      seriesIncl_injective (by
        simpa only [map_sub, map_one, map_pow, map_zero] using h)
    have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) hs
    simp at hh
  apply Eq.symm
  apply (eq_div_iff hden).2
  simpa only [map_mul, map_sub, map_one, map_pow] using congrArg seriesIncl (clusterTerm_mul j)


theorem wingPoolSignature_injective : Function.Injective wingPoolSignature := by
  intro s s' h
  have hh := congrArg expandSignature h
  rw [signature_expansion, signature_expansion] at hh
  have he := clusterProfile_injective (seriesIncl_injective hh)
  exact Multiset.ext.mpr (fun i => congrFun he i)

end
end DiameterSix
end
end
