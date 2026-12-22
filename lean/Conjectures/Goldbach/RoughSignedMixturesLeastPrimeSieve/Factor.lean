import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Defs

-- Uses cediric's SelTr.factorSum and the squarefree totient product.
noncomputable section
open Finset
open scoped Classical

namespace QMix

private theorem series_mul (M d : ℕ) (hm : 0 < M) (hd : 0 < d)
    (hc : d.Coprime M) (ho : ∀ p ∈ d.primeFactors, 2 < p) :
    SelTr.S (M*d) = SelTr.S M *
      ∏ p ∈ d.primeFactors, ((p:ℝ)-1)/((p:ℝ)-2) := by
  have hf : d.primeFactors.filter (fun p => 2 < p) = d.primeFactors :=
    filter_true_of_mem ho
  have hdis : Disjoint (M.primeFactors.filter (fun p => 2 < p)) d.primeFactors :=
    hc.symm.disjoint_primeFactors.mono_left (filter_subset _ _)
  rw [SelTr.S, Nat.primeFactors_mul hm.ne' hd.ne', filter_union, hf, prod_union hdis]
  unfold SelTr.S
  ring

theorem S_mul (M d : ℕ) (hm : 0 < M) (he : Even M) (hd : 0 < d)
    (hs : Squarefree d) (hc : d.Coprime M) :
    SelTr.S (M*d) = SelTr.S M * ((d.totient:ℝ) / SelTr.ψ d) := by
  have ho : ∀ p ∈ d.primeFactors, 2 < p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpM := hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hn : p ≠ 2 := by
      intro h
      subst p
      have hdiv : 2 ∣ M := even_iff_two_dvd.mp he
      exact Nat.prime_two.not_dvd_one (hpM.dvd_of_dvd_mul_left (by simpa using hdiv))
    exact lt_of_le_of_ne hprime.two_le (Ne.symm hn)
  rw [series_mul M d hm hd hc ho]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self hd, one_mul, Nat.cast_prod, SelTr.ψ, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp), Nat.cast_one]

theorem factor (M R d : ℕ) (hm : 0 < M) (he : Even M) (hd : 0 < d)
    (hs : Squarefree d) (hc : d.Coprime M) :
    SelTr.S M * raw M R d =
    (ArithmeticFunction.moebius d:ℝ) * (SelTr.S (M*d) * SelTr.Z (M*d) (R/d)) := by
  have hD : (SelTr.D M (R/d)).filter (fun j => j.Coprime d) = SelTr.D (M*d) (R/d) := by
    ext j
    simp only [SelTr.D, mem_filter, Nat.coprime_mul_iff_right]
    tauto
  rw [raw, SelTr.factorSum M R d hd hs hc, hD, S_mul M d hm he hd hs hc, SelTr.Z, div_eq_mul_inv]
  ring

theorem S_prime (N p : ℕ) (hN : 0 < N) (hp : p ∈ P N) :
    SelTr.S (N*p) = SelTr.S N * (((p:ℝ)-1)/((p:ℝ)-2)) := by
  simp only [P, mem_filter, mem_Ico] at hp
  obtain ⟨⟨hp3, _⟩, hpr, hnd, _⟩ := hp
  rw [series_mul N p hN hpr.pos ((hpr.coprime_iff_not_dvd).mpr hnd)]
  · rw [hpr.primeFactors, prod_singleton]
  · rw [hpr.primeFactors]
    intro q hq
    rw [mem_singleton.mp hq]
    omega

end QMix
