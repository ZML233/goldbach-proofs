import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcPrimePower
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcPrimeCoeff

/-! The periodic prime estimate from the character estimate. All character
inversion, prime power, and interval arguments are proved locally. -/

namespace GN06.Arc

open Finset
open scoped Classical

variable {q lo hi : ℕ} [NeZero q] {A : ℕ → ℂ}

private theorem coeff_prime_term (hA : Function.Periodic A q) {n : ℕ}
    (hqn : q < n) (β : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, charCoeff A χ *
      ((logPrime n : ℂ) * χ (n : ZMod q) * phase (n * β))) =
      (q.totient : ℂ) * ((logPrime n : ℂ) * A n * phase (n * β)) := by
  by_cases hp : n.Prime
  · have hcop : n.Coprime q := hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le.mpr hqn) (Nat.le_of_dvd (NeZero.pos q) hd))
    calc
      _ = (∑ χ : DirichletCharacter ℂ q, charCoeff A χ * χ (n : ZMod q)) *
          ((logPrime n : ℂ) * phase (n * β)) := by
        rw [sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [coeff_coprime hA hcop]; ring
  · simp [logPrime, hp]

theorem char_merge (hA : Function.Periodic A q) (hql : q < lo) (hi : ℕ) (β : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, charCoeff A χ * charErr χ lo hi β) =
    (q.totient : ℂ) * ((∑ n ∈ Icc lo hi, (logPrime n : ℂ) * A n * phase (n * β)) -
      unitMean q A * (∑ n ∈ Icc lo hi, phase (n * β))) := by
  simp only [charErr, mul_sub, sum_sub_distrib]
  congr 1
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun n hn => ?_)
    exact coeff_prime_term hA (hql.trans_le (mem_Icc.mp hn).1) β
  · simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq', ite_eq_left (mem_univ _), coeff_principal, mul_assoc]

theorem periodicPrime_of_character (h : Character) : PeriodicPrime := by
  obtain ⟨C, hC, herr⟩ := charErr_interval h
  refine ⟨C, hC, ?_⟩
  intro q _ lo hi X β A hlo hlh hh hql hβ hA hnorm
  have hb := coeff_bound hnorm (fun χ : DirichletCharacter ℂ q => charErr χ lo hi β)
    (fun χ => herr q χ lo hi X β hlo hlh hh hβ)
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  rw [char_merge hA hql hi β, norm_mul, Complex.norm_natCast] at hb
  exact ((mul_le_mul_iff_right₀ hφ).mp hb).trans_eq (by ring)

end GN06.Arc
