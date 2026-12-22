import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring

section
-- TruncatedEuler
open Finset
namespace Score5CutEuler
noncomputable section
def geomP (B d : ℕ) : Polynomial ℂ :=
   ∑ k ∈ range (B/d+1), ((Polynomial.X : Polynomial ℂ)^d)^k

theorem factor_exact (B d : ℕ) :
    geomP B d * (1-Polynomial.X^d) = 1-(Polynomial.X : Polynomial ℂ)^(d*(B/d+1)) := by
  unfold geomP
  rw [geom_sum_mul_neg,←pow_mul]

theorem finite_inverse_mod {ι : Type} [DecidableEq ι] (S : Finset ι) (d:ι→ℕ)
    (B:ℕ) (hd:∀ p∈S, 0<d p) :
    (Polynomial.X : Polynomial ℂ)^(B+1) ∣
      (∏ p ∈ S, geomP B (d p))*(∏ p ∈ S, (1-Polynomial.X^(d p)))-1 := by
  rw [←prod_mul_distrib]
  simp_rw [factor_exact]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hh := hd p (mem_insert_self ..)
    have hmod := Nat.mod_lt B hh
    have hval := Nat.mod_add_div B (d p)
    have hdeg : B+1 ≤ d p*(B/d p+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have hdiv := pow_dvd_pow (Polynomial.X : Polynomial ℂ) hdeg
    have hi := ih (fun x hx => hd x (mem_insert_of_mem hx))
    rw [prod_insert hp]
    set Q := ∏ i ∈ S, (1-(Polynomial.X : Polynomial ℂ)^(d i*(B/d i+1)))
    change _ ∣ (1-(Polynomial.X : Polynomial ℂ)^(d p*(B/d p+1)))*Q-1
    rw [show (1-(Polynomial.X : Polynomial ℂ)^(d p*(B/d p+1)))*Q-1 =
       (Q-1)-(Polynomial.X : Polynomial ℂ)^(d p*(B/d p+1))*Q by ring]
    exact dvd_sub hi (dvd_mul_of_dvd_left hdiv _)

theorem true_low_coeff (B : ℕ) (G H P : PowerSeries ℂ)
    (hGH : G*H=1) (hPH : PowerSeries.X^(B+1) ∣ P*H-1) (k : ℕ) (hk : k≤B) :
    PowerSeries.coeff k P = PowerSeries.coeff k G := by
  have he : (P*H-1)*G = P-G := by
    calc
      _ = P*(G*H)-G := by ring
      _ = _ := by rw [hGH,mul_one]
  have hd := dvd_mul_of_dvd_left hPH G
  rw [he] at hd
  have hzero := PowerSeries.X_pow_dvd_iff.mp hd k (by omega)
  simpa [sub_eq_zero] using hzero
end
end Score5CutEuler
end
