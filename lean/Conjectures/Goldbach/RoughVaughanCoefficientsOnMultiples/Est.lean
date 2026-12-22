import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Red
import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Sec

noncomputable section
open Finset
open scoped Classical
namespace Vmult

private theorem scalar (C d l t r a b m w : ℝ) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hl : 0 ≤ l) (ht : 0 < t) (hr : 0 ≤ r)
    (ha : |a| ≤ C*d^2/t*r) (hm : |m| ≤ C*d^2/t*r)
    (hb : |b| ≤ C*(1+l)^2*d^3/t*r) :
    |a + (w-l)*m - b| ≤ 2*C*(1+|w|+l)^2*d^3/t*r := by
  have hc' : 0 ≤ C := by linarith
  have hd' : 0 ≤ d := by linarith
  have hw : |w-l| ≤ |w|+l := (abs_sub w l).trans_eq (by rw [abs_of_nonneg hl])
  have he : 1+|w|+l ≤ (1+|w|+l)^2 := by nlinarith [abs_nonneg w]
  have hf : d^2 ≤ d^3 := by exact pow_le_pow_right₀ hd (by decide)
  calc
    _ ≤ |a| + |(w-l)*m| + |b| := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ C*d^2/t*r + (|w|+l)*(C*d^2/t*r) + C*(1+l)^2*d^3/t*r := by
      rw [abs_mul]
      gcongr
    _ = C*(1+|w|+l)*d^2/t*r + C*(1+l)^2*d^3/t*r := by ring
    _ ≤ C*(1+|w|+l)^2*d^3/t*r + C*(1+|w|+l)^2*d^3/t*r := by
      gcongr
      linarith [abs_nonneg w]
    _ = _ := by ring

theorem assemble {C:ℝ} (hc : 1 ≤ C)
    (h0 : ∀ x:ℝ, 1 ≤ x → |F (fun _ => 1) 1 x - 0| ≤ C*x^(-α))
    (h1 : ∀ x:ℝ, 1 ≤ x → |F id 1 x - 1| ≤ C*x^(-α))
    (Z t : ℕ) (w : ℝ) (ht : 1 ≤ t) (hz : t ≤ Z) :
    |((∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a), M a * (w - Real.log a)) -
      term Z t) - (ArithmeticFunction.moebius t:ℝ)/(t.totient:ℝ)| ≤
       2*C*(1+|w|+Real.log Z)^2*(τ t)^3/(t:ℝ)*wt Z t := by
  have hm (Y q : ℕ) (hq : 1 ≤ q) (hy : q ≤ Y) :
      |mult Y q| ≤ C*(τ q)^2/(q:ℝ)*wt Y q := by
    simpa only [R, mult, mul_one, zero_mul, sub_zero] using
      extract (fun _ => 1) 0 C hc (by simp) h0 Y q hq hy
  have hd : 1 ≤ τ t := by
    unfold τ
    exact_mod_cast (show 0 < t.divisors.card from card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (show 0 < t from ht).ne'⟩⟩)
  have ha := extract id 1 C hc (by simp) h1 Z t ht hz
  rw [one_mul] at ha
  have hs : (∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a), M a * (w - Real.log a)) =
      R Z t id + (w - Real.log Z)*mult Z t := by
    rw [R, mult, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [id_eq]
    ring
  rw [hs, show ∀ x y z u : ℝ, x+y-z-u = (x-u)+y-z from by intros; ring]
  exact scalar _ _ _ _ _ _ _ _ _ hc hd (Real.log_natCast_nonneg Z)
    (by exact_mod_cast (show 0 < t from ht)) (by unfold wt; positivity) ha (hm Z t ht hz)
    (term_bound hc hm ht hz)

end Vmult
