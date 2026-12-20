import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow

namespace Drift.Middle
open Finset

theorem harmonic_dyadic (m : ℕ) :
    (∑ d ∈ Ioc 0 (2^m : ℕ), (d:ℝ)⁻¹) ≤ (m:ℝ) + 1 := by
  induction m with
  | zero =>
    rw [pow_zero, show Ioc 0 (1 : ℕ) = {1} by decide]
    simp
  | succ m ih =>
    have hd : Disjoint (Ioc 0 (2^m : ℕ)) (Ioc (2^m) (2^(m+1))) := by
      exact disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
    have hh : 2^m ≤ (2^(m+1) : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hh, sum_union hd, Nat.cast_succ]
    apply (add_le_add ih (sum_le_sum (s := Ioc (2^m : ℕ) (2^(m+1)))
      (fun d hd => inv_anti₀ (by positivity : 0 < ((2^m:ℕ):ℝ))
        (Nat.cast_le.mpr (mem_Ioc.mp hd).1.le)))).trans
    rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, pow_succ, mul_two, Nat.add_sub_cancel,
      mul_inv_cancel₀ (by positivity : ((2^m:ℕ):ℝ) ≠ 0)]

theorem harmonic_subsets {Q : Finset ℕ} {m : ℕ}
    (hq : ∀ q ∈ Q, q.Prime ∧ q ≤ 2^m) (j : ℕ) :
    (∑ J ∈ powersetCard j Q, ((∏ q ∈ J, q : ℕ) : ℝ)⁻¹) ≤ (m:ℝ) * j + 1 := by
  let f (J : Finset ℕ) := ∏ q ∈ J, q
  have factor (J : Finset ℕ) (hj : J ∈ powersetCard j Q) : (f J).primeFactors = J :=
    Nat.primeFactors_prod fun q h => (hq _ ((mem_powersetCard.mp hj).1 h)).1
  have hi : Set.InjOn f ↑(powersetCard j Q) := by
    intro J hj K hk e
    exact (factor J hj).symm.trans ((congrArg Nat.primeFactors e).trans (factor K hk))
  have hs : (powersetCard j Q).image f ⊆ Ioc 0 (2^(m*j)) := by
    intro d hd
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hd
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hj
    refine mem_Ioc.mpr ⟨prod_pos fun q ha => (hq _ (h ha)).1.pos,?_⟩
    unfold f
    calc
      _ ≤ ∏ _q ∈ J, 2^m := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun q ha => (hq _ (h ha)).2)
      _ = 2^(m*j) := by rw [prod_const,hc,pow_mul]
  have hx := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d:ℝ)⁻¹) hs
    (fun _ _ _ => by positivity)
  rw [sum_image hi] at hx
  have hu := harmonic_dyadic (m*j)
  rw [Nat.cast_mul] at hu
  exact hx.trans hu

theorem geom_weight (n : ℕ) :
    (∑ j ∈ range n, (3/4 : ℝ)^j*((j:ℝ)+1)) ≤ 16 := by
  suffices (∑ j ∈ range n, (3/4 : ℝ)^j*((j:ℝ)+1)) +
      4*((n:ℝ)+4)*(3/4)^n = 16 by
    exact (le_add_of_nonneg_right (by positivity)).trans_eq this
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ,pow_succ]
    linarith

/-- Weight squarefree divisors by a geometric factor for each prime.
    The product costs at most a constant times the binary logarithm. -/
theorem light_product {Q : Finset ℕ} {m : ℕ}
    (hq : ∀ q ∈ Q, q.Prime ∧ q ≤ 2^m) :
    (∏ q ∈ Q, (1 + (3/4 : ℝ)*(q:ℝ)⁻¹)) ≤ 16*((m:ℝ)+1) := by
  rw [prod_one_add,sum_powerset]
  apply le_trans _ (mul_le_mul_of_nonneg_right (geom_weight (Q.card+1))
    (by positivity : (0:ℝ) ≤ (m:ℝ)+1))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  calc
    _ = (3/4:ℝ)^j * ∑ J ∈ powersetCard j Q, ((∏ q ∈ J, q : ℕ) : ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun J hj => ?_
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hj).2,prod_inv_distrib,Nat.cast_prod]
    _ ≤ (3/4:ℝ)^j * ((m:ℝ)*j+1) :=
      mul_le_mul_of_nonneg_left (harmonic_subsets hq j) (by positivity)
    _ ≤ (3/4:ℝ)^j * ((j:ℝ)+1) * ((m:ℝ)+1) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m]

theorem local_cost {q : ℝ} (hq : 105 ≤ q) :
    1 ≤ (1 - 7/q) * (1 + (3/4:ℝ)*q⁻¹)^10 := by
  have hq' : 0 < q := by linarith
  have h : 0 ≤ 1 - 7/q := sub_nonneg.mpr ((div_le_iff₀ hq').mpr (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (show -2 ≤ (3/4:ℝ)*q⁻¹ by
      exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) 10) h)
  push_cast
  field_simp
  linarith

theorem sieve_product {Q : Finset ℕ} {m : ℕ}
    (hq : ∀ q ∈ Q, q.Prime ∧ 105 ≤ q ∧ q ≤ 2^m) :
    1 ≤ (∏ q ∈ Q, (1 - 7/(q:ℝ))) * (16*((m:ℝ)+1))^10 := by
  have hn (q : ℕ) (h : q ∈ Q) : 0 ≤ 1 - 7/(q:ℝ) := by
    have hx : (105:ℝ) ≤ q := by exact_mod_cast (hq q h).2.1
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (q:ℝ))).mpr (by linarith))
  have hl : (∏ _q ∈ Q, (1:ℝ)) ≤
      ∏ q ∈ Q, ((1-7/(q:ℝ)) * (1 + (3/4:ℝ)*(q:ℝ)⁻¹)^10) :=
    prod_le_prod₀ (fun _ _ => zero_le_one)
      (fun q h => local_cost (by exact_mod_cast (hq q h).2.1))
  rw [prod_const_one,prod_mul_distrib,prod_pow] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg hn)
  exact pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity))
    (light_product (fun q h => ⟨(hq q h).1,(hq q h).2.2⟩)) 10

end Drift.Middle
