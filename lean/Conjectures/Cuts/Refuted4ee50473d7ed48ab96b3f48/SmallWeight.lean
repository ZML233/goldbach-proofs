import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.SmallBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.RealizeSieve

/-!
An elementary upper bound for a product over the small sieving primes.
The dyadic estimate from the finite CRT sieve only uses a primorial bound.
-/

namespace Drift.Small
open Finset Filter

theorem exp_dom (C k d : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, C * t^k ≤ 2^(t/d) := by
  have aux (A : ℕ) : ∀ᶠ m : ℕ in atTop, A * m^k ≤ 2^m := by
    have he := (tendsto_pow_const_div_const_pow_of_one_lt k
      (by norm_num : (1:ℝ) < 2)).const_mul (A:ℝ)
    rw [mul_zero] at he
    filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with m hm
    change (A:ℝ) * (m^k / (2:ℝ)^m) < 1 at hm
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hm
    exact (show A * m^k < 2^m by exact_mod_cast hm).le
  have hh := Nat.tendsto_div_const_atTop hd.ne'
  filter_upwards [hh.eventually (aux (C*(2*d)^k)), hh.eventually (eventually_ge_atTop 1)]
    with t ht hu
  change 1 ≤ t/d at hu
  have hu' : t ≤ 2 * d * (t/d) := by
    calc
      _ ≤ d * (t/d + 1) := (Nat.lt_mul_div_succ _ hd).le
      _ ≤ d * (t/d + t/d) := Nat.mul_le_mul_left d (Nat.add_le_add_left hu _)
      _ = _ := by ring
  calc
    _ ≤ C * (2*d*(t/d))^k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hu' k)
    _ = C*(2*d)^k * (t/d)^k := by rw [mul_pow, mul_assoc]
    _ ≤ 2^(t/d) := ht

noncomputable def cost (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + 64 / (p:ℝ))

theorem cost_ge (P : Finset ℕ) : 1 ≤ cost P := by
  calc
    _ = ∏ _ ∈ P, (1:ℝ) := prod_const_one.symm
    _ ≤ cost P := prod_le_prod₀ (by simp) (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem cost_bound :
    ∀ᶠ t : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ t^100) → cost P ≤ t := by
  have hg : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop ((2:ℕ)^a)] with t ht
    exact (Nat.le_log_iff_pow_le (by decide)
      (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) ht))).2 ht
  filter_upwards [hg.eventually (exp_dom 200 1 512 (by decide)),
    hg.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with t ha hlog ht
  intro P hp
  let m := Nat.log 2 t / 512
  have hhi : t^100 < 2^(2^m * 1) := by
    change 200 * (Nat.log 2 t)^1 ≤ 2^m at ha
    rw [pow_one] at ha
    calc
      _ < (2^(Nat.log 2 t + 1)) ^ 100 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) t) (by decide)
      _ = 2^((Nat.log 2 t + 1)*100) := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let B : ℕ → Finset ℕ := fun _ => range 32
  have hb : Realize.Dyadic.budget B P ≤ (2:ℚ)^(16*32*m) := by
    refine Realize.LineSieve.budget_blocks (a := 1) (by decide) ?_
      (fun p _ => by simp [B])
    intro p h
    exact ⟨(hp p h).1, by simpa using (hp p h).1.two_le, (hp p h).2.trans_lt hhi⟩
  have he : cost P = (Realize.Dyadic.budget B P : ℝ) := by
    unfold cost Realize.Dyadic.budget Realize.Dyadic.rate
    rw [Rat.cast_prod]
    apply prod_congr rfl
    intro p _
    simp only [B, card_range, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_div, Rat.cast_natCast, Nat.cast_ofNat]
    ring
  rw [he]
  have hw : (2:ℕ)^(16*32*m) ≤ t := by
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (Nat.mul_div_le _ 512)
  exact (Rat.cast_le (K := ℝ) |>.mpr hb).trans (by exact_mod_cast hw)

end Drift.Small
