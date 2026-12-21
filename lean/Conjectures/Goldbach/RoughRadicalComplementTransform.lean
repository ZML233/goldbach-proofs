import Mathlib

open ArithmeticFunction Finset

theorem Conjectures.Goldbach.RoughRadicalComplementTransform : (by
  classical
  exact
    let R := fun t : ℝ => -2*t*(1-t) -
      (-3*(max (1-4*t) 0)^2 + 8*(max (1-3*t) 0)^2 - 5*(max (1-2*t) 0)^2)/2
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let F := fun N n : ℕ => ∑ d ∈ n.divisors, μ d * R (u N d)
    let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
    ∀ N n : ℕ, 2 ≤ n → n < N →
      let r := rad n
      (∀ d ∈ n.divisors, μ d ≠ 0 →
        d ∣ r ∧ μ d = μ r * μ (r/d)) ∧
      F N n =
        (∑ d ∈ r.divisors.filter (fun d => N < d^4 ∧ d^2 ≤ N), μ d * R (u N d)) -
        2 * μ r * ∑ e ∈ r.divisors.filter (fun e => N*e^2 < r^2),
          μ e * (u N r - u N e) * (1 - u N r + u N e)) := by
  classical
  intro R u μ F rad N n hn hN r
  have hn0 : n ≠ 0 := by omega
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hL := Real.log_pos hN1
  have hr : Squarefree r := Nat.squarefree_prod_primeFactors n
  have hr0 := hr.ne_zero
  have hrd : r ∣ n := Nat.prod_primeFactors_dvd n
  have comp (d : ℕ) (hd : d ∣ r) : μ d = μ r * μ (r/d) := by
    have sf : Squarefree (d*(r/d)) := by rw [Nat.mul_div_cancel' hd]; exact hr
    have h := Nat.squarefree_mul_iff.mp sf
    have hμ : μ r = μ d * μ (r/d) := by
      have t := isMultiplicative_moebius.map_mul_of_coprime h.1.gcd_eq_one
      rw [Nat.mul_div_cancel' hd] at t
      unfold μ; rw [t,Int.cast_mul]
    have hs : μ (r/d)*μ (r/d) = 1 := by
      unfold μ; rw [moebius_apply_of_squarefree h.2.2]
      push_cast
      rw [←mul_pow]; norm_num
    rw [hμ,mul_assoc,hs,mul_one]
  have supp (d) (hd : d ∈ n.divisors) (h : μ d ≠ 0) : d ∣ r := by
    have hs : Squarefree d := by
      by_contra hc
      exact h (by simp [μ,moebius_eq_zero_of_not_squarefree hc])
    exact (Nat.prod_primeFactors_of_squarefree hs) ▸
      prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn0)
  refine ⟨fun d hd h => ⟨supp d hd h,comp d (supp d hd h)⟩,?_⟩
  have eq : F N n = ∑ d ∈ r.divisors, μ d * R (u N d) := by
    symm
    apply sum_subset (Nat.divisors_subset_of_dvd hn0 hrd)
    intro d hd h
    have h0 : μ d = 0 := by
      by_contra h'
      exact h (Nat.mem_divisors.mpr ⟨supp d hd h',hr0⟩)
    rw [h0,zero_mul]
  rw [eq,sum_filter,sum_filter,←Nat.sum_div_divisors r
    (fun e => if N*e^2 < r^2 then μ e * (u N r-u N e)*(1-u N r+u N e) else (0:ℝ)),
    mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have hdp := Nat.pos_of_mem_divisors hd
  have hm := Nat.mul_div_cancel' hd'
  have he : 0 < r/d := Nat.pos_of_mem_divisors
    (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd',hr0⟩)
  have ha : u N r = u N d + u N (r/d) := by
    have heq : Real.log (r:ℝ) = Real.log d + Real.log ((r/d:ℕ):ℝ) := by
      rw [←Real.log_mul (by positivity) (by positivity),←Nat.cast_mul,hm]
    unfold u; rw [heq,add_div]
  have iff' : N*(r/d)^2 < r^2 ↔ N < d^2 := by
    calc
      _ ↔ N*(r/d)^2 < d^2*(r/d)^2 := by rw [←mul_pow,hm]
      _ ↔ _ := Nat.mul_lt_mul_right (by positivity)
  simp only [iff']
  have h2 : 1 ≤ d := hdp
  by_cases hi : N < d^2
  · have hl : 1 ≤ 2*u N d := by
      have hh := Real.log_le_log (by linarith : 0 < (N:ℝ)) (show (N:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast hi.le)
      rw [Real.log_pow,Nat.cast_ofNat] at hh
      unfold u; rw [←mul_div_assoc,le_div_iff₀ hL]; linarith
    rw [ite_eq_left hi,ite_eq_right (by omega : ¬(N < d^4 ∧ d^2 ≤ N)),ha,comp d hd']
    unfold R
    rw [max_eq_right (by linarith : 1-4*u N d ≤ 0),max_eq_right (by linarith : 1-3*u N d ≤ 0),
        max_eq_right (by linarith : 1-2*u N d ≤ 0)]
    ring
  rw [ite_eq_right hi,mul_zero,sub_zero]
  by_cases h4 : N < d^4
  · rw [ite_eq_left (And.intro h4 (not_lt.mp hi))]
  rw [ite_eq_right (by tauto : ¬(N < d^4 ∧ d^2 ≤ N))]
  have hl : 4*u N d ≤ 1 := by
    have hh := Real.log_le_log (by positivity : 0 < (d:ℝ)^4)
      (show (d:ℝ)^4 ≤ (N:ℝ) by exact_mod_cast not_lt.mp h4)
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    unfold u; rw [←mul_div_assoc,div_le_iff₀ hL]; linarith
  unfold R
  rw [max_eq_left (by linarith : 0 ≤ 1-4*u N d),max_eq_left (by linarith : 0 ≤ 1-3*u N d),
      max_eq_left (by linarith : 0 ≤ 1-2*u N d)]
  ring
