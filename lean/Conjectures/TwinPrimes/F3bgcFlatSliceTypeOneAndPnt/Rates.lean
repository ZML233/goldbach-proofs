import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Compare

/-
SPDX-License-Identifier: Apache-2.0
Choice of the moment, lengths and exponential savings.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree
open Conjectures.TwinPrimes.F31p1BagshawAux (divisor_bound)

variable {n r k W D : ℕ} {η : ℝ}

theorem square_exp (k : ℕ) : k*k ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k ≤ 1
    · interval_cases k <;> decide
    rw [pow_succ]
    nlinarith

theorem poly_exp (hk : 2*W ≤ k) (hn : n < W*(k+1)) : n+1 ≤ 3^k := by
  have hh := Nat.mul_le_mul_right k hk
  have hw' : 1 ≤ k := by
    by_contra h
    have hw : W = 0 := by omega
    rw [hw,zero_mul] at hn
    omega
  have hw := Nat.mul_le_mul_left W hw'
  exact le_trans (by nlinarith) (square_exp k)

theorem rate_eps (hW : 0 < W) (hk : 1 ≤ k) (hn : n < W*(k+1)) :
    (1/(W:ℝ)) * n ≤ 2*(k:ℝ) := by
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  have h : (n:ℝ) ≤ W*((k:ℝ)+1) := by exact_mod_cast hn.le
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [one_div,inv_mul_le_iff₀ hw]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hw.le)

theorem uniform_params (r W : ℕ) (hW : 0 < W) :
    ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → 0 < n → n < W*(k+1) →
      Small n k ∧ MomentOK n r k := by
  let ε : ℝ := 1 / W
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,_,hm⟩ := moment_param r ε hε
  obtain ⟨B,_,hd⟩ := divisor_bound (ε/100) (by positivity)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (max C B) (show (1:ℝ) < 3 by norm_num)
  refine ⟨10+2*W+2*a,fun n k hk hn hu => ?_⟩
  have he : ε*n ≤ 2*k := rate_eps hW (by omega) hu
  have hC := (le_max_left C B).trans ha.le
  have hB := (le_max_right C B).trans ha.le
  refine ⟨⟨by omega,hn,poly_exp (by omega) hu,?_⟩,hm _ _ (by omega)
    (hC.trans (rPow (by omega))) he⟩
  intro p hp hdeg
  have he' : ε/100*(p.natDegree:ℝ) ≤ ((k-a:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have h₁ : (p.natDegree:ℝ) ≤ 20*n := by exact_mod_cast hdeg
    have h₂ : 2*(a:ℝ) ≤ k := by exact_mod_cast (show 2*a ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left h₁ hε.le]
  have hu' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) he'
  rw [Real.rpow_natCast] at hu'
  have h₁ := (hd p hp).trans (mul_le_mul hB hu' (by positivity) (by positivity))
  rw [← pow_add,Nat.add_sub_of_le (show a ≤ k by omega)] at h₁
  exact_mod_cast h₁

theorem gap_cast (hη : 0 < η) (hr : 1000000 ≤ (r:ℝ)*η)
    (hk : 1 ≤ k) (hr' : 1 ≤ r) (hn : r*(r*k) ≤ n)
    (hd : (D:ℝ) ≤ (2/3-η)*n) :
    D + 100000*(r*k) ≤ 2*(n/3) := by
  have h₁ : 1000000*((r*k:ℕ):ℝ) ≤ η*n := by
    have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (r*k))
    have h₃ : (r:ℝ)*((r*k:ℕ):ℝ) ≤ n := by exact_mod_cast hn
    exact h₂.trans (by rw [mul_comm (r:ℝ),mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ hη.le)
  have hh : (3:ℝ)*D+3000000*((r*k:ℕ):ℝ) ≤ 2*n := by linarith
  have h : 3*D+3000000*(r*k) ≤ 2*n := by exact_mod_cast hh
  have := Nat.mul_pos hr' hk
  omega

theorem uniform_level (hr : 1000000 ≤ r) (hu : n < r*r*(k+1))
    (hs : Small n k) (hm : MomentOK n r k) (hd : D+100000*(r*k) ≤ 2*(n/3)) :
    Level n D r k (2000*(r*k)) := by
  have hk := hs.big
  have h₁ := Nat.le_mul_of_pos_left k (by omega : 0 < r)
  have h₂ := Nat.mul_le_mul_left r (show k+1 ≤ k+k by omega)
  rw [mul_add r k k] at h₂
  rw [mul_assoc] at hu
  refine ⟨hs,hm,by omega,hd,by omega,by omega,?_⟩
  exact hu.le.trans (Nat.mul_le_mul_left _ (by omega))

theorem params (hη : 0 < η) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∃ r k H : ℕ,
      Small n k ∧ 100000*k ≤ n ∧ c*n ≤ k ∧
      (∀ D ≤ n/2, Level n D r k H) ∧
      ∀ D : ℕ, (D:ℝ) ≤ (2/3-η)*n → Level n D r k H := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1000000 (1000000/η))
  have hr' : 1000000 ≤ r := by exact_mod_cast (le_max_left _ _).trans hr.le
  have hη' := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hr.le)
  have hrp : 0 < r := by omega
  have hW := Nat.mul_pos hrp hrp
  obtain ⟨K,hK⟩ := uniform_params r (r*r) hW
  refine ⟨(1/((r*r:ℕ):ℝ))/2,(K+1)*(r*r),by positivity,?_⟩
  intro n hn
  let k := n/(r*r)
  have hk : K+1 ≤ k := (Nat.le_div_iff_mul_le hW).mpr hn
  have hl : r*(r*k) ≤ n := (mul_assoc r r k).symm.le.trans (Nat.mul_div_le _ _)
  have hu : n < r*r*(k+1) := Nat.lt_mul_div_succ n hW
  have hnp := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos K) hW) hn
  obtain ⟨hs,hm⟩ := hK n k (by omega) hnp hu
  have hh := (Nat.mul_le_mul_right (r*k) hr').trans hl
  have := Nat.le_mul_of_pos_left k hrp
  refine ⟨r,k,2000*(r*k),hs,by omega,?_,?_,?_⟩
  · linarith [rate_eps hW (show 1 ≤ k by omega) hu]
  · exact fun D hD => uniform_level hr' hu hs hm (by have := hs.big; omega)
  · exact fun D hD => uniform_level hr' hu hs hm
      (gap_cast hη hη' (by omega) hrp hl hD)

theorem rate_power {c : ℝ} {i : ℕ} (hc : c*n ≤ k) (hi : k ≤ i) (hs : i ≤ size n) :
    (3:ℝ)^(size n-i) ≤ 3^((size n:ℝ)-c*n) := by
  rw [← Real.rpow_natCast,Nat.cast_sub hs]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sub_le_sub_left (hc.trans (by exact_mod_cast hi)) _)

theorem prime_rate {c : ℝ} (hs : Small n k) (hn : 100000*k ≤ n) (hc : c*n ≤ k)
    (ho : ok n) {H : ℕ} (hl : ∀ D ≤ n/2, Level n D r k H) :
    |((primeSet (flat n)).card : ℝ) - (3:ℝ)^(size n)/(n:ℝ)| ≤
      (3:ℝ)^(size n)/(n:ℝ) * 3^(-c*(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hs.pos
  have hh := (flat_prime ho hs hn hl).trans
    (rate_power hc (by omega) (by have := size_low n; omega))
  rw [sub_eq_add_neg (size n:ℝ),Real.rpow_add (by norm_num : (0:ℝ) < 3),Real.rpow_natCast,← neg_mul] at hh
  apply (mul_le_mul_iff_right₀ hn').mp
  have he : ∀ x : ℝ, (n:ℝ)*|x| = |n*x| := fun x => by rw [abs_mul,abs_of_pos hn']
  rw [he,mul_sub,← mul_assoc, mul_div_cancel₀ _ hn'.ne']
  exact hh

theorem result (η : ℝ) (t : Bool) (hη : 0 < η) :
    ∃ (cη cp C₀ : ℝ) (n₀ : ℕ), 0 < cη ∧ 0 < cp ∧ 0 < C₀ ∧
      ∀ (n D : ℕ) (b : R → R), n₀ ≤ n → ok n → (D : ℝ) ≤ (2/3-η)*n →
      (∑ d ∈ M D, |∑ G ∈ residue (flat n) d (b d), wt t G|) ≤
        C₀*(3:ℝ)^((size n : ℝ)-cη*n) ∧
      (∑ d ∈ sfM D, |((residue (flat n) d (b d)).card : ℝ) -
        (3:ℝ)^((size n:ℤ)-(D:ℤ))|) ≤ C₀*(3:ℝ)^((size n : ℝ)-cη*n) ∧
      |((primeSet (flat n)).card : ℝ) - (3:ℝ)^(size n)/(n:ℝ)| ≤
        C₀*((3:ℝ)^(size n)/(n:ℝ)) * 3^(-cp*(n:ℝ)) := by
  obtain ⟨c,n₀,hc,hh⟩ := params hη
  refine ⟨c,c,1,n₀,hc,hc,one_pos,?_⟩
  intro n D b hn ho hd
  obtain ⟨r,k,H,hs,hn',hc',h₁,h₂⟩ := hh n hn
  have hl := h₂ D hd
  have := hl.slack
  have := size_low n
  have he : (3:ℝ)^((size n:ℤ)-(D:ℤ)) = (3:ℝ)^(size n-D) := by
    rw [← Nat.cast_sub (by omega : D ≤ size n),zpow_natCast]
  rw [he,one_mul,one_mul]
  exact ⟨(signed ho hl b t).trans (rate_power hc' (by omega) (by omega)),
    (unsigned ho hs (D := D) (by omega) b).trans (rate_power hc' (by omega) (by omega)),
    prime_rate hs hn' hc' ho h₁⟩

end FlatThree
