import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov
import Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit
import Conjectures.Goldbach.AlpogeWangRamanujanReciprocalTotientHarmonic

/- Short kernel transfer for all real j ≥ 2.
Below the logarithmically reduced square-root cutoff we use the uniform
prime-counting form of Bombieri–Vinogradov. In the remaining interval,
the square cutoff absorbs both the logarithmic width and the price of a
Brun–Titchmarsh estimate. Non-reduced classes cost at most one prime per
modulus. The local corrections to the singular series are all at least one.

Proof by allezgavin with Codex. Primary gpt-6.3-astra, with gpt-6.2-sol
on the reciprocal-totient interval and final limiting estimates. -/

/- Uses the prime-progression estimates of lixiang90 and contributors
   (AnalyticNumberTheory, Apache-2.0), and the Alpoge–Wang Ramanujan
   reciprocal totient harmonic bound from Goldbach Proofs. -/
open Finset
open LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section
namespace KT

def count (N d : ℕ) : ℝ :=
    (((Finset.Icc 1 N).filter fun p => p.Prime ∧ Nat.ModEq d p N).card:ℝ)

def cutBV (B : ℝ) (N : ℕ) : ℝ := Real.sqrt (N:ℝ) / Real.log N ^ B

theorem smallBV : ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ N : ℕ, 3 ≤ N → 1 ≤ Real.log N →
    1 ≤ cutBV B N →
    (∑ d ∈ (Icc 1 ⌊cutBV B N⌋₊).filter (fun d => d.Coprime N),
       |count N d - (N.primeCounting:ℝ)/(d.totient:ℝ)|) ≤
      C * N / (Real.log N)^4 := by
  obtain ⟨B, hB, C, hC, hBV⟩ := bombieriVinogradov_piAP ((5 : ℕ) : ℝ)
  refine ⟨B, C * (1 + 2 * Real.exp 1), hB, by positivity, ?_⟩
  intro N hN hlog hQ
  let R := ⌊cutBV B N⌋₊
  let E := maximalPiAPError N
  let L := logIntegral N
  let M := C * N / (Real.log N)^5
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hl : 0 < Real.log N := by linarith
  have hR : 1 ≤ R := Nat.le_floor (by simpa using hQ)
  have hRN : (R : ℝ) ≤ N := by
    have hcut : cutBV B N ≤ N :=
      (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hlog hB)).trans
        (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    exact (Nat.floor_le (show 0 ≤ cutBV B N by linarith)).trans hcut
  have he : ∀ d ∈ Icc 1 R, 0 ≤ E d :=
    fun d hd => maximalPiAPError_nonneg hx (mem_Icc.mp hd).1
  have hs : ∑ d ∈ Icc 1 R, E d ≤ M := by
    have h := hBV hx hQ le_rfl
    rw [Real.rpow_natCast] at h
    exact h
  have hp : ∀ d : ℕ, 1 ≤ d → d.Coprime N →
      |count N d - L / d.totient| ≤ E d := by
    intro d hd hcop
    have h := abs_piAP_sub_le_maximalPiAPError (x := (N : ℝ)) (y := (N : ℝ))
      ⟨hx, le_rfl⟩ hd hcop.symm
    simpa only [piAP, primeCountingAP, Nat.floor_natCast, count] using h
  have hone : |L - N.primeCounting| ≤ M := by
    have h1 : count N 1 = (N.primeCounting : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
      simp [count, Nat.modEq_one]
    have h := hp 1 le_rfl (Nat.coprime_one_left _)
    rw [h1, Nat.totient_one, Nat.cast_one, div_one, abs_sub_comm] at h
    exact h.trans ((single_le_sum he (mem_Icc.mpr ⟨le_rfl,hR⟩)).trans hs)
  have hm : 0 ≤ M := (abs_nonneg _).trans hone
  have ht : ∑ d ∈ Icc 1 R, (1 : ℝ) / d.totient ≤ Real.exp 1 * (2 * Real.log N) := by
    refine (Conjectures.Goldbach.AlpogeWangRamanujanReciprocalTotientHarmonic R hR).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hpos : 0 < (R : ℝ) := by exact_mod_cast hR
    linarith [Real.log_le_log hpos hRN]
  calc
    _ ≤ ∑ d ∈ (Icc 1 R).filter (fun d => d.Coprime N),
            (E d + M * (1 / (d.totient : ℝ))) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd',hc⟩ := mem_filter.mp hd
      refine (abs_sub_le _ (L / (d.totient : ℝ)) _).trans
        (add_le_add (hp d (mem_Icc.mp hd').1 hc) ?_)
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg d.totient : (0 : ℝ) ≤ d.totient), mul_one_div]
      exact div_le_div_of_nonneg_right hone (by positivity)
    _ ≤ ∑ d ∈ Icc 1 R, (E d + M * (1 / (d.totient : ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun d hd _ =>
        (he d hd).trans (le_add_of_nonneg_right (mul_nonneg hm (by positivity)))
    _ ≤ M + M * (Real.exp 1 * (2 * Real.log N)) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add hs (mul_le_mul_of_nonneg_left ht hm)
    _ ≤ M * Real.log N + M * (Real.exp 1 * (2 * Real.log N)) :=
      by linarith only [le_mul_of_one_le_right hm hlog]
    _ = _ := by
      dsimp [M]
      field_simp

end KT
end

-- Adapted from Conjectures.Goldbach.AlpogeWangRamanujanReciprocalTotientHarmonic
-- (TotientHarmonic), with a harmonic difference for the multiplicative shell.
namespace KT

open Finset

private noncomputable def w (p : ℕ) : ℝ := (((p-1 : ℕ) : ℝ))⁻¹

private theorem w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  positivity

private theorem w_eq {p : ℕ} (hp : 1 ≤ p) : w p = ((p : ℝ)-1)⁻¹ := by
  unfold w
  rw [Nat.cast_sub hp,Nat.cast_one]

private theorem reciprocal_product {n : ℕ} (_hn : 0 < n) :
    ((n.totient : ℝ))⁻¹ = (n : ℝ)⁻¹ * ∏ p ∈ n.primeFactors, (1+w p) := by
  have h : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors n)
    simpa only [map_mul,map_prod,map_sub,map_inv₀,map_one,map_natCast] using hq
  rw [h, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp' : (p : ℝ)-1 ≠ 0 := by linarith
  have hp'' : (1 : ℝ)-(p : ℝ)⁻¹ ≠ 0 := by
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).ne'
  rw [w_eq (Nat.prime_of_mem_primeFactors hp).one_lt.le]
  field_simp
  ring


private theorem harmonic_cast (R : ℕ) :
    (harmonic R : ℝ) = ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

private theorem harmonic_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℝ)⁻¹) ≤ 1+Real.log (b/a) := by
  have hb0 : 0 < b := ha.trans_le hab
  have hratio : 1 ≤ b/a := (one_le_div ha).2 hab
  by_cases hb : 1 ≤ b
  · let A : ℕ := ⌊a⌋₊
    let B : ℕ := ⌊b⌋₊
    have hAB : A ≤ B := Nat.floor_mono hab
    have hdisj : Disjoint (Icc 1 A) (Ioc A B) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      have := (mem_Icc.mp hk).2
      have := (mem_Ioc.mp hk').1
      omega
    have hU : Icc 1 A ∪ Ioc A B = Icc 1 B := by
      ext k
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    have hsum : (∑ k ∈ Icc 1 A, (k : ℝ)⁻¹) +
        (∑ k ∈ Ioc A B, (k : ℝ)⁻¹) = ∑ k ∈ Icc 1 B, (k : ℝ)⁻¹ := by
      rw [← sum_union hdisj,hU]
    have hlow := log_le_harmonic_floor a ha.le
    have hu := harmonic_floor_le_one_add_log b hb
    change Real.log a ≤ (harmonic A : ℝ) at hlow
    change (harmonic B : ℝ) ≤ 1+Real.log b at hu
    rw [harmonic_cast] at hlow hu
    change (∑ k ∈ Ioc A B, (k : ℝ)⁻¹) ≤ _
    rw [Real.log_div hb0.ne' ha.ne']
    linarith
  · have hb' : b < 1 := lt_of_not_ge hb
    have hB : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.mpr hb'
    rw [hB,show Ioc ⌊a⌋₊ 0 = (∅ : Finset ℕ) by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have := mem_Ioc.mp hk
      omega,Finset.sum_empty]
    linarith [Real.log_nonneg hratio]

private theorem multiples_shell {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y)
    (I : Finset ℕ) (hi : ∀ n ∈ I, x < (n : ℝ) ∧ (n : ℝ) ≤ y)
    (d : ℕ) (hd : 0 < d) :
    (∑ n ∈ I.filter (fun n => d ∣ n), (n : ℝ)⁻¹) ≤
      (d : ℝ)⁻¹*(1+Real.log (y/x)) := by
  classical
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hx0 : 0 < x := by linarith
  have hxy : x/d ≤ y/d := div_le_div_of_nonneg_right hy hd'.le
  let J := Ioc ⌊x/(d:ℝ)⌋₊ ⌊y/(d:ℝ)⌋₊
  have hIm : I.filter (fun n => d ∣ n) =
      ((J.filter (fun k => d*k ∈ I)).image (fun k => d*k)) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnI,⟨k,rfl⟩⟩ := mem_filter.mp hn
      have h := hi (d*k) hnI
      push_cast at h
      have h1 : x/(d:ℝ) < (k:ℝ) := (div_lt_iff₀ hd').2 (by simpa [mul_comm] using h.1)
      have h2 : (k:ℝ) ≤ y/(d:ℝ) := (le_div_iff₀ hd').2 (by simpa [mul_comm] using h.2)
      have hk : k ∈ J := mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).2 h1,
        (Nat.le_floor_iff (div_nonneg (by linarith : 0 ≤ y) hd'.le)).2 h2⟩
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hnI⟩,rfl⟩
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp hk).2,dvd_mul_right _ _⟩
  rw [hIm,Finset.sum_image]
  · simp only [Nat.cast_mul,mul_inv]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
    have h := harmonic_shell (div_pos hx0 hd') hxy
    have he : (y/(d:ℝ))/(x/(d:ℝ)) = y/x := by field_simp
    rw [he] at h
    exact h
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab

private theorem telescope (R : ℕ) (hR : 1 ≤ R) :
    (∑ p ∈ Icc 2 R, (((p : ℝ)-1)⁻¹-(p : ℝ)⁻¹)) = 1-(R : ℝ)⁻¹ := by
  induction R with
  | zero => omega
  | succ R ih =>
    by_cases h : R = 0
    · subst R
      norm_num [show (Icc 2 1 : Finset ℕ) = ∅ by decide]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      push_cast
      ring_nf

private theorem euler_bound (R : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ R)
    (hR : 1 ≤ R) :
    (∏ p ∈ P, (1 + w p * (p : ℝ)⁻¹)) ≤ Real.exp 1 := by
  have hsub : P ⊆ Icc 2 R := fun p hp => mem_Icc.mpr ⟨(hP p hp).1.two_le,(hP p hp).2⟩
  have hsum : (∑ p ∈ P, w p * (p : ℝ)⁻¹) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ Icc 2 R, w p*(p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => mul_nonneg (w_nonneg p) (by positivity))
      _ = ∑ p ∈ Icc 2 R, (((p : ℝ)-1)⁻¹-(p : ℝ)⁻¹) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
        rw [w_eq (by have := (mem_Icc.mp hp).1; omega)]
        field_simp
        ring
      _ ≤ 1 := by rw [telescope R hR]; exact sub_le_self _ (by positivity)
  exact (Real.prod_one_add_le_exp_sum P (f := fun p => w p * (p : ℝ)⁻¹)
    (fun p => mul_nonneg (w_nonneg p) (by positivity))).trans
    (Real.exp_le_exp.mpr hsum)

private theorem shell_exp {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y)
    (I : Finset ℕ) (hi : ∀ n ∈ I, x < (n:ℝ) ∧ (n:ℝ) ≤ y) :
    (∑ n ∈ I, (n.totient : ℝ)⁻¹) ≤ Real.exp 1*(1+Real.log (y/x)) := by
  classical
  let R : ℕ := ⌊y⌋₊
  have hR : 0 < R := Nat.floor_pos.mpr (hx.trans hy)
  have hI : ∀ n ∈ I, n ∈ Icc 1 R := by
    intro n hn
    have hn0 : 0 < n := by
      have h := (hi n hn).1
      by_contra! hzero
      have hz : n = 0 := by omega
      subst n
      norm_num at h
      linarith
    exact mem_Icc.mpr ⟨hn0, (Nat.le_floor_iff (by linarith : 0 ≤ y)).2 (hi n hn).2⟩
  let P := (Icc 2 R).filter Nat.Prime
  let A (S : Finset ℕ) := ∏ p ∈ S, w p
  let d (S : Finset ℕ) := ∏ p ∈ S, p
  have hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ R :=
    fun p hp => ⟨(mem_filter.mp hp).2,(mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hS (n : ℕ) (hn : n ∈ I) : n.primeFactors ⊆ P := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hpr.two_le,(Nat.le_of_dvd (by have := (mem_Icc.mp (hI n hn)).1; omega)
        (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp (hI n hn)).2⟩,hpr⟩
  have hIdentity (n : ℕ) (hn : n ∈ I) : (n.totient : ℝ)⁻¹ =
      ∑ S ∈ P.powerset, A S * (if d S ∣ n then (n : ℝ)⁻¹ else 0) := by
    have hn0 : 0 < n := by have := (mem_Icc.mp (hI n hn)).1; omega
    rw [reciprocal_product hn0, Finset.prod_one_add, Finset.mul_sum]
    have he : (n.primeFactors.powerset) = (P.powerset).filter (fun S => d S ∣ n) := by
      ext S
      simp only [mem_powerset,mem_filter]
      constructor
      · intro h
        exact ⟨h.trans (hS n hn),
          (Finset.prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd n)⟩
      · rintro ⟨h,hD⟩ p hp
        exact Nat.mem_primeFactors.mpr ⟨(hP p (h hp)).1,
          (Finset.dvd_prod_of_mem id hp).trans hD,hn0.ne'⟩
    rw [he,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hSp
    split_ifs <;> simp [A,mul_comm]
  calc
    _ = ∑ n ∈ I, ∑ S ∈ P.powerset, A S * (if d S ∣ n then (n : ℝ)⁻¹ else 0) :=
      Finset.sum_congr rfl hIdentity
    _ = ∑ S ∈ P.powerset, A S * ∑ n ∈ I.filter (fun n => d S ∣ n), (n : ℝ)⁻¹ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    _ ≤ ∑ S ∈ P.powerset, A S * ((d S : ℝ)⁻¹*(1+Real.log (y/x))) := by
      apply Finset.sum_le_sum
      intro S hSp
      have hd : 0 < d S := Finset.prod_pos fun p hp => (hP p (mem_powerset.mp hSp hp)).1.pos
      exact mul_le_mul_of_nonneg_left (multiples_shell hx hy I hi (d S) hd)
        (Finset.prod_nonneg (fun p _ => w_nonneg p))
    _ = (∏ p ∈ P, (1+w p*(p : ℝ)⁻¹))*(1+Real.log (y/x)) := by
      rw [Finset.prod_one_add, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hSp
      rw [← mul_assoc]
      congr 1
      unfold A d
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right (euler_bound R P hP (by omega)) (by
      have h : (1 : ℝ) ≤ y/x := (one_le_div (by linarith : 0 < x)).2 hy
      linarith [Real.log_nonneg h])


theorem shell {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (I : Finset ℕ)
    (hi : ∀ d ∈ I, x < (d:ℝ) ∧ (d:ℝ) ≤ y) :
    (∑ d ∈ I, 1 / (d.totient:ℝ)) ≤ 10*(1+Real.log (y/x)) := by
  simp only [one_div]
  apply (shell_exp hx hy I hi).trans
  apply mul_le_mul_of_nonneg_right (Real.exp_one_lt_three.le.trans (by norm_num))
  have h : 1 ≤ y/x := (one_le_div (by linarith : 0 < x)).2 hy
  linarith [Real.log_nonneg h]

end KT

open Finset
noncomputable section
namespace KT

open Filter
open scoped Topology ArithmeticFunction.Moebius

def c₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

theorem c₂_pos : 0 < c₂ := by
  let f (p : ℕ) := if p.Prime ∧ 2 < p then -(1/((p:ℝ)-1)^2) else 0
  have he : c₂ = ∏' p, (1+f p) := by
    unfold c₂
    apply tprod_congr
    intro p
    by_cases h : p.Prime ∧ 2 < p <;> simp [f,h,sub_eq_add_neg]
  have hp (p : ℕ) : 0 < 1+f p := by
    unfold f; split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2
      have hs : 1 < ((p:ℝ)-1)^2 := by nlinarith
      linarith [(div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hs]
    · norm_num
  have hs : Summable (fun p => ‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left 4)
    intro p
    unfold f; split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_div_assoc,
        div_le_div_iff₀ (by apply sq_pos_of_ne_zero;linarith) (by positivity)]
      nlinarith
    · rw [norm_zero]; positivity
  rw [he]
  exact lt_of_le_of_ne (tprod_nonneg fun p => (hp p).le)
    (tprod_one_add_ne_zero_of_summable (fun p => (hp p).ne') hs).symm

def scale (N : ℕ) :=
  2*c₂*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2

theorem scale_lb (N : ℕ) :
    2*c₂*((N:ℝ)/(Real.log N)^2) ≤ scale N := by
  have hp : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply one_le_prod₀
    intro p h
    have h2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have := c₂_pos
  rw [scale,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) hp

def obs (N d : ℕ) : ℝ :=
  ((((Ico 2 N).filter (fun n => (N-n).Prime)).filter (fun n => d ∣ n)).card:ℝ)

theorem obs_bound (N d : ℕ) : obs N d ≤ count N d ∧ count N d ≤ obs N d + 2 := by
  let S := (Icc 1 N).filter fun p => p.Prime ∧ Nat.ModEq d p N
  let T := S.filter fun p => p+2 ≤ N
  have he : obs N d = (T.card:ℝ) := by
    unfold obs
    congr 1
    apply card_bij' (fun n _ => N-n) (fun p _ => N-p)
    · intro n h
      simp only [mem_filter,mem_Ico] at h
      obtain ⟨⟨⟨hl,hr⟩,hp⟩,hd⟩ := h
      have hm : Nat.ModEq d (N-n) N := by
        rw [Nat.modEq_iff_dvd' (by omega), Nat.sub_sub_self (by omega : n ≤ N)]
        exact hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hp,hm⟩,by omega⟩
    · intro p h
      obtain ⟨a,hp⟩ := mem_filter.mp h
      obtain ⟨b,hpr,hm⟩ := mem_filter.mp a
      obtain ⟨hl,hr⟩ := mem_Icc.mp b
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
        by rwa [Nat.sub_sub_self hr]⟩,(Nat.modEq_iff_dvd' hr).mp hm⟩
    · intro n h
      exact Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).2.le
    · intro p h
      exact Nat.sub_sub_self (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have hi : S ⊆ T ∪ {N,N-1} := by
    intro p h
    have hl := (mem_Icc.mp (mem_filter.mp h).1).2
    simp only [T,mem_union,mem_filter,mem_insert,mem_singleton,h,true_and]
    omega
  have h1 : T.card ≤ S.card := card_le_card (filter_subset _ _)
  have h2 : S.card ≤ T.card+2 := (card_le_card hi).trans
    ((card_union_le _ _).trans (by
       have := card_insert_le N ({N-1} : Finset ℕ)
       rw [card_singleton] at this
       omega))
  rw [he]
  change (T.card:ℝ) ≤ S.card ∧ (S.card:ℝ) ≤ T.card + 2
  exact_mod_cast And.intro h1 h2

theorem nc_count {N d : ℕ} (h : ¬ d.Coprime N) : count N d ≤ 1 := by
  unfold count
  norm_cast
  apply card_le_one.mpr
  have he (p : ℕ) (hp : p ∈ (Icc 1 N).filter fun p => p.Prime ∧ Nat.ModEq d p N) :
      d.gcd N = p := by
    obtain ⟨_,hq,hm⟩ := mem_filter.mp hp
    exact ((Nat.dvd_prime hq).mp ((hm.dvd_iff (Nat.gcd_dvd_left d N)).mpr
      (Nat.gcd_dvd_right d N))).resolve_left h
  exact fun p hp q hq => (he p hp).symm.trans (he q hq)

def wt (j : ℝ) (N d : ℕ) : ℝ :=
  (μ d:ℝ)*(max (1-j*(Real.log d/Real.log N)) 0)^2

def yp (N d : ℕ) : ℝ := if d.Coprime N then (N.primeCounting:ℝ)/(d.totient:ℝ) else 0

def err (N d : ℕ) := |count N d - (N.primeCounting:ℝ)/(d.totient:ℝ)|

theorem weight {j : ℝ} (hj : 2 ≤ j) {N d : ℕ} (hl : 1 ≤ Real.log N) (hd : 1 ≤ d) :
    |wt j N d| ≤ 1 := by
  have h₀ : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have h₁ : 0 ≤ Real.log N := by linarith
  have hj' : 0 ≤ j := by linarith
  rw [wt,abs_mul,abs_pow,sq_abs]
  apply (mul_le_of_le_one_left (sq_nonneg _) (show |(μ d:ℝ)| ≤ 1 by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))).trans
  apply pow_le_one₀ (le_max_right ..)
  exact max_le (sub_le_self _ (by positivity)) zero_le_one

theorem outside {j : ℝ} (hj : 2 ≤ j) {N d : ℕ} (hl : 1 ≤ Real.log N) (hN : 3 ≤ N)
    (hd : Real.sqrt N < d) : wt j N d = 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h := Real.log_le_log (Real.sqrt_pos.mpr hn) hd.le
  rw [Real.log_sqrt hn.le] at h
  have h₁ : 0 < Real.log N := by linarith
  have h₂ : 1/2 ≤ Real.log d/Real.log N := (le_div_iff₀ h₁).mpr (by linarith)
  have he : 1-j*(Real.log d/Real.log N) ≤ 0 := by nlinarith
  rw [wt,max_eq_right he]
  ring

theorem tailWeight {j B : ℝ} (hj : 2 ≤ j) (hb : 0 ≤ B)
    {N d : ℕ} (hl : 1 ≤ Real.log N) (hN : 3 ≤ N) (hd : cutBV B N < d) :
    |wt j N d| ≤ (2*B*Real.log (Real.log N)/Real.log N)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h₁ : 0 < Real.log N := by linarith
  have h₂ := Real.log_nonneg hl
  have h := Real.log_le_log (show 0 < cutBV B N by unfold cutBV; positivity) hd.le
  rw [cutBV, Real.log_div (by positivity) (by positivity),Real.log_sqrt hn.le,
    Real.log_rpow h₁] at h
  have h₃ : 0 < (d:ℝ) := lt_of_le_of_lt (by unfold cutBV; positivity) hd
  have h₄ := Real.log_nonneg (show 1 ≤ (d:ℝ) by
    exact_mod_cast (show 1 ≤ d by exact_mod_cast h₃))
  rw [wt,abs_mul,abs_pow,sq_abs]
  apply (mul_le_of_le_one_left (sq_nonneg _) (show |(μ d:ℝ)| ≤ 1 by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))).trans
  apply pow_le_pow_left₀ (le_max_right ..)
  apply max_le _ (by positivity)
  rw [←mul_div_assoc,show 1-j*Real.log d/Real.log N = (Real.log N-j*Real.log d)/Real.log N by field_simp]
  apply (div_le_div_iff_of_pos_right h₁).mpr
  nlinarith

end KT
end

open Finset Filter
noncomputable section
namespace KT

def BT : Prop :=
  ∀ x q a : ℕ, 1 ≤ q → q < x → Nat.Coprime a q →
    ((((Finset.Icc 2 x).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)).card : ℝ)
      ≤ 2 * (x : ℝ) / ((Nat.totient q : ℝ) * Real.log ((x : ℝ) / (q : ℝ))))

theorem bt_count (bt : BT) {N d : ℕ} (hN : 3 ≤ N) (hl : 1 ≤ Real.log N) (hd : 1 ≤ d)
    (hu : (d:ℝ) ≤ Real.sqrt N) (hc : d.Coprime N) :
    count N d ≤ 4*(N:ℝ) / Real.log N * (1/(d.totient:ℝ)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hv : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdN : d < N := by
    exact_mod_cast hu.trans_lt ((Real.sqrt_lt' hp).mpr (by nlinarith))
  have he : count N d = (((Icc 2 N).filter
      fun p => p.Prime ∧ p % d = N % d).card:ℝ) := by
    have hs : ((Icc 1 N).filter fun p => p.Prime ∧ Nat.ModEq d p N) =
        ((Icc 2 N).filter fun p => p.Prime ∧ p % d = N % d) := by
      ext p
      rw [mem_filter,mem_Icc,mem_filter,mem_Icc]
      constructor
      · exact fun h => ⟨⟨h.2.1.two_le,h.1.2⟩,h.2⟩
      · exact fun h => ⟨⟨h.2.1.one_le,h.1.2⟩,h.2⟩
    rw [count,hs]
  rw [he]
  apply (bt N d N hd hdN hc.symm).trans
  have hl' : 0 < Real.log N := by linarith
  have hr : Real.log N/2 ≤ Real.log ((N:ℝ)/d) := by
    have h := Real.log_le_log hv hu
    rw [Real.log_sqrt hp.le] at h
    rw [Real.log_div hp.ne' hv.ne']
    linarith
  calc
    _ ≤ 2*(N:ℝ) / ((d.totient:ℝ)*(Real.log N/2)) := by gcongr
    _ = _ := by field_simp;norm_num

theorem bt_err (bt : BT) {N d : ℕ} (hN : 3 ≤ N) (hl : 1 ≤ Real.log N) (hd : 1 ≤ d)
    (hu : (d:ℝ) ≤ Real.sqrt N) (hc : d.Coprime N) :
    err N d ≤ 4*(N:ℝ) / Real.log N * (1/(d.totient:ℝ)) := by
  have hq : (1:ℝ) ≤ Real.sqrt N := by exact (show (1:ℝ) ≤ d by exact_mod_cast hd).trans hu
  have hp := bt_count bt hN hl (d:=1) le_rfl (by simpa using hq) (by simp)
  have he : count N 1 = (N.primeCounting:ℝ) := by
    rw [count,← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
    simp [Nat.ModEq,Nat.mod_one]
  rw [he] at hp
  simp only [Nat.totient_one,Nat.cast_one,div_one,mul_one] at hp
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (by positivity)).trans (bt_count bt hN hl hd hu hc)
  · have h0 : 0 ≤ count N d := by unfold count;positivity
    apply (sub_le_self _ h0).trans
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ (d.totient:ℝ)⁻¹)

def ShellBound : Prop :=
  ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → ∀ I : Finset ℕ, (∀ d ∈ I, x < (d:ℝ) ∧ (d:ℝ) ≤ y) →
    (∑ d ∈ I, 1 / (d.totient:ℝ)) ≤ 10*(1+Real.log (y/x))

def tail (B : ℝ) (N : ℕ) : ℝ :=
   (2*B*Real.log (Real.log N)/Real.log N)^2 * (4*(N:ℝ)/Real.log N) *
     (10*(1+B*Real.log (Real.log N)))

theorem high (bt : BT) (sh : ShellBound) {j B : ℝ} (hj : 2 ≤ j) (hb : 0 ≤ B)
    {N : ℕ} (hl : 1 ≤ Real.log N) (hN : 3 ≤ N) (hbv : 1 ≤ cutBV B N)
    (I : Finset ℕ)
    (hi : ∀ d ∈ I, cutBV B N < (d:ℝ) ∧ (d:ℝ) ≤ Real.sqrt N ∧ d.Coprime N) :
    (∑ d ∈ I, |wt j N d| * err N d) ≤ tail B N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl' : 0 < Real.log N := by linarith
  have hy : cutBV B N ≤ Real.sqrt N :=
    div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl hb)
  have he : Real.sqrt N / cutBV B N = (Real.log N)^B := by unfold cutBV; field_simp
  have h := sh hbv hy I fun d hd => ⟨(hi d hd).1,(hi d hd).2.1⟩
  rw [he,Real.log_rpow hl'] at h
  let c := (2*B*Real.log (Real.log N)/Real.log N)^2 * (4*(N:ℝ)/Real.log N)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ d ∈ I, c * (1 / (d.totient:ℝ)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨h₁,h₂,h₃⟩ := hi d hd
      have hlb : 1 ≤ d := by exact_mod_cast hbv.trans h₁.le
      unfold c
      rw [mul_assoc _ (4*(N:ℝ)/Real.log N)]
      exact mul_le_mul (tailWeight hj hb hl hN h₁) (bt_err bt hN hl hlb h₂ h₃)
        (abs_nonneg _) (sq_nonneg _)
    _ = c * ∑ d ∈ I, 1 / (d.totient:ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc

end KT
end

open Finset Filter
noncomputable section
namespace KT

def short (j : ℝ) (N : ℕ) :=
  ∑ d ∈ Ico 1 N, wt j N d * obs N d

def modeled (j : ℝ) (N : ℕ) :=
  (N.primeCounting:ℝ) * ∑ d ∈ (Ico 1 N).filter (fun d => d.Coprime N),
    wt j N d / (d.totient:ℝ)

theorem term {j : ℝ} (hj : 2 ≤ j) {N d : ℕ} (hl : 1 ≤ Real.log N) (hd : 1 ≤ d) :
    |wt j N d * (obs N d - yp N d)| ≤
    2 + if d.Coprime N then |wt j N d| * err N d else 0 := by
  have hw := weight hj hl hd
  obtain ⟨h₁,h₂⟩ := obs_bound N d
  have hp : 0 ≤ obs N d := by unfold obs;positivity
  rw [abs_mul,yp]
  split
  · have h : |obs N d-count N d| ≤ 2 := by rw [abs_le];constructor <;> linarith
    apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (count N d) _) (abs_nonneg _)).trans
    rw [mul_add]
    exact add_le_add (by simpa using mul_le_mul hw h (abs_nonneg _) (by norm_num)) le_rfl
  · rename_i hn
    rw [sub_zero,abs_of_nonneg hp,add_zero]
    exact (mul_le_of_le_one_left hp hw).trans (by linarith [nc_count hn])

theorem baseSum {j : ℝ} (hj : 2 ≤ j) {N : ℕ} (hl : 1 ≤ Real.log N) (hN : 3 ≤ N) :
    |short j N - modeled j N| ≤
    2*Real.sqrt N + ∑ d ∈ (Icc 1 ⌊Real.sqrt N⌋₊).filter (fun d => d.Coprime N),
      |wt j N d| * err N d := by
  let I := Icc 1 ⌊Real.sqrt N⌋₊
  have hi : I ⊆ Ico 1 N := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have hn : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hd' := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp h₂
    have hlt : (d:ℝ) < N := hd'.trans_lt ((Real.sqrt_lt' (by linarith : 0 < (N:ℝ))).mpr
      (by nlinarith))
    exact mem_Ico.mpr ⟨h₁,by exact_mod_cast hlt⟩
  have hm : modeled j N = ∑ d ∈ Ico 1 N, wt j N d * yp N d := by
    rw [modeled,Finset.mul_sum,Finset.sum_filter]
    apply sum_congr rfl
    intro d _
    unfold yp
    split <;> ring
  have hr : short j N - modeled j N = ∑ d ∈ I, wt j N d * (obs N d - yp N d) := by
    rw [short,hm,← sum_sub_distrib]
    simp_rw [← mul_sub]
    symm
    apply sum_subset hi
    intro d hd hn
    have he : Real.sqrt N < (d:ℝ) :=
      lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Ico.mp hd).1,Nat.le_floor h⟩)
    rw [outside hj hl hN he,zero_mul]
  rw [hr]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=I) (fun d hd => term hj hl (mem_Icc.mp hd).1)).trans
  rw [sum_add_distrib,← Finset.sum_filter,sum_const,nsmul_eq_mul]
  apply add_le_add _ le_rfl
  simp only [I,Nat.card_Icc,Nat.add_sub_cancel]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by norm_num)

theorem allSum (bt : BT) (sh : ShellBound) {B C : ℝ} (hb : 0 ≤ B)
    {j : ℝ} (hj : 2 ≤ j) {N : ℕ} (hl : 1 ≤ Real.log N) (hN : 3 ≤ N)
    (hbv : 1 ≤ cutBV B N)
    (hsmall : (∑ d ∈ (Icc 1 ⌊cutBV B N⌋₊).filter (fun d => d.Coprime N), err N d) ≤
      C * N / (Real.log N)^4) :
    |short j N - modeled j N| ≤
    2 * Real.sqrt N + (C*(N:ℝ)/(Real.log N)^4 + tail B N) := by
  let I := (Icc 1 ⌊Real.sqrt N⌋₊).filter (fun d => d.Coprime N)
  let p (d : ℕ) := (d:ℝ) ≤ cutBV B N
  have : DecidablePred p := fun d => inferInstanceAs (Decidable ((d:ℝ) ≤ cutBV B N))
  apply (baseSum hj hl hN).trans
  apply add_le_add le_rfl
  rw [← Finset.sum_filter_add_sum_filter_not I p]
  apply add_le_add
  · apply le_trans _ hsmall
    have he : I.filter p ⊆ (Icc 1 ⌊cutBV B N⌋₊).filter (fun d => d.Coprime N) := by
      intro d hd
      obtain ⟨h,h'⟩ := mem_filter.mp hd
      obtain ⟨hm,hc⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,Nat.le_floor h'⟩,hc⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (by intros; exact abs_nonneg _))
    exact sum_le_sum fun d hd => mul_le_of_le_one_left (abs_nonneg _)
      (weight hj hl (mem_Icc.mp (mem_filter.mp (he hd)).1).1)
  · apply high bt sh hj hb hl hN hbv
    intro d hd
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    obtain ⟨hm,hc⟩ := mem_filter.mp h
    exact ⟨lt_of_not_ge h', (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (mem_Icc.mp hm).2,hc⟩

end KT
end

open Filter
open scoped Topology
noncomputable section
namespace KT
theorem finalBound {B C δ : ℝ} (hb : 0 ≤ B) (_hc : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 1 ≤ Real.log N ∧ 1 ≤ cutBV B N ∧
     2 * Real.sqrt N + (C*(N:ℝ)/(Real.log N)^4 + tail B N) ≤
      δ * ((N:ℝ)/(Real.log N)^2) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  let D : ℝ := 160*B^2*(1+B)
  have hD : 0 ≤ D := by unfold D; positivity
  have hdpos : 0 < δ/(3*(D+1)) := by positivity
  have hcut := hn.eventually ((isLittleO_log_rpow_rpow_atTop B
      (by norm_num : 0 < (1/2:ℝ))).def one_pos)
  have hfirst := hn.eventually ((isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : 0 < (1/2:ℝ))).def (show 0 < δ/6 by positivity))
  have htail := hl.eventually ((isLittleO_log_rpow_rpow_atTop 3
      (by norm_num : 0 < (1:ℝ))).def hdpos)
  filter_upwards [eventually_ge_atTop (3:ℕ), hl.eventually_ge_atTop 1,
    hll.eventually_ge_atTop 1, hl.eventually_ge_atTop (C/(δ/3)),
    hcut,hfirst,htail] with N hn3 hL1 hll1 hC hcut hfirst htail
  let L : ℝ := Real.log (N:ℝ)
  have hL : 0 < L := by linarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hroot : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hN
  have hsquare : (Real.sqrt (N:ℝ))^2 = N := Real.sq_sqrt hN.le
  change ‖L^B‖ ≤ 1*‖(N:ℝ)^(1/2:ℝ)‖ at hcut
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hL.le _),one_mul,
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _),
    ←Real.sqrt_eq_rpow] at hcut
  have hcut' : 1 ≤ cutBV B N := by
    unfold cutBV
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL B)).2 (by simpa only [one_mul] using hcut)
  change ‖L^(2:ℝ)‖ ≤ δ/6*‖(N:ℝ)^(1/2:ℝ)‖ at hfirst
  rw [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _),
    ←Real.sqrt_eq_rpow] at hfirst
  have hfirst' : 2*Real.sqrt (N:ℝ) ≤ δ/3*((N:ℝ)/L^2) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < L^2)).2
    calc
      _ ≤ (2*Real.sqrt (N:ℝ))*(δ/6*Real.sqrt (N:ℝ)) :=
        mul_le_mul_of_nonneg_left hfirst (by positivity)
      _ = δ/3*(Real.sqrt (N:ℝ))^2 := by ring
      _ = δ/3*(N:ℝ) := by rw [hsquare]
  have hC' : C ≤ (δ/3)*L^2 := by
    have hh : C ≤ L*(δ/3) := (div_le_iff₀ (by positivity : 0 < δ/3)).1 hC
    have hLL : L ≤ L^2 := by nlinarith
    calc
      C ≤ (δ/3)*L := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by positivity)
  have hmiddle : C*(N:ℝ)/L^4 ≤ δ/3*((N:ℝ)/L^2) := by
    calc
      _ ≤ ((δ/3)*L^2)*(N:ℝ)/L^4 := by gcongr
      _ = _ := by field_simp
  change ‖Real.log L ^ (3:ℝ)‖ ≤ δ/(3*(D+1))*‖L^(1:ℝ)‖ at htail
  rw [show Real.log L ^ (3:ℝ) = Real.log L ^ (3:ℕ) by
      exact_mod_cast Real.rpow_natCast (Real.log L) 3,Real.rpow_one,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ Real.log L ^ (3:ℕ)),
    Real.norm_eq_abs,abs_of_pos hL] at htail
  have hDL : D*Real.log L ^ (3:ℕ) ≤ (δ/3)*L := by
    calc
      _ ≤ (D+1)*Real.log L ^ (3:ℕ) := by gcongr; linarith
      _ ≤ (D+1)*(δ/(3*(D+1))*L) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := by field_simp
  have hlogL : 1+B*Real.log L ≤ (1+B)*Real.log L := by nlinarith
  have htail' : tail B N ≤ δ/3*((N:ℝ)/L^2) := by
    calc
      _ = (160*B^2*(N:ℝ)*(Real.log L)^2/L^3)*(1+B*Real.log L) := by
        unfold tail
        change (2*B*Real.log L/L)^2*(4*(N:ℝ)/L)*(10*(1+B*Real.log L)) = _
        ring
      _ ≤ (160*B^2*(N:ℝ)*(Real.log L)^2/L^3)*((1+B)*Real.log L) :=
        mul_le_mul_of_nonneg_left hlogL (by positivity)
      _ = D*(Real.log L)^3*(N:ℝ)/L^3 := by unfold D; ring
      _ ≤ ((δ/3)*L)*(N:ℝ)/L^3 := by gcongr
      _ = _ := by field_simp
  refine ⟨hn3,hL1,hcut',?_⟩
  change 2*Real.sqrt (N:ℝ) + (C*(N:ℝ)/L^4+tail B N) ≤ δ*((N:ℝ)/L^2)
  linarith

end KT
end

theorem Conjectures.Goldbach.RoughShortKernelPrimeTransfer : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let model := fun (j : ℝ) (N : ℕ) => (N.primeCounting:ℝ) *
      ∑ d ∈ (Finset.Ico 1 N).filter (fun d => d.Coprime N), μ d * K j (u N d) / (d.totient:ℝ)
    let AP := fun (j : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d * K j (u N d) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    ∀ j : ℝ, (j=2 ∨ j=3 ∨ j=4) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |AP j N - model j N| ≤ (0+ε)*Y N) := by
  intro C Y I u μ K model AP j hj ε he
  have hj' : 2 ≤ j := by rcases hj with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨B,D,hB,hD,hbv⟩ := KT.smallBV
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1
    (KT.finalBound hB hD (show 0 < ε*(2*KT.c₂) from
      mul_pos he (mul_pos (by norm_num) KT.c₂_pos)))
  refine ⟨M,?_⟩
  intro N hN _
  obtain ⟨hn,hl,hu,herr⟩ := hM N hN
  have hbt : KT.BT := by
    intro x q a hq hx ha
    convert Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit x q a hq hx ha using 1
    congr 2
    ext p
    simp only [Finset.mem_filter]
  have hsh : KT.ShellBound := fun hx hy S hS => KT.shell hx hy S hS
  have h := KT.allSum hbt hsh hB hj' hl hn hu (hbv N hn hl hu)
  rw [zero_add]
  change |KT.short j N - KT.modeled j N| ≤ ε * KT.scale N
  apply (h.trans herr).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (KT.scale_lb N) he.le
