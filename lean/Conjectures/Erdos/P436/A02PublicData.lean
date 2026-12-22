import Mathlib
import Conjectures.Erdos.P436.A01Halasz

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.PublicData
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P H : ℕ} {τ : ℝ} {L : Type*}
  [Fintype L] [DecidableEq L]

theorem reference_expand (H : ℕ) (τ : ℝ) (A : ℕ → Finset ℕ)
    (B : ℕ → ℕ → Finset L) (a : ℕ → ℕ → ℂ) (S : ℕ → ℂ) :
    reference H τ A B a S = ∑ σ, inkWeight 0 (fun _ : L => 0) σ *
      (trial H S (fun i => capScore τ (signRow (A i) (B i) (a i) σ)) - 1) := by
  simp only [reference,mul_sub,mul_one,sum_sub_distrib,inkWeight_sum]

theorem public_reference (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hP : 0 < P) (hτ : 0 ≤ τ)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (A : ℕ → ℕ → ℕ → Finset ℕ) (B : ℕ → ℕ → Finset L) (a : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ range H,
      A l x i = A l y i ∧ ∀ d ∈ A l x i, a l x i d = a l y i d) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      reference H τ (A l x) B (a l x) (fun i => r l (x+i))) := by
  let K := fun (σ : L → Fin 4) l x i => capScore τ (signRow (A l x i) (B i) (a l x i) σ)
  have hh (σ : L → Fin 4) (l x y : ℕ) (he : sameSlice P (D l) x y)
      (i : ℕ) (hi : i ∈ range H) : K σ l x i = K σ l y i := by
    obtain ⟨hA,ha⟩ := hfree l x y he i hi
    unfold K signRow
    refine congrArg _ (sum_congr hA (fun d hd => ?_))
    rw [ha d (by rwa [hA])]
  simp_rw [reference_expand,sum_comm (s:=Ioc 0 _),← mul_sum]
  refine negligible_sum hX _ (fun σ l => inkWeight 0 (fun _ : L => 0) σ *
    ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊), (trial H (fun i => r l (x+i)) (K σ l x) - 1))
    (fun σ _ => ?_)
  exact negligible_mul _ (trial_average hX hr hm hP T M D hD (K σ)
    (fun _ _ _ _ => (capScore_norm hτ _).trans (by norm_num)) (hh σ)) hX

end
end AffineElliott
end

-- AffineElliott.RoughCount
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

variable {N : ℕ} {y : ℝ}

theorem large_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (h : smooth y n = 1) :
    smooth y (n/d) = 1 := by
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  apply ((smooth_mul_eq_one hd' (Nat.div_pos (Nat.le_of_dvd hn hd) hd')).mp _).2
  rwa [Nat.mul_div_cancel' hd]

theorem sum_log_large_le (y : ℝ) (N : ℕ) :
    ∑ d ∈ largeParts y N, log d ≤ (log 4 + 4) * N * ∑ d ∈ largeParts y N, 1 / (d:ℝ) := by
  let F (d u : ℕ) := if smooth y d = 1 then vonMangoldt u else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show largeParts y N ⊆ Ioc 0 N from filter_subset _ _) (fun n _ _ =>
          sum_nonneg (fun d _ => by unfold F; split; exact vonMangoldt_nonneg; exact le_rfl)))
      refine sum_le_sum fun n hn => le_of_eq ?_
      rw [← vonMangoldt_sum,← Nat.sum_div_divisors]
      refine sum_congr rfl fun d hd => ?_
      have h : smooth y d = 1 := by
        have e := large_div (mem_large.mp hn).1.1 (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
          (mem_large.mp hn).2
        rwa [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (mem_large.mp hn).1.1.ne'] at e
      simp [F,h]
    _ = ∑ d ∈ largeParts y N, ∑ u ∈ Ioc 0 (N/d), vonMangoldt u := by
      rw [hyperbola,largeParts,sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : smooth y d = 1 <;> simp [F,h]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (mem_large.mp hd).1.1
      have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/d by positivity)
      rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast] at h
      exact h.trans_eq (by ring)

theorem rough_count_aux (hN : 0 < N) (y : ℝ) :
    ((largeParts y N).card:ℝ) * log N ≤
      ∑ d ∈ largeParts y N, log d + 2 * N := by
  have h := Erdos970.Mertens.sum_log_ge (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h
  have he : ∑ d ∈ largeParts y N, (log N-log d) ≤ ∑ d ∈ Ioc 0 N, (log N-log d) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
      sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hd).1)
        (Nat.cast_le.mpr (mem_Ioc.mp hd).2))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,tsub_zero] at he
  linarith

def roughTail (y : ℝ) (N : ℕ) := (largeParts y N).erase 1

theorem mem_roughTail {d : ℕ} :
    d ∈ roughTail y N ↔ 1 < d ∧ d ≤ N ∧ smooth y d = 1 := by
  rw [roughTail,mem_erase,mem_large]
  omega

theorem rough_count (hy : 1 ≤ y) (hl : 1 ≤ log y) (N : ℕ) :
    ((roughTail y N).card:ℝ) ≤ (32 / log y) * N := by
  have hy0 := zero_lt_one.trans_le hy
  have hl0 := zero_lt_one.trans_le hl
  by_cases he : y ≤ N
  · have hn := hy.trans he
    have hN := rough_count_aux (show 0 < N by exact_mod_cast hn) y
    have h := large_harmonic hy he hl
    have e := sum_log_large_le y N
    have g : log 4 + 4 ≤ 9 := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
    have ho : (0:ℝ) ≤ log 4 + 4 := by positivity
    have hp := log_le_log hy0 he
    have hx := zero_lt_one.trans_le (hl.trans hp)
    have hcard : ((roughTail y N).card:ℝ) ≤ (largeParts y N).card :=
      Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    apply hcard.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hl0]
    apply le_of_mul_le_mul_right _ hx
    have he' := mul_le_mul_of_nonneg_left h (mul_nonneg ho (Nat.cast_nonneg N))
    have he'' := mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg N) hx.le)
    have hs := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)
    linarith only [mul_le_mul_of_nonneg_right (hN.trans (add_le_add_left e _)) hl0.le,
      he',he'',hs,mul_pos (Nat.cast_pos.mpr (show 0 < N by exact_mod_cast hn)) hx]
  · have h : roughTail y N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨h,k,l⟩ := mem_roughTail.mp hd
      rw [smooth_of_le (by omega) ((Nat.cast_le.mpr k).trans (le_of_not_ge he))] at l
      omega
    rw [h,card_empty,Nat.cast_zero]
    positivity

end
end AffineElliott
end

-- AffineElliott.BandCost
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {N : ℕ} {y R B : ℝ}

theorem nat_div_cast_le (a b : ℕ) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := by
  by_cases h : 0 < b
  · exact (le_div_iff₀ (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  simp [show b = 0 by omega]

theorem band_cost {T : Finset ℕ} {f : ℕ → ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : ∀ d ∈ T, 0 < d ∧ d ≤ N ∧ log N - log d ≤ R ∧ 0 ≤ f d)
    (hc : ∀ u : ℕ, ∑ d ∈ T with d ≤ u, f d ≤ B*u) :
    ∑ d ∈ T, f d / d ≤ 2 * B * (1+R) := by
  let W := ⌊exp R⌋₊
  let A := Ioc 0 W
  have h₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ (d : ℕ) (hd : d ∈ T) :
      f d / d * N ≤ 2 * ∑ u ∈ A, if d ≤ N/u then f d else 0 := by
    obtain ⟨e,l,r,k⟩ := h d hd
    have hd₀ : (0:ℝ) < d := by positivity
    have hl : N/d ≤ W := by
      apply Nat.le_floor
      refine (nat_div_cast_le _ _).trans ?_
      rw [← log_le_iff_le_exp (by positivity),log_div h₀.ne' hd₀.ne']
      exact r
    have ha : A.filter (fun u => d ≤ N/u) = Ioc 0 (N/d) := by
      ext u
      simp only [A,mem_filter,mem_Ioc]
      by_cases hu : 0 < u
      · rw [Nat.le_div_iff_mul_le hu,Nat.le_div_iff_mul_le e,mul_comm d]
        have he : u*d ≤ N ↔ u ≤ N/d := (Nat.le_div_iff_mul_le e).symm
        exact ⟨fun h => ⟨hu,h.2⟩,fun h => ⟨⟨hu,(he.mp h.2).trans hl⟩,h.2⟩⟩
      simp [hu]
    rw [← sum_filter,ha,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
    have hn : N ≤ 2 * (N/d)*d := by
      apply (Nat.lt_mul_div_succ N e).le.trans
      rw [mul_comm _ d]
      exact Nat.mul_le_mul_left d (by have := Nat.div_pos l e; omega)
    rw [div_mul_eq_mul_div,div_le_iff₀ hd₀]
    linarith only [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ 2 * (↑(N/d : ℕ):ℝ)*d by
      exact_mod_cast hn) k]
  have h₂ : ∑ u ∈ A, 1/(u:ℝ) ≤ 1+R := by
    have hW : 1 ≤ W := Nat.le_floor (by simpa using one_le_exp_iff.mpr hR)
    rw [harmonic_prefix]
    refine (harmonic_le_one_add_log W).trans (by
      have hl := log_le_log (show (0:ℝ) < W by positivity) (Nat.floor_le (exp_pos R).le)
      rw [log_exp] at hl
      linarith)
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ ≤ 2 * ∑ d ∈ T, ∑ u ∈ A, if d ≤ N/u then f d else 0 := by
      rw [sum_mul,mul_sum]
      exact sum_le_sum h₁
    _ ≤ 2 * ∑ u ∈ A, (B*N)*(1/(u:ℝ)) := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
      rw [← sum_filter]
      exact (hc _).trans ((mul_le_mul_of_nonneg_left (nat_div_cast_le _ _) hB).trans_eq (by ring))
    _ ≤ _ := by rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hB h₀.le)]

theorem rough_band {T : Finset ℕ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hN : 0 < N)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ roughTail y N ∧ log N - log d ≤ R) :
    ∑ d ∈ T, 1 / (d:ℝ) ≤ 64 * (1+R) / log y := by
  have hs := zero_lt_one.trans_le hl
  refine le_trans (band_cost (f:=fun _ => 1) hN hR (B:=32/log y) (by positivity) ?_ ?_)
    (by exact le_of_eq (by ring))
  · intro d hd
    obtain ⟨l,r,_⟩ := mem_roughTail.mp (h d hd).1
    exact ⟨by omega,r,(h d hd).2,zero_le_one⟩
  · intro u
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (rough_count hy hl u)
    intro d hd
    obtain ⟨e,l⟩ := mem_filter.mp hd
    obtain ⟨r,_,k⟩ := mem_roughTail.mp (h d e).1
    exact mem_roughTail.mpr ⟨r,l,k⟩

theorem rough_window {T : Finset ℕ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hN : 0 < N)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d ≤ R) :
    ∑ d ∈ T, 1 / (d:ℝ) ≤ 1 + 64 * (1+R) / log y := by
  have e : ∑ d ∈ T.erase 1, 1 / (d:ℝ) ≤ 64 * (1+R) / log y := by
    refine rough_band hy hl hN hR (fun d hd => ?_)
    obtain ⟨l,r⟩ := mem_erase.mp hd
    exact ⟨mem_erase.mpr ⟨l,(h d r).1⟩,(h d r).2⟩
  by_cases h₁ : 1 ∈ T
  · rw [← sum_erase_add _ _ h₁,Nat.cast_one,div_one]
    linarith
  rw [erase_eq_of_notMem h₁] at e
  linarith

end
end AffineElliott
end

-- AffineElliott.SmoothTail
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {N : ℕ} {y R : ℝ}

theorem smooth_log (hy : 1 ≤ y) {n : ℕ} (hn : 0 < n) :
    log (smooth y n) = ∑ p ∈ primes y, (n.factorization p:ℝ) * log p := by
  have e : log (smooth y n) =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), (n.factorization p:ℝ) * log p := by
    unfold smooth
    rw [Nat.cast_prod,log_prod (by
      intro p hp
      have h := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
      positivity)]
    simp [log_pow]
  rw [e]
  have hy' := zero_le_one.trans hy
  refine sum_subset ?_ ?_
  · intro p hp
    exact (primes_mem hy').mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2⟩
  · intro p hp h
    obtain ⟨e,g⟩ := (primes_mem hy').mp hp
    have hd : ¬ p ∣ n := fun h₁ => h (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨e,h₁,hn.ne'⟩,g⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem valuation_budget {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (n.factorization p:ℝ) ≤ 2*N/(p:ℝ) := by
  have hs : Ioc 0 N = Ico 1 (N+1) := by ext; simp; omega
  have h := Nat.factorization_factorial_le_div_pred hp N
  rw [← Finset.prod_Ico_id_eq_factorial,
    Nat.factorization_prod_apply (fun n hn => Nat.ne_of_gt (mem_Ico.mp hn).1)] at h
  rw [hs,le_div_iff₀ (Nat.cast_pos.mpr hp.pos)]
  have he : p ≤ 2 * (p-1) := by have := hp.two_le; omega
  have e : (∑ n ∈ Ico 1 (N+1), n.factorization p) * p ≤ 2*N := by
    apply (Nat.mul_le_mul h he).trans
    rw [← mul_assoc,mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self N _)
  exact_mod_cast e

theorem smooth_log_total (hy : 1 ≤ y) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log (smooth y n) ≤ 4*N*log y := by
  calc
    _ = ∑ p ∈ primes y, ∑ n ∈ Ioc 0 N, (n.factorization p:ℝ) * log p := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => smooth_log hy (mem_Ioc.mp hn).1
    _ ≤ 2*N * ∑ p ∈ primes y, log p / (p:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := (mem_filter.mp hp).2
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (valuation_budget h N)
        (log_nonneg (by exact_mod_cast h.one_le))).trans_eq (by ring)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (log_prime_budget hy) (Nat.cast_nonneg (α:=ℝ) N)]

theorem log_width_total (hN : 0 < N) (hy : 1 ≤ y) (hl : 1 ≤ log y) :
    ∑ d ∈ largeParts y N, ((smallParts y (N/d)).card:ℝ) * (log N - log d) ≤ 6*N*log y := by
  have e := cofactor_sum y N fun d _ => log N - log d
  simp only [sum_const,nsmul_eq_mul] at e
  rw [← e]
  have h : ∑ n ∈ Ioc 0 N, (log N - log (rough y n)) =
      ∑ n ∈ Ioc 0 N, (log (smooth y n) + (log N - log n)) := by
    refine sum_congr rfl fun n hn => ?_
    have h := (mem_Ioc.mp hn).1
    obtain ⟨hu,hv⟩ := parts_pos y h
    have k := log_mul (show (0:ℝ) < _ from Nat.cast_pos.mpr hu).ne' (show (0:ℝ) < _ from Nat.cast_pos.mpr hv).ne'
    rw [← Nat.cast_mul,parts_mul _ h] at k
    linarith
  rw [h,sum_add_distrib,sum_sub_distrib,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  have g := Erdos970.Mertens.sum_log_ge (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [Nat.floor_natCast] at g
  linarith [smooth_log_total hy N,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

theorem long_tail {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hl : 1 ≤ log y)
    (hR : 0 < R) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ R * log y ≤ log N - log d) :
    ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) ≤ 6/R * N := by
  have hl' := zero_lt_one.trans_le hl
  apply le_of_mul_le_mul_right _ (mul_pos hR hl')
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) * (log N - log d) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd).2 (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show T ⊆ largeParts y N from fun d hd => (h d hd).1)
      fun d hd _ => mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log
        (Nat.cast_pos.mpr (mem_large.mp hd).1.1) (Nat.cast_le.mpr (mem_large.mp hd).1.2)))
    _ ≤ _ := log_width_total hN hy hl
    _ = _ := by field_simp

end
end AffineElliott
end

-- AffineElliott.MassInsert
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
abbrev Profile := lp (fun _ : ℕ => ℝ) 1

theorem profile_norm (f : Profile) : ‖f‖ = ∑' n, |f n| := by
  simpa using lp.norm_eq_tsum_rpow (by simp) f

theorem profile_sum (f : Profile) : Summable (fun n => |f n|) := by
  simpa using (lp.memℓp f).summable (by simp)

theorem profile_partial (f : Profile) (n : ℕ) : ∑ i ∈ range n, |f i| ≤ ‖f‖ := by
  rw [profile_norm]
  exact (profile_sum f).sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem profile_mono_dist {f g : Profile} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    dist g f = ‖g‖ - ‖f‖ := by
  rw [dist_eq_norm, profile_norm, profile_norm, profile_norm,
    ← (profile_sum g).tsum_sub (profile_sum f)]
  exact tsum_congr fun i => by
    change |g i - f i| = |g i| - |f i|
    rw [abs_of_nonneg (sub_nonneg.mpr (h i)), abs_of_nonneg ((hf i).trans (h i)),
      abs_of_nonneg (hf i)]

theorem profile_coord (f g : Profile) (n : ℕ) : |f n - g n| ≤ dist f g := by
  rw [dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp) (f - g) n

def massCarry (x : ℝ) (f : Profile) : ℕ → ℝ
  | 0 => x
  | n+1 => min (massCarry x f n) (f n)

def massOut (x : ℝ) (f : Profile) (n : ℕ) : ℝ := max (massCarry x f n) (f n)

theorem comparator_dist (a b c d : ℝ) :
    |max a b - max c d| + |min a b - min c d| ≤ |a-c| + |b-d| := by
  simp only [abs_eq_max_neg, max_def, min_def]
  grind

theorem mass_step (x y : ℝ) (f g : Profile) (n : ℕ) :
    ∑ i ∈ range n, |massOut x f i - massOut y g i| + |massCarry x f n - massCarry y g n|
    ≤ |x-y| + ∑ i ∈ range n, |f i - g i| := by
  induction n with
  | zero => simp [massCarry]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, add_assoc, massCarry, massCarry]
    exact (add_le_add_right (comparator_dist _ _ _ _) _).trans
      (by rw [← add_assoc, ← add_assoc]; exact add_le_add_left ih _)

theorem mass_zero (n : ℕ) : massOut 0 0 n = 0 := by
  have h : massCarry 0 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [massCarry, ih]
  simp [massOut, h]

theorem mass_bound (x : ℝ) (f : Profile) (n : ℕ) :
    ∑ i ∈ range n, |massOut x f i| ≤ |x| + ‖f‖ := by
  have h := (le_add_of_nonneg_right (abs_nonneg _)).trans (mass_step x 0 f 0 n)
  simpa [mass_zero] using h.trans (add_le_add_right (profile_partial (f-0) n) |x-0|)

def insertMass (x : ℝ) (f : Profile) : Profile :=
  ⟨massOut x f, (memℓp_gen_iff (by simp)).mpr (by
    simpa using summable_of_sum_range_le (fun i => abs_nonneg (massOut x f i))
      (mass_bound x f))⟩

@[simp] theorem insertMass_zero : insertMass 0 0 = 0 := lp.ext (funext mass_zero)

theorem insertMass_norm (x : ℝ) (f : Profile) : ‖insertMass x f‖ ≤ |x| + ‖f‖ := by
  rw [profile_norm]
  exact Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (mass_bound x f)

theorem insertMass_dist (x y : ℝ) (f g : Profile) :
    dist (insertMass x f) (insertMass y g) ≤ |x-y| + dist f g := by
  rw [dist_eq_norm, dist_eq_norm, profile_norm]
  apply Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _)
  intro n
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((mass_step x y f g n).trans (add_le_add_right (profile_partial (f-g) n) _))

theorem insertMass_ge (x : ℝ) (f : Profile) (i : ℕ) : f i ≤ insertMass x f i :=
  le_max_right _ _

theorem insertMass_mono {x y : ℝ} {f g : Profile} (hx : x ≤ y) (h : ∀ n, f n ≤ g n) (i : ℕ) :
    insertMass x f i ≤ insertMass y g i := by
  have hc : massCarry x f i ≤ massCarry y g i := by
    induction i with
    | zero => exact hx
    | succ n ih => exact min_le_min ih (h n)
  exact max_le_max hc (h i)

theorem insertMass_smul {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (f : Profile) :
    insertMass (r*x) (r • f) = r • insertMass x f := by
  refine lp.ext (funext fun i => ?_)
  have hc : massCarry (r*x) (r • f) i = r * massCarry x f i := by
    induction i with
    | zero => rfl
    | succ n ih =>
      rw [massCarry, massCarry, ih, mul_min_of_nonneg _ _ hr]
      rfl
  change max (massCarry (r*x) (r • f) i) (r*f i) = r * max (massCarry x f i) (f i)
  rw [hc, mul_max_of_nonneg _ _ hr]

end
end AffineElliott
end

-- AffineElliott.RankedLists
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def padded (l : List ℝ) : Profile :=
  ⟨fun i => l.getD i 0, (memℓp_gen_iff (by simp)).mpr (by
    apply summable_of_ne_finset_zero (s := range l.length)
    intro i hi
    have h : l.length ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    simp [List.getD, List.getElem?_eq_none h])⟩

@[simp] theorem padded_val (l : List ℝ) (i : ℕ) : padded l i = l.getD i 0 := rfl

@[simp] theorem padded_nil : padded [] = 0 := by
  refine lp.ext (funext fun i => ?_)
  simp [List.getD]

theorem padded_norm (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) : ‖padded l‖ = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have h' := ih (fun b hb => h b (by simp [hb]))
    rw [profile_norm] at h' ⊢
    rw [(profile_sum _).tsum_eq_zero_add, List.sum_cons]
    simpa only [padded_val, List.getD_cons_zero, List.getD_cons_succ, abs_of_nonneg ha]
      using congrArg (a + ·) h'

theorem insertMass_padded_nil {x : ℝ} (hx : 0 ≤ x) : insertMass x (padded []) = padded [x] := by
  refine lp.ext (funext fun i => ?_)
  change max (massCarry x (padded []) i) (padded [] i) = padded [x] i
  have hzero (n : ℕ) : padded [] n = 0 := by simp
  cases i with
  | zero => rw [massCarry, hzero, max_eq_left hx, padded_val, List.getD_cons_zero]
  | succ n =>
    rw [massCarry, hzero, hzero, max_eq_right (min_le_right _ _), padded_val,
      List.getD_cons_succ, ← padded_val, hzero]

theorem insertMass_head (x a : ℝ) (l : List ℝ) : insertMass x (padded (a::l)) 0 = max x a := rfl

theorem insertMass_tail (x a : ℝ) (l : List ℝ) (n : ℕ) :
    insertMass x (padded (a::l)) (n+1) = insertMass (min x a) (padded l) n := by
  have h : massCarry x (padded (a::l)) (n+1) = massCarry (min x a) (padded l) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [massCarry] at ih ⊢; rw [ih]; rfl
  change max (massCarry x (padded (a :: l)) (n+1)) _ = _
  rw [h]
  rfl

theorem insertMass_sorted {x : ℝ} {l : List ℝ} (h : (x :: l).Pairwise (· ≥ ·))
    (hn : ∀ a ∈ x :: l, 0 ≤ a) : insertMass x (padded l) = padded (x::l) := by
  induction l generalizing x with
  | nil => exact insertMass_padded_nil (hn _ (by simp))
  | cons a l ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    have ha : a ≤ x := hd a (by simp)
    have hi := ih ht (fun t ht => hn t (List.mem_cons_of_mem x ht))
    refine lp.ext (funext fun i => ?_)
    cases i with
    | zero => rw [insertMass_head, max_eq_left ha]; rfl
    | succ n => rw [insertMass_tail, min_eq_right ha, hi]; rfl

theorem insertMass_padded {x : ℝ} (hx : 0 ≤ x) {l : List ℝ} (h : l.Pairwise (· ≥ ·))
    (hn : ∀ a ∈ l, 0 ≤ a) :
    insertMass x (padded l) = padded (l.orderedInsert (· ≥ ·) x) := by
  induction l with
  | nil => simpa using insertMass_padded_nil hx
  | cons a l ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    rw [List.orderedInsert_cons]
    split_ifs with ha
    · exact insertMass_sorted (List.pairwise_cons.mpr
        ⟨by simpa using And.intro ha (fun b hb => le_trans (hd b hb) ha), h⟩)
        (by rw [List.forall_mem_cons]; exact ⟨hx, hn⟩)
    · have hi := ih ht (fun b hb => hn b (List.mem_cons_of_mem a hb))
      refine lp.ext (funext fun i => ?_)
      have hxa : x ≤ a := le_of_not_ge ha
      cases i with
      | zero => rw [insertMass_head, max_eq_right hxa]; rfl
      | succ n => rw [insertMass_tail, min_eq_left hxa, hi]; rfl

def ranked (l : List ℝ) := padded (l.insertionSort (· ≥ ·))

@[simp] theorem ranked_nil : ranked [] = 0 := by simp [ranked]

theorem ranked_cons {x : ℝ} {l : List ℝ} (hx : 0 ≤ x) (hn : ∀ a ∈ l, 0 ≤ a) :
    ranked (x::l) = insertMass x (ranked l) := by
  unfold ranked
  rw [List.insertionSort_cons, insertMass_padded hx (List.pairwise_insertionSort _ _)
    (fun a ha => hn a ((List.mem_insertionSort _).mp ha))]

theorem ranked_perm {l r : List ℝ} (h : l.Perm r) : ranked l = ranked r :=
  congrArg padded (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm)))

theorem ranked_norm {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) : ‖ranked l‖ = l.sum :=
  (padded_norm _ (fun _ ha => hn _ ((List.mem_insertionSort _).mp ha))).trans
    (List.perm_insertionSort _ _).sum_eq

theorem ranked_nonneg {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) (i : ℕ) : 0 ≤ ranked l i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := fun b hb => hn b (List.mem_cons_of_mem a hb)
    rw [ranked_cons (hn _ (by simp)) ht]
    exact (ih ht).trans (insertMass_ge _ _ _)

theorem ranked_append {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) {r : List ℝ} (hr : ∀ a ∈ r, 0 ≤ a)
    (i : ℕ) : ranked r i ≤ ranked (l ++ r) i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := fun b hb => hn b (List.mem_cons_of_mem a hb)
    rw [List.cons_append, ranked_cons (hn _ (by simp)) (by intro t h; exact (List.mem_append.mp h).elim (ht t) (hr t))]
    exact (ih ht).trans (insertMass_ge _ _ _)

theorem ranked_smul {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) :
    ranked (l.map (fun x => r*x)) = r • ranked l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := fun b hb => hn b (List.mem_cons_of_mem a hb)
    have ha := hn a (by simp)
    rw [List.map_cons, ranked_cons (mul_nonneg hr ha) (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg hr (ht b hb)), ih ht, ranked_cons ha ht, insertMass_smul hr]

end
end AffineElliott
end

-- AffineElliott.PrimeLists
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def logFactors (n : ℕ) := n.primeFactorsList.map fun p : ℕ => log (p:ℝ)

def primeProfile (X : ℝ) (n : ℕ) : Profile := (log X)⁻¹ • ranked (logFactors n)

def primeList (n : ℕ) := primeProfile n n

variable {m n p : ℕ} {X : ℝ}

theorem logFactors_nonneg (n : ℕ) : ∀ x ∈ logFactors n, 0 ≤ x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).one_lt.le)

theorem logFactors_mul (hm : 0 < m) (hn : 0 < n) :
    (logFactors (m*n)).Perm (logFactors m ++ logFactors n) := by
  simpa [logFactors] using (Nat.perm_primeFactorsList_mul hm.ne' hn.ne').map (fun p : ℕ => log (p:ℝ))

theorem logFactors_sum (n : ℕ) : (logFactors n).sum = log n := by
  induction n using Nat.recOnMul with
  | zero => simp [logFactors]
  | one => simp [logFactors]
  | prime p hp => simp [logFactors, Nat.primeFactorsList_prime hp]
  | mul m n hm hn =>
    rcases Nat.eq_zero_or_pos m with rfl|hm'
    · simp [logFactors]
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · simp [logFactors]
    rw [(logFactors_mul hm' hn').sum_eq, List.sum_append, hm, hn, Nat.cast_mul,
      log_mul (by positivity) (by positivity)]

theorem primeProfile_ranked (hX : 1 ≤ X) (n : ℕ) :
    primeProfile X n = ranked (n.primeFactorsList.map fun p : ℕ => log (p:ℝ) / log X) := by
  rw [primeProfile, ← ranked_smul (logFactors_nonneg _) (inv_nonneg.mpr (log_nonneg hX))]
  simp [logFactors, Function.comp_def, div_eq_inv_mul]

@[simp] theorem primeProfile_one (X : ℝ) : primeProfile X 1 = 0 := by
  simp [primeProfile, logFactors]

theorem primeProfile_norm (hX : 1 ≤ X) (n : ℕ) :
    ‖primeProfile X n‖ = log n / log X := by
  rw [primeProfile, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (log_nonneg hX)),
    ranked_norm (logFactors_nonneg _), logFactors_sum, div_eq_inv_mul]

theorem primeProfile_small (hX : 1 < X) (hn : 0 < n) (h : (n:ℝ) ≤ X) :
    ‖primeProfile X n‖ ≤ 1 := by
  rw [primeProfile_norm hX.le]
  exact (div_le_one (log_pos hX)).mpr (log_le_log (by positivity) h)

theorem primeProfile_rescale {Y : ℝ} (hY : 1 < Y) (X : ℝ) (n : ℕ) :
    primeProfile X n = (log Y / log X) • primeProfile Y n := by
  have h := log_pos hY
  simp only [primeProfile, smul_smul]
  congr 1
  rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ h.ne', mul_one]

theorem primeProfile_change {Y : ℝ} (hY : 1 < Y) (X : ℝ) (n : ℕ) :
    dist (primeProfile X n) (primeProfile Y n) =
      |log Y / log X - 1| * ‖primeProfile Y n‖ := by
  rw [primeProfile_rescale hY, dist_eq_norm, ← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]

theorem primeList_change (hn : 1 < n) (X : ℝ) :
    dist (primeProfile X n) (primeList n) = |log n / log X - 1| := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  rw [primeList, primeProfile_change hn', primeProfile_norm hn'.le, div_self (log_pos hn').ne',
    mul_one]

theorem primeProfile_mul (hX : 1 ≤ X) (hp : p.Prime) (hm : 0 < m) :
    primeProfile X (p*m) = insertMass (log p / log X) (primeProfile X m) := by
  have hh : logFactors p = [log p] := by simp [logFactors, Nat.primeFactorsList_prime hp]
  have h := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  rw [primeProfile, primeProfile, ranked_perm (logFactors_mul hp.pos hm), hh,
    List.singleton_append, ranked_cons h (logFactors_nonneg m), div_eq_inv_mul,
    insertMass_smul (inv_nonneg.mpr (log_nonneg hX))]

theorem primeProfile_delete (hX : 1 ≤ X) (y : ℝ) (hn : 0 < n) :
    dist (primeProfile X n) (primeProfile X (rough y n)) = log (smooth y n) / log X := by
  obtain ⟨hs,hr⟩ := parts_pos y hn
  have hm : ∀ i, primeProfile X (rough y n) i ≤ primeProfile X n i := by
    intro i
    have h := ranked_append (logFactors_nonneg (smooth y n)) (logFactors_nonneg (rough y n)) i
    rw [← ranked_perm (logFactors_mul hs hr), parts_mul y hn] at h
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (log_nonneg hX))
  have hn' : ∀ i, 0 ≤ primeProfile X (rough y n) i :=
    fun i => mul_nonneg (inv_nonneg.mpr (log_nonneg hX))
      (ranked_nonneg (logFactors_nonneg (rough y n)) i)
  have he : log n = log (smooth y n) + log (rough y n) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, parts_mul y hn]
  rw [profile_mono_dist hn' hm, primeProfile_norm hX, primeProfile_norm hX, he, add_div, add_sub_cancel_right]

end
end AffineElliott
end

-- AffineElliott.Stick
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open TopologicalSpace MeasureTheory

instance profileSeparable : SeparableSpace Profile := by
  let t (s : Finset ℕ) (x : ℕ → ℝ) : Profile := ∑ i ∈ s, lp.single 1 i (x i)
  have hc (s : Finset ℕ) : Continuous (t s) :=
    continuous_finsetSum _ (fun i _ => (lp.isometry_single (p := 1) (E := fun _ : ℕ => ℝ) i
      ).continuous.comp (continuous_apply i))
  have hd : closure (⋃ s, Set.range (t s)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    apply mem_closure_of_tendsto (lp.hasSum_single (by simp) f)
    exact Eventually.of_forall fun s => Set.mem_iUnion.mpr ⟨s, ⇑f, rfl⟩
  rw [← isSeparable_univ_iff, ← hd]
  exact (IsSeparable.iUnion (fun s => isSeparable_range (hc s))).closure

instance profileMeasurable : MeasurableSpace Profile := borel Profile

instance profileBorel : BorelSpace Profile := ⟨rfl⟩

def stick (u : ℝ) (f : Profile) : Profile := insertMass u ((1-u) • f)

theorem insertMass_continuous : Continuous (fun p : ℝ × Profile => insertMass p.1 p.2) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  apply (insertMass_dist p.1 q.1 p.2 q.2).trans
  rw [← Real.dist_eq, Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem stick_continuous : Continuous (fun p : ℝ × Profile => stick p.1 p.2) :=
  insertMass_continuous.comp
    (show Continuous (fun p : ℝ × Profile => (p.1, (1-p.1) • p.2)) by fun_prop)

theorem stick_norm {u : ℝ} (hu : u ∈ unitInterval) {f : Profile} (hf : ‖f‖ ≤ 1) :
    ‖stick u f‖ ≤ 1 := by
  apply (insertMass_norm _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  nlinarith [hu.2]

theorem stick_contract {u : ℝ} (hu : u ≤ 1) (f g : Profile) :
    dist (stick u f) (stick u g) ≤ (1-u) * dist f g := by
  apply (insertMass_dist _ _ _ _).trans
  rw [sub_self, abs_zero, zero_add, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu), dist_eq_norm]

theorem stick_change (u v : ℝ) {f : Profile} (hf : ‖f‖ ≤ 1) :
    dist (stick u f) (stick v f) ≤ 2 * |u-v| := by
  apply (insertMass_dist _ _ _ _).trans
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show 1-u-(1-v) = v-u by ring, abs_sub_comm v u, two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hf)

abbrev Breaks := ℕ → unitInterval

def dropBreak (ω : Breaks) : Breaks := fun i => ω (i+1)

def sticks : ℕ → Breaks → Profile
  | 0, _ => 0
  | d+1, ω => stick (ω 0) (sticks d (dropBreak ω))

theorem sticks_continuous (d : ℕ) : Continuous (sticks d) := by
  induction d with
  | zero => simp [show sticks 0 = (fun _ => 0) from funext (fun _ => rfl), continuous_const]
  | succ d ih =>
    have ht : Continuous dropBreak := continuous_pi fun _ => continuous_apply _
    exact stick_continuous.comp ((continuous_subtype_val.comp (continuous_apply 0)).prodMk
      (ih.comp ht))

theorem sticks_bound (d : ℕ) (ω : Breaks) : ‖sticks d ω‖ ≤ 1 := by
  induction d generalizing ω with
  | zero => simp [sticks]
  | succ d ih => exact stick_norm (ω 0).property (ih _)

theorem sticks_mono (ω : Breaks) (i : ℕ) : Monotone (fun d => sticks d ω i) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing i ω with
  | zero =>
    apply le_trans _ (insertMass_ge (ω 0) ((1-(ω 0:ℝ)) • sticks 0 (dropBreak ω)) i)
    simp [sticks]
  | succ d ih =>
    exact insertMass_mono le_rfl (fun n =>
      mul_le_mul_of_nonneg_left (ih (dropBreak ω) n) (sub_nonneg.mpr (ω 0).property.2)) i

theorem sticks_nonneg (ω : Breaks) (d i : ℕ) : 0 ≤ sticks d ω i :=
  sticks_mono ω i (Nat.zero_le d)

theorem sticks_cauchy (ω : Breaks) : CauchySeq (fun d => sticks d ω) := by
  have he {d e : ℕ} (h : d ≤ e) : dist (sticks e ω) (sticks d ω) =
      ‖sticks e ω‖ - ‖sticks d ω‖ :=
    profile_mono_dist (sticks_nonneg ω d) (fun i => sticks_mono ω i h)
  have hm : Monotone (fun d => ‖sticks d ω‖) :=
    fun _ _ h => sub_nonneg.mp ((he h) ▸ dist_nonneg)
  have hc := (tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨d,rfl⟩; exact sticks_bound d ω⟩).cauchySeq
  rw [Metric.cauchySeq_iff'] at hc ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [he hn]
  simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hn))] using hN n hn

def pd (ω : Breaks) : Profile := (cauchySeq_tendsto_of_complete (sticks_cauchy ω)).choose

theorem sticks_tendsto (ω : Breaks) : Tendsto (fun d => sticks d ω) atTop (𝓝 (pd ω)) :=
  (cauchySeq_tendsto_of_complete (sticks_cauchy ω)).choose_spec

theorem pd_bound (ω : Breaks) : ‖pd ω‖ ≤ 1 :=
  le_of_tendsto (sticks_tendsto ω).norm (Eventually.of_forall fun d => sticks_bound d ω)

theorem pd_measurable : Measurable pd :=
  measurable_of_tendsto_metrizable (fun d => (sticks_continuous d).measurable)
    (tendsto_pi_nhds.mpr sticks_tendsto)

theorem pd_unfold (ω : Breaks) : pd ω = stick (ω 0) (pd (dropBreak ω)) := by
  apply tendsto_nhds_unique ((sticks_tendsto ω).comp (tendsto_add_atTop_nat 1))
  have hp : Tendsto (fun n => ((ω 0 : ℝ), sticks n (dropBreak ω))) atTop
      (𝓝 ((ω 0 : ℝ), pd (dropBreak ω))) :=
    tendsto_const_nhds.prodMk_nhds (sticks_tendsto (dropBreak ω))
  have h := stick_continuous.continuousAt.tendsto.comp hp
  exact h

end
end AffineElliott
end

-- AffineElliott.PDLaw
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory ProbabilityTheory

def uniforms : Measure Breaks := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

instance uniforms_probability : IsProbabilityMeasure uniforms := by
  unfold uniforms
  infer_instance

def pdLaw : ProbabilityMeasure Profile :=
  ⟨uniforms.map pd, (Measure.isProbabilityMeasure_map_iff pd_measurable.aemeasurable).mpr
    inferInstance⟩

def pdMean (f : Profile → ℝ) : ℝ := ∫ ω, f (pd ω) ∂uniforms

theorem pdMean_eq {f : Profile → ℝ} (hf : Measurable f) :
    pdMean f = ∫ x, f x ∂(pdLaw : Measure Profile) :=
  (integral_map pd_measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem uniforms_indep : iIndepFun (fun i (ω : Breaks) => ω i) uniforms :=
  iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
    (X := fun _ => id) (fun _ => measurable_id)

theorem dropBreak_measurable : Measurable dropBreak :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem uniforms_shift : uniforms.map dropBreak = uniforms := by
  have h := uniforms_indep.precomp Nat.succ_injective
  have he := h.map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)
  change uniforms.map dropBreak = Measure.infinitePi (fun i : ℕ =>
      uniforms.map fun ω => ω (i+1)) at he
  simpa only [uniforms, Measure.infinitePi_map_eval] using he

theorem uniforms_split : uniforms.map (fun ω => (ω 0, dropBreak ω)) =
    (volume : Measure unitInterval).prod uniforms := by
  have hd := uniforms_indep.indepFun_set {0} (Set.Ioi 0) (by simp)
    (fun _ => measurable_pi_apply _)
  have hi : IndepFun (fun ω : Breaks => ω 0) dropBreak uniforms :=
    hd.comp (show Measurable (fun a : ↥({0} : Set ℕ) → unitInterval => a ⟨0,by simp⟩)
      from measurable_pi_apply _ )
      (show Measurable (fun a : ↥(Set.Ioi (0:ℕ)) → unitInterval =>
        (fun i : ℕ => a ⟨i+1,Nat.succ_pos _⟩)) from
        Measurable.of_eval (fun _ => measurable_pi_apply _))
  rw [hi.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    dropBreak_measurable.aemeasurable, uniforms_shift]
  unfold uniforms
  rw [Measure.infinitePi_map_eval]

theorem uniform_interval (g : ℝ → ℝ) :
    (∫ u : unitInterval, g u) = ∫ u in (0:ℝ)..1, g u := by
  rw [integral_subtype (s := unitInterval) measurableSet_Icc g,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

theorem pdMean_rec {f : Profile → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖x‖ ≤ 1 → |f x| ≤ C) :
    pdMean f = ∫ u in (0:ℝ)..1, pdMean (f ∘ stick u) := by
  let G : unitInterval × Breaks → ℝ := fun z => f (stick z.1 (pd z.2))
  have hp : Measurable (fun z : unitInterval × Breaks => ((z.1 : ℝ), pd z.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (pd_measurable.comp measurable_snd)
  have hm : Measurable G := hf.comp (stick_continuous.measurable.comp hp)
  have hi : Integrable G ((volume : Measure unitInterval).prod uniforms) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z =>
      hb _ (stick_norm z.1.property (pd_bound _)))
  calc
    pdMean f = ∫ ω, G (ω 0, dropBreak ω) ∂uniforms := by
      unfold pdMean
      exact integral_congr_ae (Eventually.of_forall fun ω => congrArg f (pd_unfold ω))
    _ = ∫ z, G z ∂(volume.prod uniforms) := by
      rw [← uniforms_split, integral_map ((measurable_pi_apply 0).prodMk dropBreak_measurable).aemeasurable
        hm.aestronglyMeasurable]
    _ = ∫ u : unitInterval, pdMean (f ∘ stick u) := integral_prod G hi
    _ = _ := uniform_interval (fun u => pdMean (f ∘ stick u))

def RLip {E : Type} [PseudoMetricSpace E] (K : ℝ) (g : E → ℝ) : Prop :=
  ∀ x y, |g x - g y| ≤ K * dist x y

theorem RLip.cont {E : Type} [PseudoMetricSpace E] {K : ℝ} {g : E → ℝ} (h : RLip K g) :
    Continuous g := by
  apply LipschitzWith.continuous (K := K.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)

variable {K : ℝ} {f : Profile → ℝ}

theorem RLip.ball (hf : RLip K f) (hk : 0 ≤ K) {x : Profile} (hx : ‖x‖ ≤ 1) :
    |f x - f 0| ≤ K := by
  simpa using (hf x 0).trans (mul_le_of_le_one_right hk (by simpa using hx))

theorem RLip.abs_ball (hf : RLip K f) (hk : 0 ≤ K) {x : Profile} (hx : ‖x‖ ≤ 1) :
    |f x| ≤ K + |f 0| :=
  (abs_sub_abs_le_abs_sub (f x) (f 0)).trans (hf.ball hk hx) |> sub_le_iff_le_add.mp

theorem RLip.integrable_pd (hf : RLip K f) (hk : 0 ≤ K) :
    Integrable (fun ω => f (pd ω)) uniforms :=
  (integrable_const (K+|f 0|)).mono' (hf.cont.measurable.comp pd_measurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => hf.abs_ball hk (pd_bound ω))

theorem RLip.pd_bound (hf : RLip K f) (hk : 0 ≤ K) (h0 : f 0 = 0) : |pdMean f| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := uniforms) (f := fun ω => f (pd ω))
    (C := K) (Eventually.of_forall fun ω => by
      simpa [h0] using hf.ball hk (AffineElliott.pd_bound ω))
  simpa [pdMean] using h

theorem RLip.stick_comp (hf : RLip K f) (hk : 0 ≤ K) {u : ℝ} (hu : u ≤ 1) :
    RLip (K*(1-u)) (f ∘ stick u) := fun x y =>
  (hf _ _).trans ((mul_le_mul_of_nonneg_left (stick_contract hu x y) hk).trans_eq
    (mul_assoc _ _ _).symm)

theorem RLip.pd_stick (hf : RLip K f) (hk : 0 ≤ K) :
    RLip (2*K) (fun u : ℝ => pdMean (f ∘ stick u)) := by
  have hi (u : ℝ) : Integrable (fun ω => f (stick u (pd ω))) uniforms := by
    have hh : RLip (K*|1-u|) (f ∘ stick u) := by
      intro x y
      apply (hf _ _).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk
      apply (insertMass_dist _ _ _ _).trans
      rw [sub_self, abs_zero, zero_add, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        dist_eq_norm]
    exact hh.integrable_pd (by positivity)
  intro u v
  simp only [pdMean, Function.comp_apply, ← integral_sub (hi u) (hi v)]
  have h := norm_integral_le_of_norm_le_const (μ := uniforms)
    (f := fun ω => f (stick u (pd ω)) - f (stick v (pd ω))) (C := 2*K*|u-v|)
    (Eventually.of_forall fun ω => by
      apply (hf _ _).trans
      apply (mul_le_mul_of_nonneg_left (stick_change u v (AffineElliott.pd_bound ω)) hk).trans_eq
      ring)
  simpa [Real.dist_eq] using h

end
end AffineElliott
end

-- AffineElliott.Height
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def decoder {k : ℕ} (v : Fin k → ℝ) := (Matrix.vandermonde v).transpose⁻¹

def amplification {k : ℕ} (v : Fin k → ℝ) :=
  1 + ∑ j, ∑ l, |decoder v j l|

theorem amplification_ge {k : ℕ} (v : Fin k → ℝ) : 1 ≤ amplification v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem recover_heights {k : ℕ} {v : Fin k → ℝ} (hv : Function.Injective v)
    (t : Fin k → ℝ) (j : Fin k) : ∑ l, decoder v j l * moment v t l = t j := by
  let V := (Matrix.vandermonde v).transpose
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero,show V.det = (Matrix.vandermonde v).det from Matrix.det_transpose _]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have he : V⁻¹.mulVec (V.mulVec t) = t := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul V hV,Matrix.one_mulVec]
  exact congrFun he j

theorem height_bound {k : ℕ} {v t : Fin k → ℝ} {X K : ℝ} (hv : Function.Injective v)
    (hx : 1 ≤ X) (hK : 0 ≤ K) (hr : Resonance v t X K) (j : Fin k) :
    |t j| ≤ amplification v * K * X^(k-1) := by
  have hx0 : 0 ≤ X := by linarith
  rw [← recover_heights hv t j]
  calc
    _ ≤ ∑ l, |decoder v j l * moment v t l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |decoder v j l| * (K*X^(k-1)) := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr l).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (show l.val ≤ k-1 by omega)) hK)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,mul_assoc (amplification v)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (single_le_sum (f:=fun i => ∑ l, |decoder v i l|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j))
        (le_add_of_nonneg_left zero_le_one)

end
end AffineElliott
end

-- AffineElliott.MomentSize
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {v t : Fin k → ℝ} {x X A R : ℝ}

def shiftRadius (v : Fin k → ℝ) : ℝ := 1 + ∑ i, |v i|

theorem shiftRadius_ge (v : Fin k → ℝ) : 1 ≤ shiftRadius v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem shiftRadius_bound (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ shiftRadius v :=
  (single_le_sum (f:=fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem shiftRadius_half (h : 2*shiftRadius v ≤ X) (hx : X ≤ x) (i : Fin k) :
    |v i / x| ≤ 1/2 := by
  have hp : 0 < x := by linarith [shiftRadius_ge v]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith [shiftRadius_bound v i]

theorem translate_pos (h : 2*shiftRadius v ≤ X) (hx : X ≤ x) (i : Fin k) :
    0 < x+v i := by
  linarith [shiftRadius_ge v,(abs_le.mp (shiftRadius_bound v i)).1]

def momentSize (v t : Fin k → ℝ) (X : ℝ) := ∑ l : Fin k, |moment v t l|/X^l.val

theorem momentSize_nonneg (v t : Fin k → ℝ) (hx : 0 ≤ X) : 0 ≤ momentSize v t X :=
  sum_nonneg fun _ _ => by positivity

theorem momentSize_bound (v t : Fin k → ℝ) (hx : 0 < X) (l : Fin k) :
    |moment v t l| / X^l.val ≤ momentSize v t X :=
  single_le_sum (f:=fun j : Fin k => |moment v t j| / X^j.val)
    (fun _ _ => by positivity) (mem_univ l)

theorem momentSize_resonance (v t : Fin k → ℝ) (hx : 0 < X) :
    Resonance v t X (momentSize v t X) :=
  fun l => (div_le_iff₀ (by positivity)).mp (momentSize_bound v t hx l)

theorem resonance_size (hx : 0 < X) (h : momentSize v t X ≤ R) : Resonance v t X R := by
  intro l
  exact (div_le_iff₀ (by positivity)).mp ((momentSize_bound v t hx l).trans h)

theorem sized_heights (hv : Function.Injective v) (hx : 1 ≤ X) (t : Fin k → ℝ)
    (i : Fin k) : |t i| ≤ amplification v * momentSize v t X * X^(k-1) :=
  height_bound hv hx (momentSize_nonneg _ _ (zero_le_one.trans hx))
    (momentSize_resonance _ _ (zero_lt_one.trans_le hx)) i

def momentWeight (v : Fin k → ℝ) := ∑ l : Fin k, ∑ i, |v i ^ l.val|

theorem momentSize_box (v : Fin k → ℝ) (hx : 1 ≤ X) (ht : ∀ i, |t i| ≤ X^A) :
    momentSize v t X ≤ momentWeight v * X^A := by
  rw [momentSize,momentWeight,sum_mul]
  refine sum_le_sum fun l _ => ?_
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ hx)).trans
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ht i) (abs_nonneg _)

theorem momentSize_eventually (v : Fin k → ℝ) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : Fin k → ℝ, (∀ i, |t i| ≤ X^A) → momentSize v t X ≤ X^(A+1) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (momentWeight v)] with X hx he t ht
  rw [rpow_add (zero_lt_one.trans_le hx),rpow_one,mul_comm]
  exact (momentSize_box v hx ht).trans (mul_le_mul_of_nonneg_right he
    (rpow_nonneg (zero_le_one.trans hx) _))

end
end AffineElliott
end

-- AffineElliott.Cycle
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {q r n m : ℕ} {f g : ℕ → ℂ}

def cycle (q : ℕ) (f : ℕ → ℂ) : ℂ := (∑ n ∈ range q, f n)/q

theorem periodic_enlarge {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q) (hd : q ∣ r) :
    Function.Periodic f r := by
  obtain ⟨d,rfl⟩ := hd
  simpa only [Nat.cast_id,mul_comm d] using hf.nat_mul d

theorem periodic_mod {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q) (n : ℕ) :
    f (n % q) = f n := by
  have h := periodic_enlarge hf (dvd_mul_right q (n/q)) (n % q)
  rwa [Nat.mod_add_div,eq_comm] at h

theorem periodic_eq {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q)
    (he : n ≡ m [MOD q]) : f n = f m := by
  rw [← periodic_mod hf n,← periodic_mod hf m,show n % q=m % q from he]

theorem periodic_shift_sum {E : Type*} [AddCommGroup E] {f : ℕ → E}
    (hf : Function.Periodic f q) (a : ℕ) :
    ∑ n ∈ range q, f (a+n) = ∑ n ∈ range q, f n := by
  have e := sum_range_add f a q
  rw [add_comm a q,sum_range_add] at e
  have h : ∑ n ∈ range a, f (q+n) = ∑ n ∈ range a, f n :=
    sum_congr rfl fun n _ => by rw [add_comm,hf n]
  rw [h,add_comm] at e
  exact (add_left_cancel e).symm

theorem cycle_shift (hf : Function.Periodic f q) (a : ℕ) :
    cycle q (fun n => f (a+n)) = cycle q f := by rw [cycle,cycle,periodic_shift_sum hf]

theorem periodic_blocks (hf : Function.Periodic f q) (d : ℕ) :
    ∑ n ∈ range (q*d), f n = (d:ℂ) * ∑ n ∈ range q, f n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih,periodic_shift_sum hf,Nat.cast_succ,add_mul,one_mul]

theorem cycle_dvd (hf : Function.Periodic f q) (hr : 0 < r) (hd : q ∣ r) :
    cycle r f = cycle q f := by
  obtain ⟨d,rfl⟩ := hd
  have hq := Nat.pos_of_mul_pos_right hr
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₁ : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hr).ne'
  rw [cycle,cycle,periodic_blocks hf,Nat.cast_mul]
  field_simp

theorem cycle_Ico (hf : Function.Periodic f q) (hq : 0 < q) (a : ℕ) (hd : q ∣ r) :
    ∑ n ∈ Ico a (a+r), f n = (r:ℂ) * cycle q f := by
  obtain ⟨d,rfl⟩ := hd
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    periodic_shift_sum (periodic_enlarge hf (dvd_mul_right q d)),
    periodic_blocks hf,Nat.cast_mul,cycle]
  field_simp

theorem cycle_norm (hq : 0 < q) (hf : ∀ n, ‖f n‖ ≤ 1) : ‖cycle q f‖ ≤ 1 := by
  rw [cycle,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hq),one_mul]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun n _ => hf n)).trans_eq (by simp))

theorem sum_zmod [NeZero q] (f : ℕ → ℂ) :
    ∑ u : ZMod q, f u.val = ∑ n ∈ range q, f n := by
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr (ZMod.val_lt u))
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun _ _ => rfl)
  exact fun n hn => ⟨n,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩

theorem cycle_crt (hq : 0 < q) (hr : 0 < r) (h : q.Coprime r)
    (hf : Function.Periodic f q) (hg : Function.Periodic g r) :
    cycle (q*r) (fun n => f n * g n) = cycle q f * cycle r g := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  let e := ZMod.chineseRemainder h
  rw [cycle,cycle,cycle,Nat.cast_mul,div_mul_div_comm]
  congr 1
  rw [← sum_zmod,← sum_zmod f,← sum_zmod g]
  let F (v : ZMod q × ZMod r) := f v.1.val * g v.2.val
  calc
    _ = ∑ u : ZMod (q*r), F (e u) := by
      refine sum_congr rfl fun u _ => ?_
      have he : e u = ((u.val : ZMod q),(u.val : ZMod r)) := by
        have ee := map_natCast e u.val
        rw [ZMod.natCast_zmod_val] at ee
        exact ee
      simp only [he,F,ZMod.val_natCast,periodic_mod hf,periodic_mod hg]
    _ = ∑ v, F v := Equiv.sum_comp e.toEquiv F
    _ = _ := by rw [Fintype.sum_prod_type]; simp [F,sum_mul_sum]

end
end AffineElliott
end

-- AffineElliott.RealWave
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X η : ℝ}

def wave (φ : ℝ → ℝ) (x : ℝ) := Complex.exp ((φ x : ℂ) * Complex.I)

theorem wave_norm (φ : ℝ → ℝ) (x : ℝ) : ‖wave φ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def logPhase (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, t i * log ((a i:ℝ)*x + (b i:ℝ))

def cellIntegral (φ : ℝ → ℝ) (I : Finset ℕ) : ℂ :=
  ∑ n ∈ I, ∫ x in (n:ℝ)..(n+1:ℝ), wave φ x

theorem cell_bound (φ : ℝ → ℝ) (n : ℕ) :
    ‖∫ x in (n:ℝ)..(n+1:ℝ), wave φ x‖ ≤ 1 := by
  apply (norm_integral_le_of_norm_le_const (fun x _ => (wave_norm φ x).le)).trans
  simp

theorem cellIntegral_bound (φ : ℝ → ℝ) (I : Finset ℕ) : ‖cellIntegral φ I‖ ≤ I.card :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun n _ => cell_bound φ n)).trans_eq
    (by simp))

def ShortTest (X η : ℝ) (v : ℕ → ℂ) (I : Finset ℕ) (J : ℂ) :=
  ∀ P : ℕ, 0 < P → (P:ℝ) ≤ X^η → ∀ u : ℕ → ℂ, Weight P u →
    ‖(∑ n ∈ I, u n * v n) - cycle P u * J‖ ≤ X / (X^η)^2

def LogShort (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ∀ A : ℝ, 1 ≤ A → ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
    ∀ t : Fin k → ℝ, (∀ j, |t j| ≤ X^A) → ∀ I : Finset ℕ, InScale X I →
    ShortTest X η (fun n => wave (logPhase a b t) n) I (cellIntegral (logPhase a b t) I)

def LogDecay (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ X : ℝ in atTop,
    ∀ t : Fin k → ℝ, ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖cellIntegral (logPhase a b t) I‖ → Resonance (beta a b) t X R

end
end AffineElliott
end
