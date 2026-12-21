import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.ZwsAll.Batch01
import Conjectures.Goldbach.ZwsAll.Batch16
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch17
import Conjectures.Goldbach.ZwsAll.Batch08
import Conjectures.Goldbach.ZwsAll.Batch06
import Mathlib.Data.List.Perm.Subperm
import Conjectures.Goldbach.ZwsAll.Batch09
import Conjectures.Goldbach.ZwsAll.Batch35
import Conjectures.Goldbach.ZwsAll.ReciprocalMicroBoxes
import Conjectures.Goldbach.ZwsAll.Batch33

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Count.DensityMean -/
section
noncomputable section
namespace SignedReflection.Packets.Quantitative.LocalProduct
open Finset Real

private lemma log_factorial (n : ℕ) (hn : 16 ≤ n) :
    log (n.factorial : ℝ) ≤ n * log n - 0.5 * n := by
  have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := sum_log_le (x := n) (by linarith)
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at h₁
  have h₂ := log_le_sub_one_of_pos (show 0 < (n : ℝ)/4 by linarith)
  rw [log_div (by linarith) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow] at h₂
  norm_num at h₂
  linarith only [h₁, h₂, h, log_two_lt_d9]

private lemma log_primes (s : Finset ℕ) (n : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ s, log p ≤ 1.5 * n := by
  have h := Chebyshev.theta_le_log4_mul_x (x := n) (by positivity)
  unfold Chebyshev.theta at h
  rw [Nat.floor_natCast] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (h.trans ?_)
  · intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs p hp).1.pos,(hs p hp).2⟩, (hs p hp).1⟩
  · intro p _ _
    exact log_natCast_nonneg _
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]

private lemma prime_share (p n : ℕ) (hp : Nat.Prime p) :
    n * (log p / (p+1)) ≤ ((n.factorial.factorization p : ℝ) * log p) + log p := by
  have hd : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using (single_le_sum (f := fun i : ℕ => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
  have hlo : n ≤ p * (n / p + 1) := by
    rw [mul_add, mul_one]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp.pos
    omega
  have hreal : (n:ℝ) ≤ p * ((n.factorial.factorization p : ℝ) + 1) := by
    exact_mod_cast hlo.trans (Nat.mul_le_mul_left p (Nat.add_le_add_right hd 1))
  rw [← add_one_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h' : (n:ℝ) ≤ (p+1) * ((n.factorial.factorization p : ℝ) + 1) := by
    linarith only [hreal, Nat.cast_nonneg (α := ℝ) (n.factorial.factorization p)]
  linarith only [mul_le_mul_of_nonneg_right h' (log_natCast_nonneg p)]

private lemma log_part (s : Finset ℕ) (n : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ s, (n.factorial.factorization p : ℝ) * log p ≤ log (n.factorial : ℝ) := by
  have eq := congrArg (fun k : ℕ => log k) (Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero)
  rw [Nat.cast_prod, log_prod] at eq
  · simp only [Nat.cast_pow, log_pow] at eq
    rw [eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1,
        Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2, n.factorial_ne_zero⟩
    · intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero

theorem mean_bound (s : Finset ℕ) (t : ℝ) (ht : 4 ≤ t)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ exp t) :
    ∑ p ∈ s, log p / (p+1) ≤ t + 1 := by
  let n := ⌊exp t⌋₊
  have hn : 16 ≤ n := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 16)).mp
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    norm_num
    linarith only [ht, log_two_lt_d9]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n :=
    fun p hp => ⟨(hs p hp).1, Nat.le_floor (hs p hp).2⟩
  have hlog : log n ≤ t :=
    (log_le_iff_le_exp hn').mpr (Nat.floor_le (exp_pos _).le)
  have h := sum_le_sum (s := s) (fun p hp => prime_share p n (hs p hp).1)
  rw [← mul_sum, sum_add_distrib] at h
  apply le_of_mul_le_mul_left _ hn'
  linarith only [h, log_part s n hs', log_primes s n hs', log_factorial n hn,
    mul_le_mul_of_nonneg_left hlog hn'.le]

end SignedReflection.Packets.Quantitative.LocalProduct
end
end

/- Chen.Count.DensityOdd -/
section
noncomputable section
namespace SignedReflection.Packets.Quantitative.LocalProduct
open Finset Real

theorem harmonic_odd (s : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ d ∈ s, Odd d ∧ (d:ℝ) ≤ a) :
    ∑ d ∈ s, (d:ℝ)⁻¹ ≤ 1 + log a / 2 := by
  induction s using Finset.induction_on_max generalizing a with
  | empty =>
    rw [sum_empty]
    linarith only [log_nonneg ha]
  | insert p s hm ih =>
    obtain ⟨ho,hpa⟩ := hs p (mem_insert_self _ _)
    have hpo : p  %  2 = 1 := Nat.odd_iff.mp ho
    have hd : ∀ d ∈ s, Odd d ∧ (d:ℝ) ≤ (p:ℝ) - 2 := by
      intro d hds
      have hdo := (hs d (mem_insert_of_mem hds)).1
      have := Nat.odd_iff.mp hdo
      have := hm d hds
      exact ⟨hdo, le_sub_iff_add_le.mpr (by exact_mod_cast (show d + 2 ≤ p by omega))⟩
    rw [sum_insert (fun h => (hm p h).false)]
    by_cases h : p = 1
    · have he : s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hds
        have := (hd d hds).2
        subst p
        norm_num at this
        linarith only [this, Nat.cast_nonneg (α := ℝ) d]
      rw [he, sum_empty, h, Nat.cast_one, inv_one]
      linarith only [log_nonneg ha]
    have hp : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hl := log_le_sub_one_of_pos (show 0 < ((p:ℝ) - 2) / p by
      apply div_pos <;> linarith)
    rw [log_div (by linarith) (by linarith), sub_div, div_self (by linarith),
      div_eq_mul_inv] at hl
    linarith only [hl, ih (p-2) (by linarith) hd, log_le_log (by linarith) hpa]

private lemma product_odd_aux (s : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ p ∈ s, Odd p ∧ 3 ≤ p ∧ (p:ℝ) ≤ a) :
    (a+1)/(2*a) ≤ ∏ p ∈ s, ((1 - 1 / ((p:ℝ)-1)) * (1 + (p:ℝ)⁻¹)) := by
  induction s using Finset.induction_on_max generalizing a with
  | empty =>
    rw [prod_empty, div_le_iff₀ (by linarith)]
    linarith only [ha]
  | insert p s hm ih =>
    obtain ⟨ho,hp,hpa⟩ := hs p (mem_insert_self _ _)
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have hd : ∀ d ∈ s, Odd d ∧ 3 ≤ d ∧ (d:ℝ) ≤ (p:ℝ) - 2 := by
      intro d hds
      obtain ⟨hdo,h3,-⟩ := hs d (mem_insert_of_mem hds)
      have := Nat.odd_iff.mp hdo
      have := Nat.odd_iff.mp ho
      have := hm d hds
      exact ⟨hdo, h3, le_sub_iff_add_le.mpr (by exact_mod_cast (show d + 2 ≤ p by omega))⟩
    rw [prod_insert (fun h => (hm p h).false)]
    have h₁ : (0:ℝ) < p - 1 := by linarith
    have h₂ : (0:ℝ) < p - 2 := by linarith
    have h₀ : (0:ℝ) < p := by linarith
    calc
      _ ≤ ((p:ℝ)+1)/(2*p) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        linarith only [hpa]
      _ = (1 - 1 / ((p:ℝ)-1)) * (1 + (p:ℝ)⁻¹) * (((p:ℝ)-2+1)/(2*(p-2))) := by
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (ih (p-2) (by linarith) hd)
        exact mul_nonneg (sub_nonneg.mpr ((div_le_one h₁).mpr (by linarith))) (by positivity)

theorem product_odd (s : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ p ∈ s, Odd p ∧ 3 ≤ p ∧ (p:ℝ) ≤ a) :
    1 / 2 ≤ (∏ p ∈ s, (1 - 1 / ((p:ℝ)-1))) * ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := by
  rw [← prod_mul_distrib]
  apply le_trans _ (product_odd_aux s a ha hs)
  rw [le_div_iff₀ (by linarith)]
  linarith

end SignedReflection.Packets.Quantitative.LocalProduct
end
end

/- Chen.Count.DensityMass -/
section
noncomputable section
namespace SignedReflection.Packets.Quantitative.LocalProduct
open Finset Real

private def D (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private lemma D_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < (D s : ℝ) := by
  exact_mod_cast (prod_pos (fun p hp => (hs p hp).pos) : 0 < ∏ p ∈ s, p)

private lemma D_odd {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) :
    Odd (D s) := by
  unfold D
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    rw [prod_insert hn]
    exact (hs p (mem_insert_self _ _)).mul (ih fun q hq => hs q (mem_insert_of_mem hq))

private lemma mass (s : Finset ℕ) :
    ∑ a ∈ s.powerset, (D a : ℝ)⁻¹ = ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := by
  simp only [prod_one_add, D, Nat.cast_prod, prod_inv_distrib]

private lemma moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ a ∈ s.powerset, log (D a) * (D a : ℝ)⁻¹) =
      (∑ p ∈ s, log p / (p+1)) * ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert p s hn ih =>
    have hps : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p (mem_insert_self _ _)).pos
    have hstep :
        (∑ a ∈ s.powerset, log (D (insert p a)) * (D (insert p a) : ℝ)⁻¹) =
          (p:ℝ)⁻¹ * (log p * (∑ a ∈ s.powerset, (D a : ℝ)⁻¹) +
          ∑ a ∈ s.powerset, log (D a) * (D a : ℝ)⁻¹) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have hpa : p ∉ a := fun h => hn (mem_powerset.mp ha h)
      have hd := D_pos (s := a) fun q hq => hps q (mem_powerset.mp ha hq)
      rw [show D (insert p a) = p * D a from prod_insert hpa, Nat.cast_mul,
        log_mul hp.ne' hd.ne', mul_inv]
      ring
    rw [sum_powerset_insert hn, hstep, mass, ih hps, sum_insert hn, prod_insert hn]
    field_simp
    ring

private lemma low_mass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p)
    (b : ℝ) (hb : 0 ≤ b) :
    (∑ a ∈ s.powerset with log (D a) ≤ b, (D a : ℝ)⁻¹) ≤ 1 + b / 2 := by
  let u := s.powerset.filter (fun a => log (D a) ≤ b)
  have hsub : ∀ a ∈ u, a ⊆ s :=
    fun _ ha => mem_powerset.mp (mem_filter.mp ha).1
  have hprime : ∀ a ∈ u, ∀ p ∈ a, Nat.Prime p :=
    fun a ha p hp => (hs p (hsub a ha hp)).1
  have hinj : Set.InjOn D ↑u := by
    intro a ha c hc h
    have he := congrArg Nat.primeFactors h
    unfold D at he
    rwa [Nat.primeFactors_prod (hprime a ha), Nat.primeFactors_prod (hprime c hc)] at he
  have h := harmonic_odd (u.image D) (exp b) (one_le_exp_iff.mpr hb) (by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact ⟨D_odd (fun p hp => (hs p (hsub a ha hp)).2),
      (log_le_iff_le_exp (D_pos (hprime a ha))).mp (mem_filter.mp ha).2⟩)
  rw [sum_image hinj, log_exp] at h
  exact h

theorem mass_bound (s : Finset ℕ) (t : ℝ) (ht : 4 ≤ t)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ exp t) :
    ∏ p ∈ s, (1 + (p:ℝ)⁻¹) ≤ 2*t+4 := by
  have hmean := mean_bound s t ht fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩
  have hlow := low_mass s (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
    (2*(t+1)) (by linarith)
  have he :
      2*(t+1) * (∑ a ∈ s.powerset, (D a : ℝ)⁻¹) ≤
      2*(t+1) * (∑ a ∈ s.powerset with log (D a) ≤ 2*(t+1), (D a : ℝ)⁻¹) +
      ∑ a ∈ s.powerset, log (D a) * (D a : ℝ)⁻¹ := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    split
    · exact le_add_of_nonneg_right (mul_nonneg (log_natCast_nonneg _) (by positivity))
    · rename_i h
      rw [mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  rw [mass, moment s (fun p hp => (hs p hp).1)] at he
  have hpos : 0 < t+1 := by linarith
  have hprod : 0 ≤ ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := prod_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, mul_le_mul_of_nonneg_right hmean hprod,
    mul_le_mul_of_nonneg_left hlow hpos.le]

end SignedReflection.Packets.Quantitative.LocalProduct
end
end

/- Chen.Count.Density -/
section
noncomputable section
namespace SignedReflection.Packets.Quantitative
open SpectralChen.Intervals.Rows Finset Real LocalProduct

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem density_lower (N : ℕ) {t u : ℝ} (ht : 4 ≤ t) (hu : u ≤ exp t) :
    1 / 2 ≤ V N u * (2*t+4) := by
  let s := (range (⌊u⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)
  have hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp t := by
    intro p hp
    obtain ⟨hr, hpr, h3, -⟩ := mem_filter.mp hp
    have hb : p ≤ ⌊u⌋₊ := Nat.le_of_lt_succ (mem_range.mp hr)
    have h₀ : 0 ≤ u := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hb
      omega
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),h3,
      ((Nat.cast_le.mpr hb).trans (Nat.floor_le h₀)).trans hu⟩
  have hp := product_odd s (exp t) (one_le_exp_iff.mpr (by linarith))
    fun p h => (hs p h).2
  have hm := mass_bound s t ht fun p h =>
    ⟨(hs p h).1,(hs p h).2.1,(hs p h).2.2.2⟩
  exact hp.trans (mul_le_mul_of_nonneg_left hm (V_pos N u).le)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem density (N : ℕ) (hN : 42.28 ≤ log N) (u : ℝ)
    (hu : u ≤ exp (log N / 10)) : 42.28 / 25 ≤ V N u * log N := by
  have hd := density_lower N (by linarith only [hN] : 4 ≤ log N / 10) hu
  have h : 42.28 / 25 * (2*(log N/10)+4) ≤ (1/2) * log N := by
    linarith only [hN]
  apply le_of_mul_le_mul_right _ (by linarith only [hN] : 0 < 2*(log N/10)+4)
  linarith only [h, mul_le_mul_of_nonneg_right hd (log_natCast_nonneg N)]

end SignedReflection.Packets.Quantitative
end
end

/- Chen.Tail.HalfCorrections -/
section
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open High Real Finset

variable {N : ℕ}

theorem z_large (hL : 4600 ≤ log N) : 53 ≤ halfZ N := by
  unfold halfZ
  linarith only [hL,add_one_le_exp (0.089*log N)]

theorem safe_scale (hL : 4600 ≤ log N) :
    1000000000000 * (log N)^2 ≤ halfZ N := by
  have hp : (2500000000000000:ℝ) ≤ exp (0.049 * log N) := calc
    _ ≤ (2:ℝ)^60 := by norm_num
    _ ≤ (exp 1)^60 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [exp_one_gt_d9]) _
    _ = exp ((60:ℕ)* (1:ℝ)) := (exp_nat_mul 1 60).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hL])
  have hl : 0.02 * log N ≤ exp (0.02*log N) := by
    linarith only [add_one_le_exp (0.02*log N)]
  have h := mul_le_mul hp (pow_le_pow_left₀ (by linarith only [hL]) hl 2)
    (sq_nonneg _) (exp_pos _).le
  rw [pow_two, pow_two,← exp_add,← exp_add,
    show 0.049 * log N + (0.02 * log N + 0.02 * log N) = 0.089 * log N by ring] at h
  unfold halfZ
  linarith only [h]

theorem unit_small (hL : 4600 ≤ log N) (_he : Even N) :
    (N:ℝ)/halfZ N * log N ≤ 0.000000001 * B .first N (halfZ N) := by
  have hz : 0 < halfZ N := exp_pos _
  have hh : 0 < log N := by linarith only [hL]
  have hV := V_pos N (halfZ N)
  have hd := Quantitative.density N (by linarith only [hL]) (halfZ N)
    (exp_le_exp.mpr (by linarith only [hL]))
  have hm : log N ≤ 0.000000001 * V N (halfZ N) * halfZ N / 6 := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [mul_le_mul_of_nonneg_right hd hz.le,safe_scale hL,sq_nonneg (log N)]
  simp only [B]
  rw [div_mul_eq_mul_div,div_le_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N)]

theorem sizes (hN : 4 ≤ N) :
    1 ≤ √N ∧ √N ≤ (N:ℝ)/halfZ N ∧
      (halfY N+1)*(halfZ N+1) ≤ 4*√N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h0 := log_natCast_nonneg N
  have h1 : (1:ℝ) ≤ √N := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hyz : halfZ N ≤ halfY N := exp_le_exp.mpr (by linarith only [h0])
  have hy : 1 ≤ halfZ N := one_le_exp_iff.mpr (by linarith only [h0])
  have hz : 0 < halfZ N := exp_pos _
  have hb : halfY N * halfZ N ≤ √N := by
    rw [Real.le_sqrt (mul_nonneg (show 0 ≤ halfY N from (exp_pos _).le) hz.le) hp.le]
    unfold halfY halfZ
    rw [← exp_add,pow_two,← exp_add]
    exact (exp_le_exp.mpr (show log N / 3 + 0.089*log N + (log N / 3 + 0.089*log N)
      ≤ log N by linarith only [h0])).trans_eq (exp_log hp)
  have hx : halfZ N ≤ √N :=
    (le_mul_of_one_le_left hz.le (hy.trans hyz)).trans hb
  refine ⟨h1,(le_div_iff₀ hz).mpr ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)
  · have h := mul_le_mul (show halfY N + 1 ≤ 2*halfY N by linarith)
      (show halfZ N + 1 ≤ 2*halfZ N by linarith) (by linarith) (by linarith)
    linarith only [h,hb]

theorem unmarked_lower (hN : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N)
    (h : NegativeReading N) :
    (1-0.000616)*B .first N (halfZ N) ≤ S .first N (halfZ N) 1 := by
  obtain ⟨h1,h2,-⟩ := sizes hN
  have hm : (⌊√N⌋₊:ℝ)+2 ≤ (N:ℝ)/halfZ N * 4 := by
    linarith only [h1,h2,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have hc := mul_le_mul_of_nonneg_right hm (log_natCast_nonneg N)
  have hu := unmarked_le_row (by omega : 0 < N) (z_large hL)
  have hp : SpectralChen.Resolvent.points true 177 = 612550 := by decide +kernel
  unfold NegativeReading at h
  rw [hp] at h
  push_cast at h
  linarith only [hu,h,hc,unit_small hL he,B_pos hN .first (halfZ N)]

theorem square_upper (hN : 4 ≤ N) (hL : 4600 ≤ log N) :
    (∑ q ∈ outer N (halfZ N), (1/((q:ℝ)-1) - 1/(q:ℝ))) ≤ 2 / halfZ N := by
  have hz : 0 < halfZ N := exp_pos _
  have hlt : halfZ N ≤ N := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact (exp_le_exp.mpr (show 0.089*log N ≤ log N by linarith)).trans_eq (exp_log hn)
  have hu := Reciprocal.reciprocal_tail (by positivity : 0 < halfZ N / 2)
    (by linarith : halfZ N/2 ≤ N) (outer N (halfZ N)) (by
      intro p hp
      obtain ⟨hi,_,hh⟩ := mem_filter.mp hp
      exact ⟨by linarith only [hh,z_large hL],by exact_mod_cast (mem_range.mp hi).le⟩)
  rw [show 1/(halfZ N / 2) = 2 / halfZ N by ring] at hu
  exact hu.trans (sub_le_self _ (by positivity))

theorem ordinary_upper (g : Targets.GRH) (hN : 4 ≤ N) (hL : 4600 ≤ log N)
    (he : Even N) (h : PositiveReadings N) :
    debit .first N (halfZ N) (halfY N) ≤ 0.797727*B .first N (halfZ N) := by
  obtain ⟨_,h2,h3⟩ := sizes hN
  have hl := log_natCast_nonneg N
  have h0 := debit_sq_le (z:=halfZ N) (y:=halfY N) (cut_tail hN).2.1 N
  have h4 := marked_total N (show 0 ≤ halfZ N from (exp_pos _).le)
    (show 0 ≤ halfY N from (exp_pos _).le)
  have h5 := marked_half g hN hL h
  unfold marks at h5
  have h6 := mul_le_mul_of_nonneg_right (h3.trans
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4))) hl
  have h7 := mul_le_mul_of_nonneg_left (square_upper hN hL)
    (by positivity : 0 ≤ (N:ℝ)*(log N/4))
  rw [show (N:ℝ) * (log N/4) * (2 / halfZ N) = (N:ℝ)/halfZ N * log N / 2 by ring] at h7
  linarith only [h0,h4,h5,h6,h7,unit_small hL he,B_pos hN .first (halfZ N)]

end SignedReflection.Packets.HalfLine
end
end

/- Chen.Tail.HalfPrimeSpectrum -/
section
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real

variable {N q m : ℕ} {A J : List ℕ}

theorem dvd_prod_subset (hd : J.Nodup) (hs : J ⊆ A) : J.prod ∣ A.prod := by
  obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hs)
  rw [← hk.prod_eq]
  exact hj.prod_dvd_prod

def rad (N : ℕ) : ℝ := 0.089 * log N
def primeData (N q : ℕ) : Sample :=
  primeSample N (exp (rad N)) q (P (rad N)) (key (rad N) (P (rad N)))
    (primeReference (P (rad N)) q)

theorem rad_ge (hL : 4600 ≤ log N) : 200 ≤ rad N := by
  unfold rad
  linarith only [hL]

theorem p_odd {r : ℝ} : ∀ p ∈ P r, 3 ≤ p := by
  intro p hp
  exact le_trans (by decide) (mem_P.mp hp).2.1

theorem pA (hL : 4600 ≤ log N) (ha : A.Sublist (P (rad N))) :
    (A ++ seven).Nodup ∧ A ++ seven ⊆ P (rad N) ++ seven ∧
    ∀ p ∈ A ++ seven, Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (rad N) := by
  have h := ha.append_right seven
  exact ⟨(P_seven_nodup _).sublist h,h.subset,
    fun _ hp => (mem_P_seven (by linarith only [rad_ge hL] : 15 ≤ rad N)).mp (h.subset hp)⟩

def Mark (N q : ℕ) : Prop := (q = 1 ∨ q.Prime ∧ exp (rad N) < (q:ℝ)) ∧ N.Coprime q

theorem Mark.pos (h : Mark N q) : 0 < q := by
  rcases h.1 with rfl | h
  · decide
  · exact h.1.pos

theorem Mark.coprime_list (h : Mark N q)
    (hp : ∀ p ∈ J, Nat.Prime p ∧ (p:ℝ) ≤ exp (rad N)) : q.Coprime J.prod := by
  rcases h.1 with rfl | h
  · exact Nat.coprime_one_left _
  exact list_coprime fun p h' => (Nat.coprime_primes h.1 (hp p h').1).mpr
    (fun he => h.2.not_ge (he.symm ▸ (hp p h').2))

theorem prime_monomials (G : GRH) (hL : 4600 ≤ log N)
    (hq : Mark N q) (ha : A.Sublist (P (rad N)))
    (hm : ((q*A.prod:ℕ):ℝ) * seven.prod ≤ √N) :
    MonomialBound N ((primeData N q).μ - (primeData N q).μ₀)
      (A ++ seven) (log N / √N) := by
  obtain ⟨_,hsub,hp⟩ := pA hL ha
  intro J hJ hjs hactive
  have hp' : ∀ p ∈ J, Nat.Prime p ∧ (p:ℝ) ≤ exp (rad N) :=
    fun p h => ⟨(hp p (hjs h)).1,(hp p (hjs h)).2.2⟩
  have hcap : ((q*J.prod:ℕ):ℝ) ≤ √N := by
    have hz := list_primes_pos (J:=A++seven) fun p h => (hp p h).1
    have hd := Nat.le_of_dvd hz (dvd_prod_subset hJ hjs)
    have hx := Nat.mul_le_mul_left q hd
    rw [List.prod_append,← mul_assoc] at hx
    have hj := (Nat.cast_le (α:=ℝ)).mpr hx
    rw [Nat.cast_mul (q * A.prod)] at hj
    exact hj.trans hm
  have hh : exp (rad N) ≤ exp (log N / 10) :=
    exp_le_exp.mpr (by unfold rad; linarith only [hL])
  exact G.joint_hits (by linarith only [hL]) hh (hq.1.imp_right And.left) hq.2
    (P_seven_nodup _) hJ (List.Subset.trans hjs hsub) hp' hactive
    (hq.coprime_list hp') hcap

theorem prime_spectrum (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N)
    (hq : Mark N q) (ha : A.Sublist (P (rad N)))
    (hs : 1 ≤ ((primeData N q).node [] A).1) :
    |((primeData N q).node [] A).2| ≤ base ((primeData N q).node [] A).1 := by
  let D := primeData N q
  have hd := pA hL ha
  have hp : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_P.mp (ha.subset h)).1
  have hr := rad_ge hL
  have hk : 3*v seven ≤ D.key := by rw [v_seven]; exact (P_base G hr).le
  have hv := v_pos (p_odd (r:=rad N))
  have hC : 1 ≤ D.C * D.M := by
    change 1 ≤ V N (exp (rad N)) / v (P (rad N) ++ seven) * 1
    rw [mul_one]
    exact (one_le_div hv).mpr (v_le_V (by linarith only [hr]) N)
  have hm := Nat.mul_pos hq.pos (list_primes_pos hp)
  have htime := seven_time D A hk hs
  rw [Sample.time,logProduct_eq D (show 0 < D.Q from hq.pos) hp] at htime
  have ht : 3*(D.node [] A).1 ≤ 0.496*log N - log ((q*A.prod:ℕ):ℝ) := htime
  obtain ⟨hprice,hmod⟩ := prime_seven_scale (by omega : 0 < N) hm hL hs ht
  have hmono := prime_monomials G hL hq ha hmod
  have hε : 0 ≤ log N / √N := div_nonneg (log_natCast_nonneg _) (sqrt_nonneg _)
  have hrow := hmono.seven_bound hε D hL
    (fun p h => p_odd p (ha.subset h)) hd.1 (List.Subset.refl _)
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hf : D.factor A ≤ ((q*A.prod:ℕ):ℝ) :=
    hfc.trans (div_le_self (by positivity) hC)
  change |D.E [] A / (1.005 * v seven)| ≤ base (D.node [] A).1
  have hv7 : 0 < v seven := by rw [v_seven]; norm_num
  rw [abs_div,abs_of_pos (by positivity : 0 < 1.005 * v seven),
    Sample.E,SpectralChen.SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  exact (div_le_div_of_nonneg_right (mul_le_mul hf hrow (abs_nonneg _) (by positivity))
    (by positivity)).trans hprice

end SignedReflection.Packets.HalfLine
end
end

/- Chen.Tail.HalfReflectedSpectrum -/
section
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset

variable {N : ℕ} {A J : List ℕ} {C : ℝ}

def spanR (N : ℕ) := 0.19 * log N

theorem spanR_ge (hL : 4600 ≤ log N) : 200 ≤ spanR N := by
  unfold spanR
  linarith only [hL]

def productData (N : ℕ) (hL : 4600 ≤ log N) (C : ℝ) : Sample :=
  reflectedSample (Cell.infinite (log N) hL) N (P (spanR N))
    (key (spanR N) (P (spanR N))) C

theorem product_divisor {r : ℝ} (hr : 15 ≤ r) (hd : J.Nodup)
    (hj : J ⊆ P r ++ seven) :
    J.prod ∣ Cell.P (exp r) := by
  have e : J.prod = ∏ p ∈ J.toFinset, p := by
    clear hj
    induction J with
    | nil => simp
    | cons p J ih =>
      obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
      rw [List.prod_cons, List.toFinset_cons,prod_insert (by simpa using h),ih hn]
  rw [e]
  apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
  intro p hp
  obtain ⟨h,h',h''⟩ := (mem_P_seven hr).mp (hj (List.mem_toFinset.mp hp))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor h'')),h,h'⟩

theorem product_monomials (G : GRH) (hL : 4600 ≤ log N)
    (ha : A.Sublist (P (spanR N))) (hm : (A.prod:ℝ) * seven.prod ≤ √N) (C : ℝ) :
    ProductBound N ((productData N hL C).μ - (productData N hL C).μ₀)
      (A ++ seven) (spacingPrice N) := by
  have hr : 15 ≤ spanR N := by linarith only [spanR_ge hL]
  have hsub := (ha.append_right seven).subset
  have hpr : ∀ p ∈ A ++ seven, Nat.Prime p :=
    fun _ hp => ((mem_P_seven hr).mp (hsub hp)).1
  intro J hJ hjs hactive
  have hp : ∀ p ∈ J, Nat.Prime p := fun p h => hpr p (hjs h)
  have hjp := List.Subset.trans hjs hsub
  have hdiv := product_divisor hr hJ hjp
  have hcap : (J.prod:ℝ) ≤ √N := by
    have hd := Nat.le_of_dvd (list_primes_pos hpr) (dvd_prod_subset hJ hjs)
    have hj := (Nat.cast_le (α:=ℝ)).mpr hd
    rw [List.prod_append,Nat.cast_mul] at hj
    exact hj.trans hm
  have hc : N.Coprime J.prod := list_coprime fun p h =>
    ((hp p h).coprime_iff_not_dvd.mpr (hactive p h)).symm
  have h := Cell.infinite_error G.complete hL hdiv hc hcap
  change |(reflection (Cell.infinite (log N) hL) N -
    reflectedRef (Cell.infinite (log N) hL) N (P (spanR N))) (bits N J)| ≤ _
  rw [reflected_trace (P_seven_nodup _) hJ hjp hp hactive,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)/6)]
  exact h

theorem product_spectrum (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N)
    (hC : 1 ≤ C) (ha : A.Sublist (P (spanR N)))
    (hs : 1 ≤ ((productData N hL C).node [] A).1) :
    |((productData N hL C).node [] A).2| ≤ base ((productData N hL C).node [] A).1 := by
  let D := productData N hL C
  have hp : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_P.mp (ha.subset h)).1
  have hr := spanR_ge hL
  have hk : 3*v seven ≤ D.key := by rw [v_seven]; exact (P_base G hr).le
  have hm := list_primes_pos hp
  have htime := seven_time D A hk hs
  rw [Sample.time,logProduct_eq D (show 0 < D.Q from Nat.zero_lt_one) hp] at htime
  have ht : 3*(D.node [] A).1 ≤ 0.485*log N - log A.prod := by
    change 3*(D.node [] A).1 ≤ 0.485*log N - log (↑(1*A.prod:ℕ):ℝ) at htime
    rwa [one_mul] at htime
  obtain ⟨hprice,hmod⟩ := product_seven_scale (by omega : 0 < N) hm hL hs ht
  have hmono := product_monomials G hL ha hmod C
  have hnd := (P_seven_nodup _).sublist (ha.append_right seven)
  have hrow := hmono.seven_bound (spacing_cost N) D hL
    (fun p h => p_odd p (ha.subset h)) hnd (List.Subset.refl _)
  have hCM : 0.2814 ≤ D.C * D.M := by
    change (0.2814:ℝ) ≤ C * 0.2814
    linarith only [hC]
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hCM]) hp
  have hf : D.factor A ≤ (A.prod:ℝ)/0.2814 := by
    rw [show D.Q = 1 from rfl,one_mul] at hfc
    exact hfc.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hCM)
  change |D.E [] A / (1.005 * v seven)| ≤ base (D.node [] A).1
  have hv7 : 0 < v seven := by rw [v_seven]; norm_num
  rw [abs_div,abs_of_pos (by positivity : 0 < 1.005 * v seven),
    Sample.E,SpectralChen.SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  exact (div_le_div_of_nonneg_right (mul_le_mul hf hrow (abs_nonneg _) (by positivity))
    (by positivity)).trans hprice

end SignedReflection.Packets.HalfLine
end
end

/- Chen.Tail.HalfPrime -/
section
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open High Real

variable {N q : ℕ}

theorem prime_estimates (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (hq : Mark N q) :
    (primeData N q).Estimates := by
  have hr := rad_ge hL
  have hr' : 15 ≤ rad N := by linarith only [hr]
  have hmin : 3 ≤ log N * v (P (rad N) ++ seven) := by
    have hv := v_lower G hr'
    rw [div_le_iff₀ (by linarith only [hr] : 0 < rad N)] at hv
    unfold rad at hv ⊢
    linarith only [hv]
  have hpr : ∀ p ∈ P (rad N), 9 ≤ p ∧ q.Coprime p := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_P.mp hp
    refine ⟨by omega,?_⟩
    rcases hq.1 with rfl | h
    · exact Nat.coprime_one_left _
    exact (Nat.coprime_primes h.1 h₁).mpr (by rintro rfl; exact h.2.not_ge h₃)
  constructor
  · exact lt_trans (by norm_num) (P_base G hr)
  · exact p_odd
  · exact P_scale G hr
  · intro J I A hIJ ha hact _
    exact prime_lattice (by omega) hq.pos (by linarith only [hL]) (P_seven_nodup _)
      (fun _ => mem_P_seven hr') hpr hmin hIJ ha hact
  · intro A ha _ hs
    exact prime_spectrum G hn hL hq ha hs

theorem prime_inputs (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (hq : Mark N q) :
    PrimeInput N (halfZ N) q (P (rad N)) (key (rad N) (P (rad N)))
      (primeReference (P (rad N)) q) := by
  have hr := rad_ge hL
  exact prime_input (P_seven_nodup _) (fun _ => mem_P_seven (by linarith : 15 ≤ rad N))
    (key_root hr p_odd).le (prime_estimates G hn hL hq)

theorem positive_readings (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    PositiveReadings N := by
  intro q hq i ha hb hs
  obtain ⟨hp,hz,_,hd⟩ := mark_mem hq
  have h : Mark N q := ⟨Or.inr ⟨hp,hz⟩,(hp.coprime_iff_not_dvd.mpr hd).symm⟩
  exact (prime_inputs G hn hL h).marked hn he hp ha hb hs

theorem negative_reading (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    NegativeReading N := by
  have h : Mark N 1 := ⟨Or.inl rfl,Nat.coprime_one_right _⟩
  rw [NegativeReading,mul_comm]
  exact (prime_inputs G hn hL h).unmarked hn he

theorem prime_rows (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    (1-0.000616)*B .first N (halfZ N) ≤ S .first N (halfZ N) 1 ∧
    debit .first N (halfZ N) (halfY N) ≤ 0.797727*B .first N (halfZ N) :=
  ⟨unmarked_lower hn hL he (negative_reading G hn hL he),
    ordinary_upper G hn hL he (positive_readings G hn hL he)⟩

end SignedReflection.Packets.HalfLine
end
end

/- Chen.Estimates.Common.ReciprocalMainPrice -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset

variable {i z : ℕ}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
def c : ℝ := 4597/13800
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
def x (i : ℕ) : ℝ := (i:ℝ)/42000
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
def top (i : ℕ) := (1-x i)/c - 1
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
def ell (z : ℕ) : ℝ := (z:ℝ)/10000000
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
def coef (i z : ℕ) := (ell z + 1/1000000000)/(1-x (i+1))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
lemma log_bound (hi : i < 14000) (h : valid i z) : log (top i) ≤ ell z := by
  have hr : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hp : 0 < top i := by unfold top x c; linarith only [hr]
  have he := sum_le_exp_of_nonneg (by unfold ell; positivity : 0 ≤ ell z) 7
  apply (log_le_iff_le_exp hp).mpr
  apply le_trans _ he
  unfold valid poly at h
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 42000)] at hh
  push_cast at hh
  norm_num [sum_range_succ, Nat.factorial, ell,top,x,c]
  linarith only [hh]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
lemma price_bound (hi₀ : 3738 ≤ i) (hi : i < 14000) (z : ℕ) :
    coef i z * (1/(i:ℝ)+1/1000000000000) ≤ (price i z:ℝ) / 1000000000000 := by
  let a := (100*z+1)*(1000000000000+i)*42000
  let b := 1000000000*i*(41999-i)
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have h : a ≤ price i z * b := by
    change a ≤ (a/b + 1)*b
    have h₁ := Nat.div_add_mod a b
    have h₂ := Nat.mod_lt a hb
    rw [add_mul, one_mul, Nat.mul_comm (a/b)]
    omega
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  unfold a b at hh
  rw [Nat.cast_mul _ (1000000000*i*(41999-i)),Nat.cast_mul _ (41999-i),
    Nat.cast_sub (by omega : i ≤ 41999)] at hh
  push_cast at hh
  have hi₁ : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hi₂ : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hd : 0 < 1-x (i+1) := by unfold x; push_cast; linarith
  rw [coef, div_mul_eq_mul_div,div_le_div_iff₀ hd (by norm_num)]
  unfold ell x
  push_cast
  field_simp
  linarith only [hh]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
lemma coef_pos (hi : i < 14000) (z : ℕ) : 0 < coef i z := by
  have hi₂ : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hd : 0 < 1-x (i+1) := by unfold x; push_cast; linarith
  unfold coef ell
  positivity

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
lemma short_charge (g : GRH) {L : ℝ} (hL : 4600 ≤ L) (hi₀ : 3738 ≤ i)
    (hi : i < 14000) (z : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ L*x i ≤ log p ∧ log p ≤ L*x (i+1)) :
    (∑ p ∈ s, coef i z / (p:ℝ)) ≤ (price i z:ℝ) / 1000000000000 := by
  have h₀ : 0 < L := by linarith
  have h₁ : (3738:ℝ) ≤ i := by exact_mod_cast hi₀
  have h₂ : 0 < (i:ℝ) := by linarith
  have hu : 15 ≤ L * x i := by
    unfold x
    linarith only [mul_le_mul hL h₁ (by norm_num) h₀.le]
  have huv : L*x i ≤ L*x (i+1) := by
    apply mul_le_mul_of_nonneg_left _ h₀.le
    unfold x
    push_cast
    linarith
  have h := t2 g hu huv s (fun p hp => by
    obtain ⟨hₚ,hlo,hhi⟩ := hs p hp
    have hpos : (0:ℝ)<p := by exact_mod_cast hₚ.pos
    exact ⟨hₚ,(le_log_iff_exp_le hpos).mp hlo,(log_le_iff_le_exp hpos).mp hhi⟩)
  have he : (L*x (i+1))/(L*x i) = 1+1/(i:ℝ) := by
    unfold x
    push_cast
    field_simp
  have hu' : 200 ≤ L*x i := by
    unfold x
    linarith only [mul_le_mul hL h₁ (by norm_num) h₀.le]
  rw [he] at h
  have hlog := log_le_sub_one_of_pos (show 0 < 1+1/(i:ℝ) by positivity)
  have hh : (∑ p ∈ s, 1/(p:ℝ)) ≤ 1/(i:ℝ)+1/1000000000000 := by
    linarith only [h,hlog,endpoint_small hu',endpoint_small (hu'.trans huv)]
  have ht := (mul_le_mul_of_nonneg_left hh (coef_pos hi z).le).trans (price_bound hi₀ hi z)
  simpa only [div_eq_mul_inv,one_mul,← mul_sum] using ht

end SignedReflection.Reciprocal.Main
end
end

/- Chen.Estimates.Common.ReciprocalMainGrid -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset

variable {i z : ℕ} {L : ℝ}

set_option maxHeartbeats 600000 in
def A (L : ℝ) := L/3 - 1
set_option maxHeartbeats 600000 in
def B (L : ℝ) (q : ℕ) := L - log q
set_option maxHeartbeats 600000 in
def unit (L : ℝ) (q : ℕ) :=
  (log ((B L q - A L)/A L) + 1/1000000000) * L / B L q / q

set_option maxHeartbeats 600000 in
lemma main_box (hL : 4600 ≤ L) (hi : i < 14000) (hz : valid i z) (q : ℕ)
    (hlo : L*x i ≤ log q) (hhi : log q ≤ L*x (i+1)) :
    unit L q ≤ coef i z / q := by
  have h₀ : 0 < L := by linarith
  have ha : 0 < A L := by unfold A; linarith
  have hc : c*L ≤ A L := by unfold c A; linarith
  have hc' : 0 < c := by unfold c; norm_num
  have hei : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hx : x (i+1) ≤ 1/3 := by
    have h : (i:ℝ)+1 ≤ 14000 := by exact_mod_cast hi
    unfold x
    push_cast
    linarith
  have hq : log q ≤ L/3 := by linarith only [hhi,mul_le_mul_of_nonneg_left hx h₀.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - A L)/A L ≤ top i := by
    unfold top
    rw [sub_div,div_self ha.ne',sub_le_sub_iff_right,div_le_div_iff₀ ha hc']
    have h₁ : 0 ≤ 1-x i := by unfold x; linarith
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hlo hc'.le,
      mul_le_mul_of_nonneg_left hc h₁]
  have hp : 0 < (B L q - A L)/A L := div_pos (by unfold B A; linarith) ha
  have hl := (log_le_log hp ht).trans (log_bound hi hz)
  unfold unit coef
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hb (by linarith)]
  have h₁ : L*(1-x (i+1)) ≤ B L q := by unfold B; linarith
  have h₂ : 0 ≤ ell z+1/1000000000 := by unfold ell; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ h₂,mul_le_mul_of_nonneg_right hl
    (mul_nonneg h₀.le (by linarith : 0 ≤ 1-x (i+1)))]

set_option maxHeartbeats 600000 in
lemma grid_sound (g : GRH) (hL : 4600 ≤ L) (ds : List ℕ) {b : ℕ} (hi₀ : 3738 ≤ i)
    (hr : run i b ds = true) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ L*x i < log p ∧ log p ≤ L/3) :
    (b:ℝ)/1000000000000 + (∑ q ∈ s, unit L q) ≤ 0.56247 := by
  induction ds generalizing i b s with
  | nil =>
    simp only [run,decide_eq_true_eq] at hr
    obtain ⟨rfl,h⟩ := hr
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := hs p hp
      norm_num [x] at this
      linarith only [this.2.1,this.2.2]
    rw [he,sum_empty]
    have : (b:ℝ) ≤ 562470000000 := by exact_mod_cast h
    linarith
  | cons z ds ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨hi,hz⟩,hr⟩ := hr
    let a := s.filter fun p : ℕ => log p ≤ L*x (i+1)
    let d := s.filter fun p : ℕ => ¬ log p ≤ L*x (i+1)
    have ha : ∀ p ∈ a, Nat.Prime p ∧ L*x i ≤ log p ∧ log p ≤ L*x (i+1) := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hs p h).2.1.le,h'⟩
    have h₁ : (∑ p ∈ a, unit L p) ≤ (price i z:ℝ)/1000000000000 :=
      (sum_le_sum (fun p hp => main_box hL hi hz p (ha p hp).2.1 (ha p hp).2.2)).trans
        (short_charge g hL hi₀ hi z a ha)
    have h₂ := ih (by omega) hr d (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,lt_of_not_ge h',(hs p h).2.2⟩)
    have he : (∑ p ∈ a, unit L p) + (∑ p ∈ d, unit L p) = ∑ p ∈ s, unit L p :=
      sum_filter_add_sum_filter_not _ _ _
    rw [Nat.cast_add] at h₂
    linarith only [he,h₁,h₂]

set_option maxHeartbeats 600000 in
theorem grid (g : GRH) (hL : 4600 ≤ L) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    (∑ q ∈ s, unit L q) ≤ 0.56247 := by
  obtain ⟨ds,hds⟩ := certificate
  have h := grid_sound g hL ds le_rfl hds s (fun p hp =>
    ⟨(hs p hp).1,by norm_num [x]; linarith only [(hs p hp).2.1],(hs p hp).2.2⟩)
  simpa using h

end SignedReflection.Reciprocal.Main
end
end

/- Chen.Estimates.Common.ReciprocalPolynomial -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset MeasureTheory

variable {a X : ℝ}

set_option maxHeartbeats 800000 in
def polyWin (X t : ℝ) := (t + X/6000)*(X-t)
set_option maxHeartbeats 800000 in
def slope (X t : ℝ) := X*5999/6000 - 2*t
set_option maxHeartbeats 800000 in
def upper (X t : ℝ) := -slope X t * t + 0.000002 * X^2
set_option maxHeartbeats 800000 in
def area (X t : ℝ) := 2/3*t^3 - 5999/12000*X*t^2 + 0.000002*X^2*t

set_option maxHeartbeats 800000 in
lemma deriv_polyWin (X t : ℝ) : HasDerivAt (polyWin X) (slope X t) t := by
  convert ((hasDerivAt_id' t).add_const (X/6000)).fun_mul
    ((hasDerivAt_id' t).const_sub X) using 1
  · rfl
  · unfold slope; ring

set_option maxHeartbeats 800000 in
lemma deriv_area (X t : ℝ) : HasDerivAt (area X) (upper X t) t := by
  convert ((((hasDerivAt_id' t).pow 3).const_mul (2/3)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (5999/12000*X))).add
    ((hasDerivAt_id' t).const_mul (0.000002*X^2)) using 1
  · rfl
  · unfold upper slope; norm_num; ring

set_option maxHeartbeats 800000 in
private lemma major {t y : ℝ} (ht : 0 ≤ t) (htX : t ≤ X)
    (hy : 0.999999*t ≤ y ∧ y ≤ 1.000001*t) : -(slope X t*y) ≤ upper X t := by
  have hx := ht.trans htX
  have h₁ : -(2*X) ≤ slope X t := by unfold slope; linarith
  have h₂ : slope X t ≤ 2*X := by unfold slope; linarith
  have h₃ : |y-t| ≤ 0.000001 * X := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
  have h₄ := mul_le_mul (abs_le.mpr ⟨h₁,h₂⟩ : |slope X t| ≤ 2*X) h₃
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₄
  unfold upper
  linarith only [(abs_le.mp h₄).1]

set_option maxHeartbeats 800000 in
lemma polynomial_bound (g : GRH) (ha : 400 ≤ a) (hx : exp a ≤ X) :
    (∑ p ∈ Ioc ⌊exp a⌋₊ ⌊X⌋₊, polyWin X p * thetaWeight 1 p) ≤
      1.00052/6 * X^3 := by
  let y := exp a
  have hy : 0 < y := exp_pos _
  have hX := hy.trans_le hx
  have hc : ContinuousOn (slope X) (Set.Icc y X) := by unfold slope; fun_prop
  have hd : deriv (polyWin X) = slope X := funext fun t => (deriv_polyWin X t).deriv
  have he := sum_mul_eq_sub_sub_integral_mul (thetaWeight 1) hy.le hx
    (f := polyWin X) (fun t _ => (deriv_polyWin X t).differentiableAt)
    (by rw [hd]; exact hc.integrableOn_Icc)
  rw [hd] at he
  have hi : IntegrableOn (fun t => slope X t * thetaN 1 t) (Set.Icc y X) :=
    integrableOn_mul_sum_Icc (thetaWeight 1) hy.le hc.integrableOn_Icc
  have hθ {t : ℝ} (ht : y ≤ t) := theta_bounds g 1 (by decide) ha (by norm_num;linarith) ht
  have hj : (∫ t in Set.Ioc y X, -(slope X t * thetaN 1 t)) ≤ area X X - area X y := by
    refine integral_le_diff (V := upper X) hx hi.neg (by unfold upper slope; fun_prop)
      (fun t _ => deriv_area X t) ?_
    intro t ht
    exact major (hy.le.trans ht.1) ht.2 (hθ ht.1)
  rw [integral_neg] at hj
  have hz : polyWin X X = 0 := by simp [polyWin]
  have hlow : 0 ≤ polyWin X y * thetaN 1 y + area X y := by
    have hp : 0 ≤ polyWin X y := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    have h₁ := mul_le_mul_of_nonneg_left (hθ le_rfl).1 hp
    unfold polyWin at h₁ ⊢
    unfold area
    linarith only [h₁,mul_le_mul_of_nonneg_right hx (sq_nonneg y),
      mul_nonneg (sq_nonneg X) hy.le,mul_nonneg hX.le (sq_nonneg y)]
  have hend : area X X ≤ 1.00052/6 * X^3 := by
    unfold area
    linarith only [show 0 ≤ X^3 by positivity]
  rw [he,hz,zero_mul]
  unfold thetaN at hlow hj
  linarith only [hlow,hj,hend]

set_option maxHeartbeats 800000 in
def test (X : ℝ) (p : ℕ) :=
  if (p:ℝ) ≤ X then polyWin X p * thetaWeight 1 p / X^2 else 0

set_option maxHeartbeats 800000 in
lemma test_nonneg (X : ℝ) (p : ℕ) : 0 ≤ test X p := by
  unfold test
  split
  · rename_i h
    have h₀ := (Nat.cast_nonneg (α := ℝ) p).trans h
    have h₁ : 0 ≤ thetaWeight 1 p := by
      unfold thetaWeight
      split
      · exact log_natCast_nonneg _
      · exact le_rfl
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) h₁) (sq_nonneg _)
  · exact le_rfl

set_option maxHeartbeats 800000 in
lemma test_sum (g : GRH) (ha : 400 ≤ a) (hX : 0 < X) (s : Finset ℕ)
    (hs : ∀ p ∈ s, exp a < (p:ℝ)) :
    (∑ p ∈ s, test X p) ≤ 1.00052/6 * X := by
  unfold test
  rw [← sum_filter]
  by_cases hx : exp a ≤ X
  · have hsub : s.filter (fun p : ℕ => (p:ℝ) ≤ X) ⊆ Ioc ⌊exp a⌋₊ ⌊X⌋₊ := by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr (hs p hp₁),Nat.le_floor hp₂⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · rw [← Finset.sum_div,div_le_iff₀ (by positivity)]
      linarith only [polynomial_bound g ha hx]
    · intro p hp _
      have h := (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans (Nat.floor_le hX.le)
      simpa only [test,ite_eq_left h] using test_nonneg X p
  · have he : s.filter (fun p : ℕ => (p:ℝ) ≤ X) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun p hp =>
        hx ((hs p (mem_filter.mp hp).1).le.trans (mem_filter.mp hp).2))
    rw [he,sum_empty]
    positivity

end SignedReflection.Reciprocal.Main
end
end

/- Chen.Estimates.Common.ReciprocalSymmetry -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable {N q r s : ℕ} {X : ℝ}

set_option maxHeartbeats 800000 in
def scale (N q r : ℕ) : ℝ := (N:ℝ)/(q*r)

set_option maxHeartbeats 800000 in
lemma scale_pos (hn : 0 < N) (hq : q.Prime) (hr : r.Prime) :
    0 < scale N q r := by
  have := hq.pos
  have := hr.pos
  unfold scale
  positivity

set_option maxHeartbeats 800000 in
lemma scale_eq (hn : 0 < N) (hq : q.Prime) (hr : r.Prime) (s : ℕ) :
    (s:ℝ) / scale N q r = (q:ℝ)*r*s/N := by
  have := hq.pos
  have := hr.pos
  unfold scale
  field_simp

set_option maxHeartbeats 800000 in
lemma test_formula (hx : 0 < X) (hs : s.Prime) (h : (s:ℝ) ≤ X) :
    test X s = log s * (((s:ℝ)/X + 1/6000)*(1-(s:ℝ)/X)) := by
  rw [test,ite_eq_left h,thetaWeight,ite_eq_left ⟨hs,by simpa only [Nat.dvd_one] using hs.ne_one⟩,
    polyWin]
  field_simp

set_option maxHeartbeats 800000 in
private lemma log_loss (x : ℝ) (hx : 0 < x) : -log x * x ≤ 1/2 := by
  have h := log_le_sub_one_of_pos (show 0 < 1/(2*x) by positivity)
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) hx.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,div_mul_eq_mul_div,one_mul,show x/(2*x) = 1/2 by field_simp] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right (show log 2 ≤ 1 by
    linarith only [log_two_lt_d9]) hx.le]

set_option maxHeartbeats 800000 in
private lemma split_weight (b z y x : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (hz : 1500 ≤ z) (hy : 1500 ≤ y) (he : b = z + y - log x) :
    b * (x*(1-x)) ≤ y*((x+1/6000)*(1-x)) + z*((x+1/6000)*(1-x)) := by
  rw [he]
  have h : -log x*x ≤ (y+z)/6000 := by linarith only [log_loss x hx,hz,hy]
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx')]

set_option maxHeartbeats 800000 in
lemma symmetric (d : Cell) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hr : r.Prime) (hs : s.Prime) (hrL : 1500 ≤ log r) (hsL : 1500 ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * d.W ((q:ℝ)*r*s/N)) ≤
      test (scale N q r) s + test (scale N q s) r := by
  let x := (q:ℝ)*r*s/N
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : 0 < x := by unfold x; positivity
  have hw : d.G (log r) * d.G (log s) * d.W x ≤ w x :=
    (mul_le_of_le_one_left (d.W_bounds x).1
      ((mul_le_of_le_one_right (d.G_bounds _).1 (d.G_bounds _).2).trans
        (d.G_bounds _).2)).trans (d.W_bounds x).2
  apply le_trans (mul_le_mul_of_nonneg_left hw hb)
  rw [w]
  split
  · rename_i ht
    have hx₁ : (s:ℝ)/scale N q r = x := scale_eq hn hq hr s
    have hx₂ : (r:ℝ)/scale N q s = x := by
      rw [scale_eq hn hq hs]
      unfold x
      ring
    have h₁ := scale_pos hn hq hr
    have h₂ := scale_pos hn hq hs
    rw [test_formula h₁ hs ((div_le_one h₁).mp (hx₁.le.trans ht.2)),
      test_formula h₂ hr ((div_le_one h₂).mp (hx₂.le.trans ht.2)),hx₁,hx₂]
    apply split_weight _ _ _ _ hx ht.2 hrL hsL
    unfold B x
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  · rw [mul_zero]
    exact add_nonneg (test_nonneg _ _) (test_nonneg _ _)

set_option maxHeartbeats 800000 in
lemma row_bound (g : GRH) (hn : 0 < N) (hL : 4600 ≤ log N) (hq : q.Prime)
    (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (scale N q r) s) ≤
      1.00052/6 * ((N:ℝ)/q) *
        (log ((B (log N) q - A (log N))/A (log N)) + 1/1000000000) := by
  let a := A (log N)
  let b := B (log N) q - a
  let T := S.filter fun r : ℕ => log r ≤ b
  have ha : 400 ≤ a := by unfold a A; linarith
  have hab : a ≤ b := by unfold b B a A; linarith
  have hlow : ∀ s ∈ S, exp a < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hsum : (∑ r ∈ T, 1/(r:ℝ)) ≤ log (b/a) + 1/1000000000 := by
    have hh := t2 g (by linarith) hab T (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hlow p h).le,
        (log_le_iff_le_exp (by exact_mod_cast (hs p h).1.pos)).mp h'⟩)
    linarith only [hh,endpoint_small (by linarith : 200 ≤ a),endpoint_small (by linarith : 200 ≤ b)]
  have hdel : (∑ r ∈ S, ∑ s ∈ S, test (scale N q r) s) =
      ∑ r ∈ T, ∑ s ∈ S, test (scale N q r) s := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr hr'
    have hor : b < log r := lt_of_not_ge (fun h => hr' (mem_filter.mpr ⟨hr,h⟩))
    have h₀ := hq.pos
    have h₁ := (hs r hr).1.pos
    have hX := scale_pos hn hq (hs r hr).1
    have hx : scale N q r < exp a := by
      apply (log_lt_iff_lt_exp hX).mp
      rw [scale,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
      unfold b B at hor
      linarith only [hor]
    exact sum_eq_zero fun s h => by rw [test,ite_eq_right (hx.trans (hlow s h)).not_ge]
  rw [hdel]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ 1.00052/6 * ((N:ℝ)/q)))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp := (hs r (mem_filter.mp hr).1).1
  refine (test_sum g ha (scale_pos hn hq hp) S hlow).trans_eq ?_
  unfold scale
  have := hp.pos
  have := hq.pos
  field_simp

end SignedReflection.Reciprocal.Main
end
end

/- Chen.Estimates.Common.ReciprocalMain -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q : ℕ}

set_option maxHeartbeats 1000000 in
def longMass (d : Cell) (N q : ℕ) := ∑ r ∈ d.long, ∑ s ∈ d.long,
  d.G (log r) * d.G (log s) * d.W ((q:ℝ)*r*s/N)

set_option maxHeartbeats 1000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 4600 ≤ log N)
    (hq : q.Prime) (hl : log q ≤ log N/3) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      ((N:ℝ)/6 * (1.00052/2)) * unit (log N) q := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hs₀ : ∀ p ∈ d.long, 1500 ≤ log p := fun p hp => by
    have hh := (hs p hp).2
    unfold A at hh
    linarith only [hh,hL]
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, test (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      symmetric d hn hq hb.le (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, test (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, test (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_bound g hn hL hq hl d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]

set_option maxHeartbeats 1000000 in
theorem short_interval (hL : 4600 ≤ log N)
    (hq : q ∈ (infinite (log N) hL).short N) :
    Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,infinite_Q] at hq
  obtain ⟨hr,hpr,hz,-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  exact ⟨hpr,(lt_log_iff_exp_lt hq₀).mpr hz,(log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))⟩

set_option maxHeartbeats 1000000 in
theorem infinite_main (g : GRH) (hL : 4600 ≤ log N) :
    (infinite (log N) hL).L N (fun _ => 1) ≤ (N:ℝ)/6 * 0.2814 := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  let d := infinite (log N) hL
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hlo⟩
  have h₁ := grid g hL (d.short N) (fun _ hp => short_interval hL hp)
  have he : d.L N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [L_eq,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
    rfl
  rw [he]
  calc
    _ ≤ ∑ q ∈ d.short N, ((N:ℝ)/6 * (1.00052/2)) * unit (log N) q :=
      sum_le_sum fun q hq => per_prime g hn hL (short_interval hL hq).1
        (short_interval hL hq).2.2 d hs
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        Nat.cast_nonneg (α := ℝ) N]

end SignedReflection.Reciprocal.Main
end
end

/- Chen.Estimates.Early.ReciprocalMicroMask -/
section
namespace SignedReflection.Reciprocal.Micro
open Finset
variable {B x n i j k a b t : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
def raw (i : ℕ) := box i  %  (chunk-1)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
def token (t i : ℕ) := if pass t (104-i) then 1 else 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
def mark (t : ℕ) := vec chunk (token t) 105
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
def masked (t i : ℕ) := lane (box i * mark t) 104

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
def massOK (i : ℕ) := decide
  (raw i = vec 1 (lane (box i)) 105 ∧ box i < chunk^105 ∧
    (256 ≤ i → raw i * 105 < chunk))

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
theorem masses : ∀ j : Fin 738, massOK (96+j.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
lemma mass_spec (hi : 96 ≤ i) (ht : i < 834) :
    raw i = vec 1 (lane (box i)) 105 ∧ box i < chunk^105 ∧
    (256 ≤ i → raw i * 105 < chunk) := by
  have h := masses ⟨i-96,by omega⟩
  change massOK (96+(i-96)) = true at h
  rw [Nat.add_sub_cancel' hi,massOK,decide_eq_true_eq] at h
  exact h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
lemma raw_eq (hi : 96 ≤ i) (ht : i < 834) : raw i = ∑ j ∈ range 105, lane (box i) j := by
  rw [(mass_spec hi ht).1,vec_one]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
lemma masked_eq (hi : 256 ≤ i) (ht : i < 834) : masked t i =
    ∑ j ∈ range 105, if pass t j then lane (box i) j else 0 := by
  obtain ⟨hv,hb,hm⟩ := mass_spec (by omega : 96 ≤ i) ht
  have hp : vec 1 (token t) 105 ≤ 105 := by
    rw [vec_one]
    exact (sum_le_sum (s:=range 105) (g:=fun _ => 1) (fun j _ => by unfold token; split <;> simp)).trans (by simp)
  have h := vec_prod (B:=chunk) (by unfold chunk; positivity) (lane (box i)) (token t)
    105 105 104 (by rw [←hv]; exact (Nat.mul_le_mul_left _ hp).trans_lt (hm hi))
  have hr : vec chunk (lane (box i)) 105 = box i := (vec_read chunk _ _).trans (Nat.mod_eq_of_lt hb)
  rw [hr] at h
  refine h.trans ?_
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [sum_eq_single_of_mem (104-j) (by simp;omega)]
  · have he : j+(104-j)=104 := by omega
    simp [he,token,show 104-(104-j)=j by omega]
  · intro l _ hl
    rw [if_neg (by omega)]

open Real

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
lemma raw_bound (hi : 96 ≤ i) (ht : i < 834) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (i/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/64)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (raw i:ℝ)/10000000000 := by
  rw [raw_eq hi ht,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => box_band hi ht j _ ?_
  intro p hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  exact ⟨(hs p hp).1,hj,(hs p hp).2⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
lemma masked_bound (hi : 256 ≤ i) (ht : i < 834) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ pass t (cls p) ∧ exp (i/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/64)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (masked t i:ℝ)/10000000000 := by
  rw [masked_eq hi ht,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => ?_
  split
  · refine box_band (by omega : 96 ≤ i) ht j _ ?_
    intro p hp
    obtain ⟨hp,hj⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,hj,(hs p hp).2.2⟩
  · rename_i hn
    have he : s.filter (fun p => cls p = j) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hp,rfl⟩
      exact hn (hs p hp).2.1
    simp [he]
end SignedReflection.Reciprocal.Micro
end
