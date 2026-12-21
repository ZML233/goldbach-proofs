import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RoughMovingHingeTransferAux
open Finset ArithmeticFunction
noncomputable section

private def F (l : List ℝ) : ℝ → ℝ :=
  l.foldr (fun x (f : ℝ → ℝ) (t : ℝ) => f (t + x) - f (t - x)) (fun t => (max t 0) ^ 2)

private theorem step (x : ℝ) (l : List ℝ) (t : ℝ) :
    F (x :: l) t = F l (t + x) - F l (t - x) := rfl

private theorem divis (p m : ℕ) (hp : p.Prime) (hc : p.Coprime m) (f : ℕ → ℝ) :
    ∑ d ∈ (p * m).divisors, f d = ∑ d ∈ m.divisors, (f d + f (p * d)) := by
  by_cases hm : m = 0
  · subst hm; simp
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
  have hd : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
    ext d
    simp only [Nat.mem_divisors, mem_union, mem_image]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hpd : p ∣ d
      · obtain ⟨v, rfl⟩ := hpd
        right
        exact ⟨v, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hdvd, hm⟩, rfl⟩
      · left
        have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact ⟨hcop.dvd_of_dvd_mul_left hdvd, hm⟩
    · rintro (⟨h, _⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right h p, hpm⟩
      · exact ⟨mul_dvd_mul_left p hv, hpm⟩
  have hs : Disjoint m.divisors (m.divisors.image (p * ·)) := by
    refine disjoint_left.mpr fun d hd' h => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans (dvd_mul_right p u) (Nat.dvd_of_mem_divisors hd'))
  rw [hd, sum_union hs, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),
    sum_add_distrib]

private theorem expansion (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p)
    (hs : Squarefree l.prod) (t L : ℝ) :
    F (l.map (fun p : ℕ => Real.log (p : ℝ) / L)) t =
      ∑ d ∈ l.prod.divisors, (moebius d : ℝ) *
        (max (t + Real.log (l.prod : ℝ) / L - 2 * Real.log (d : ℝ) / L) 0) ^ 2 := by
  induction l generalizing t with
  | nil => simp [F]
  | cons p l ih =>
    have hp := hl p (by simp)
    rw [List.prod_cons] at hs
    obtain ⟨hc, _, hs⟩ := Nat.squarefree_mul_iff.mp hs
    specialize ih (fun q hq => hl q (by simp [hq])) hs
    rw [List.map_cons, step, ih, ih, List.prod_cons, divis p l.prod hp hc, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    have hm := hs.ne_zero
    have hp' := hp.pos
    rw [isMultiplicative_moebius.map_mul_of_coprime
        (hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)),
      moebius_apply_prime hp,
      Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Int.cast_mul, Int.cast_neg, Int.cast_one]
    rw [show t + (Real.log p + Real.log l.prod) / L - 2 * Real.log d / L =
          t + Real.log p / L + Real.log l.prod / L - 2 * Real.log d / L by ring,
        show t + (Real.log p + Real.log l.prod) / L - 2 * (Real.log p + Real.log d) / L =
          t - Real.log p / L + Real.log l.prod / L - 2 * Real.log d / L by ring]
    ring

private theorem cont_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_max_sub_zero_of_le (x y c : ℝ) (hxy : x ≤ y) (hcx : c ≤ x) :
    ∫ z in x..y, max (z - c) 0 = ((y - c) ^ 2 - (x - c) ^ 2) / 2 := by
  have hcongr : ∀ z ∈ Set.uIcc x y, max (z - c) 0 = z - c := by
    rw [Set.uIcc_of_le hxy]
    intro z hz
    exact max_eq_left (by linarith [hz.1])
  rw [intervalIntegral.integral_congr hcongr]
  have hd : ∀ z ∈ Set.uIcc x y, HasDerivAt (fun t : ℝ => (t - c) * (t - c) / 2) (z - c) z := by
    intro z _
    have h0 : HasDerivAt (fun t : ℝ => t - c) 1 z := (hasDerivAt_id z).sub_const c
    have h1 := (h0.mul h0).div_const 2
    convert h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable x y)]
  ring

private theorem integral_max_sub_zero_of_ge (x y c : ℝ) (hxy : x ≤ y) (hyc : y ≤ c) :
    ∫ z in x..y, max (z - c) 0 = 0 := by
  have hcongr : ∀ z ∈ Set.uIcc x y, max (z - c) 0 = 0 := by
    rw [Set.uIcc_of_le hxy]
    intro z hz
    exact max_eq_right (by linarith [hz.2])
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private theorem eight_mul_integral_max_sub_zero (a b c : ℝ) (hab : a ≤ b) :
    8 * ∫ z in a..b, max (z - c) 0 =
      (max (2 * b - 2 * c) 0) ^ 2 - (max (2 * a - 2 * c) 0) ^ 2 := by
  by_cases hbc : b ≤ c
  · rw [integral_max_sub_zero_of_ge a b c hab hbc,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have hbc' : c < b := lt_of_not_ge hbc
    by_cases hca : c ≤ a
    · rw [integral_max_sub_zero_of_le a b c hab hca,
        max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · have hca' : a < c := lt_of_not_ge hca
      have hint : ∀ u v : ℝ,
          IntervalIntegrable (fun z : ℝ => max (z - c) 0) MeasureTheory.volume u v :=
        fun u v => ((continuous_id.sub continuous_const).max continuous_const).intervalIntegrable u v
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c b),
        integral_max_sub_zero_of_ge a c c hca'.le le_rfl,
        integral_max_sub_zero_of_le c b c hbc'.le le_rfl,
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring

private theorem map_do_eq (l : List ℕ) (L : ℝ) :
    List.map (fun p : ℝ => Real.log p / L) (do let a ← l; pure (a : ℝ)) =
      l.map (fun p : ℕ => Real.log (p : ℝ) / L) := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (List.cons _) ih

end
end RoughMovingHingeTransferAux

open RoughMovingHingeTransferAux Finset

theorem Conjectures.Goldbach.RoughMovingHingeTransfer : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let V := fun n : ℕ =>
      ((n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))).foldr
        (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let D := fun (N n : ℕ) (z : ℝ) =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max (z-u N d) 0
    let K := fun N n : ℕ =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (max (1-2*u N d) 0)^2
    let w := fun N n : ℕ => Real.log ((N-n:ℕ):ℝ)
    ∀ N : ℕ, 4 ≤ N → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
    ∀ T : Finset ℕ, T ⊆ I N →
      (∀ n ∈ T, Squarefree n ∧ 1-δ ≤ u N n ∧ 1-δ ≤ u N (N-n)) →
      (∀ n ∈ T, (u N n)^2 * V n =
        K N n - 8 * ∫ z in (u N n/2)..((1:ℝ)/2), D N n z) ∧
      (1-δ)^3 * Real.log (N:ℝ) * (∑ n ∈ T, max (V n) 0) ≤
        (∑ n ∈ T, w N n * |K N n|) +
        8 * ∫ z in ((1-δ)/2)..((1:ℝ)/2), ∑ n ∈ T, w N n * |D N n z|) := by
  classical
  intro I V u D K w N hN δ hδ0 hδ1 T hTI hTprop
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hDcont : ∀ n : ℕ, Continuous (D N n) := by
    intro n
    refine cont_sum n.divisors _ fun d _ => ?_
    exact continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hn_bounds : ∀ n ∈ T, 2 ≤ n ∧ n < N ∧ u N n < 1 ∧ 0 < u N n := by
    intro n hn
    have hnI := hTI hn
    simp only [I, mem_filter, mem_Ico] at hnI
    have hn2 : 2 ≤ n := hnI.1.1
    have hnN : n < N := hnI.1.2
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlt : Real.log (n : ℝ) < Real.log (N : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hnN)
    refine ⟨hn2, hnN, (div_lt_one hlogN).mpr hlt, div_pos hlogn hlogN⟩
  have hpart1 : ∀ n ∈ T,
      (u N n) ^ 2 * V n = K N n - 8 * ∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z := by
    intro n hn
    obtain ⟨hn2, _, hun1, hun0⟩ := hn_bounds n hn
    obtain ⟨hsq, _, _⟩ := hTprop n hn
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have he := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    have hexp := expansion n.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)
      (he.symm ▸ hsq : Squarefree n.primeFactorsList.prod) 0 (Real.log (n : ℝ))
    rw [he, zero_add, div_self hlogn.ne'] at hexp
    have hV : V n = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (max (1 - 2 * Real.log (d : ℝ) / Real.log (n : ℝ)) 0) ^ 2 := by
      dsimp only [V]
      rw [map_do_eq]
      exact hexp
    rw [hV, mul_sum]
    have hLHS : ∑ d ∈ n.divisors, (u N n) ^ 2 *
        ((ArithmeticFunction.moebius d : ℝ) *
          (max (1 - 2 * Real.log (d : ℝ) / Real.log (n : ℝ)) 0) ^ 2) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (max (u N n - 2 * u N d) 0) ^ 2 := by
      refine sum_congr rfl fun d _ => ?_
      have hscale : u N n * max (1 - 2 * Real.log (d : ℝ) / Real.log (n : ℝ)) 0 =
          max (u N n - 2 * u N d) 0 := by
        rw [mul_max_of_nonneg _ _ hun0.le, mul_zero]
        congr 1
        dsimp only [u]
        field_simp [hlogn.ne', hlogN.ne']
      calc (u N n) ^ 2 * ((ArithmeticFunction.moebius d : ℝ) *
              (max (1 - 2 * Real.log (d : ℝ) / Real.log (n : ℝ)) 0) ^ 2)
          = (ArithmeticFunction.moebius d : ℝ) *
              (u N n * max (1 - 2 * Real.log (d : ℝ) / Real.log (n : ℝ)) 0) ^ 2 := by ring
        _ = (ArithmeticFunction.moebius d : ℝ) * (max (u N n - 2 * u N d) 0) ^ 2 := by rw [hscale]
    rw [hLHS]
    have hint_D : 8 * ∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ((max (1 - 2 * u N d) 0) ^ 2 - (max (u N n - 2 * u N d) 0) ^ 2) := by
      dsimp only [D]
      have hint_term : ∀ d ∈ n.divisors,
          IntervalIntegrable (fun z : ℝ => (ArithmeticFunction.moebius d : ℝ) * max (z - u N d) 0)
            MeasureTheory.volume (u N n / 2) ((1 : ℝ) / 2) := fun d _ =>
        (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_term]
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have h8 := eight_mul_integral_max_sub_zero (u N n / 2) ((1 : ℝ) / 2) (u N d) (by linarith)
      have h2b : 2 * ((1 : ℝ) / 2) - 2 * u N d = 1 - 2 * u N d := by ring
      have h2a : 2 * (u N n / 2) - 2 * u N d = u N n - 2 * u N d := by ring
      rw [h2b, h2a] at h8
      calc 8 * ((ArithmeticFunction.moebius d : ℝ) *
              ∫ z in (u N n / 2)..((1 : ℝ) / 2), max (z - u N d) 0)
          = (ArithmeticFunction.moebius d : ℝ) *
              (8 * ∫ z in (u N n / 2)..((1 : ℝ) / 2), max (z - u N d) 0) := by ring
        _ = (ArithmeticFunction.moebius d : ℝ) *
              ((max (1 - 2 * u N d) 0) ^ 2 - (max (u N n - 2 * u N d) 0) ^ 2) := by rw [h8]
    rw [hint_D]
    dsimp only [K]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  refine ⟨hpart1, ?_⟩
  have hRHS_int :
      8 * ∫ z in ((1 - δ) / 2)..((1 : ℝ) / 2), ∑ n ∈ T, w N n * |D N n z| =
        ∑ n ∈ T, w N n * (8 * ∫ z in ((1 - δ) / 2)..((1 : ℝ) / 2), |D N n z|) := by
    have hint_term : ∀ n ∈ T,
        IntervalIntegrable (fun z : ℝ => w N n * |D N n z|)
          MeasureTheory.volume ((1 - δ) / 2) ((1 : ℝ) / 2) := fun n _ =>
      (continuous_const.mul (hDcont n).abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hint_term]
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hRHS_int, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨_, _, hun1, hun0⟩ := hn_bounds n hn
  obtain ⟨_, hδ_un, hδ_w⟩ := hTprop n hn
  have hw_ge : (1 - δ) * Real.log (N : ℝ) ≤ w N n := by
    have hmul := mul_le_mul_of_nonneg_right hδ_w hlogN.le
    dsimp only [u, w] at hmul ⊢
    rwa [div_mul_cancel₀ _ hlogN.ne'] at hmul
  have hw0 : 0 ≤ w N n := le_trans (mul_nonneg (by linarith) hlogN.le) hw_ge
  have h1d0 : 0 ≤ 1 - δ := by linarith
  have hu2_ge : (1 - δ) ^ 2 ≤ (u N n) ^ 2 := by nlinarith
  have hstep1 : (1 - δ) ^ 3 * Real.log (N : ℝ) * max (V n) 0 ≤ w N n * ((u N n) ^ 2 * max (V n) 0) := by
    have hmax0 : 0 ≤ max (V n) 0 := le_max_right _ _
    have ha : (1 - δ) * Real.log (N : ℝ) * ((1 - δ) ^ 2 * max (V n) 0) ≤
        w N n * ((u N n) ^ 2 * max (V n) 0) := by
      refine mul_le_mul hw_ge (mul_le_mul_of_nonneg_right hu2_ge hmax0)
        (mul_nonneg (sq_nonneg _) hmax0) hw0
    linarith [show (1 - δ) ^ 3 * Real.log (N : ℝ) * max (V n) 0 =
      (1 - δ) * Real.log (N : ℝ) * ((1 - δ) ^ 2 * max (V n) 0) by ring]
  have hstep2 : (u N n) ^ 2 * max (V n) 0 ≤ |(u N n) ^ 2 * V n| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u N n))]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self (V n)) (abs_nonneg (V n))) (sq_nonneg _)
  have hstep3 : |(u N n) ^ 2 * V n| ≤ |K N n| + 8 * ∫ z in ((1 - δ) / 2)..((1 : ℝ) / 2), |D N n z| := by
    rw [hpart1 n hn]
    have htri : |K N n - 8 * ∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z| ≤
        |K N n| + |8 * ∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z| := abs_sub _ _
    have habs8 : |8 * ∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z| =
        8 * |∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    have habs_int : |∫ z in (u N n / 2)..((1 : ℝ) / 2), D N n z| ≤
        ∫ z in (u N n / 2)..((1 : ℝ) / 2), |D N n z| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hextend : ∫ z in (u N n / 2)..((1 : ℝ) / 2), |D N n z| ≤
        ∫ z in ((1 - δ) / 2)..((1 : ℝ) / 2), |D N n z| := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hDcont n).abs.intervalIntegrable (μ := MeasureTheory.volume) ((1 - δ) / 2) (u N n / 2))
        ((hDcont n).abs.intervalIntegrable (μ := MeasureTheory.volume) (u N n / 2) ((1 : ℝ) / 2))
      have hnonneg : 0 ≤ ∫ z in ((1 - δ) / 2)..(u N n / 2), |D N n z| :=
        intervalIntegral.integral_nonneg (by linarith) (fun z _ => abs_nonneg _)
      linarith
    linarith
  have hstep4 : w N n * ((u N n) ^ 2 * max (V n) 0) ≤
      w N n * |K N n| + w N n * (8 * ∫ z in ((1 - δ) / 2)..((1 : ℝ) / 2), |D N n z|) := by
    have := mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) hw0
    linarith
  exact le_trans hstep1 hstep4
