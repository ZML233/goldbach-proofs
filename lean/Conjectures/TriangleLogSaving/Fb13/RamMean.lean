import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset Filter
open scoped Classical
open ArithmeticFunction

-- The complete additive sum at a fixed frequency.
private def complete (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => if q ∣ n then (q:ℂ) else 0, by simp⟩

private lemma complete_apply (n q : ℕ) :
    complete n q = if q ∣ n then (q:ℂ) else 0 := rfl

private lemma complete_one : complete 1 = 1 := by
  ext q
  by_cases hq : q = 1 <;> simp [complete_apply, Nat.dvd_one, hq]

private lemma complete_mult (n : ℕ) : (complete n).IsMultiplicative := by
  refine ⟨by simp [complete_apply], ?_⟩
  intro a b hab
  have hi : a*b ∣ n ↔ a ∣ n ∧ b ∣ n := by
    refine ⟨fun h => ⟨dvd_trans (dvd_mul_right a b) h, dvd_trans (dvd_mul_left b a) h⟩,
      fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd hab h.1 h.2⟩
  simp only [complete_apply, hi, Nat.cast_mul]
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha,hb]

private lemma complete_phase (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (∑ a ∈ range q, PF.phase (-((a:ℝ)/q)) n) = complete n q := by
  let : NeZero q := ⟨by omega⟩
  trans ∑ a : ZMod q, ZMod.stdAddChar (a * -(n : ZMod q))
  · refine sum_bij' (fun a _ => (a:ZMod q)) (fun j _ => j.val)
      (fun _ _ => mem_univ _) (fun j _ => mem_range.mpr j.val_lt)
      (fun _ ha => ZMod.val_natCast_of_lt (mem_range.mp ha))
      (fun j _ => ZMod.natCast_zmod_val j) ?_
    intro a _
    have he : (a:ZMod q) * -(n:ZMod q) = (↑(-((a*n:ℕ):ℤ)) : ZMod q) := by
      push_cast
      ring
    rw [he, ZMod.stdAddChar_coe, PF.phase]
    push_cast
    congr 1
    ring
  · rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card, complete_apply]
    simp [ZMod.natCast_eq_zero_iff]

private lemma complete_multiples (n : ℕ) {q d : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q) :
    (∑ a ∈ (range q).filter (fun a => d ∣ a), PF.phase (-((a:ℝ)/q)) n) =
      complete n (q/d) := by
  obtain ⟨m, rfl⟩ := hdq
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right d m) hq
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_left m d) hq
  rw [Nat.mul_div_cancel_left m hd, ← complete_phase n hm]
  symm
  refine sum_bij (fun a _ => d*a) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hd).mpr (mem_range.mp ha)),
      dvd_mul_right d a⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro b hb
    obtain ⟨hb, hdiv⟩ := mem_filter.mp hb
    obtain ⟨a, rfl⟩ := hdiv
    exact ⟨a, mem_range.mpr ((Nat.mul_lt_mul_left hd).mp (mem_range.mp hb)), rfl⟩
  · intro a _
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (d:ℝ) ≠ 0)]

private lemma coprime_sum (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, if d ∣ a then mu d else 0) =
      if Nat.Coprime a q then (1:ℂ) else 0 := by
  have he : q.divisors.filter (fun d => d ∣ a) = (Nat.gcd a q).divisors := by
    have hq' : q ≠ 0 := by omega
    have hg := (Nat.gcd_pos_of_pos_right a hq).ne'
    ext d
    simp [hq', hg, Nat.dvd_gcd_iff, and_comm]
  rw [← sum_filter, he]
  simp only [Nat.coprime_iff_gcd_eq_one]
  change (∑ d ∈ (Nat.gcd a q).divisors, (moebius:ArithmeticFunction ℂ) d) = _
  rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma clock_conv {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    clockSum q n = ((moebius:ArithmeticFunction ℂ) * complete n) q := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d e => (moebius:ArithmeticFunction ℂ) d * complete n e)]
  calc
    clockSum q n = ∑ a ∈ range q,
        (∑ d ∈ q.divisors, if d ∣ a then mu d else 0) * PF.phase (-((a:ℝ)/q)) n := by
      rw [clockSum, units, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [coprime_sum a hq]
      split <;> simp
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter, ← mul_sum, complete_multiples n hq (Nat.dvd_of_mem_divisors hd)]
      rfl

theorem ram_mean : RamMean := by
  intro q hq
  rw [clock_conv hq, complete_one, mul_one]
  rfl

theorem clock_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    clockSum p n = if p ∣ n then (p:ℂ) - 1 else -1 := by
  rw [clock_conv hp.pos, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d e => (moebius:ArithmeticFunction ℂ) d * complete n e), hp.sum_divisors,
    Nat.div_self hp.pos, Nat.div_one]
  simp only [complete_apply, intCoe_apply, moebius_apply_prime hp, moebius_apply_one,
    one_dvd, ite_true, Int.cast_one, Int.cast_neg, Nat.cast_one, one_mul, mul_one]
  split <;> ring

theorem clock_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : Nat.Coprime a b) (n : ℕ) :
    clockSum (a*b) n = clockSum a n * clockSum b n := by
  rw [clock_conv (Nat.mul_pos ha hb), clock_conv ha, clock_conv hb]
  exact (isMultiplicative_moebius.intCast.mul (complete_mult n)).map_mul_of_coprime hc

end FB
end
