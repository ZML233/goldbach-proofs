import Conjectures.Goldbach.FerrLagBalancedClass.Quartic

/- Grouping by the reduced denominator, as in Goldbach Proofs
   ROrbitHead.raw_eq_sum. The function now sees both parity classes. -/
namespace LagBalanced.Quartic
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits

theorem orbitSum_repeat {q : ℕ} [NeZero q] (a : ZMod q) (m : ℕ) :
    orbitSum (E q * m) a = (m : ℂ) * orbitSum (E q) a := by
  induction m with
  | zero => simp [orbitSum]
  | succ m ih =>
    unfold orbitSum at *
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    refine congrArg (fun x : ℂ => (m : ℂ) * orbitSum (E q) a + x) ?_
    apply sum_congr rfl
    intro i _
    rw [pow_add, pow_mul, show (4 : ZMod q) ^ E q = 1 from pow_orderOf_eq_one _,
      one_pow, one_mul]

theorem avg_of_multiple {q h : ℕ} (ho : Odd q) (hp : 0 < h) (hd : E q ∣ h) (a : ℕ) :
    avg q a = (∑ k ∈ range h, crossPhase ((4:ℝ)^k * ((a:ℝ) / q))) / (h : ℂ) := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have he : (∑ k ∈ range h, crossPhase ((4:ℝ)^k * ((a:ℝ) / q))) =
      orbitSum h (a : ZMod q) := by
    apply sum_congr rfl
    intro j _
    rw [show (a : ZMod q) * 4^j =
      (((a : ℤ) * ((4 : ℤ)^j) : ℤ) : ZMod q) by push_cast; rfl, ZMod.stdAddChar_coe]
    unfold crossPhase
    congr 1
    push_cast
    ring
  rw [he, avg_eq_sum (h := E q) rfl]
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hp
  rw [orbitSum_repeat, Nat.cast_mul, mul_comm (E q : ℂ), mul_div_mul_left _ _ (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne')]

theorem eq_fraction {q d : ℕ} (ho : Odd q) (ho' : Odd d) (hd : d ∣ q) (a b : ℕ)
    (h : (a : ℝ) / q = (b : ℝ) / d) :
    avg q a = avg d b := by
  rw [avg_of_multiple ho' (period_pos ho) (period_dvd hd), avg, h]

noncomputable def prim4 (f : ℂ → ℂ → ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ openNumerators q, f (avg q a) (avg q (2*a))

noncomputable def raw4 (f : ℂ → ℂ → ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ range q, f (avg q a) (avg q (2*a))

theorem raw_eq_sum {q : ℕ} (ho : Odd q) (f : ℂ → ℂ → ℝ) :
    raw4 f q = ∑ d ∈ q.divisors, prim4 f d := by
  have hq := ho.pos
  unfold raw4 prim4
  rw [sum_sigma' q.divisors openNumerators
    (fun d a => f (avg d a) (avg d (2*a)))]
  refine sum_bij' (fun a _ => ⟨q / a.gcd q, a / a.gcd q⟩)
    (fun x _ => q / x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hd := Nat.gcd_dvd_right a q
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hq.ne'⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hd (mem_range.mp ha)),
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hq)⟩
  · rintro ⟨d,b⟩ h
    obtain ⟨hd,hb⟩ := mem_sigma.mp h
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hpos := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
    have hb' : b < d := mem_range.mp (mem_filter.mp hb).1
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_left hb' hpos).trans_eq (Nat.div_mul_cancel hdq))
  · intro a _
    change q / (q / a.gcd q) * (a / a.gcd q) = a
    rw [Nat.div_div_self (Nat.gcd_dvd_right a q) hq.ne',
      Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)]
  · rintro ⟨d,b⟩ ht
    obtain ⟨hd,hb⟩ := mem_sigma.mp ht
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hpos := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
    have hc : b.gcd d = 1 := (mem_filter.mp hb).2
    have heq : Nat.gcd (q / d * b) q = q / d := calc
      _ = Nat.gcd (q / d * b) (q / d * d) := by rw [Nat.div_mul_cancel hdq]
      _ = q / d := by rw [Nat.gcd_mul_left, hc, mul_one]
    dsimp only
    rw [heq, Nat.div_div_self hdq hq.ne', Nat.mul_div_cancel_left b hpos]
  · intro a _
    have hd := Nat.gcd_dvd_right a q
    have hg : (a.gcd q : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right a hq).ne'
    have he : (a : ℝ) / q = ((a / a.gcd q : ℕ) : ℝ) / ((q / a.gcd q : ℕ) : ℝ) := by
      rw [Nat.cast_div (Nat.gcd_dvd_left a q) hg, Nat.cast_div hd hg]
      exact (div_div_div_cancel_right₀ hg _ _).symm
    have hd' := Nat.div_dvd_of_dvd hd
    have ho' := ho.of_dvd_nat hd'
    dsimp only
    rw [eq_fraction ho ho' hd' a (a / a.gcd q) he, eq_fraction ho ho' hd' (2*a)
      (2*(a/a.gcd q)) (by rw [Nat.cast_mul, Nat.cast_mul, mul_div_assoc, mul_div_assoc, he])]

end LagBalanced.Quartic
