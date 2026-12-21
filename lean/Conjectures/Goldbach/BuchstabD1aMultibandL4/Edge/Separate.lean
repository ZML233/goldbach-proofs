import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Shape
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/- The comparison sequence is the sum of an ordinary sifted sequence,
   one marked sifted sequence, and one convolution with both variables
   large. All indicators in this decomposition have fixed end points. -/
noncomputable section
namespace L4Edge
open Finset
open scoped Classical

abbrev Ar := ArithmeticFunction ℝ

def ar (f : ℕ → ℝ) : Ar := ⟨fun n => if n = 0 then 0 else f n,by simp⟩

theorem ar_apply {n : ℕ} (h : 0 < n) (f : ℕ → ℝ) : ar f n = f n :=
  ite_eq_right h.ne'

theorem ar_eq (f : ℕ → ℝ) (n : ℕ) : ar f n = if n = 0 then 0 else f n := rfl

theorem ar_sub (a b : Ar) (n : ℕ) : (a-b) n = a n - b n := rfl

def plain (N : ℕ) (m : ℝ) : Ar := ar fun n => if Rough N m n then 1 else 0
def near (N : ℕ) (m : ℝ) : Ar :=
  ar fun q => if q.Prime ∧ floorExp m ≤ expo N q then unit N m q else 0
def far (N : ℕ) (m : ℝ) : Ar :=
  ar fun q => if q.Prime ∧ m ≤ expo N q then 1 else 0
def partner (N : ℕ) (m : ℝ) : Ar := ar fun y => core N m y * charge N m y

variable {N n p q r : ℕ} {m : ℝ}

theorem conv_apply (a b : Ar) (n : ℕ) :
    (a*b) n = ∑ d ∈ n.divisors, a d * b (n/d) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal fun d f => a d * b f

theorem conv_primes {a : Ar} (b : Ar) (n : ℕ) (hp : ∀ p, a p ≠ 0 → p.Prime) :
    (a*b) n = ∑ p ∈ n.primeFactors, a p * b (n/p) := by
  rw [conv_apply,Nat.primeFactors_eq_to_filter_divisors_prime]
  symm
  apply sum_subset (filter_subset _ _)
  intro p h he
  have : a p = 0 := by
    by_contra hn
    exact he (mem_filter.mpr ⟨h,hp p hn⟩)
  rw [this,zero_mul]

theorem near_support (hq : near N m q ≠ 0) :
    q.Prime ∧ floorExp m ≤ expo N q ∧ expo N q < m := by
  simp only [near,ar_eq,unit] at hq
  split at hq
  · contradiction
  split at hq
  next h =>
    refine ⟨h.1,h.2,?_⟩
    by_contra he
    exact hq (ite_eq_right he)
  contradiction

theorem far_support (hq : far N m q ≠ 0) : q.Prime ∧ m ≤ expo N q := by
  simp only [far,ar_eq] at hq
  split at hq
  · contradiction
  split at hq
  next h => exact h
  contradiction

theorem rough_iff (hp : 0 < p) (hq : 0 < q) :
    Rough N m (p*q) ↔ Rough N m p ∧ Rough N m q := by
  simp only [Rough,Nat.primeFactors_mul hp.ne' hq.ne',Finset.forall_mem_union]

theorem near_mul (hp : p.Prime) (hq : 0 < q) :
    near N m p * plain N m q = unit N m p * plain N m (p*q) := by
  rw [near,ar_apply hp.pos,plain,ar_apply hq,ar_apply (Nat.mul_pos hp.pos hq),
    rough_iff hp.pos hq]
  have hr : Rough N m p ↔ floorExp m ≤ expo N p := by simp [Rough,primeFac hp]
  rw [hr]
  by_cases he : floorExp m ≤ expo N p <;> simp [he,hp]

theorem core_eq (hn : 0 < n) : core N m n = (plain N m - near N m * plain N m) n := by
  rw [ar_sub,conv_primes _ _ (fun _ hp => (near_support hp).1)]
  have hx (p) (hp : p ∈ n.primeFactors) :
      near N m p * plain N m (n/p) = unit N m p * plain N m n := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [near_mul (Nat.prime_of_mem_primeFactors hp) (Nat.div_pos (Nat.le_of_dvd hn hd)
       (Nat.pos_of_mem_primeFactors hp)),Nat.mul_div_cancel' hd]
  rw [sum_congr rfl hx,← sum_mul,core,plain,ar_apply hn]
  split <;> ring

theorem core_invariant (hp : p.Prime) (hq : 0 < q) (h : m ≤ expo N p)
    (he : floorExp m ≤ expo N p) : core N m (p*q) = core N m q := by
  rw [core,rough_iff hp.pos hq]
  have ht : Rough N m p := by simpa [Rough,primeFac hp] using he
  rw [and_iff_right ht,Nat.primeFactors_mul hp.ne_zero hq.ne',primeFac hp,singleton_union]
  by_cases hc : p ∈ q.primeFactors
  · rw [insert_eq_of_mem hc]; rfl
  rw [sum_insert hc,unit_high h,zero_add]; rfl

theorem far_mul (h : Level N m) (hp : p.Prime) (hq : 0 < q) :
    far N m p * partner N m q = core N m (p*q) * part N m (p*q) p := by
  rw [far,ar_apply hp.pos,partner,ar_apply hq]
  by_cases he : m ≤ expo N p
  · rw [ite_eq_left ⟨hp,he⟩,one_mul,part_of_mul' q hp.pos he,
      core_invariant hp hq he ((floor_lt h).le.trans he)]
  simp [he,part]

theorem major_eq (h : Level N m) (hn : 0 < n) :
    major N m n = (plain N m - near N m * plain N m - far N m * partner N m) n := by
  rw [ar_sub,← core_eq hn,conv_primes _ _ (fun _ hp => (far_support hp).1)]
  have hx (p) (hp : p ∈ n.primeFactors) :
      far N m p * partner N m (n/p) = core N m n * part N m n p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [far_mul h (Nat.prime_of_mem_primeFactors hp) (Nat.div_pos (Nat.le_of_dvd hn hd)
       (Nat.pos_of_mem_primeFactors hp)),Nat.mul_div_cancel' hd]
  rw [sum_congr rfl hx,← mul_sum,major,remain,mul_sub,mul_one]

end L4Edge
end
