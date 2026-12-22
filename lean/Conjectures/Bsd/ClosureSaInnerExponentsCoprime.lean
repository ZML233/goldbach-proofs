import Mathlib

/- Choose distinct prime offsets above all slopes. A common divisor of
two shifted values divides a fixed nonzero cross difference. Spacing
the parameter by one factorial then reduces it to a common divisor
of the offsets themselves. -/
namespace OffsetPrime
lemma cross {a b p q t x M : ℕ} (h : x ∣ a*t+p) (h' : x ∣ b*t+q)
    (lt : a*q < b*p) (le : b*p ≤ M) : x ≤ M := by
  have w := Nat.dvd_sub (dvd_mul_of_dvd_right h b) (dvd_mul_of_dvd_right h' a)
  rw [mul_add,mul_add,← mul_assoc b,← mul_assoc a,mul_comm b a,Nat.add_sub_add_left] at w
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) w).trans ((Nat.sub_le ..).trans le)

lemma sep {a b p q : ℕ} (ha : 0 < a) (hap : a < p) (pp : p.Prime) (pq : q.Prime)
    (ne : p ≠ q) : a*q ≠ b*p := by
  intro h
  have hd : p ∣ a*q := h.symm ▸ dvd_mul_left _ _
  rcases pp.dvd_mul.mp hd with h|h
  · exact (not_le.mpr hap) (Nat.le_of_dvd ha h)
  · exact ne ((Nat.prime_dvd_prime_iff_eq pp pq).mp h)
end OffsetPrime

open OffsetPrime Finset in
theorem Conjectures.Bsd.ClosureSaInnerExponentsCoprime : (by classical exact ∀ {ι : Type*} [Fintype ι] (b : ι → ℕ), (∀ i, 0 < b i) → (q : ℕ) → q.Prime → ∃ C : ℕ, ∀ L : ℕ, C ≤ L → ∃ n : ι → ℕ, (∀ i, 0 < n i) ∧ (∀ i, ¬ q ∣ n i) ∧ Pairwise (fun i j => (n i).Coprime (n j)) ∧ (∀ i, n i ≤ b i * L) ∧ ∀ i, b i * (L - C) ≤ n i) := by
  intro ι inst b hb q hq
  let A := q+1+∑ i, b i
  let e := Fintype.equivFin ι
  let p := fun i => Nat.nth Nat.Prime (A+(e i).val)
  have pr (i) : (p i).Prime := Nat.prime_nth_prime _
  have inc : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have low (i) : A ≤ p i := (Nat.le_add_right _ _).trans (inc.id_le _)
  have high (i) : b i < p i := by
    have h : b i ≤ ∑ j, b j := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := low i
    unfold A at this
    omega
  have inj : Function.Injective p := by
    intro i j h
    exact e.injective (Fin.ext (Nat.add_left_cancel (inc.injective h)))
  let M := A+∑ i, p i
  have ub (i) : p i ≤ M := by
    exact (single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  have qm : q ≤ M := by unfold M A; omega
  have m2 : M ≤ M*M := Nat.le_mul_of_pos_left _ (hq.pos.trans_le qm)
  let U := (M*M).factorial
  refine ⟨M+U,?_⟩
  intro L hl
  let t := (L-M) / U * U
  have ut : U ∣ t := dvd_mul_left _ _
  have r := Nat.mod_lt (L-M) (show 0 < U from Nat.factorial_pos _)
  have h : (L-M) % U + t = L-M := by
    unfold t
    rw [mul_comm,Nat.mod_add_div]
  let n := fun i => b i*t+p i
  have pos (i) : 0 < n i := (pr i).pos.trans_le (Nat.le_add_left _ _)
  have reduce (i) (x) (hx : 0 < x) (u : x ≤ M*M) (d : x ∣ n i) : x ∣ p i := by
    have v : x ∣ t := (Nat.dvd_factorial hx u).trans ut
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right v (b i))).mp d
  refine ⟨n,pos,?_,?_,?_,?_⟩
  · intro i hi
    have := (Nat.prime_dvd_prime_iff_eq hq (pr i)).mp (reduce i q hq.pos (qm.trans m2) hi)
    have z := low i
    unfold A at z
    omega
  · intro i j ne
    let x := (n i).gcd (n j)
    have xp : 0 < x := Nat.gcd_pos_of_pos_left _ (pos i)
    have di : x ∣ n i := Nat.gcd_dvd_left _ _
    have dj : x ∣ n j := Nat.gcd_dvd_right _ _
    have hd := sep (b:=b j) (hb i) (high i) (pr i) (pr j) (inj.ne ne)
    have xm : x ≤ M*M := by
      rcases lt_or_gt_of_ne hd with h|h
      · exact cross di dj h (Nat.mul_le_mul ((high j).le.trans (ub j)) (ub i))
      · exact cross dj di h (Nat.mul_le_mul ((high i).le.trans (ub i)) (ub j))
    have hx := Nat.dvd_gcd (reduce i x xp xm di) (reduce j x xp xm dj)
    rw [((Nat.coprime_primes (pr i) (pr j)).mpr (inj.ne ne)).gcd_eq_one] at hx
    exact Nat.eq_one_of_dvd_one hx
  · intro i
    have h₁ := (ub i).trans (Nat.le_mul_of_pos_left M (hb i))
    calc
      _ ≤ b i*t + b i*M := Nat.add_le_add_left h₁ _
      _ = b i*(t+M) := (mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · intro i
    exact (Nat.mul_le_mul_left (b i) (show L-(M+U) ≤ t by omega)).trans (Nat.le_add_right ..)
