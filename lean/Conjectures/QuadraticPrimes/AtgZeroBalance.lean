import Mathlib

theorem Conjectures.QuadraticPrimes.AtgZeroBalance : (by
  classical
  exact let S := fun (E : Finset ℕ) (d : ℕ) => (E.filter fun n => d ∣ n^2 + 1).card
    let Z := fun (E : Finset ℕ) (p q r : ℕ) =>
      (E.filter fun n => ¬ p ∣ n^2+1 ∧ ¬ q ∣ n^2+1 ∧ ¬ r ∣ n^2+1).card
    ∀ (A B : Finset ℕ) (p q r D : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r →
      p < q → q < r → q*r ≤ D → D < p*q*r →
      (∀ d ∈ Finset.Icc 1 D, S A d = S B d) →
      Z A p q r + S A (p*q*r) = Z B p q r + S B (p*q*r)) := by
  intro S Z A B p q r D hp hq hr pq qr hd _ h
  have a := (Nat.coprime_primes hp hq).mpr pq.ne
  have b := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have c := (Nat.coprime_primes hq hr).mpr qr.ne
  have dm {i j : ℕ} (hij : Nat.Coprime i j) {x : ℕ} : i*j ∣ x ↔ i ∣ x ∧ j ∣ x :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right i j) h,dvd_trans (dvd_mul_left j i) h⟩,fun h => hij.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have aux (E : Finset ℕ) : Z E p q r + S E (p*q*r) + S E p + S E q + S E r =
      S E 1 + S E (p*q) + S E (p*r) + S E (q*r) := by
    simp only [Z,S,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [dm (b.mul_left c),dm a,dm b,dm c,one_dvd,ite_true]
    by_cases x : p ∣ i^2+1 <;> by_cases y : q ∣ i^2+1 <;> by_cases z : r ∣ i^2+1 <;> simp [x,y,z]
  have pr := hp.pos
  have qs := hq.pos
  have rs := hr.pos
  have le1 : p*q ≤ q*r := Nat.mul_le_mul pq.le qr.le
  have le2 : p*r ≤ q*r := Nat.mul_le_mul_right _ pq.le
  have le3 : r ≤ q*r := Nat.le_mul_of_pos_left _ qs
  have u (d : ℕ) (e : 1 ≤ d) (f : d ≤ q*r) := h d (Finset.mem_Icc.mpr ⟨e,f.trans hd⟩)
  have v := aux A
  rw [u 1 le_rfl (by omega),u p pr (by omega),u q qs (by omega),u r rs le3,
      u (p*q) (Nat.mul_pos pr qs) le1,u (p*r) (Nat.mul_pos pr rs) le2,
      u (q*r) (Nat.mul_pos qs rs) le_rfl] at v
  have w := aux B
  omega
