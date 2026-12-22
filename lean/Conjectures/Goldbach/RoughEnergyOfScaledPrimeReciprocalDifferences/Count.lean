import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

open Finset

namespace RecipDiff

abbrev X := ℕ × ℕ × ℕ
def gap (x : X) := x.1 - x.2.1
def A (x : X) := x.2.2 * gap x
def B (x : X) := x.1 * x.2.1
def Good (P : ℕ) (x : X) := x.1.Prime ∧ x.2.1.Prime ∧
  P ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < 2*P ∧ 0 < x.2.2 ∧ x.2.2 < P^2

variable {P : ℕ} {x y : X}

theorem cop (hx : Good P x) : (gap x).Coprime (B x) := by
  obtain ⟨a,b,c,d,e,_,_⟩ := hx
  have small : gap x < P := by unfold gap; omega
  have pos : 0 < gap x := by unfold gap; omega
  exact Nat.Coprime.mul_right
    ((a.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd pos h; omega).symm)
    ((b.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd pos h; omega).symm)

theorem anchor (hx : Good P x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ B x ∧ ¬ p ∣ A x := by
  obtain ⟨a,b,c,d,e,f,g⟩ := hx
  have nd : ¬B x ∣ A x := by
    intro h
    have j := (cop (P := P) ⟨a,b,c,d,e,f,g⟩).symm.dvd_of_dvd_mul_right (m := x.2.2) h
    have v := Nat.le_of_dvd f j
    have low : P^2 ≤ B x := by rw [pow_two]; exact Nat.mul_le_mul (by omega) c
    omega
  by_cases l : x.1 ∣ A x
  · refine ⟨x.2.1,b,dvd_mul_left _ _,fun h => nd ?_⟩
    exact ((Nat.coprime_primes a b).mpr (by omega)).mul_dvd_of_dvd_of_dvd l h
  · exact ⟨x.1,a,dvd_mul_right _ _,l⟩

set_option maxHeartbeats 600000 in
theorem count {D : ℕ} {S : Finset X} (hP : 2 ≤ P)
    (hd : ∀ n : ℕ, 0 < n → n < P^3 → n.divisors.card ≤ D)
    (hs : ∀ z ∈ S, Good P z) (hx : x ∈ S) :
    (S.filter fun y => A x * B y = A y * B x).card ≤ 2*D := by
  obtain ⟨p,hp,pb,pa⟩ := anchor (hs x hx)
  obtain ⟨a,b,c,d,e,f,g⟩ := hs x hx
  have small : gap x < P := by unfold gap; omega
  have pos : 0 < A x := Nat.mul_pos f (Nat.sub_pos_of_lt d)
  have top : A x < P^3 := by rw [pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt g small
  let T := S.filter fun y => A x * B y = A y * B x
  have key (y : X) (hy : y ∈ T) : p = y.1 ∨ p = y.2.1 := by
    obtain ⟨s,t⟩ := mem_filter.mp hy
    have v : p ∣ A x * B y := t.symm ▸ (dvd_mul_of_dvd_right pb (A y))
    have j := (hp.dvd_mul.mp v).resolve_left pa
    rcases hp.dvd_mul.mp j with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hs y s).1).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (hs y s).2.1).mp h)
  let enc := fun z : X => (if p = z.1 then (0 : ℕ) else 1,gap z)
  have card : T.card ≤ ((range 2) ×ˢ (A x).divisors).card := by
    apply card_le_card_of_injOn enc
    · intro y hy
      obtain ⟨s,t⟩ := mem_filter.mp hy
      refine mem_product.mpr ⟨mem_range.mpr ?_, Nat.mem_divisors.mpr ⟨?_,pos.ne'⟩⟩
      · dsimp [enc]; split <;> omega
      · apply (cop (hs y s)).dvd_of_dvd_mul_right
        rw [t]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · intro y hy z hz eq
      obtain ⟨sy,ty⟩ := mem_filter.mp hy
      obtain ⟨sz,tz⟩ := mem_filter.mp hz
      have first : (if p = y.1 then (0 : ℕ) else 1) = (if p = z.1 then 0 else 1) :=
        congrArg Prod.fst eq
      have second : gap y = gap z := congrArg Prod.snd eq
      have uy := (hs y sy).2.2.2.1
      have uz := (hs z sz).2.2.2.1
      have ky := key y hy
      have kz := key z hz
      have pair : y.1 = z.1 ∧ y.2.1 = z.2.1 := by
        unfold gap at second
        split at first <;> split at first <;> omega
      have prod : B y = B z := by unfold B; rw [pair.1,pair.2]
      have same : A y = A z := Nat.mul_right_cancel (Nat.mul_pos a.pos b.pos)
        (show A y * B x = A z * B x by rw [← ty,← tz,prod])
      unfold A at same
      rw [second] at same
      exact Prod.ext pair.1 (Prod.ext pair.2 (Nat.mul_right_cancel (Nat.sub_pos_of_lt uz) same))
  rw [card_product,card_range] at card
  exact card.trans (Nat.mul_le_mul_left 2 (hd _ pos top))

end RecipDiff
