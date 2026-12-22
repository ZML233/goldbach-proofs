import Conjectures.EmberEdisonNumberTheory.OeisBalaA357507PrimePowerCongruence.BalaA357507PrimePowerReduction
import Conjectures.EmberEdisonNumberTheory.OeisBalaA357507PrimePowerCongruence.BalaA357959

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A357507
-/

namespace Oeis.Bala

open OMA.S_oeis_a357507
open OMA.S_oeis_a357959.Tower

private theorem apery_eq_W (n : ℕ) : apery n = OMA.S_oeis_a357959.W n := by
  simp only [apery, OMA.S_oeis_a357959.W, mul_pow]

private theorem shifted_apery {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 1 ≤ m) :
    apery (p ^ (m + 1) - 1) ≡ apery (p ^ m - 1) [MOD p ^ (3 * (m + 1))] := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [apery_eq_W, apery_eq_W]
  apply O.nat_congr (p := p)
  push_cast
  apply W_baseline hm
  intro k
  by_cases hk : k = 0
  · simp [hk, J]
  have q := (O.prime p).mul_int (O.nat p k)
  have q2 := (momentB_order (p := p)).mul (q.pow 2)
  have terms := ((uniform_J h5 k (Nat.pos_of_ne_zero hk)).weaken
    (by decide : (0 : ℤ) ≤ 3)).add ((momentA_int h5).add (q2.weaken (by decide)))
  convert terms using 1
  push_cast
  ring

theorem a357507_prime_power_congruence {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 2 ≤ r) :
    a357507 (p ^ r) ≡ a357507 (p ^ (r - 1)) [MOD p ^ (3 * r + 3)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm : 1 ≤ m := by omega
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    a357507_prime_power_of_shifted_apery hp h5 (fun _ hj => shifted_apery hp h5 hj) m hm

end Oeis.Bala
