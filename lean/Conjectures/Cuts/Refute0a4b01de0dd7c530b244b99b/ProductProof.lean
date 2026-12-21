import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.PrimeProducts
import Mathlib.Data.Nat.Squarefree

/-
SPDX-License-Identifier: Apache-2.0
Proofs of the prime product formulas.
-/

/-
An elementary sieve certificate. To extend from m to at most its square,
retain the larger integers coprime to the product through m.
-/
namespace Neighbours.Check

structure Through (c m : ℕ) : Prop where
  sq : Squarefree c
  iff (p : ℕ) : p.Prime → (p ∣ c ↔ p ≤ m)

def Extends (m delta : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ l u, Through u l → m ≤ l → l+delta ≤ m^2 → Through (u*f l) (l+delta)

def takePrime (a l : ℕ) := cond (Nat.beq (Nat.gcd (l+1) a) 1) (l+1) 1

variable {m a d : ℕ} {f : ℕ → ℕ}

lemma first_two : Through 2 2 := by
  refine ⟨(Nat.prime_iff.mp Nat.prime_two).irreducible.squarefree,fun p hp => ?_⟩
  rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
  have := hp.two_le
  omega

lemma Through.step (h : Through a m) (hm : 2 ≤ m) : Extends m 1 (takePrime a) := by
  intro l u hv hl hh
  by_cases hp : Nat.Prime (l+1)
  · have hn : (l+1).Coprime a := hp.coprime_iff_not_dvd.mpr (by rw [h.iff _ hp]; omega)
    have he : Nat.beq (Nat.gcd (l+1) a) 1 = true := Nat.beq_eq.mpr hn
    rw [takePrime,he,Bool.cond_true]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨?_,hv.sq,(Nat.prime_iff.mp hp).irreducible.squarefree⟩,
      fun p hq => ?_⟩
    · exact (hp.coprime_iff_not_dvd.mpr (by rw [hv.iff _ hp]; omega)).symm
    rw [hq.dvd_mul,hv.iff _ hq,Nat.prime_dvd_prime_iff_eq hq hp]
    omega
  have hd := Nat.minFac_dvd (l+1)
  have hs := Nat.minFac_prime (show l+1 ≠ 1 by omega)
  have hs' := (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    ((Nat.minFac_sq_le_self (by omega) hp).trans hh)
  have he : Nat.beq (Nat.gcd (l+1) a) 1 = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have hh' := Nat.dvd_gcd hd ((h.iff _ hs).mpr hs')
    rw [Nat.beq_eq.mp hc] at hh'
    exact hs.ne_one (Nat.eq_one_of_dvd_one hh')
  rw [takePrime,he,Bool.cond_false,mul_one]
  refine ⟨hv.sq,fun p hq => ?_⟩
  rw [hv.iff _ hq]
  have : p ≠ l+1 := by rintro rfl; contradiction
  omega

def block (d : ℕ) (f : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.mul (block d f l n) (f (Nat.add l (Nat.mul d n)))

def runs (d n : ℕ) (f : ℕ → ℕ) (l : ℕ) := block d f l n

lemma Extends.runs (h : Extends m d f) (n : ℕ) :
    Extends m (d*n) (Check.runs d n f) := by
  unfold Check.runs
  intro l u hu hl ht
  induction n with
  | zero => simpa [block] using hu
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc] at ht
    have hv := h _ _ (ih (by omega)) (by omega) ht
    change Through (u*(block d f l n*f (l+d*n))) _
    rw [← mul_assoc,Nat.mul_succ,← add_assoc]
    exact hv

end Neighbours.Check

/-
Kernel certificates for the two squarefree products.
-/
namespace Neighbours.Check

lemma through_four : Through 6 4 := by
  have hh := (first_two.step (by decide)).runs 2 2 2 first_two le_rfl (by decide)
  rwa [show 2*runs 1 2 (takePrime 2) 2 = 6 by decide +kernel] at hh

lemma through_sixteen : Through 30030 16 := by
  have hh := (through_four.step (by decide)).runs 12 4 6 through_four le_rfl (by decide)
  rwa [show 6*runs 1 12 (takePrime 6) 4 = 30030 by decide +kernel] at hh

def p256 := 30030*runs 1 240 (takePrime 30030) 16

lemma through_256 : Through p256 256 :=
  (through_sixteen.step (by decide)).runs 240 16 30030 through_sixteen le_rfl (by decide)

lemma first_ok : Through first 4096 := by
  have hh := ((through_256.step (by decide)).runs 64).runs 60 256 p256 through_256 le_rfl (by decide)
  rwa [show p256*runs 64 60 (runs 1 64 (takePrime p256)) 256 = first by decide +kernel] at hh

lemma bound_ok : Through bound 131072 := by
  have hh := (((first_ok.step (by decide)).runs 64).runs 64).runs 31 4096 first first_ok le_rfl
    (by decide)
  rwa [show first*runs 4096 31 (runs 64 64 (runs 1 64 (takePrime first))) 4096 = bound
    by decide +kernel] at hh

end Neighbours.Check
