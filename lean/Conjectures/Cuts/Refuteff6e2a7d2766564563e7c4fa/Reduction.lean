import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Modulus
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Terminal

/-! End-to-end cost calculation for the candidate obstruction.
Only a one-scale placement and a finite terminal construction are
assumed. The allowed terminal multiplier length is charged separately
from the product of the new and old primes. -/

namespace GN06.Segments

open GN06.Obstruction

variable {b k k₀ k₁ C ρ : ℕ} {S : Segment} {F : Gate.Plan}

theorem scale_next_bits (hk : 6 ≤ k) :
    2 * scale (advance k) ≤ 2 ^ cost k := by
  rw [scale, Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by
    have := advance_upper k
    have := big_advance hk
    omega)

theorem cutoff_at (hb : 0 < b) (hk : 239 * b ≤ k) :
    239 ≤ cut b k := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  exact le_trans hk (Nat.le_mul_of_pos_right k (copies_pos _))

private theorem drop_power {a d t : ℕ} (h : a ^ t ≤ d) (ht : t ≠ 0) : a ≤ d :=
  (Nat.le_self_pow ht a).trans h

theorem old_bits {m : ℕ} (hs : S.Fits b k) (hk : 6 ≤ k) (hz : 239 ≤ cut b k)
    (hb : 2^32 ≤ b) (hm : m ≤ (baseModulus S b k)^7) : m ≤ 2 ^ cost k := by
  have he := enlarged_modulus hs hk hz hb hm
  have h1 := scale_next_bits hk
  have h2 := drop_power he (by decide)
  exact h2.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h1)

/-- Separate bounds on the old modulus, the largest fresh prime and the
number of multipliers. None of them involves the length of the segment. -/
def Price (S : Segment) (F : Gate.Plan) (b k C : ℕ) : Prop :=
  F.N ≤ (baseModulus S b k)^7 ∧ 0 < F.W ∧ F.W ≤ 2 ^ cost k ∧
  F.ell ≤ 2 ^ (C * cost k)

theorem Price.bits (h : Price S F b k C) (hs : S.Fits b k)
    (hsound : F.Sound (S.template b k ρ) (100 * (scale k)^2))
    (hk : 6 ≤ k) (hz : 239 ≤ cut b k) (hb : 2^32 ≤ b) :
    F.oddPart S.input₁ * F.ell ≤ 2 ^ ((C+29) * cost k) := by
  have hN := old_bits hs hk hz hb h.1
  have hnew : F.oddPart S.input₁ ≤ F.N * F.W ^ 28 :=
    Gate.oddProduct_le hsound.2.1 h.2.1
  have hodd : F.oddPart S.input₁ ≤ 2 ^ (29 * cost k) := by
    calc
      _ ≤ 2 ^ cost k * (2 ^ cost k)^28 :=
        hnew.trans (Nat.mul_le_mul hN (Nat.pow_le_pow_left h.2.2.1 _))
      _ = 2 ^ (29 * cost k) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  rw [Nat.add_mul, pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul h.2.2.2 hodd

/-- Terminal construction at each large scale. Only a modular plan,
its three size parameters and a sieve need to be supplied. -/
def Finish (b k₀ C : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (ρ : ℕ) (F : Gate.Plan), S.Matches b k ρ ∧ Price S F b k C ∧
      F.Sound (S.template b k ρ) (100 * (scale k)^2) ∧ F.Sifted (S.template b k ρ)

theorem Finish.gate (ht : Finish b k₁ C) (hb : 2^32 ≤ b)
    (hstart : k₁ ≤ k₀) (hk : 6 ≤ k₀) (hc : 239*b ≤ k₀) :
    GateTerminal b k₀ (C+29) := by
  intro k h S hs
  obtain ⟨ρ, F, hr, hp, hf, hg⟩ := ht k (hstart.trans h) S hs
  exact ⟨ρ, F, hr, hp.bits hs hf (hk.trans h) (cutoff_at (by omega) (hc.trans h)) hb,
    hf, hg⟩

/-- The start scale is chosen after both thresholds. The seed, all bit
comparisons, both directions and all possible first moves are accounted for. -/
theorem checked_of_place_finish (hb : 2^32 ≤ b)
    (ha : Layout.Place b k₀) (ht : Finish b k₁ C) :
    ∃ D : Data, D.check = true := by
  let K := k₀ + k₁ + 239*b + 6
  have hk : 6 ≤ K := by unfold K; omega
  have hc : 239*b ≤ K := by unfold K; omega
  have he : Layout.Place b K := fun k h => ha k (by unfold K at h; omega)
  have hg := ht.gate hb (by unfold K; omega) hk hc
  exact checked_of_extension_terminal (by omega : 4 ≤ K) (cutoff_at (by omega) hc)
    (he.assemble (by omega)).extension hg.terminal

theorem refute_of_place_finish (hb : 2^32 ≤ b)
    (ha : Layout.Place b k₀) (ht : Finish b k₁ C) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := checked_of_place_finish hb ha ht
  exact D.refute hD

end GN06.Segments
