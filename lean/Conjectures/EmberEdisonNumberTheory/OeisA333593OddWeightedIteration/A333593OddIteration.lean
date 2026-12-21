import Conjectures.EmberEdisonNumberTheory.OeisA333593OddWeightedIteration.A333593OddBlock

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open Polynomial

namespace Oeis.A333593

private theorem cast_oddWeightedSum (q len : ℕ) (w : ℕ → ℤ) (φ : ℤ[X]) :
    ((oddWeightedSum len w φ : ℤ) : ZMod q) =
      oddWeightedSum len (fun k => (w k : ZMod q)) (φ.map (Int.castRingHom (ZMod q))) := by
  let f := Int.castRingHom (ZMod q)
  change f (oddWeightedSum len w φ) = oddWeightedSum len (fun k => f (w k)) (φ.map f)
  unfold oddWeightedSum
  simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.eval_map_apply, map_natCast]

theorem pow_dvd_oddWeightedSum {p len : ℕ} (hp : Odd p) (w : ℕ → ℕ → ℤ)
    (hw : ∀ (r : ℕ) (k : Fin (len * p ^ r)) (b : Fin p),
      (w (r + 1) (p * k.val + b.val) : ZMod (p ^ (r + 1))) = (w r k.val : ZMod _))
    (r : ℕ) {φ : ℤ[X]} (hφ : ReflectsOdd φ) :
    (↑(p ^ r) : ℤ) ∣ oddWeightedSum (len * p ^ r) (w r) φ := by
  induction r generalizing φ with
  | zero => simp
  | succ r ih =>
    obtain ⟨ψ, hψ, hs⟩ := oddWeightedSum_mod_step (L := len * p ^ r) (q := p ^ (r + 1)) hp
      (w := fun k => (w (r + 1) k : ZMod (p ^ (r + 1))))
      (v := fun k => (w r k : ZMod (p ^ (r + 1)))) (hw r) hφ
    obtain ⟨c, hc⟩ := ih hψ
    have hlen : len * p ^ (r + 1) = (len * p ^ r) * p := by
      rw [pow_succ, Nat.mul_assoc]
    have hcast : ((oddWeightedSum (len * p ^ (r + 1)) (w (r + 1)) φ : ℤ) : ZMod (p ^ (r + 1))) =
        ((p : ℤ) * oddWeightedSum (len * p ^ r) (w r) ψ : ℤ) := by
      simp only [hlen, Int.cast_mul, Int.cast_natCast, cast_oddWeightedSum]
      exact hs
    have hm : (p : ℤ) * oddWeightedSum (len * p ^ r) (w r) ψ = (↑(p ^ (r + 1)) : ℤ) * c := by
      rw [hc, pow_succ, Nat.cast_mul, ← mul_assoc, mul_comm (p : ℤ) ((p ^ r : ℕ) : ℤ)]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [hcast, hm, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end Oeis.A333593
