import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadFrobUnique
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Residue.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace NumberField
namespace ResidueTransfer

theorem chain {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    {a b c : X} {r : ℝ} (h : dist a b < r) (k : dist b c < r) : dist a c < r :=
  (IsUltrametricDist.dist_triangle_max a b c).trans_lt (max_lt h k)

/-- The comparison map only needs to detect the zero residue on the unit ball. -/
theorem same {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} {v w : FinEmb K p} (f : Cp p → Cp p)
    (hf : ∀ x, ‖x‖ ≤ 1 → (‖f x‖ < 1 ↔ ‖x‖ < 1))
    (h : ∀ x : 𝓞 K, ‖w x - f (v x)‖ < 1) : padAV w = padAV v := by
  apply padCenter_eq.mp
  ext x
  rw [mem_padCenter, mem_padCenter, ← hf _ (finEmb_norm_le_one v x),
    ← dist_zero_right, ← dist_zero_right (f _)]
  have hx : dist (w x) (f (v x)) < 1 := by rw [dist_eq_norm]; exact h x
  exact ⟨chain ((dist_comm _ _).trans_lt hx), chain hx⟩

end ResidueTransfer


theorem Conjectures.Goldbach.BsdClosurePlacePadcongrNorm : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {v w : Conjectures.Bsd.SeedPlace.FinEmb K p} {n : ℕ}, n ≠ 0 → (∀ x : NumberField.RingOfIntegers K, ‖w x - v x ^ n‖ < 1) → (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, w⟩).abs = (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩).abs) := by
  intro K _ _ p v w n hn h
  apply ResidueTransfer.same (v := v) (w := w) (fun z => z ^ n) _ h
  intro z _
  rw [norm_pow]
  exact pow_lt_one_iff_of_nonneg (norm_nonneg _) hn
