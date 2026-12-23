import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadFrobUnique
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Inertia.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace NumberField
namespace FrobeniusPeriod

theorem periodic {F : Type*} [Field F] [Finite F] {a f m : ℕ}
    (ha : 1 < a) (hc : Nat.card F = a ^ f) :
    (∀ x : F, x ^ a ^ m = x) ↔ f ∣ m := by
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff ha, ← hc, ← Nat.card_units F]
  have hn : a ^ m - 1 + 1 = a ^ m := Nat.sub_add_cancel (one_le_pow₀ ha.le)
  constructor
  · intro h
    obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    rw [← hg, orderOf_dvd_iff_pow_eq_one]
    apply mul_right_cancel (b := g)
    rw [← pow_succ, hn, one_mul]
    exact Units.ext (by simpa using h (g : F))
  · intro h x
    by_cases hx : x = 0
    · rw [hx, zero_pow (by positivity)]
    let g := Units.mk0 x hx
    have hg := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans h)
    have eq : g ^ a ^ m = g := by
      calc
        _ = g ^ (a ^ m - 1 + 1) := congrArg (fun t => g ^ t) hn.symm
        _ = g := by rw [pow_succ, hg, one_mul]
    simpa [g] using congrArg Units.val eq

end FrobeniusPeriod

open Conjectures.Bsd.SeedPlace NumberField
namespace FrobeniusPeriod
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

/-- Even at a ramified prime, the powers landing in inertia are determined exactly. -/
theorem in_inertia (v : FinEmb K p) (n : ℕ) :
    frobeniusAt v ^ n ∈ padInertia v ↔ padF K p ∣ n := by
  classical
  let _ := Ideal.Quotient.field (padCenter v)
  rw [← periodic (m := n) p.property.one_lt (padCenter_card v)]
  change _ ∈ Ideal.inertia Gal(K/ℚ) (padCenter v) ↔ _
  rw [Ideal.mem_inertia]
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← pad_frob_iter]
    exact Ideal.Quotient.eq.mpr (h x)
  · intro h x
    apply Ideal.Quotient.eq.mp
    rw [pad_frob_iter, h]

end FrobeniusPeriod


theorem Conjectures.Goldbach.BsdClosurePlaceFrobOrder : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (h : Conjectures.Bsd.SeedPlace.Unram K p) (v : Conjectures.Bsd.SeedPlace.FinEmb K p), orderOf (Conjectures.Bsd.SeedPlace.frobeniusAt v) = (Ideal.span {(p.val : ℤ)} : Ideal ℤ).inertiaDegIn (NumberField.RingOfIntegers K)) := by
  intro K _ _ _ p h v
  change orderOf (frobeniusAt v) = padF K p
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply (unram_iff_inertia v).mp h
    exact (mem_padInertia v _).mp ((FrobeniusPeriod.in_inertia v _).mpr dvd_rfl)
  · apply (FrobeniusPeriod.in_inertia v _).mp
    rw [pow_orderOf_eq_one]
    exact Subgroup.one_mem _
