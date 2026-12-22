import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

theorem localization_has_representative_mod {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (d : R)
    (hcop : ∀ s : M, IsCoprime (s : R) d) (x : S) :
    ∃ a : R, algebraMap R S d ∣ x - algebraMap R S a := by
  obtain ⟨⟨a, s⟩, hfrac⟩ := IsLocalization.surj M x
  obtain ⟨u, v, hbez⟩ := hcop s
  let f := algebraMap R S
  have hbez' : f u * f (s : R) + f v * f d = 1 := by
    simpa only [map_add, map_mul, map_one] using congrArg f hbez
  refine ⟨u * a, x * f v, sub_eq_iff_eq_add.mpr ?_⟩
  calc
    x = x * (f u * f (s : R) + f v * f d) := by rw [hbez', mul_one]
    _ = f d * (x * f v) + f u * (x * f (s : R)) := by ring
    _ = f d * (x * f v) + f (u * a) := by rw [hfrac, map_mul]

theorem localization_has_representative_mod_pow {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (v : Ideal R) [v.IsPrime] [IsLocalization v.primeCompl S]
    (p : R) (n : ℕ) (huniq : ∀ I : Ideal R, I.IsMaximal → p ∈ I → I = v)
    (x : S) : ∃ a : R, algebraMap R S (p ^ n) ∣ x - algebraMap R S a := by
  apply localization_has_representative_mod v.primeCompl (p ^ n) _ x
  intro s
  have hcop : IsCoprime (s : R) p := by
    classical
    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hproper
    obtain ⟨I, hmax, hle⟩ := Ideal.exists_le_maximal _ hproper
    have hleft : Ideal.span ({(s : R)} : Set R) ≤ I := le_trans le_sup_left hle
    have hright : Ideal.span ({p} : Set R) ≤ I := le_trans le_sup_right hle
    have hs : (s : R) ∈ I := hleft (Ideal.subset_span (Set.mem_singleton _))
    have hp : p ∈ I := hright (Ideal.subset_span (Set.mem_singleton _))
    exact (Ideal.mem_primeCompl_iff.mp s.property) (huniq I hmax hp ▸ hs)
  exact hcop.pow_right

end OEIS.A060748
