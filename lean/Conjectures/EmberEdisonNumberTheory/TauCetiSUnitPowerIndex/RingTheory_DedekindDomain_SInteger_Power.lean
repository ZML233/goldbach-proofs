import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_SInteger_Unit

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/DedekindDomain/SInteger/Power.lean
-/

section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

 
theorem pow_mem_unit_iff {n : ℕ} (hn : n ≠ 0) {x : Kˣ} : x ^ n ∈ S.unit K ↔ x ∈ S.unit K := by
  refine ⟨fun h ↦ (mem_unit_iff ..).mpr fun v hv ↦ ?_, fun h ↦ pow_mem h n⟩
  rw [← valuationOfNeZero_eq_one_iff, ← pow_eq_one_iff_left hn, ← map_pow,
    valuationOfNeZero_eq_one_iff]
  exact (mem_unit_iff ..).mp h v hv

 
theorem rootsOfUnity_le_unit (n : ℕ) [NeZero n] : rootsOfUnity n K ≤ S.unit K :=
  fun x hx ↦ (pow_mem_unit_iff S K (NeZero.ne n)).mp <| (mem_rootsOfUnity n x).mp hx ▸ one_mem _

 
theorem range_powMonoidHom_subgroupOf_unit (n : ℕ) :
    (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf (S.unit K) = (powMonoidHom n).range := by
  ext u
  simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_range, powMonoidHom_apply, Subtype.ext_iff,
    Subgroup.coe_pow, Subtype.exists, exists_prop]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, one_mem _, by simpa using hy⟩
  · exact ⟨y, (pow_mem_unit_iff S K hn).mp (hy ▸ u.2), hy⟩

 
theorem ker_powMonoidHom_unit (n : ℕ) :
    (powMonoidHom n : S.unit K →* S.unit K).ker = (rootsOfUnity n K).subgroupOf (S.unit K) := by
  ext u
  simp [Subgroup.mem_subgroupOf, mem_rootsOfUnity, Subtype.ext_iff]

 
theorem natCard_ker_powMonoidHom_unit (n : ℕ) [NeZero n] :
    Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker = Nat.card (rootsOfUnity n K) := by
  rw [ker_powMonoidHom_unit]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (rootsOfUnity_le_unit S K n)).toEquiv

end Set
