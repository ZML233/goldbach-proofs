import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown

/-
SPDX-License-Identifier: Apache-2.0
Formalize the negative-index binomial expansion for A380681–A380686.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#1-the-key-identity
-/

namespace A380681.SubstitutedCancellation.NegativeBinomial

open PowerSeries

/-- The negative-binomial expansion after substituting `X ^ m * Y`. -/
theorem coeff_inverse_pow : (∀ {R : Type*} [CommRing R] (Y : PowerSeries R) (m d k : ℕ),
    0 < m → ∀ u : (PowerSeries R)ˣ,
    (u : PowerSeries R) = 1 - PowerSeries.X ^ m * Y →
    PowerSeries.coeff k (↑((u⁻¹) ^ (d + 1)) : PowerSeries R) =
      (Finset.range (k + 1)).sum (fun j ↦
        ((d + j).choose d : R) *
          if m * j ≤ k then PowerSeries.coeff (k - m * j) (Y ^ j) else 0)) := by
  intro R _ Y m d k hm u hu
  classical
  have hSubst : HasSubst (X ^ m * Y) :=
    HasSubst.of_constantCoeff_zero' (by simp [hm.ne'])
  let s : PowerSeries R →ₐ[R] PowerSeries R := substAlgHom hSubst
  let w := Units.map s.toMonoidHom (invOneSubPow R (d + 1))
  have hinv : w⁻¹ = u ^ (d + 1) := by
    apply Units.ext
    change s (invOneSubPow R (d + 1)).inv = (↑(u ^ (d + 1)) : PowerSeries R)
    rw [invOneSubPow_inv_eq_one_sub_pow, map_pow, map_sub, map_one,
      show s X = X ^ m * Y from substAlgHom_X hSubst, Units.val_pow_eq_pow_val, hu]
  have hw : w = u⁻¹ ^ (d + 1) := by
    rw [inv_pow, ← hinv, inv_inv]
  rw [← hw]
  have hwVal : (w : PowerSeries R) =
      (mk fun j ↦ ((d + j).choose d : R)).subst (X ^ m * Y) := by
    change s (invOneSubPow R (d + 1)).val = _
    rw [invOneSubPow_val_succ_eq_mk_add_choose]
    exact congrFun (coe_substAlgHom hSubst) _
  rw [hwVal]
  rw [coeff_subst' hSubst]
  simp_rw [coeff_mk, smul_eq_mul, mul_pow, ← pow_mul, coeff_X_pow_mul']
  refine finsum_eq_sum_of_support_subset _ ?_
  intro j hj
  change j ∈ Finset.range (k + 1)
  rw [Finset.mem_range]
  by_contra hjk
  have hmul : j ≤ m * j := Nat.le_mul_of_pos_left j hm
  exact hj (by simp [if_neg (show ¬m * j ≤ k by omega)])

end A380681.SubstitutedCancellation.NegativeBinomial
