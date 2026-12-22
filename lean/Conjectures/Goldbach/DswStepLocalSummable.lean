import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DswLocal
open Polynomial
open scoped Classical
noncomputable section

theorem bound (K : Type) [Field K] [Fintype K] :
    let q := Fintype.card K
    let I := {P : Polynomial K // P.Monic ∧ Irreducible P}
    Summable (fun P : I => 4 / ((q : ℝ)^P.val.natDegree)^2) := by
  intro q I
  let enc : I → (Σ n : ℕ, Fin (n+1) → K) := fun P =>
    ⟨P.val.natDegree, fun i => P.val.coeff i⟩
  have hi : Function.Injective enc := by
    intro P Q hpq
    have he : P.val.natDegree = Q.val.natDegree := congrArg Sigma.fst hpq
    apply Subtype.ext
    ext i
    by_cases h : i ≤ P.val.natDegree
    · let read : (Σ n : ℕ, Fin (n+1) → K) → K :=
        fun a => if ha : i < a.1 + 1 then a.2 ⟨i,ha⟩ else 0
      have h' : i ≤ Q.val.natDegree := he ▸ h
      simpa only [read, enc, dite_eq_left (Nat.lt_succ_of_le h), dite_eq_left (Nat.lt_succ_of_le h')]
        using congrArg read hpq
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h),
        coeff_eq_zero_of_natDegree_lt (he ▸ lt_of_not_ge h : Q.val.natDegree < i)]
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hq0 : 0 < (q : ℝ) := by linarith
  have hs : Summable (fun a : (Σ n : ℕ, Fin (n+1) → K) => 4 / ((q : ℝ)^a.1)^2) := by
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).2
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    apply ((summable_geometric_of_lt_one (by positivity : 0 ≤ (q:ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hq)).mul_left (4*(q:ℝ))).congr
    intro n
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, inv_pow]
    rw [pow_succ _ n]
    change 4*(q:ℝ)*((q:ℝ)^n)⁻¹ = ((q:ℝ)^n * q) * (4 / ((q:ℝ)^n)^2)
    field_simp <;> ring
  have hg := hs.comp_injective hi
  simpa only [Function.comp_def, enc] using hg

end
end DswLocal

theorem Conjectures.Goldbach.DswStepLocalSummable : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let I := {P : Polynomial K // P.Monic ∧ Irreducible P}
    let f := fun (h : Polynomial K) (P : I) =>
      let x : ℝ := (q : ℝ)^P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    ∀ h : Polynomial K, h ≠ 0 →
      Summable (fun P : I => |f h P - 1|) ∧ Multipliable (f h)) := by
  classical
  intro K _ _ q I f h hh
  have hq : 2 ≤ (q : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hs : Summable (fun P : I => f h P - 1) := by
    apply Summable.of_norm_bounded_eventually (DswLocal.bound K)
    have hev : ∀ᶠ P : I in Filter.cofinite, ¬ P.val ∣ h := by
      apply Filter.eventually_cofinite.mpr
      refine (Set.Finite.preimage (f := (Subtype.val : I → Polynomial K))
        Subtype.val_injective.injOn
        (UniqueFactorizationMonoid.normalizedFactors h).toFinset.finite_toSet).subset ?_
      intro P hp
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh).mpr
        ⟨P.property.2, P.property.1, not_not.mp hp⟩)
    filter_upwards [hev] with P hp
    let x := (q:ℝ)^P.val.natDegree
    have hx : 2 ≤ x := hq.trans (le_self_pow₀ (by linarith) P.property.2.natDegree_pos.ne')
    change ‖(if P.val ∣ h then (1-1/x)⁻¹ else 1-1/(x-1)^2) - 1‖ ≤ 4/x^2
    rw [ite_eq_right hp, sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1/(x-1)^2)]
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith))
      (sq_pos_of_pos (by linarith))]
    nlinarith [sq_nonneg (x-2)]
  refine ⟨summable_abs_iff.mpr hs, ?_⟩
  simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, add_sub_assoc, add_comm] using Real.multipliable_one_add_of_summable hs
