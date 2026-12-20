import Mathlib

/-!
Integer changes of basis for the finite set of local directions in Erdős 451.
-/

noncomputable section

namespace Erdos451

open Matrix

abbrev Change (ι : Type) [Fintype ι] [DecidableEq ι] := (Matrix ι ι ℤ)ˣ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def shear {i j : ι} (h : i ≠ j) (c : ℤ) : Change ι :=
  ⟨transvection i j c, transvection i j (-c),
    by rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]⟩

private lemma shear_eval {i j : ι} (h : i ≠ j) (c : ℤ) (x : ι → ℤ) (k : ι) :
    ((shear h c).val *ᵥ x) k = x k + if k = i then c * x j else 0 := by
  simp [shear, transvection, add_mulVec, single_mulVec, Function.update_apply]

private lemma decrease {i j : ι} (h : i ≠ j) (x : ι → ℤ)
    (hj : x j ≠ 0) (hle : (x j).natAbs ≤ (x i).natAbs) :
    ∃ M : Change ι, (∑ k, ((M.val *ᵥ x) k).natAbs) < ∑ k, (x k).natAbs := by
  refine ⟨shear h (-(x i / x j)), ?_⟩
  have hi : ((shear h (-(x i / x j))).val *ᵥ x) i = x i % x j := by
    rw [shear_eval, ite_eq_left rfl, Int.emod_def]
    ring
  have hlt : (((shear h (-(x i / x j))).val *ᵥ x) i).natAbs < (x i).natAbs := by
    rw [hi]
    have ha := Int.emod_nonneg (x i) hj
    have hb := Int.emod_lt_abs (x i) hj
    apply lt_of_lt_of_le _ hle
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg ha]
    exact hb
  refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, hlt⟩
  intro k _
  by_cases hk : k = i
  · subst k; exact hlt.le
  · simp [shear_eval, hk]

theorem basis_exists [Nonempty ι] (y : ι → ℤ) :
    ∃ (M : Change ι) (j : ι), ∀ i, i ≠ j → (M.val *ᵥ y) i = 0 := by
  classical
  let cost (M : Change ι) := ∑ k, ((M.val *ᵥ y) k).natAbs
  have he : ∃ n : ℕ, ∃ M : Change ι, cost M = n := ⟨_, 1, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec he
  let x := M.val *ᵥ y
  have hmin (N : Change ι) : ¬ (∑ k, ((N.val *ᵥ x) k).natAbs) < ∑ k, (x k).natAbs := by
    have hn := Nat.find_min' he (m := cost (N * M)) ⟨_, rfl⟩
    rw [← hM] at hn
    unfold x
    simp only [mulVec_mulVec]
    exact not_lt.mpr hn
  by_cases hn : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := hn
    refine ⟨M, j, fun i hij => ?_⟩
    change x i = 0
    by_contra hi
    rcases le_total (x j).natAbs (x i).natAbs with h | h
    · obtain ⟨N, hN⟩ := decrease hij x hj h
      exact hmin N hN
    · obtain ⟨N, hN⟩ := decrease hij.symm x hi h
      exact hmin N hN
  · push Not at hn
    exact ⟨M, Classical.arbitrary ι, fun i _ => hn i⟩

lemma basis_dvd (M : Change ι) (z y : ι → ℤ) (p : ℕ) (c : ℤ)
    (hz : ∀ i, (p : ℤ) ∣ z i - c * y i) {i : ι} (hi : (M.val *ᵥ y) i = 0) :
    (p : ℤ) ∣ (M.val *ᵥ z) i := by
  have hh : (p : ℤ) ∣ (M.val *ᵥ (z - c • y)) i := by
    unfold mulVec dotProduct
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hz k) _
  rwa [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, hi, smul_zero, sub_zero] at hh

variable {β : Type}

def values (M : β → Change ι) (z : ι → ℤ) (j : β × ι) : ℤ :=
  ((M j.1).val *ᵥ z) j.2

def point (M : β → Change ι) (z : ι → ℤ) (j : β × ι) : ℚ := values M z j

lemma point_base (M : β → Change ι) {b : β} (hb : M b = 1) (z : ι → ℤ) :
    point M z ∘ Prod.mk b = fun i => (z i : ℚ) := by
  funext i
  simp [point, values, hb]

lemma matching (M : β → Change ι) {b : β} (hb : M b = 1) (z : ι → ℤ) (a : β) :
    (((M a)⁻¹).val.map (Int.castRingHom ℚ)) *ᵥ (point M z ∘ Prod.mk a) =
      point M z ∘ Prod.mk b := by
  rw [point_base M hb]
  funext i
  change ((((M a)⁻¹).val.map (Int.castRingHom ℚ)) *ᵥ
    ((Int.castRingHom ℚ) ∘ ((M a).val *ᵥ z))) i = _
  rw [← RingHom.map_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]
  rfl

end Erdos451
