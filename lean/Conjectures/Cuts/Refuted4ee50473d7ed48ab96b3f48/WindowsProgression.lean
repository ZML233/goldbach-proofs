import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.WindowsMass

namespace Drift.Windows

open Finset
open scoped Classical

noncomputable section

def mass (y H q a : ℕ) : ℝ :=
  ∑ p ∈ (Ioc y (y+H)).filter (fun p => p ≡ a [MOD q]), ArithmeticFunction.vonMangoldt p

def primeMass (y H q a : ℕ) : ℝ :=
  ∑ p ∈ (Ioc y (y+H)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), Real.log p

/-- The twist on the reversed index is chosen to select the residue of the prime. -/
theorem mass_eq (y H q j a : ℕ) (h : (y:ZMod q) + (H+1) - j = a) :
    revMass y H q j = mass y H q a := by
  have step (t p : ℕ) (hs : p+t = y+(H+1)) :
      ((t : ZMod q) = j) ↔ p ≡ a [MOD q] := by
    have he : (p:ZMod q) + t = (a:ZMod q) + j := by
      rw [← sub_eq_iff_eq_add, ← Nat.cast_add, hs, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact h
    rw [← ZMod.natCast_eq_natCast_iff]
    constructor
    · intro ht
      rw [ht] at he
      exact add_right_cancel he
    · intro hp
      rw [hp] at he
      exact add_left_cancel he
  unfold revMass mass
  refine sum_bij (fun t _ => y + (H+1) - t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    have := mem_Icc.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), (step _ _ (by omega)).mp he⟩
  · intro a ha b hb h
    have := mem_Icc.mp (mem_filter.mp ha).1
    have := mem_Icc.mp (mem_filter.mp hb).1
    omega
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    have := mem_Ioc.mp hp
    refine ⟨y+(H+1)-p, mem_filter.mpr ⟨mem_Icc.mpr (by omega), (step _ _ (by omega)).mpr he⟩, ?_⟩
    omega
  · intro t ht
    apply congrArg ArithmeticFunction.vonMangoldt
    omega

theorem mass_extra (y H q a : ℕ) :
    |mass y H q a - primeMass y H q a| ≤ excess y H := by
  let I := (Ioc y (y+H)).filter (fun p => p ≡ a [MOD q])
  have heq : mass y H q a = primeMass y H q a + ∑ p ∈ I, extra p := by
    simp only [mass, primeMass, I, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hc : p ≡ a [MOD q]
    · by_cases hp : p.Prime
      · simp [hc, hp, ArithmeticFunction.vonMangoldt_apply_prime, extra]
      · simp [hc, hp, extra]
    · simp [hc]
  rw [heq, add_sub_cancel_left, abs_of_nonneg (sum_nonneg fun p _ => extra_nn p)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => extra_nn p)

def error (y H q j : ℕ) : ℝ := revMass y H q j - (H:ℝ) / q.totient

theorem ap_of_bounds {y H Q E : ℕ} (hp : excess y H ≤ (E:ℝ)/2)
    (hu : ∀ q : ℕ, 0 < q → q ≤ Q → ∀ j < q, IsUnit ((y:ZMod q) + (H+1) - j) →
      |error y H q j| ≤ (E:ℝ)/2) : AP y H Q E := by
  intro q hq hqQ a ha
  let _ : NeZero q := ⟨hq.ne'⟩
  let z := (y:ZMod q) + (H+1) - a
  have he : (y:ZMod q) + (H+1) - z.val = a := by
    rw [ZMod.natCast_zmod_val, show z = (y:ZMod q) + (H+1) - a from rfl, sub_sub_cancel]
  have hU := hu q hq hqQ z.val z.val_lt (he.symm ▸ (ZMod.isUnit_iff_coprime a q).mpr ha)
  unfold error at hU
  rw [mass_eq _ _ _ _ _ he] at hU
  change |primeMass y H q a - (H:ℝ) / q.totient| ≤ (E:ℝ)
  have hM := (mass_extra y H q a).trans hp
  rw [abs_le] at hU hM ⊢
  constructor <;> linarith only [hU, hM]

end
end Drift.Windows
