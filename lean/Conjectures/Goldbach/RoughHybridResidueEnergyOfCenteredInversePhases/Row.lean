import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Defs

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

private theorem piece (q t : ℕ) (ht : 0 < t) (s j : ℕ → ℕ)
    (hin : Set.InjOn j ↑(Ico 1 q))
    (hb : ∀ h ∈ Ico 1 q, j h ∈ Icc 1 q ∧ j h * t ≤ t + s h) :
    (∑ h ∈ Ico 1 q, ((t:ℝ) + s h)⁻¹) ≤ (1 + Real.log q) / t := by
  have sub : (Ico 1 q).image j ⊆ Icc 1 q := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hi
    exact (hb h hh).1
  calc
    _ ≤ ∑ h ∈ Ico 1 q, (j h : ℝ)⁻¹ / t := by
      refine sum_le_sum fun h hh => ?_
      have hp : 0 < j h := (mem_Icc.mp (hb h hh).1).1
      have hl : (j h : ℝ) * t ≤ (t:ℝ) + s h := by exact_mod_cast (hb h hh).2
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) hl
    _ = (∑ i ∈ (Ico 1 q).image j, (i : ℝ)⁻¹) / t := by
      rw [sum_image hin, sum_div]
    _ ≤ (∑ i ∈ Icc 1 q, (i : ℝ)⁻¹) / t := by
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by positivity) (by positivity)
    _ ≤ _ := by
      have h := harmonic_le_one_add_log q
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      simp only [Rat.cast_inv, Rat.cast_natCast] at h
      exact div_le_div_of_nonneg_right h (by positivity)

theorem row (q t a : ℕ) (hq : 2 ≤ q) (ht : 0 < t) (ha : a < t) :
    (∑ h ∈ Ico 1 q, W q t a h) ≤ 2 * (1+Real.log q) / t := by
  have ht' : 0 < t := (Nat.zero_le a).trans_lt ha
  let r := fun h => n q t a h / t
  have eq (h) : r h = HMod.hMod (a*q/t + h) q := by
    unfold r n
    rw [Nat.mul_comm q t, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ ht]
  have lt (h) : r h < q := by
    rw [eq]
    exact Nat.mod_lt _ (by omega)
  have inj : Set.InjOn r ↑(Ico 1 q) := by
    intro h hh k hk he
    rw [eq, eq] at he
    have he' : a*q/t + h ≡ a*q/t + k [MOD q] := he
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he').eq_of_lt_of_lt
      (mem_Ico.mp hh).2 (mem_Ico.mp hk).2
  have h₁ := piece q t ht' (n q t a) (fun h => r h + 1)
    (fun _ hi _ hj he => inj hi hj (Nat.add_right_cancel he)) (by
      intro h _
      refine ⟨mem_Icc.mpr ⟨Nat.succ_pos _, lt h⟩, ?_⟩
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
      exact Nat.add_le_add_left (Nat.mul_div_le _ _) _)
  have h₂ := piece q t ht (fun h => q*t - n q t a h) (fun h => q - r h)
    (by
      intro i hi j hj he
      apply inj hi hj
      change q - r i = q - r j at he
      have := lt i
      have := lt j
      omega) (by
      intro h _
      refine ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt (lt h), Nat.sub_le _ _⟩, ?_⟩
      have hlt : n q t a h < t * (r h + 1) := Nat.lt_mul_div_succ _ ht
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at hlt
      rw [Nat.sub_mul]
      omega)
  simp only [W, K, sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Hybrid
