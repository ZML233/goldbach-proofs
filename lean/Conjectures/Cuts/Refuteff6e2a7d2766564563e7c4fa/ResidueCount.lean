import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeFourier

/-!
Counting a single congruence class in an integer interval and reducing
an affine congruence with prime modulus to this form.
-/

namespace GN06.ResidueMask

open Finset

variable {q N p M : ℕ}

/-- The quotient by q determines the integer once its residue is fixed. -/
theorem quotient_bound (q N : ℕ) (r : ℤ) :
    ((Icc (0 : ℤ) ((N : ℤ)-1)).filter fun x => (q : ℤ) ∣ x-r).card ≤ N/q+1 := by
  rw [← card_range (N/q+1)]
  refine card_le_card_of_injOn (fun x : ℤ => x.toNat / q) ?_ ?_
  · intro x hx
    have h := mem_Icc.mp (mem_filter.mp hx).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.toNat ≤ N)))
  · intro x hx y hy he
    obtain ⟨hx,hxr⟩ := mem_filter.mp hx
    obtain ⟨hy,hyr⟩ := mem_filter.mp hy
    have h₁ := (mem_Icc.mp hx).1
    have h₂ := (mem_Icc.mp hy).1
    have hmod : x.toNat ≡ y.toNat [MOD q] := by
      rw [Nat.modEq_iff_dvd, Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂,
        show y - x = y - r - (x - r) by omega]
      exact Int.dvd_sub hyr hxr
    change x.toNat % q = y.toNat % q at hmod
    change x.toNat / q = y.toNat / q at he
    have h := Nat.mod_add_div x.toNat q
    rw [he, hmod, Nat.mod_add_div] at h
    omega

theorem size (hq : 0 < q) (hqN : q ≤ N) (r : ℤ) :
    ((Icc (0 : ℤ) ((N : ℤ)-1)).filter fun x => (q : ℤ) ∣ x-r).card * q ≤ 2*N := by
  apply (Nat.mul_le_mul_right q (quotient_bound q N r)).trans
  rw [Nat.succ_mul]
  have := (Nat.le_div_iff_mul_le hq).mp (le_refl (N/q))
  omega

/-- The representative of the affine congruence is canonical in [0,p). -/
theorem cover_iff (hp : p.Prime) (hm : ¬ p ∣ M) (u : ℤ) :
    ∃ r : ℕ, r < p ∧ ∀ x : ℤ, (p : ℤ) ∣ u + (M : ℤ)*x ↔ (p : ℤ) ∣ x-r := by
  let _ : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := -(u : ZMod p) / (M : ZMod p)
  have hn : (M : ZMod p) ≠ 0 := fun h => hm ((ZMod.natCast_eq_zero_iff M p).mp h)
  refine ⟨z.val,z.val_lt,?_⟩
  intro x
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero]
  unfold z
  rw [eq_div_iff hn, mul_comm (x : ZMod p)]
  exact ⟨eq_neg_of_add_eq_zero_right, fun h => by rw [h, add_neg_cancel]⟩

theorem cover (hp : p.Prime) (hm : ¬ p ∣ M) (u : ℤ) :
    ∃ r : ℕ, r < p ∧ ∀ x : ℤ, (p : ℤ) ∣ u + (M : ℤ)*x → (p : ℤ) ∣ x-r := by
  obtain ⟨r,hr,h⟩ := cover_iff hp hm u
  exact ⟨r,hr,fun x => (h x).mp⟩

theorem affine_size (hp : p.Prime) (hm : ¬ p ∣ M) (hN : p ≤ N) (u : ℤ) :
    ((Icc (0 : ℤ) ((N : ℤ)-1)).filter fun x => (p : ℤ) ∣ u + (M : ℤ)*x).card * p ≤ 2*N := by
  obtain ⟨r,_,hr⟩ := cover hp hm u
  apply Nat.le_trans _ (size hp.pos hN (r : ℤ))
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hr x (mem_filter.mp hx).2⟩


end GN06.ResidueMask
