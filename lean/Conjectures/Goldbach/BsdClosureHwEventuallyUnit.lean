import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwEventuallyUnit : (
by classical exact ∀ (n : ℤ), n ≠ 0 → ∀ᶠ p : Nat.Primes in Filter.cofinite, (letI : Fact p.val.Prime := ⟨p.property⟩; IsUnit (n : PadicInt p.val))) := by
  intro n hn
  rw [Filter.eventually_cofinite]
  have hfin : {p : Nat.Primes | ¬ (letI : Fact p.val.Prime := ⟨p.property⟩; IsUnit (n : PadicInt p.val))}.Finite := by
    have hpre : (((↑) : Nat.Primes → ℕ) ⁻¹' Set.Iic (n.natAbs : ℕ)).Finite :=
      (Set.finite_Iic (n.natAbs : ℕ)).preimage (fun p _ q _ h => Subtype.ext h)
    refine hpre.subset ?_
    intro p hp
    show (p.val : ℕ) ≤ n.natAbs
    by_contra hgt
    haveI : Fact p.val.Prime := ⟨p.property⟩
    have hp_not_dvd : ¬ (p.val : ℤ) ∣ n := by
      intro hdvd
      have hd : p.val ∣ n.natAbs := by
        have h1 := (Int.natAbs_dvd_natAbs).mpr hdvd
        simpa using h1
      have hle : p.val ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
      omega
    have hnorm_lt : ¬ ‖(n : PadicInt p.val)‖ < 1 := by
      rwa [PadicInt.norm_intCast_lt_one_iff]
    have hnorm : ‖(n : PadicInt p.val)‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt hnorm_lt)
    have hunit : IsUnit (n : PadicInt p.val) := PadicInt.isUnit_iff.mpr hnorm
    exact hp hunit
  exact hfin
