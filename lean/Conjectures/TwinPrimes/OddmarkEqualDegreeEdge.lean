import Conjectures.TwinPrimes.OddmarkMarkSize
import Conjectures.TwinPrimes.OddmarkUnitFibers

theorem Conjectures.TwinPrimes.OddmarkEqualDegreeEdge : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
      ∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m = N → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then gamma N d (mkM N Y) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then gamma N d (mkM N Y) else 0
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) := by
  classical
  intro F _ _ ho q mkV mkM mu gamma N m d g a hm he hd hg _ hdeg _
  subst N
  intro phi atRes totCop C1 C2
  have bound (P : (Fin m → F) → Prop) [DecidablePred P] :
      |∑ Y : Fin m → F, if P Y then gamma m d (mkM m Y) else 0| ≤
        ((Finset.univ.filter P).card : ℝ) * m.choose d := by
    rw [← Finset.sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (m.choose d : ℝ)) ?_).trans ?_
    · intro Y _
      exact Conjectures.TwinPrimes.OddmarkMarkSize F ho m d (mkM m Y) hd.le
        (OddMonic9.spec Y).1 (OddMonic9.spec Y).2
    rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hp, hc, hr⟩ :=
    Conjectures.TwinPrimes.OddmarkUnitFibers F ho m m g (by omega) le_rfl hg hdeg
  have hphi : 0 < phi := hp
  have ha : |atRes| ≤ (m.choose d : ℝ) := by
    have hv : ((Finset.univ : Finset (Fin m → F)).filter
        (fun Y => g ∣ mkM m Y - a)).card = Fintype.card F ^ (m-m) := hr a
    have hb := bound (fun Y => g ∣ mkM m Y - a)
    rw [hv, Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at hb
    exact hb
  have hb : |totCop / phi| ≤ (m.choose d : ℝ) := by
    have hv : (((Finset.univ : Finset (Fin m → F)).filter
        (fun Y => IsCoprime (mkM m Y) g)).card : ℝ) = phi * q^(m-m) := hc
    have ht := bound (fun Y => IsCoprime (mkM m Y) g)
    rw [hv, Nat.sub_self, pow_zero, mul_one, mul_comm] at ht
    rw [abs_div, abs_of_pos hphi]
    exact (div_le_iff₀ hphi).mpr ht
  have h1 : (m.choose d : ℝ) - 1 ≤ C1 := by
    unfold C1
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    · rw [show m - d + d + m - 2 = 2*m - 2 by omega, Nat.choose_self,
        Nat.sub_self, pow_zero, one_mul, Nat.cast_one, mul_one, Nat.choose_self]
      split <;> push_cast <;> linarith
    · intro j hj hne
      have hjd := Finset.mem_range.mp hj
      rw [Nat.choose_eq_zero_of_lt (show m-d+j+m-2 < 2*m-2 by omega), Nat.cast_zero, mul_zero]
  have h2 : 1 ≤ C2 := by
    unfold C2
    exact_mod_cast (show 1 ≤ (m-1).choose d * (m+m-2).choose (2*m-3) from
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  have hq : 1 ≤ Real.sqrt q := by
    apply Real.one_le_sqrt.mpr
    unfold q
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have h3 : 1 ≤ C2 * Real.sqrt q := one_le_mul_of_one_le_of_one_le h2 hq
  rw [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
  exact (abs_sub _ _).trans (by linarith)
