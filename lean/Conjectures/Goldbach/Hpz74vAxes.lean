import Mathlib

theorem Conjectures.Goldbach.Hpz74vAxes : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
      ∀ b : ZMod p → ZMod p,
        (∀ a, a ≠ 0 → b a ≠ 0) →
        Set.InjOn b {a | a ≠ 0} →
        ∃ a c : ZMod p, a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧ b a * c = b c * a) := by
  classical
  intro p hpinst hpodd b hb0 hbinj
  by_contra h
  have hcross : ∀ a c : ZMod p, a ≠ 0 → c ≠ 0 → a ≠ c → b a * c ≠ b c * a := by
    intro a c ha hc hac heq
    exact h ⟨a, c, ha, hc, hac, heq⟩
  let β : (ZMod p)ˣ → (ZMod p)ˣ := fun u => Units.mk0 (b (u : ZMod p)) (hb0 (u : ZMod p) u.ne_zero)
  have hβco : ∀ u : (ZMod p)ˣ, ((β u : ZMod p)) = b (u : ZMod p) := by
    intro u
    rfl
  have hβinj : Function.Injective β := by
    intro u v huv
    have h1 : (β u : ZMod p) = (β v : ZMod p) := congrArg Units.val huv
    rw [hβco u, hβco v] at h1
    exact Units.ext (hbinj u.ne_zero v.ne_zero h1)
  have hβbij : Function.Bijective β := (Finite.injective_iff_bijective).mp hβinj
  have hβprod : ∏ u : (ZMod p)ˣ, β u = ∏ u : (ZMod p)ˣ, u :=
    Fintype.prod_bijective β hβbij (fun u => β u) (fun u => u) (fun u => rfl)
  let σ : (ZMod p)ˣ → (ZMod p)ˣ := fun u => β u * u⁻¹
  have hσinj : Function.Injective σ := by
    intro u v huv
    by_contra hne
    have hvalne : (u : ZMod p) ≠ (v : ZMod p) := by
      intro hval
      exact hne (Units.ext hval)
    have hmul : β u * v = β v * u := mul_inv_eq_mul_inv_iff_mul_eq_mul.mp huv
    have hvalmul : ((β u * v : (ZMod p)ˣ) : ZMod p) = ((β v * u : (ZMod p)ˣ) : ZMod p) :=
      congrArg Units.val hmul
    simp only [Units.val_mul, hβco u, hβco v] at hvalmul
    exact hcross (u : ZMod p) (v : ZMod p) u.ne_zero v.ne_zero hvalne hvalmul
  have hσbij : Function.Bijective σ := (Finite.injective_iff_bijective).mp hσinj
  have hσprod : ∏ u : (ZMod p)ˣ, σ u = ∏ u : (ZMod p)ˣ, u :=
    Fintype.prod_bijective σ hσbij (fun u => σ u) (fun u => u) (fun u => rfl)
  have hdecomp : ∏ u : (ZMod p)ˣ, σ u = (∏ u : (ZMod p)ˣ, β u) * (∏ u : (ZMod p)ˣ, u)⁻¹ := by
    change (∏ u : (ZMod p)ˣ, β u * u⁻¹) = _
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hneg : ∏ u : (ZMod p)ˣ, u = (-1 : (ZMod p)ˣ) := FiniteField.prod_univ_units_id_eq_neg_one
  have hbad : (-1 : (ZMod p)ˣ) = 1 := by
    calc (-1 : (ZMod p)ˣ) = ∏ u : (ZMod p)ˣ, u := hneg.symm
      _ = ∏ u : (ZMod p)ˣ, σ u := hσprod.symm
      _ = (∏ u : (ZMod p)ˣ, β u) * (∏ u : (ZMod p)ˣ, u)⁻¹ := hdecomp
      _ = (-1 : (ZMod p)ˣ) * (-1 : (ZMod p)ˣ)⁻¹ := by rw [hβprod, hneg]
      _ = 1 := by simp
  have hbad' : (-1 : ZMod p) = 1 := by
    have h1 := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hbad
    simpa only [Units.val_neg, Units.val_one] using h1
  have htwo : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 + 1 := by norm_num
      _ = (-1 : ZMod p) + 1 := by rw [hbad']
      _ = 0 := by simp
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
  have hp2 : p = 2 := by
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  obtain ⟨k, hk⟩ := hpodd
  omega
