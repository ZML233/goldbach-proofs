import Mathlib

open Finset

theorem Conjectures.Goldbach.FerrNextCosetSupport : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ∀ H : Subgroup (ZMod N)ˣ,
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
    ((∀ χ ∈ X, S χ ≠ 0 → χ ∈ A) ↔ (∀ h ∈ H, ∀ u : (ZMod N)ˣ, u ∈ P ↔ h*u ∈ P))) := by
  classical
  intro N hN h4 hEven
  dsimp only
  intro H
  set P : Finset (ZMod N)ˣ := (Finset.univ.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)) with hP
  set X : Finset (DirichletCharacter ℂ N) := Finset.univ with hX
  set S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N) with hS
  set A : Finset (DirichletCharacter ℂ N) := X.filter (fun χ => ∀ h ∈ H, χ (h : ZMod N) = 1) with hA
  have hstar : ∀ (χ : DirichletCharacter ℂ N) (v : (ZMod N)ˣ),
      star (χ (v : ZMod N)) = χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    intro χ v
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]
  have hfourier : ∀ u : (ZMod N)ˣ,
      (∑ χ : DirichletCharacter ℂ N, star (χ (u : ZMod N)) * S χ)
        = (N.totient : ℂ) * (if u ∈ P then (1 : ℂ) else 0) := by
    intro u
    have hsum1 : (∑ χ : DirichletCharacter ℂ N, star (χ (u : ZMod N)) * S χ)
        = ∑ χ : DirichletCharacter ℂ N, ∑ a ∈ P,
            star (χ (u : ZMod N)) * χ (a : ZMod N) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [hS, Finset.mul_sum]
    have hsum2 : (∑ χ : DirichletCharacter ℂ N, ∑ a ∈ P,
            star (χ (u : ZMod N)) * χ (a : ZMod N))
        = ∑ a ∈ P, ∑ χ : DirichletCharacter ℂ N,
            star (χ (u : ZMod N)) * χ (a : ZMod N) := by
      rw [Finset.sum_comm]
    have hsum3 : (∑ a ∈ P, ∑ χ : DirichletCharacter ℂ N,
            star (χ (u : ZMod N)) * χ (a : ZMod N))
        = ∑ a ∈ P, ∑ χ : DirichletCharacter ℂ N,
            χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (a : ZMod N) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro χ _
      rw [hstar χ u]
    have hsum4 : (∑ a ∈ P, ∑ χ : DirichletCharacter ℂ N,
            χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (a : ZMod N))
        = ∑ a ∈ P, if u = a then (N.totient : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← ZMod.inv_coe_unit u]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := N)
        (a := ((u : ZMod N))) u.isUnit (a : ZMod N)]
      simp only [Units.ext_iff]
    have hsum5 : (∑ a ∈ P, if u = a then (N.totient : ℂ) else 0)
        = (N.totient : ℂ) * (if u ∈ P then (1 : ℂ) else 0) := by
      by_cases hu : u ∈ P
      · rw [if_pos hu]
        rw [Finset.sum_eq_single u]
        · simp
        · intro b hb hbu
          rw [if_neg]
          intro h
          exact hbu h.symm
        · intro hnot
          exact absurd hu hnot
      · rw [if_neg hu, mul_zero]
        apply Finset.sum_eq_zero
        intro a ha
        rw [if_neg]
        intro h
        exact hu (h ▸ ha)
    rw [hsum1, hsum2, hsum3, hsum4, hsum5]
  have hphi_ne : (N.totient : ℂ) ≠ 0 := by
    have hpos : 0 < N.totient := Nat.totient_pos.mpr (by omega)
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
  constructor
  · intro hsupp h hH u
    have hχA : ∀ χ : DirichletCharacter ℂ N, S χ ≠ 0 → χ ∈ A := by
      intro χ hχ
      exact hsupp χ (by rw [hX]; exact Finset.mem_univ χ) hχ
    have hterm_eq : ∀ χ : DirichletCharacter ℂ N, χ ∈ A →
        star (χ ((h*u : (ZMod N)ˣ) : ZMod N)) * S χ
          = star (χ (u : ZMod N)) * S χ := by
      intro χ hχA
      rw [hA] at hχA
      have hχh : χ (h : ZMod N) = 1 := (Finset.mem_filter.mp hχA).2 h hH
      have hmul : χ ((h*u : (ZMod N)ˣ) : ZMod N)
          = χ (h : ZMod N) * χ (u : ZMod N) := by
        rw [show ((h*u : (ZMod N)ˣ) : ZMod N) = (h : ZMod N) * (u : ZMod N) by simp,
          map_mul]
      rw [hmul, hχh, one_mul]
    have hsum_h : (∑ χ : DirichletCharacter ℂ N,
          star (χ ((h*u : (ZMod N)ˣ) : ZMod N)) * S χ)
        = ∑ χ : DirichletCharacter ℂ N, star (χ (u : ZMod N)) * S χ := by
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hS : S χ = 0
      · rw [hS, mul_zero, mul_zero]
      · exact hterm_eq χ (hχA χ hS)
    have hmul_eq : (N.totient : ℂ) * (if (h*u) ∈ P then (1 : ℂ) else 0)
        = (N.totient : ℂ) * (if u ∈ P then (1 : ℂ) else 0) := by
      rw [← hfourier (h*u), hsum_h, hfourier u]
    have hf_eq : (if (h*u) ∈ P then (1 : ℂ) else 0)
        = (if u ∈ P then (1 : ℂ) else 0) := mul_left_cancel₀ hphi_ne hmul_eq
    have hiff : (h*u ∈ P) ↔ (u ∈ P) := by
      by_cases h1 : (h*u) ∈ P
      · by_cases h2 : u ∈ P
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exfalso
          rw [if_pos h1, if_neg h2] at hf_eq
          norm_num at hf_eq
      · by_cases h2 : u ∈ P
        · exfalso
          rw [if_neg h1, if_pos h2] at hf_eq
          norm_num at hf_eq
        · exact ⟨fun hh => absurd hh h1, fun hh => absurd hh h2⟩
    exact hiff.symm
  · intro hinv χ hχX hSne
    rw [hA]
    refine Finset.mem_filter.mpr ⟨hχX, ?_⟩
    intro h hH
    by_contra hne
    have hsum_eq : (∑ a ∈ P, χ ((h * a : (ZMod N)ˣ) : ZMod N)) = S χ := by
      rw [hS]
      refine Finset.sum_nbij (s := P) (t := P) (fun a => h * a) ?_ ?_ ?_ ?_
      · intro a ha
        exact (hinv h hH a).mp ha
      · intro a1 _ a2 _ heq
        exact mul_left_cancel heq
      · intro b hb
        refine ⟨h⁻¹ * b, ?_, by simp⟩
        exact (hinv h hH (h⁻¹ * b)).mpr (by simpa using hb)
      · intro a _
        rfl
    have hmul_terms : ∀ a : (ZMod N)ˣ,
        χ ((h * a : (ZMod N)ˣ) : ZMod N) = χ (h : ZMod N) * χ (a : ZMod N) := by
      intro a
      rw [show ((h * a : (ZMod N)ˣ) : ZMod N) = (h : ZMod N) * (a : ZMod N) by simp,
        map_mul]
    have hS_eq : S χ = χ (h : ZMod N) * S χ := by
      calc S χ = ∑ a ∈ P, χ ((h * a : (ZMod N)ˣ) : ZMod N) := hsum_eq.symm
        _ = ∑ a ∈ P, χ (h : ZMod N) * χ (a : ZMod N) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hmul_terms a
        _ = χ (h : ZMod N) * S χ := by
            rw [hS, Finset.mul_sum]
    have hzero : (χ (h : ZMod N) - 1) * S χ = 0 := by
      rw [sub_mul, one_mul, ← hS_eq, sub_self]
    have hsub : χ (h : ZMod N) - 1 = 0 := (mul_eq_zero.mp hzero).resolve_right hSne
    exact hne (sub_eq_zero.mp hsub)
