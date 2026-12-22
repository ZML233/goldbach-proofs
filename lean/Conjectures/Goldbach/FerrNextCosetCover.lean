import Mathlib

namespace Conjectures.Goldbach.FerrNextCosetCoverAux

private lemma star_dirichlet_unit {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : (ZMod N)ˣ) :
    star (χ (a : ZMod N)) = χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have h1 : ‖χ (a : ZMod N)‖ = 1 := χ.unit_norm_eq_one a
  have hne : χ (a : ZMod N) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  have hmul : star (χ (a : ZMod N)) * χ (a : ZMod N) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', h1]; norm_num
  have hinv : χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (a : ZMod N) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  exact mul_right_cancel₀ hne (hmul.trans hinv.symm)

open scoped Classical in
private lemma sum_annihilator_eq {N : ℕ} [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : (ZMod N)ˣ) :
    let A := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    (∑ χ ∈ A, χ (g : ZMod N)) = if g ∈ H then (A.card : ℂ) else 0 := by
  classical
  intro A
  by_cases hg : g ∈ H
  · rw [if_pos hg]
    have h1 : ∀ χ ∈ A, χ (g : ZMod N) = 1 := fun χ hχ => (Finset.mem_filter.mp hχ).2 g hg
    rw [Finset.sum_congr rfl h1]; simp
  · rw [if_neg hg]
    let q : (ZMod N)ˣ ⧸ H := QuotientGroup.mk g
    have hq : q ≠ 1 := fun h1 => hg ((QuotientGroup.eq_one_iff g).mp h1)
    haveI : Fintype ((ZMod N)ˣ ⧸ H) := Fintype.ofFinite _
    have hexp_ne : Monoid.exponent ((ZMod N)ˣ ⧸ H) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Monoid.exponent_pos.mpr
        ⟨Fintype.card ((ZMod N)ˣ ⧸ H), Fintype.card_pos, fun x => pow_card_eq_one⟩)
    haveI : NeZero ((Monoid.exponent ((ZMod N)ˣ ⧸ H) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod N)ˣ ⧸ H) ℂ hq
    let χ₀ : DirichletCharacter ℂ N := MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' H))
    have hχ₀A : χ₀ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hh
      have hmk : (h : (ZMod N)ˣ ⧸ H) = 1 := (QuotientGroup.eq_one_iff h).mpr hh
      simp [χ₀, MulChar.ofUnitHom_eq, hmk]
    have hχ₀g : χ₀ (g : ZMod N) ≠ 1 := by
      intro h1; apply hφ; apply Units.ext
      simpa [χ₀, MulChar.ofUnitHom_eq, q] using h1
    have hmul : χ₀ (g : ZMod N) * (∑ χ ∈ A, χ (g : ZMod N)) = ∑ χ ∈ A, χ (g : ZMod N) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun χ _ => χ₀ * χ) ?_ ?_ ?_ ?_
      · intro χ hχ
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        intro h hh
        rw [MulChar.mul_apply, (Finset.mem_filter.mp hχ₀A).2 h hh, hχ h hh, one_mul]
      · intro χ₁ _ χ₂ _ heq; exact mul_left_cancel heq
      · intro χ hχ
        refine ⟨χ₀⁻¹ * χ, ?_, by simp⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        intro h hh
        have hinv : χ₀⁻¹ (h : ZMod N) = 1 := by
          have hmul1 : χ₀ (h : ZMod N) * χ₀⁻¹ (h : ZMod N) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply h.isUnit]
          rw [(Finset.mem_filter.mp hχ₀A).2 h hh, one_mul] at hmul1
          exact hmul1
        rw [MulChar.mul_apply, hinv, hχ h hh, one_mul]
      · intro χ _; rw [MulChar.mul_apply]
    exact eq_zero_of_mul_eq_self_left hχ₀g hmul

end Conjectures.Goldbach.FerrNextCosetCoverAux

open Conjectures.Goldbach.FerrNextCosetCoverAux

theorem Conjectures.Goldbach.FerrNextCosetCover : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ∀ H : Subgroup (ZMod N)ˣ,
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
    ((∑ χ ∈ A.erase 1, ‖S χ‖) < (P.card : ℝ) → ∀ u : (ZMod N)ˣ, 0 < C u)) := by
  classical
  intro N _ _ _ P X S H A C hlt u
  have h1A : (1 : DirichletCharacter ℂ N) ∈ A := by
    simp only [A, X, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h _; exact MulChar.one_apply h.isUnit
  have hC_fourier : ((A.card : ℝ) * (C u : ℝ) : ℂ) = ∑ χ ∈ A, star (χ (u : ZMod N)) * S χ := by
    dsimp only [S]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ P, (∑ χ ∈ A, star (χ (u : ZMod N)) * χ (a : ZMod N)) =
        if u⁻¹ * a ∈ H then (A.card : ℂ) else 0 := by
      intro a _
      have hrew : ∀ χ ∈ A, star (χ (u : ZMod N)) * χ (a : ZMod N) =
          χ (((u⁻¹ * a : (ZMod N)ˣ) : ZMod N)) := by
        intro χ _
        rw [star_dirichlet_unit χ u, ← map_mul, Units.val_mul]
      rw [Finset.sum_congr rfl hrew, sum_annihilator_eq H (u⁻¹ * a)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  have hsplit := Finset.add_sum_erase A (fun χ => star (χ (u : ZMod N)) * S χ) h1A
  have hS1 : star ((1 : DirichletCharacter ℂ N) (u : ZMod N)) * S 1 = (P.card : ℂ) := by
    rw [MulChar.one_apply u.isUnit, star_one, one_mul]
    dsimp only [S]
    have h1P : ∀ a ∈ P, (1 : DirichletCharacter ℂ N) (a : ZMod N) = 1 :=
      fun a _ => MulChar.one_apply a.isUnit
    rw [Finset.sum_congr rfl h1P]
    simp
  rw [← hsplit, hS1] at hC_fourier
  have hre := congrArg Complex.re hC_fourier
  simp only [Complex.re_add_im, Complex.add_re, Complex.natCast_re, Complex.re_sum] at hre
  have hlhs : (((A.card : ℝ) * (C u : ℝ) : ℂ)).re = (A.card : ℝ) * (C u : ℝ) := by
    rw [show ((A.card : ℝ) * (C u : ℝ) : ℂ) = (((A.card : ℝ) * (C u : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hlhs] at hre
  have hbound : (∑ χ ∈ A.erase 1, -(star (χ (u : ZMod N)) * S χ).re) ≤ ∑ χ ∈ A.erase 1, ‖S χ‖ := by
    refine Finset.sum_le_sum fun χ _ => ?_
    have h1 : -(star (χ (u : ZMod N)) * S χ).re ≤ ‖star (χ (u : ZMod N)) * S χ‖ := by
      have habs := Complex.abs_re_le_norm (star (χ (u : ZMod N)) * S χ)
      linarith [neg_le_abs (star (χ (u : ZMod N)) * S χ).re]
    rw [norm_mul, norm_star, χ.unit_norm_eq_one u, one_mul] at h1
    exact h1
  rw [Finset.sum_neg_distrib] at hbound
  have hpos : (0 : ℝ) < (A.card : ℝ) * (C u : ℝ) := by linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1A⟩
  have hCpos : (0 : ℝ) < (C u : ℝ) := pos_of_mul_pos_right hpos (le_of_lt hApos)
  exact_mod_cast hCpos
