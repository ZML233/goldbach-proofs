import Mathlib

namespace Conjectures.Goldbach.FerrNextCosetFiberShiftAux

private lemma star_dirichlet_unit {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : (ZMod N)ˣ) :
    star (χ (a : ZMod N)) = χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have h1 : ‖χ (a : ZMod N)‖ = 1 := χ.unit_norm_eq_one a
  have hne : χ (a : ZMod N) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hmul : star (χ (a : ZMod N)) * χ (a : ZMod N) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', h1]
    norm_num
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
    rw [Finset.sum_congr rfl h1]
    simp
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
      intro h1
      apply hφ
      apply Units.ext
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

private lemma sum_units_eq_ite {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (∑ u : (ZMod N)ˣ, χ (u : ZMod N)) = if χ = 1 then (N.totient : ℂ) else 0 := by
  by_cases h1 : χ = 1
  · subst h1
    have hval : ∀ u : (ZMod N)ˣ, (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1 :=
      fun u => MulChar.one_apply u.isUnit
    simp [hval, ZMod.card_units_eq_totient]
  · rw [if_neg h1]
    have hex : ∃ u₀ : (ZMod N)ˣ, χ (u₀ : ZMod N) ≠ 1 := by
      by_contra hall
      push_neg at hall
      apply h1
      apply MulChar.ext
      intro u
      rw [hall u, MulChar.one_apply u.isUnit]
    obtain ⟨u₀, hu₀⟩ := hex
    have hmul : χ (u₀ : ZMod N) * (∑ u : (ZMod N)ˣ, χ (u : ZMod N)) =
        ∑ u : (ZMod N)ˣ, χ (u : ZMod N) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ fun u => ?_
      change χ (u₀ : ZMod N) * χ (u : ZMod N) = χ (((u₀ * u : (ZMod N)ˣ) : ZMod N))
      rw [← map_mul, Units.val_mul]
    exact eq_zero_of_mul_eq_self_left hu₀ hmul

open scoped Classical in
private lemma card_annihilator_mul {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    let A := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    (A.card : ℝ) * (Nat.card H : ℝ) = (N.totient : ℝ) := by
  classical
  intro A
  have h1 : (∑ u : (ZMod N)ˣ, ∑ χ ∈ A, χ (u : ZMod N)) = (A.card : ℂ) * (Nat.card H : ℂ) := by
    have hinner : ∀ u : (ZMod N)ˣ, (∑ χ ∈ A, χ (u : ZMod N)) = if u ∈ H then (A.card : ℂ) else 0 :=
      fun u => sum_annihilator_eq H u
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Finset.univ : Finset (ZMod N)ˣ).filter (fun u => u ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro ⟨u, hu⟩ _
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩
    exact_mod_cast hcard
  have h2 : (∑ u : (ZMod N)ˣ, ∑ χ ∈ A, χ (u : ZMod N)) = (N.totient : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_units_eq_ite]
    have h1A : (1 : DirichletCharacter ℂ N) ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h _; exact MulChar.one_apply h.isUnit
    rw [Finset.sum_ite_eq' A (1 : DirichletCharacter ℂ N), if_pos h1A]
  have hC : ((A.card : ℝ) * (Nat.card H : ℝ) : ℂ) = (N.totient : ℂ) := by
    push_cast
    exact h1.symm.trans h2
  have hre := congrArg Complex.re hC
  simpa using hre

end Conjectures.Goldbach.FerrNextCosetFiberShiftAux

open Conjectures.Goldbach.FerrNextCosetFiberShiftAux

theorem Conjectures.Goldbach.FerrNextCosetFiberShift : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ∀ H : Subgroup (ZMod N)ˣ,
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
    (∀ t : (ZMod N)ˣ, (A.card : ℝ) * (∑ u : (ZMod N)ˣ, ((C (t*u) : ℝ) - (C u : ℝ))^2) = (Nat.card H : ℝ) * ∑ χ ∈ A, ‖χ (t : ZMod N) - 1‖^2 * ‖S χ‖^2)) := by
  classical
  intro N _ hN _ P X S H A C t
  have hC_fourier : ∀ u : (ZMod N)ˣ, ((A.card : ℝ) * (C u : ℝ) : ℂ) =
      ∑ χ ∈ A, star (χ (u : ZMod N)) * S χ := by
    intro u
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
  have hdiff : ∀ u : (ZMod N)ˣ,
      ((A.card : ℝ) * ((C (t * u) : ℝ) - (C u : ℝ)) : ℂ) =
      ∑ χ ∈ A, star (χ (u : ZMod N)) * ((star (χ (t : ZMod N)) - 1) * S χ) := by
    intro u
    have h1 := hC_fourier (t * u)
    have h2 := hC_fourier u
    have hsub : ((A.card : ℝ) * ((C (t * u) : ℝ) - (C u : ℝ)) : ℂ) =
        ((A.card : ℝ) * (C (t * u) : ℝ) : ℂ) - ((A.card : ℝ) * (C u : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hm : star (χ (((t * u : (ZMod N)ˣ) : ZMod N))) =
        star (χ (u : ZMod N)) * star (χ (t : ZMod N)) := by
      rw [Units.val_mul, map_mul, star_mul']
      ring
    rw [hm]
    ring
  have hparseval : (∑ u : (ZMod N)ˣ, ((A.card : ℝ) * ((C (t * u) : ℝ) - (C u : ℝ))) ^ 2) =
      (N.totient : ℝ) * ∑ χ ∈ A, ‖(star (χ (t : ZMod N)) - 1) * S χ‖ ^ 2 := by
    have hC : ((∑ u : (ZMod N)ˣ, ((A.card : ℝ) * ((C (t * u) : ℝ) - (C u : ℝ))) ^ 2 : ℝ) : ℂ) =
        (N.totient : ℂ) * ∑ χ ∈ A, ((‖(star (χ (t : ZMod N)) - 1) * S χ‖ : ℂ) ^ 2) := by
      push_cast
      have hterm : ∀ u : (ZMod N)ˣ,
          ((A.card : ℂ) * ((C (t * u) : ℂ) - (C u : ℂ))) ^ 2 =
          star (∑ χ ∈ A, star (χ (u : ZMod N)) * ((star (χ (t : ZMod N)) - 1) * S χ)) *
            (∑ χ ∈ A, star (χ (u : ZMod N)) * ((star (χ (t : ZMod N)) - 1) * S χ)) := by
        intro u
        have hdu : (A.card : ℂ) * ((C (t * u) : ℂ) - (C u : ℂ)) =
            ∑ χ ∈ A, star (χ (u : ZMod N)) * ((star (χ (t : ZMod N)) - 1) * S χ) := by
          simpa using hdiff u
        rw [← hdu]
        have hreal : star ((A.card : ℂ) * ((C (t * u) : ℂ) - (C u : ℂ))) =
            (A.card : ℂ) * ((C (t * u) : ℂ) - (C u : ℂ)) := by
          have hr := Complex.conj_ofReal ((A.card : ℝ) * ((C (t * u) : ℝ) - (C u : ℝ)))
          rw [← Complex.star_def] at hr
          simpa using hr
        rw [hreal, sq]
      simp_rw [hterm]
      have hexp : ∀ u : (ZMod N)ˣ,
          star (∑ χ ∈ A, star (χ (u : ZMod N)) * ((star (χ (t : ZMod N)) - 1) * S χ)) *
            (∑ χ ∈ A, star (χ (u : ZMod N)) * ((star (χ (t : ZMod N)) - 1) * S χ)) =
          ∑ χ₁ ∈ A, ∑ χ₂ ∈ A,
            (star ((star (χ₁ (t : ZMod N)) - 1) * S χ₁) * ((star (χ₂ (t : ZMod N)) - 1) * S χ₂)) *
            ((χ₁ * χ₂⁻¹) (u : ZMod N)) := by
        intro u
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        rw [star_mul', star_star, MulChar.mul_apply]
        have hinv : star (χ₂ (u : ZMod N)) = χ₂⁻¹ (u : ZMod N) := by
          rw [star_dirichlet_unit χ₂ u]
          have h1 : χ₂ (u : ZMod N) * χ₂⁻¹ (u : ZMod N) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
          have h2 : χ₂ (u : ZMod N) * χ₂ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          have hne : χ₂ (u : ZMod N) ≠ 0 := by
            intro h0; have := χ₂.unit_norm_eq_one u; rw [h0, norm_zero] at this; norm_num at this
          exact mul_left_cancel₀ hne (h2.trans h1.symm)
        rw [hinv]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : (∑ χ₁ ∈ A, ∑ u : (ZMod N)ˣ, ∑ χ₂ ∈ A,
            (star ((star (χ₁ (t : ZMod N)) - 1) * S χ₁) * ((star (χ₂ (t : ZMod N)) - 1) * S χ₂)) *
            ((χ₁ * χ₂⁻¹) (u : ZMod N))) =
          ∑ χ₁ ∈ A, ∑ χ₂ ∈ A,
            (star ((star (χ₁ (t : ZMod N)) - 1) * S χ₁) * ((star (χ₂ (t : ZMod N)) - 1) * S χ₂)) *
            (∑ u : (ZMod N)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod N)) := by
        refine Finset.sum_congr rfl fun χ₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        rw [← Finset.mul_sum]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ₁ hχ₁ => ?_
      have hinner : ∀ χ₂ ∈ A,
          (star ((star (χ₁ (t : ZMod N)) - 1) * S χ₁) * ((star (χ₂ (t : ZMod N)) - 1) * S χ₂)) *
            (∑ u : (ZMod N)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod N)) =
          if χ₂ = χ₁ then (N.totient : ℂ) * ((‖(star (χ₁ (t : ZMod N)) - 1) * S χ₁‖ : ℂ) ^ 2) else 0 := by
        intro χ₂ _
        rw [sum_units_eq_ite]
        by_cases h2 : χ₂ = χ₁
        · subst h2
          simp only [mul_inv_cancel, ↓reduceIte]
          rw [Complex.star_def, Complex.conj_mul', mul_comm]
        · have hne : χ₁ * χ₂⁻¹ ≠ 1 := fun h => h2 (mul_inv_eq_one.mp h).symm
          simp [hne, h2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' A χ₁, if_pos hχ₁]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre]
    rw [show (N.totient : ℂ) = ((N.totient : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hstar_norm : ∀ χ : DirichletCharacter ℂ N,
      ‖(star (χ (t : ZMod N)) - 1) * S χ‖ ^ 2 = ‖χ (t : ZMod N) - 1‖ ^ 2 * ‖S χ‖ ^ 2 := by
    intro χ
    rw [norm_mul, mul_pow]
    congr 1
    have h1 : star (χ (t : ZMod N) - 1) = star (χ (t : ZMod N)) - 1 := by simp
    rw [← h1, Complex.star_def, Complex.norm_conj]
  simp_rw [hstar_norm] at hparseval
  have hLHS : (∑ u : (ZMod N)ˣ, ((A.card : ℝ) * ((C (t * u) : ℝ) - (C u : ℝ))) ^ 2) =
      (A.card : ℝ) * ((A.card : ℝ) * ∑ u : (ZMod N)ˣ, ((C (t * u) : ℝ) - (C u : ℝ)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hcard : (A.card : ℝ) * (Nat.card H : ℝ) = (N.totient : ℝ) := card_annihilator_mul H
  rw [hLHS, ← hcard] at hparseval
  have hApos : (0 : ℝ) < (A.card : ℝ) := by
    apply Nat.cast_pos.mpr
    refine Finset.card_pos.mpr ⟨(1 : DirichletCharacter ℂ N), ?_⟩
    simp only [A, X, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h _; exact MulChar.one_apply h.isUnit
  have hAne : (A.card : ℝ) ≠ 0 := ne_of_gt hApos
  have hmul_eq : (A.card : ℝ) * ((A.card : ℝ) * ∑ u : (ZMod N)ˣ, ((C (t * u) : ℝ) - (C u : ℝ)) ^ 2) =
      (A.card : ℝ) * ((Nat.card H : ℝ) * ∑ χ ∈ A, ‖χ (t : ZMod N) - 1‖ ^ 2 * ‖S χ‖ ^ 2) := by
    linarith
  exact mul_left_cancel₀ hAne hmul_eq
