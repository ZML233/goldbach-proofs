import Mathlib

namespace Conjectures.Goldbach.FerrNextCosetLossAux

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
    have hq : q ≠ 1 := by
      intro h1
      exact hg ((QuotientGroup.eq_one_iff g).mp h1)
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
      · intro χ₁ _ χ₂ _ heq
        exact mul_left_cancel heq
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
      · intro χ _
        rw [MulChar.mul_apply]
    exact eq_zero_of_mul_eq_self_left hχ₀g hmul

end Conjectures.Goldbach.FerrNextCosetLossAux

open Conjectures.Goldbach.FerrNextCosetLossAux

theorem Conjectures.Goldbach.FerrNextCosetLoss : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ∀ H : Subgroup (ZMod N)ˣ,
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
    (∀ ψ : DirichletCharacter ℂ N, 2 * ((∑ χ ∈ A, ‖S χ‖^2) - ∑ χ ∈ A, ‖S (ψ*χ)‖^2) = (A.card : ℝ) * ∑ u ∈ P, ∑ v ∈ P.filter (fun v => u⁻¹ * v ∈ H), ‖ψ (u : ZMod N) - ψ (v : ZMod N)‖^2)) := by
  classical
  intro N _ _ _ P X S H A _C ψ
  have henergy : ∀ φ : DirichletCharacter ℂ N,
      (∑ χ ∈ A, ‖S (φ * χ)‖ ^ 2) =
      (A.card : ℝ) * ∑ u ∈ P, ∑ v ∈ P.filter (fun v => u⁻¹ * v ∈ H),
        (star (φ (u : ZMod N)) * φ (v : ZMod N)).re := by
    intro φ
    have hC : ((∑ χ ∈ A, ‖S (φ * χ)‖ ^ 2 : ℝ) : ℂ) =
        (A.card : ℂ) * ∑ u ∈ P, ∑ v ∈ P.filter (fun v => u⁻¹ * v ∈ H),
          star (φ (u : ZMod N)) * φ (v : ZMod N) := by
      push_cast
      have hsq : ∀ χ : DirichletCharacter ℂ N,
          (‖S (φ * χ)‖ : ℂ) ^ 2 =
          ∑ u ∈ P, ∑ v ∈ P, (star (φ (u : ZMod N)) * φ (v : ZMod N)) * χ (((u⁻¹ * v : (ZMod N)ˣ) : ZMod N)) := by
        intro χ
        have h1 : (‖S (φ * χ)‖ : ℂ) ^ 2 = star (S (φ * χ)) * S (φ * χ) := by
          rw [Complex.star_def, Complex.conj_mul']
        rw [h1]
        dsimp only [S]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [MulChar.mul_apply, MulChar.mul_apply, star_mul', star_dirichlet_unit χ u]
        have hchar : χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (v : ZMod N) =
            χ (((u⁻¹ * v : (ZMod N)ˣ) : ZMod N)) := by
          rw [← map_mul, Units.val_mul]
        linear_combination (star (φ (u : ZMod N)) * φ (v : ZMod N)) * hchar
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap : (∑ u ∈ P, ∑ χ ∈ A, ∑ v ∈ P,
            (star (φ (u : ZMod N)) * φ (v : ZMod N)) * χ (((u⁻¹ * v : (ZMod N)ˣ) : ZMod N))) =
          ∑ u ∈ P, ∑ v ∈ P, (star (φ (u : ZMod N)) * φ (v : ZMod N)) *
            ∑ χ ∈ A, χ (((u⁻¹ * v : (ZMod N)ˣ) : ZMod N)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sum_annihilator_eq H (u⁻¹ * v)]
      split_ifs <;> ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre]
    rw [show (A.card : ℂ) = ((A.card : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum]
  have h1 := henergy 1
  have hψ := henergy ψ
  have h1' : (∑ χ ∈ A, ‖S χ‖ ^ 2) =
      (A.card : ℝ) * ∑ u ∈ P, ∑ v ∈ P.filter (fun v => u⁻¹ * v ∈ H), (1 : ℝ) := by
    have h1'' : ∀ u ∈ P, ∀ v ∈ P.filter (fun v => u⁻¹ * v ∈ H),
        (star ((1 : DirichletCharacter ℂ N) (u : ZMod N)) * (1 : DirichletCharacter ℂ N) (v : ZMod N)).re = 1 := by
      intro u _ v _
      rw [MulChar.one_apply u.isUnit, MulChar.one_apply v.isUnit]
      simp
    simpa only [one_mul] using h1.trans (by
      congr 1
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h1'' u hu v hv)
  have hnorm_diff : ∀ u v : (ZMod N)ˣ,
      ‖ψ (u : ZMod N) - ψ (v : ZMod N)‖ ^ 2 = 2 - 2 * (star (ψ (u : ZMod N)) * ψ (v : ZMod N)).re := by
    intro u v
    have hu : ‖ψ (u : ZMod N)‖ = 1 := ψ.unit_norm_eq_one u
    have hv : ‖ψ (v : ZMod N)‖ = 1 := ψ.unit_norm_eq_one v
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hsq, star_sub]
    have hm : (star (ψ (u : ZMod N)) - star (ψ (v : ZMod N))) * (ψ (u : ZMod N) - ψ (v : ZMod N)) =
        star (ψ (u : ZMod N)) * ψ (u : ZMod N) + star (ψ (v : ZMod N)) * ψ (v : ZMod N) -
        star (ψ (u : ZMod N)) * ψ (v : ZMod N) - star (ψ (v : ZMod N)) * ψ (u : ZMod N) := by ring
    rw [hm]
    simp only [Complex.sub_re, Complex.add_re]
    have huu : (star (ψ (u : ZMod N)) * ψ (u : ZMod N)).re = 1 := by rw [← hsq, hu, one_pow]
    have hvv : (star (ψ (v : ZMod N)) * ψ (v : ZMod N)).re = 1 := by rw [← hsq, hv, one_pow]
    have hsym : (star (ψ (v : ZMod N)) * ψ (u : ZMod N)).re = (star (ψ (u : ZMod N)) * ψ (v : ZMod N)).re := by
      have : star (star (ψ (v : ZMod N)) * ψ (u : ZMod N)) = star (ψ (u : ZMod N)) * ψ (v : ZMod N) := by
        simp [star_mul', mul_comm]
      rw [← this, Complex.star_def, Complex.conj_re]
    rw [huu, hvv, hsym]
    ring
  rw [h1', hψ]
  rw [← mul_sub, ← mul_assoc, mul_comm 2 (A.card : ℝ), mul_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hnorm_diff u v]
  ring
