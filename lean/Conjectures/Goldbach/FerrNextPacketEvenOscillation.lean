import Mathlib

namespace FerrNextPacketEvenOscillationAux

theorem full_sum (N : ℕ) [NeZero N] (G : DirichletCharacter ℂ N → ℂ) (x : (ZMod N)ˣ) :
    ∑ η : DirichletCharacter ℂ N,
        (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ * η)) * star (η (x : ZMod N))
      = star (∑ χ : DirichletCharacter ℂ N, G χ * star (χ ((-x : (ZMod N)ˣ) : ZMod N)))
        * ∑ χ : DirichletCharacter ℂ N, G χ * star (χ (x : ZMod N)) := by
  have hin : ∀ χ : DirichletCharacter ℂ N,
      ∑ η : DirichletCharacter ℂ N, G (χ * η) * star (η (x : ZMod N))
        = χ (x : ZMod N) * ∑ ψ : DirichletCharacter ℂ N, G ψ * star (ψ (x : ZMod N)) := by
    intro χ
    have h1 : ∀ η : DirichletCharacter ℂ N, G (χ * η) * star (η (x : ZMod N))
        = χ (x : ZMod N) * (G (χ * η) * star ((χ * η) (x : ZMod N))) := by
      intro η
      have hinv : η⁻¹ = χ * (χ * η)⁻¹ := by rw [mul_inv, mul_inv_cancel_left]
      rw [MulChar.star_apply', MulChar.star_apply', hinv, MulChar.mul_apply]
      ring
    calc ∑ η : DirichletCharacter ℂ N, G (χ * η) * star (η (x : ZMod N))
        = ∑ η : DirichletCharacter ℂ N,
            χ (x : ZMod N) * (G (χ * η) * star ((χ * η) (x : ZMod N))) :=
          Finset.sum_congr rfl fun η _ => h1 η
      _ = χ (x : ZMod N) * ∑ η : DirichletCharacter ℂ N,
            G (χ * η) * star ((χ * η) (x : ZMod N)) := by
          rw [Finset.mul_sum]
      _ = χ (x : ZMod N) * ∑ ψ : DirichletCharacter ℂ N, G ψ * star (ψ (x : ZMod N)) := by
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft χ)
            (fun η => G (χ * η) * star ((χ * η) (x : ZMod N)))
            (fun ψ => G ψ * star (ψ (x : ZMod N))) fun η => rfl
  have hneg : ∀ χ : DirichletCharacter ℂ N,
      χ ((-x : (ZMod N)ˣ) : ZMod N) = χ (-1) * χ (x : ZMod N) := by
    intro χ
    rw [Units.val_neg, ← map_mul, neg_one_mul]
  calc ∑ η : DirichletCharacter ℂ N,
        (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ * η)) * star (η (x : ZMod N))
      = ∑ η : DirichletCharacter ℂ N, ∑ χ : DirichletCharacter ℂ N,
          χ (-1) * star (G χ) * (G (χ * η) * star (η (x : ZMod N))) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        ring
    _ = ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) *
          ∑ η : DirichletCharacter ℂ N, G (χ * η) * star (η (x : ZMod N)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) *
          (χ (x : ZMod N) * ∑ ψ : DirichletCharacter ℂ N, G ψ * star (ψ (x : ZMod N))) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [hin χ]
    _ = _ := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [star_mul', star_star, hneg]
        ring

end FerrNextPacketEvenOscillationAux

theorem Conjectures.Goldbach.FerrNextPacketEvenOscillation : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ G : DirichletCharacter ℂ N → ℂ,
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ*η)
    let H := fun x : (ZMod N)ˣ => ∑ χ : DirichletCharacter ℂ N, G χ * star (χ (x : ZMod N))
    let R := fun x : (ZMod N)ˣ => (star (H (-x)) * H x).re
    let U := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    ∀ x y : (ZMod N)ˣ, R x ≠ R y →
      ∃ η ∈ U, 0 < ‖T η‖ ∧ |R x - R y| ≤ 2 * (U.card:ℝ) * ‖T η‖) := by
  intro N _ _ _ G T H R U x y hxy
  have hfull : ∀ z : (ZMod N)ˣ, ∑ η : DirichletCharacter ℂ N, T η * star (η (z : ZMod N))
      = star (H (-z)) * H z := fun z => FerrNextPacketEvenOscillationAux.full_sum N G z
  have hsym : ∀ η : DirichletCharacter ℂ N, star (η (-1)) = η (-1) := by
    intro η
    rcases η.even_or_odd with h | h
    · rw [show η (-1) = 1 from h, star_one]
    · rw [show η (-1) = -1 from h, star_neg, star_one]
  have hstar_neg : ∀ (η : DirichletCharacter ℂ N) (z : (ZMod N)ˣ),
      star (η ((-z : (ZMod N)ˣ) : ZMod N)) = η (-1) * star (η (z : ZMod N)) := by
    intro η z
    rw [Units.val_neg, ← neg_one_mul, map_mul, star_mul', hsym]
  have hA : ∀ z : (ZMod N)ˣ, ((R z : ℝ) : ℂ)
      = ∑ η : DirichletCharacter ℂ N, (1 + η (-1)) / 2 * (T η * star (η (z : ZMod N))) := by
    intro z
    have e1 : ∑ η : DirichletCharacter ℂ N, (1 + η (-1)) / 2 * (T η * star (η (z : ZMod N)))
        = (∑ η : DirichletCharacter ℂ N, T η * star (η (z : ZMod N))
            + ∑ η : DirichletCharacter ℂ N, T η * star (η ((-z : (ZMod N)ˣ) : ZMod N))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hstar_neg]
      ring
    rw [e1, hfull, hfull, neg_neg]
    show (((star (H (-z)) * H z).re : ℝ) : ℂ) = _
    rw [Complex.re_eq_add_conj, starRingEnd_apply, star_mul', star_star]
    ring
  have hdiff : ((R x - R y : ℝ) : ℂ) = ∑ η ∈ U,
      (1 + η (-1)) / 2 * (T η * (star (η (x : ZMod N)) - star (η (y : ZMod N)))) := by
    calc ((R x - R y : ℝ) : ℂ)
        = ∑ η : DirichletCharacter ℂ N,
            (1 + η (-1)) / 2 * (T η * (star (η (x : ZMod N)) - star (η (y : ZMod N)))) := by
          rw [Complex.ofReal_sub, hA x, hA y, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun η _ => ?_
          ring
      _ = _ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ U) fun η _ hη => ?_
          have hU : ¬ (η ≠ 1 ∧ η (-1) = 1) := fun h =>
            hη (Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩)
          by_cases h1 : η = 1
          · subst h1
            simp only [MulChar.one_apply_coe, sub_self, mul_zero]
          · have h2 : ¬ η.Even := fun h => hU ⟨h1, h⟩
            have h3 : η (-1) = -1 := η.even_or_odd.resolve_left h2
            rw [h3]
            ring
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hU
    apply hxy
    have h0 := hdiff
    rw [hU, Finset.sum_empty] at h0
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
  obtain ⟨η0, hη0U, hmax⟩ := Finset.exists_max_image U (fun η => ‖T η‖) hUne
  have hbound : |R x - R y| ≤ 2 * (U.card : ℝ) * ‖T η0‖ := by
    have e : |R x - R y| = ‖((R x - R y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e, hdiff]
    calc ‖∑ η ∈ U, (1 + η (-1)) / 2 * (T η * (star (η (x : ZMod N)) - star (η (y : ZMod N))))‖
        ≤ ∑ η ∈ U,
            ‖(1 + η (-1)) / 2 * (T η * (star (η (x : ZMod N)) - star (η (y : ZMod N))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ η ∈ U, 2 * ‖T η0‖ := by
          refine Finset.sum_le_sum fun η hη => ?_
          have hη' := (Finset.mem_filter.mp hη).2
          rw [hη'.2]
          have hx1 : ‖star (η (x : ZMod N))‖ = 1 := by
            rw [norm_star]
            exact η.unit_norm_eq_one x
          have hy1 : ‖star (η (y : ZMod N))‖ = 1 := by
            rw [norm_star]
            exact η.unit_norm_eq_one y
          have hd : ‖star (η (x : ZMod N)) - star (η (y : ZMod N))‖ ≤ 2 := by
            calc _ ≤ ‖star (η (x : ZMod N))‖ + ‖star (η (y : ZMod N))‖ := norm_sub_le _ _
              _ = 2 := by
                rw [hx1, hy1]
                norm_num
          have hc : (1 + (1 : ℂ)) / 2 = 1 := by norm_num
          rw [hc, one_mul, norm_mul]
          calc ‖T η‖ * ‖star (η (x : ZMod N)) - star (η (y : ZMod N))‖ ≤ ‖T η0‖ * 2 :=
                mul_le_mul (hmax η hη) hd (norm_nonneg _) (norm_nonneg _)
            _ = 2 * ‖T η0‖ := by ring
      _ = 2 * (U.card : ℝ) * ‖T η0‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  refine ⟨η0, hη0U, ?_, hbound⟩
  by_contra hle
  have h0 : ‖T η0‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
  rw [h0, mul_zero] at hbound
  apply hxy
  have habs : |R x - R y| = 0 := le_antisymm hbound (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)
