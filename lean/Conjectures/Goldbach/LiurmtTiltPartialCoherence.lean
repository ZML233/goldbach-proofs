import Mathlib

open Finset
open scoped Classical

namespace LiurmtTiltPartialCoherenceAux

private lemma char_neg_one_cases {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have h0 : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h0 with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

private lemma sum_char_mul_star {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N) * star (χ (b : ZMod N))) =
    if b = a then (N.totient : ℂ) else 0 := by
  have he : ∀ χ : DirichletCharacter ℂ N,
      χ (a : ZMod N) * star (χ (b : ZMod N)) =
      χ (b : ZMod N)⁻¹ * χ (a : ZMod N) := by
    intro χ
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
      Ring.inverse_unit, ZMod.inv_coe_unit]
    ring
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit]
  simp only [Units.ext_iff]

private lemma sum_char_neg_mul_star {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * χ (a : ZMod N) * star (χ (b : ZMod N))) =
    if b = -a then (N.totient : ℂ) else 0 := by
  have he : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * χ (a : ZMod N) * star (χ (b : ZMod N)) =
      χ ((-a : (ZMod N)ˣ) : ZMod N) * star (χ (b : ZMod N)) := by
    intro χ
    rw [← map_mul, Units.val_neg, neg_one_mul]
  simp_rw [he]
  exact sum_char_mul_star (-a) b

lemma odd_trace {N : ℕ} [NeZero N] (f g : (ZMod N)ˣ → ℝ) :
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let Af := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (f a : ℂ) * χ (a : ZMod N)
    let Ag := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (g a : ℂ) * χ (a : ZMod N)
    2 * (∑ χ ∈ O, (Af χ * star (Ag χ)).re) =
      (N.totient : ℝ) * (∑ a : (ZMod N)ˣ, f a * g a - ∑ a : (ZMod N)ˣ, f a * g (-a)) := by
  intro O Af Ag
  have hcomplex :
      2 * (∑ χ ∈ O, Af χ * star (Ag χ)) =
      (N.totient : ℂ) * ((∑ a : (ZMod N)ˣ, (f a : ℂ) * (g a : ℂ)) -
        (∑ a : (ZMod N)ˣ, (f a : ℂ) * (g (-a) : ℂ))) := by
    have hfilt : 2 * (∑ χ ∈ O, Af χ * star (Ag χ)) =
        ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (Af χ * star (Ag χ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rcases char_neg_one_cases χ with h1 | h2
      · have hne : χ (-1) ≠ -1 := by rw [h1]; norm_num
        rw [ite_eq_right hne, h1, sub_self, zero_mul]
      · rw [ite_eq_left h2, h2]
        ring
    rw [hfilt]
    have hexpand : ∀ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (Af χ * star (Ag χ)) =
        ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          (f a : ℂ) * (g b : ℂ) * (χ (a : ZMod N) * star (χ (b : ZMod N)) -
            χ (-1) * χ (a : ZMod N) * star (χ (b : ZMod N))) := by
      intro χ
      dsimp only [Af, Ag]
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : (∑ a : (ZMod N)ˣ, ∑ χ : DirichletCharacter ℂ N, ∑ b : (ZMod N)ˣ,
          (f a : ℂ) * (g b : ℂ) * (χ (a : ZMod N) * star (χ (b : ZMod N)) -
            χ (-1) * χ (a : ZMod N) * star (χ (b : ZMod N)))) =
        ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ, (f a : ℂ) * (g b : ℂ) *
          ((∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N) * star (χ (b : ZMod N))) -
           (∑ χ : DirichletCharacter ℂ N, χ (-1) * χ (a : ZMod N) * star (χ (b : ZMod N)))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hswap]
    simp_rw [sum_char_mul_star, sum_char_neg_mul_star]
    have hsplit : (∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          (f a : ℂ) * (g b : ℂ) * ((if b = a then (N.totient : ℂ) else 0) -
            (if b = -a then (N.totient : ℂ) else 0))) =
        (∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          if b = a then (N.totient : ℂ) * ((f a : ℂ) * (g b : ℂ)) else 0) -
        (∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          if b = -a then (N.totient : ℂ) * ((f a : ℂ) * (g b : ℂ)) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, ← mul_sub]
  have hre := congrArg Complex.re hcomplex
  have hl : (2 * ∑ χ ∈ O, Af χ * star (Ag χ)).re = 2 * ∑ χ ∈ O, (Af χ * star (Ag χ)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum]
  have hr : ((N.totient : ℂ) * ((∑ a : (ZMod N)ˣ, (f a : ℂ) * (g a : ℂ)) -
      (∑ a : (ZMod N)ˣ, (f a : ℂ) * (g (-a) : ℂ)))).re =
      (N.totient : ℝ) * (∑ a : (ZMod N)ˣ, f a * g a - ∑ a : (ZMod N)ˣ, f a * g (-a)) := by
    have h1 : (∑ a : (ZMod N)ˣ, (f a : ℂ) * (g a : ℂ)) = ((∑ a : (ZMod N)ˣ, f a * g a : ℝ) : ℂ) := by
      push_cast; rfl
    have h2 : (∑ a : (ZMod N)ˣ, (f a : ℂ) * (g (-a) : ℂ)) = ((∑ a : (ZMod N)ˣ, f a * g (-a) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, h2]
    norm_cast
  rw [hl, hr] at hre
  exact hre

end LiurmtTiltPartialCoherenceAux

theorem Conjectures.Goldbach.LiurmtTiltPartialCoherence : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun t : ℝ => if |4*t-2| < 1 then Real.exp (1 - 1/(1-(4*t-2)^2)) else 0
    let z := fun a : (ZMod N)ˣ => 4 * ((a : ZMod N).val : ℝ) / (N:ℝ) - 2
    let v := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val:ℝ) * W (((a : ZMod N).val:ℝ) / (N:ℝ)) else 0
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let A := fun (s : ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((1+s*z a)*v a : ℝ):ℂ) * χ (a : ZMod N)
    let D := ∑ a : (ZMod N)ˣ, (1 - (z a)^2) * (v a)^2
    let C := fun χ : DirichletCharacter ℂ N => (A 1 χ * star (A (-1) χ)).re
    let d := (N.totient : ℝ)
    let B := D - 2/d * ∑ χ ∈ O, C χ
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) →
    ∀ S : Finset (DirichletCharacter ℂ N), S ⊆ O →
    (d*D/2 - ∑ χ ∈ S, C χ)^2 ≤ (∑ χ ∈ O \ S, ‖A 1 χ‖^2) * (∑ χ ∈ O \ S, ‖A (-1) χ‖^2)) := by
  classical
  intro N _ hN4 _ W z v O A D C d _B hno S hSO
  have hpair0 : ∀ a : (ZMod N)ˣ, v a * v (-a) = 0 := by
    intro a
    by_cases hp : (a : ZMod N).val.Prime
    · by_cases hq : ((-a : (ZMod N)ˣ) : ZMod N).val.Prime
      · exfalso
        apply hno
        refine ⟨(a : ZMod N).val, ((-a : (ZMod N)ˣ) : ZMod N).val, hp, hq, ?_⟩
        have ha_ne0 : (a : ZMod N) ≠ 0 := by
          intro h0
          have := ZMod.val_zero (n := N)
          rw [h0, this] at hp
          exact Nat.not_prime_zero hp
        have ha_val_pos : 0 < (a : ZMod N).val := by
          by_contra h0
          have hv0 : (a : ZMod N).val = 0 := by omega
          exact ha_ne0 (ZMod.val_injective N (by rw [hv0, ZMod.val_zero]))
        have ha_lt : (a : ZMod N).val < N := ZMod.val_lt _
        have hneg_val : ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val := by
          rw [Units.val_neg, ZMod.neg_val]
          rw [ite_eq_right ha_ne0]
        omega
      · have hv0 : v (-a) = 0 := by dsimp only [v]; rw [ite_eq_right hq]
        rw [hv0, mul_zero]
    · have hv0 : v a = 0 := by dsimp only [v]; rw [ite_eq_right hp]
      rw [hv0, zero_mul]
  have htrace : d * D / 2 = ∑ χ ∈ O, C χ := by
    have ht := LiurmtTiltPartialCoherenceAux.odd_trace
      (fun a : (ZMod N)ˣ => (1 + 1 * z a) * v a)
      (fun a : (ZMod N)ˣ => (1 + (-1) * z a) * v a)
    dsimp only at ht
    have h1 : (∑ a : (ZMod N)ˣ, (1 + 1 * z a) * v a * ((1 + (-1) * z a) * v a)) = D := by
      refine Finset.sum_congr rfl fun a _ => by ring
    have h2 : (∑ a : (ZMod N)ˣ, (1 + 1 * z a) * v a * ((1 + (-1) * z (-a)) * v (-a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 := hpair0 a
      calc (1 + 1 * z a) * v a * ((1 + (-1) * z (-a)) * v (-a))
          = (1 + 1 * z a) * (1 + (-1) * z (-a)) * (v a * v (-a)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [h1, h2, sub_zero] at ht
    have hCeq : (∑ χ ∈ O, C χ) = ∑ χ ∈ O,
        ((∑ a : (ZMod N)ˣ, (((1 + 1 * z a) * v a : ℝ) : ℂ) * χ (a : ZMod N)) *
          star (∑ a : (ZMod N)ˣ, (((1 + (-1) * z a) * v a : ℝ) : ℂ) * χ (a : ZMod N))).re := rfl
    rw [← hCeq] at ht
    change (N.totient : ℝ) * D / 2 = ∑ χ ∈ O, C χ
    linarith
  have hdiff : d * D / 2 - ∑ χ ∈ S, C χ = ∑ χ ∈ O \ S, C χ := by
    rw [htrace]
    have hsplit := Finset.sum_sdiff hSO (f := C)
    linarith
  rw [hdiff]
  have habs : |∑ χ ∈ O \ S, C χ| ≤ ∑ χ ∈ O \ S, ‖A 1 χ‖ * ‖A (-1) χ‖ := by
    calc |∑ χ ∈ O \ S, C χ|
        ≤ ∑ χ ∈ O \ S, |C χ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ χ ∈ O \ S, ‖A 1 χ‖ * ‖A (-1) χ‖ := by
          refine Finset.sum_le_sum fun χ _ => ?_
          calc |C χ| ≤ ‖A 1 χ * star (A (-1) χ)‖ := Complex.abs_re_le_norm _
            _ = ‖A 1 χ‖ * ‖A (-1) χ‖ := by rw [norm_mul, norm_star]
  have hsq : (∑ χ ∈ O \ S, C χ) ^ 2 ≤ (∑ χ ∈ O \ S, ‖A 1 χ‖ * ‖A (-1) χ‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs : (∑ χ ∈ O \ S, ‖A 1 χ‖ * ‖A (-1) χ‖) ^ 2 ≤
      (∑ χ ∈ O \ S, ‖A 1 χ‖ ^ 2) * (∑ χ ∈ O \ S, ‖A (-1) χ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (O \ S) (fun χ => ‖A 1 χ‖) (fun χ => ‖A (-1) χ‖)
  exact hsq.trans hcs
