import Mathlib
import Conjectures.Goldbach.OddCharacterMixedMoment
import Conjectures.Goldbach.CharactersOddParseval

/- Sources: OddCharacterMixedMoment and CharactersOddParseval.
   The first identity reuses our LiurmtTiltMixedDeficit argument. -/

theorem Conjectures.Goldbach.LiurmtTiltAmbientStability : (by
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
    let B₀ := (∑ a : (ZMod N)ˣ, (v a)^2) - 2/d * ∑ χ ∈ O, ‖A 0 χ‖^2
    B₀ ≤ B ∧ B ≤ 2 * B₀) := by
  classical
  intro N inst hn he W z v O A D C d B B₀
  have mix : B = ∑ a : (ZMod N)ˣ, (1+(z a)^2) * v a * v (-a) := by
    haveI : Fact (1 < N) := ⟨by omega⟩
    have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hd : 0 < d := by
      unfold d
      exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
    have hz (a : (ZMod N)ˣ) : z (-a) = -z a := by
      haveI : NeZero (a : ZMod N) := ⟨a.ne_zero⟩
      have hv : ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val :=
        ZMod.val_neg_of_ne_zero (a : ZMod N)
      unfold z
      rw [hv, Nat.cast_sub (ZMod.val_lt _).le]
      field_simp
      <;> ring
    let f := fun (s : ℝ) (a : (ZMod N)ˣ) => (1 + s*z a)*v a
    have moment (s t : ℝ) :
        2 * (∑ χ ∈ O, (star (A s χ) * A t χ).re) =
          d * ∑ a, f s a * (f t a - f t (-a)) := by
      have m : (2 : ℂ) * (∑ χ ∈ O, star (A s χ) * A t χ) =
          (d : ℂ) * ∑ a, star (f s a : ℂ) * ((f t a : ℂ) - (f t (-a) : ℂ)) := by
        simp only [d, Complex.ofReal_natCast]
        exact Conjectures.Goldbach.OddCharacterMixedMoment N
          (fun a => (f s a : ℂ)) (fun a => (f t a : ℂ))
      have mr := congrArg Complex.re m
      simpa [Complex.mul_re, Complex.re_sum, Complex.star_def] using mr
    have m₁ : 2 * (∑ χ ∈ O, C χ) =
        d * ∑ a, f (-1) a * (f 1 a - f 1 (-a)) := by
      simpa only [C, mul_comm (A 1 _) (star _)] using moment (-1) 1
    have m₂ : 2 * (∑ χ ∈ O, C χ) =
        d * ∑ a, f 1 a * (f (-1) a - f (-1) (-a)) := by
      have eq (χ : DirichletCharacter ℂ N) : (star (A 1 χ) * A (-1) χ).re = C χ := by
        simp [C, Complex.mul_re]
        <;> ring
      simpa only [eq] using moment 1 (-1)
    let R := ∑ a : (ZMod N)ˣ, (1 + (z a)^2) * v a * v (-a)
    have hav : (∑ a, f (-1) a * (f 1 a - f 1 (-a))) +
        (∑ a, f 1 a * (f (-1) a - f (-1) (-a))) = 2 * (D - R) := by
      unfold D R
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold f
      rw [hz]
      ring
    change D - 2/d * (∑ χ ∈ O, C χ) = R
    have av := congrArg (fun t : ℝ => d * t) hav
    field_simp
    <;> linarith only [m₁, m₂, av]
  have base : B₀ = ∑ a : (ZMod N)ˣ, v a * v (-a) := by
    have h0 : 2/d * (∑ χ ∈ O, ‖A 0 χ‖^2) =
        (∑ a : (ZMod N)ˣ, (v a)^2) - ∑ a : (ZMod N)ˣ, v a * v (-a) := by
      simp only [A, zero_mul, add_zero, one_mul]
      exact Conjectures.Goldbach.CharactersOddParseval N (by omega) v
    unfold B₀
    rw [h0, sub_sub_cancel]
  have hp (a : (ZMod N)ˣ) : 0 ≤ v a := by
    unfold v
    split
    · rename_i h
      refine mul_nonneg (Real.log_nonneg (by exact_mod_cast h.one_le)) ?_
      unfold W
      split <;> positivity
    · exact le_rfl
  rw [mix, base, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (hp a) (hp (-a))) (by nlinarith [sq_nonneg (z a)])
  · refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : |z a| < 1
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hp a) (hp (-a)))
      have h' := abs_lt.mp ha
      nlinarith [h'.1, h'.2]
    · have hz : v a = 0 := by
        dsimp only [z] at ha
        simp only [v, W, ← mul_div_assoc, if_neg ha, mul_zero, ite_self]
      simp [hz]
