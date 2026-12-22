import Mathlib
import Conjectures.Goldbach.OddCharacterMixedMoment

/- Source: Conjectures.Goldbach.OddCharacterMixedMoment.
   Average the two orders of the real bilinear form. -/

theorem Conjectures.Goldbach.LiurmtTiltTwoModel : (by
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
    ∀ U V : DirichletCharacter ℂ N → ℂ,
    let R := ∑ χ ∈ O, (‖A 1 χ - U χ‖ * ‖A (-1) χ‖ + ‖U χ‖ * ‖A (-1) χ - V χ‖)
    (∑ χ ∈ O, (U χ * star (V χ)).re) + R < d*D/2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p+q=N ∧ N<4*p ∧ 4*p<3*N) := by
  classical
  intro N inst hn he W z v O A D C d B U V R hb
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
  have err (x y u v : ℂ) : (x * star y).re ≤ (u * star v).re +
      (‖x-u‖ * ‖y‖ + ‖u‖ * ‖y-v‖) := by
    have eq : x * star y - u * star v =
        (x-u) * star y + u * star (y-v) := by rw [star_sub]; ring
    rw [← sub_le_iff_le_add', ← Complex.sub_re, eq]
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, norm_star, norm_star]
  have bound : (∑ χ ∈ O, C χ) < d * D / 2 := by
    refine lt_of_le_of_lt ?_ hb
    unfold R
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun χ _ => err _ _ _ _)
  have hd : 0 < d := by
    unfold d
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  have good : 0 < B := by
    unfold B
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hd]
    linarith only [bound]
  rw [mix] at good
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero good.ne'
  have hv : v a ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
  have hw : v (-a) ≠ 0 := (mul_ne_zero_iff.mp ha).2
  have support (b : (ZMod N)ˣ) (h : v b ≠ 0) :
      (b : ZMod N).val.Prime ∧ |z b| < 1 := by
    constructor
    · by_contra hbad
      exact h (by simp [v, hbad])
    · by_contra hbad
      dsimp only [z] at hbad
      apply h
      simp only [v, W, ← mul_div_assoc, if_neg hbad, mul_zero, ite_self]
  obtain ⟨hp, hz⟩ := support a hv
  have hq := (support (-a) hw).1
  haveI : Fact (1 < N) := ⟨by omega⟩
  haveI : NeZero (a : ZMod N) := ⟨a.ne_zero⟩
  have neg : ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val :=
    ZMod.val_neg_of_ne_zero (a : ZMod N)
  rw [neg] at hq
  have le := (ZMod.val_lt (a : ZMod N)).le
  have diff : (a : ZMod N).val ≠ N - (a : ZMod N).val := by
    intro eq
    apply hp.coprime_iff_not_dvd.mp (ZMod.val_coe_unit_coprime a)
    exact ⟨2, by omega⟩
  refine ⟨_, _, hp, hq, diff, by omega, ?_, ?_⟩
  · have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have low : 1 < 4 * ((a : ZMod N).val : ℝ) / N := by
      unfold z at hz
      linarith only [(abs_lt.mp hz).1]
    rw [lt_div_iff₀ hN, one_mul] at low
    exact_mod_cast low
  · have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have high : 4 * ((a : ZMod N).val : ℝ) / N < 3 := by
      unfold z at hz
      linarith only [(abs_lt.mp hz).2]
    rw [div_lt_iff₀ hN] at high
    exact_mod_cast high
