import Conjectures.Goldbach.U2BilinearRational
-- Adapted from d791d0af, U2BilinearRational. Retain the upstream helper lemmas.
open Finset
namespace QuarterFifth.Dyadic11
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem quarterInverse16 : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    ∀ X Y : ℕ, 100 ≤ Y → 0 < X →
    ∀ x H : ℕ,
    ∀ (A : ℕ) (α : ℝ) (u v : ℕ → ℂ), Y^190 ≤ A → A^3 ≤ X →
    (∀ a, ‖u a‖ ≤ 1) → (∀ b, ‖v b‖ ≤ 1) →
    (X : ℝ) / (Y : ℝ)^11 ≤
      ‖∑ a ∈ Finset.Ioc A (2*A), ∑ b ∈ Finset.Icc 1 (3*X/A),
        if x < a*b ∧ a*b ≤ x+H then u a * v b * e (α*(a*b : ℕ)) else 0‖ →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Y^60 ∧ ∃ z : ℤ, |(q : ℝ)*α-z| ≤ (Y : ℝ)^60 / X) := by
  classical
  intro e
  intro X Y hY hX x H A α u v hAY hAX hu hv hsum
  have hy : (100 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : (0 : ℝ) < Y := by linarith only [hy]
  have hay : (Y : ℝ)^190 ≤ A := by exact_mod_cast hAY
  have ha : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) hay
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let B := 3*X/A
  let I := Ioc A (2*A)
  let J := Icc 1 B
  let F := fun i b : ℕ => if x < i*b ∧ i*b ≤ x+H then e (α*(i*b : ℕ)) else 0
  let G := fun a c : ℕ => ‖∑ b ∈ J, F a b * star (F c b)‖
  let D : ℝ := (Y : ℝ)^25 * A / X
  have hD : 0 < D := by unfold D; positivity
  let P := fun a c : ℕ => ∃ z : ℤ, |((a : ℝ) - c)*α-z| ≤ D
  have hi : I.card = A := by unfold I; rw [Nat.card_Ioc]; omega
  have hj : (J.card : ℝ) ≤ 3*X/(A : ℝ) := by
    rw [le_div_iff₀ ha]
    have hj' : J.card = B := by simp [J, Nat.card_Icc]
    rw [hj']
    exact_mod_cast Nat.div_mul_le_self (3*X) A
  have hf (a b : ℕ) : ‖F a b‖ ≤ 1 := by
    unfold F
    split
    · have he (t : ℝ) : ‖e t‖ = 1 := by
        unfold e
        rw [show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      exact (he _).le
    · simp
  have hG (a : ℕ) (_ : a ∈ I) (c : ℕ) (_ : c ∈ I) : G a c ≤ J.card := by
    unfold G
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _b ∈ J, (1 : ℝ) := by
        apply sum_le_sum
        intro b _
        rw [norm_mul, norm_star]
        exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)
      _ = _ := by simp
  have hbad (a : ℕ) (_ : a ∈ I) (c : ℕ) (_ : c ∈ I) (hh : ¬ P a c) : G a c ≤ 1 / D :=
    urGeom x H B a c α D hD hh
  by_contra hno
  have hm (a : ℕ) (_ : a ∈ I) : ((I.filter (P a)).card : ℝ) ≤ A / (Y : ℝ)^24 := by
    apply le_of_not_gt
    intro h
    exact hno (urRat A X Y hy hay (by exact_mod_cast hAX) α a _
      (filter_subset (P a) I) h (fun _ hc => (mem_filter.mp hc).2))
  have upper := urMany I G P J.card (1/D) (by positivity) hG hbad _ hm
  rw [hi] at upper
  have lower : (X : ℝ) / (Y : ℝ)^11 ≤ ‖∑ a ∈ I, ∑ b ∈ J, u a * v b * F a b‖ := by
    simpa only [I, J, B, F, mul_ite, mul_zero] using hsum
  have h := (pow_le_pow_left₀ (by positivity) lower 2).trans (urCauchy I J F u v hu hv)
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))))
    (urReal A X Y J.card ha hx hy (by positivity) hj)

theorem minorBlock16 (X Y A x H : ℕ) (α : ℝ) (u v : ℕ → ℂ)
    (hy : 100 ≤ Y) (hx : 0 < X) (ha : Y^190 ≤ A) (hb : A^3 ≤ X)
    (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1)
    (hm : ∀ q : ℕ, 1 ≤ q → q ≤ Y^60 → ∀ z : ℤ,
      (Y : ℝ)^60 / X < |(q : ℝ)*α-z|) :
    ‖∑ a ∈ Ioc A (2*A), ∑ b ∈ Icc 1 (3*X/A),
      if x < a*b ∧ a*b ≤ x+H then u a * v b *
        Complex.exp (2 * Real.pi * Complex.I * (↑(α*(a*b : ℕ)) : ℂ)) else 0‖ <
          (X : ℝ) / (Y : ℝ)^11 := by
  by_contra! h
  obtain ⟨q,hq,hQ,z,hz⟩ := quarterInverse16 X Y hy hx x H A α u v ha hb hu hv h
  exact (hm q hq hQ z).not_ge hz

#print axioms quarterInverse16
#print axioms minorBlock16
end QuarterFifth.Dyadic11
