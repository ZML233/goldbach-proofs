import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs

namespace Conjectures.BenGreen.U4Cubic.MiddleFourth

open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

private def pair (g : V p n → ℂ) (m y : V p n) : ℂ :=
  g (2 • m - y) * star (g y)

private def lastPoint (m a b c : V p n) : V p n :=
  2 • m + 2 • m - (a + b + c)

private lemma real_fourth (g : V p n → ℂ) (m ξ : V p n) :
    (↑(‖wigner g m ξ‖ ^ 4) : ℂ) = wigner g m ξ ^ 4 := by
  rw [wigner_eq_re, Complex.norm_real, Real.norm_eq_abs,
    Even.pow_abs (by decide : Even 4), Complex.ofReal_pow]

private lemma fourth_sum (f : V p n → ℂ) :
    (∑ y, f y) ^ 4 =
      ∑ t : V p n × V p n × V p n × V p n,
        f t.1 * f t.2.1 * f t.2.2.1 * f t.2.2.2 := by
  rw [show (∑ y, f y) ^ 4 = (∑ y, f y) * (∑ y, f y) * (∑ y, f y) * (∑ y, f y) by ring]
  simp only [Fintype.sum_prod_type, mul_sum, sum_mul]
  iterate 4 refine sum_congr rfl fun _ _ => ?_
  ac_rfl

private lemma phase (m a b c d ξ : V p n) :
    eChar p (2 * dotV ξ (a - m)) * eChar p (2 * dotV ξ (b - m)) *
        eChar p (2 * dotV ξ (c - m)) * eChar p (2 * dotV ξ (d - m)) =
      eChar p (dotV ξ ((2 : ZMod p) • (d - lastPoint m a b c))) := by
  rw [← eChar_add, ← eChar_add, ← eChar_add, dotV_smul_right]
  congr 1
  simp only [lastPoint, two_nsmul, dotV_sub_right, dotV_add_right]
  ring

private lemma frequency_sum (hp : 5 ≤ p) (g : V p n → ℂ) (m a b c d : V p n) :
    (∑ ξ, (pair g m a * eChar p (2 * dotV ξ (a - m))) *
        (pair g m b * eChar p (2 * dotV ξ (b - m))) *
        (pair g m c * eChar p (2 * dotV ξ (c - m))) *
        (pair g m d * eChar p (2 * dotV ξ (d - m)))) =
      if d = lastPoint m a b c then
        pair g m a * pair g m b * pair g m c * pair g m d * (p : ℂ) ^ n
      else 0 := by
  have hd : (2 : ZMod p) • (d - lastPoint m a b c) = 0 ↔ d = lastPoint m a b c := by
    rw [smul_eq_zero, or_iff_right (Reflection.two_ne hp), sub_eq_zero]
  calc
    _ = (pair g m a * pair g m b * pair g m c * pair g m d) *
        ∑ ξ, eChar p (dotV ξ ((2 : ZMod p) • (d - lastPoint m a b c))) := by
      rw [mul_sum]
      refine sum_congr rfl fun ξ _ => ?_
      rw [← phase]
      ac_rfl
    _ = _ := by rw [sum_eChar_dotV, if_congr hd rfl rfl, mul_ite, mul_zero]

-- Orthogonality fixes the fourth point once the first three are chosen.
private lemma at_midpoint (hp : 5 ≤ p) (g : V p n → ℂ) (m : V p n) :
    (∑ ξ, wigner g m ξ ^ 4) =
      ((p : ℂ) ^ n)⁻¹ ^ 4 *
        ((∑ a, ∑ b, ∑ c, pair g m a * pair g m b * pair g m c *
          pair g m (lastPoint m a b c)) * (p : ℂ) ^ n) := by
  have hw (ξ : V p n) : wigner g m ξ = ((p : ℂ) ^ n)⁻¹ *
      ∑ y, pair g m y * eChar p (2 * dotV ξ (y - m)) := rfl
  simp only [hw, mul_pow, fourth_sum]
  rw [← mul_sum, sum_comm]
  simp only [Fintype.sum_prod_type, frequency_sum hp, sum_ite_eq',
    mem_univ, ite_true, sum_mul]

private def cube (t : V p n × V p n × V p n × V p n) :
    V p n × (Fin 3 → V p n) :=
  let (m, a, b, c) := t
  let x := a + b + c - 2 • m
  (x, ![a - x, b - x, c - x])

private lemma cube_bijective (hp : 5 ≤ p) :
    Function.Bijective (cube (p := p) (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨m, a, b, c⟩ ⟨m', a', b', c'⟩ he
    have hx : a + b + c - 2 • m = a' + b' + c' - 2 • m' := congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    simp only [cube, hx] at hh
    have ha : a = a' := sub_left_injective (congrFun hh 0)
    have hb : b = b' := sub_left_injective (congrFun hh 1)
    have hc : c = c' := sub_left_injective (congrFun hh 2)
    subst a' b' c'
    rw [two_nsmul, two_nsmul] at hx
    have hm : m = m' := Reflection.dbl_inj hp (sub_right_injective hx)
    rw [hm]
  · simp [pow_succ, mul_assoc]


-- Pair opposite vertices of the cube, with a conjugate on each odd vertex.
private lemma cube_term (g : V p n → ℂ) (m a b c : V p n) :
    pair g m a * pair g m b * pair g m c * pair g m (lastPoint m a b c) =
      deriv3 g (cube (m, a, b, c)).2 (cube (m, a, b, c)).1 := by
  let x := a + b + c - 2 • m
  change _ = deriv3 g ![a - x, b - x, c - x] x
  have hx : 2 • m - lastPoint m a b c = x := by unfold x lastPoint; abel
  have ha : b + (c - x) = 2 • m - a := by unfold x; abel
  have hb : a + (c - x) = 2 • m - b := by unfold x; abel
  have hc : a + (b - x) = 2 • m - c := by unfold x; abel
  have hd : 2 • m - c + (c - x) = lastPoint m a b c := by unfold x lastPoint; abel
  simp only [deriv3_expand, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (![a - x, b - x, c - x] : Fin 3 → V p n) 2 = c - x from rfl,
    star_mul', star_star, pair]
  rw [show x + (a - x) = a by abel, show x + (b - x) = b by abel,
    show x + (c - x) = c by abel, ha, hb, hc, hd, hx]
  ring

private lemma cube_sum (hp : 5 ≤ p) (g : V p n → ℂ) :
    (∑ m, ∑ a, ∑ b, ∑ c, pair g m a * pair g m b * pair g m c *
      pair g m (lastPoint m a b c)) =
      ∑ x, ∑ h, deriv3 g h x := by
  have h := Fintype.sum_bijective cube (cube_bijective hp)
    (fun t => pair g t.1 t.2.1 * pair g t.1 t.2.2.1 * pair g t.1 t.2.2.2 *
      pair g t.1 (lastPoint t.1 t.2.1 t.2.2.1 t.2.2.2))
    (fun u => deriv3 g u.2 u.1) (fun _ => cube_term g _ _ _ _)
  simpa only [Fintype.sum_prod_type] using h

theorem fourth : Fourth := by
  intro p _ hp n g
  have hN : (p : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h : (↑((∑ m, ∑ ξ, ‖wigner g m ξ‖ ^ 4) / (p : ℝ) ^ n) : ℂ) =
      (((p : ℂ) ^ n) ^ 4)⁻¹ * ∑ x, ∑ h, deriv3 g h x := by
    simp only [Complex.ofReal_div, Complex.ofReal_sum, real_fourth, at_midpoint hp]
    rw [Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_sum, ← sum_mul,
      cube_sum hp, ← mul_assoc, mul_div_cancel_right₀ _ hN, inv_pow]
  exact (congrArg Complex.re h).symm

end

end Conjectures.BenGreen.U4Cubic.MiddleFourth
