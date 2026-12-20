import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private theorem normBound (a b c u v : ℕ) :
    c * (a*u+b*v)^2 ≤ (c*a^2+b^2) * (u^2+c*v^2) := by
  have h : (c : ℤ) * (a*u+b*v : ℤ)^2 ≤
      ((c : ℤ)*a^2+b^2) * ((u : ℤ)^2+c*v^2) := by
    nlinarith only [sq_nonneg ((c : ℤ)*a*v-b*u)]
  exact_mod_cast h

private theorem normDvd (a b c u v : ℕ) (huv : Nat.Coprime u v)
    (h : u^2+c*v^2 ∣ a*u+b*v) : u^2+c*v^2 ∣ c*a^2+b^2 := by
  have hc : Nat.Coprime (u^2+c*v^2) (v^2) :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr (huv.pow 2 2)
  apply hc.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h (2*a*u))).mpr
  rw [show v^2*(c*a^2+b^2) + 2*a*u*(a*u+b*v) =
    (u^2+c*v^2)*a^2 + (a*u+b*v)*(a*u+b*v) by ring]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)

theorem Conjectures.Goldbach.Hpz72aPrimitive : (by
  classical
  exact
    ∀ (a b c G x y : ℕ), 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
      let H := c*a^2+b^2
      ((x^2+c*y^2 = a*x+b*y ∧ G ≤ Nat.gcd x y) ↔
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
        let d := u^2+c*v^2
        let L := a*u+b*v
        d ∣ L ∧ d ∣ H ∧ c*G^2*d ≤ H ∧
          G ≤ L/d ∧ x = L/d*u ∧ y = L/d*v)) := by
  classical
  intro a b c G x y _ _ hc hx hy H
  constructor
  · rintro ⟨he, hG⟩
    let g := Nat.gcd x y
    let u := x / g
    let v := y / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
    have hxu : g*u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hyv : g*v = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hu : 0 < u := Nat.pos_of_mul_pos_left (hxu.symm ▸ hx : 0 < g*u)
    have hv : 0 < v := Nat.pos_of_mul_pos_left (hyv.symm ▸ hy : 0 < g*v)
    have huv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
    refine ⟨u, v, hu, hv, huv, ?_⟩
    let d := u^2+c*v^2
    let L := a*u+b*v
    have hd : 0 < d := by unfold d; positivity
    have hL : g*d = L := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*(g*d) = (g*u)^2+c*(g*v)^2 := by unfold d; ring
        _ = a*(g*u)+b*(g*v) := by rw [hxu, hyv, he]
        _ = g*L := by unfold L; ring
    have div : d ∣ L := ⟨g, (Nat.mul_comm d g).trans hL |>.symm⟩
    have hq : L/d = g := (Nat.eq_div_of_mul_eq_left hd.ne' hL).symm
    refine ⟨div, normDvd a b c u v huv div, ?_, hq.symm ▸ hG, ?_, ?_⟩
    · apply Nat.le_of_mul_le_mul_right _ hd
      calc
        c*G^2*d*d ≤ c*g^2*d*d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG 2)))
        _ = c*L^2 := by rw [← hL]; ring
        _ ≤ H*d := normBound a b c u v
    · exact hxu.symm.trans (congrArg (· * u) hq.symm)
    · exact hyv.symm.trans (congrArg (· * v) hq.symm)
  · rintro ⟨u, v, _, _, huv, hd, _, _, hG, ex, ey⟩
    let d := u^2+c*v^2
    let L := a*u+b*v
    let g := L/d
    have hL : g*d = L := Nat.div_mul_cancel hd
    rw [ex, ey]
    constructor
    · calc
        (g*u)^2+c*(g*v)^2 = g*(g*d) := by unfold d; ring
        _ = g*L := by rw [hL]
        _ = a*(g*u)+b*(g*v) := by unfold L; ring
    · rw [Nat.gcd_mul_left, huv.gcd_eq_one, Nat.mul_one]
      exact hG
