import Conjectures.TriangleLogSaving.Fb03.Frame
import Conjectures.TriangleLogSaving.Fb03.Cauchy
import Conjectures.TriangleLogSaving.Fb03.Fourier
import Conjectures.TriangleLogSaving.Fb03.Spectrum
import Conjectures.TriangleLogSaving.Fb03.Poly
import Conjectures.TriangleLogSaving.Fb03.CutCycle

noncomputable section
namespace Rect
open scoped Classical BigOperators
open Finset Filter Real

private theorem cycle_scalar {x u a v q w s : ℝ}
    (ha : x^4 ≤ u^4*a)
    (hb : a^4 ≤ 256*v^3*q)
    (hc : q^8 ≤ w^6*s^4*v^7) :
    x^128 ≤ 256^8 * u^128 * v^31 * w^6 * s^4 := by
  calc
    _ = (x^4)^32 := by rw [← pow_mul]
    _ ≤ (u^4*a)^32 := pow_le_pow_left₀ (by positivity) ha _
    _ = u^128*(a^4)^8 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ u^128*(256*v^3*q)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = u^128*(256*v^3)^8*q^8 := by rw [mul_pow _ q, mul_assoc]
    _ ≤ u^128*(256*v^3)^8*(w^6*s^4*v^7) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

private theorem compensate {A B C u w v L x y ε : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hy : 0 ≤ y) (he : 0 < ε)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : 0 ≤ v) (hL : 1 ≤ L)
    (h1 : u ≤ 40*y) (h2 : v ≤ A*L^4) (h3 : w ≤ B*L^3)
    (h4 : x^128 ≤ 256^8 * u^128 * v^31 * w^6 * (C/L^100)^4)
    (hs : (256:ℝ)^8 * 40^128 * A^31 * B^6 * C^4 / ε^128 ≤ L) :
    L^2 * x ≤ ε*y := by
  have hl : 0 < L := by linarith
  have hp : 256^8 * 40^128 * A^31 * B^6 * C^4 ≤ L^2 * ε^128 :=
    ((div_le_iff₀ (by positivity)).mp hs).trans (by
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide)) (by positivity))
  apply le_of_pow_le_pow_left₀ (show 128 ≠ 0 by decide) (by positivity)
  rw [mul_pow (L^2)]
  calc
    _ ≤ (L^2)^128 * (256^8 * (40*y)^128 * (A*L^4)^31 * (B*L^3)^6 * (C/L^100)^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h4.trans ?_
      gcongr
    _ = y^128 * (256^8 * 40^128 * A^31 * B^6 * C^4) / L^2 := by
      field_simp
    _ ≤ y^128 * (L^2 * ε^128) / L^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem tiny_core (hm : Moment) (hl : LawBound) (hs : Flat) : Tiny core := by
  obtain ⟨A,hA,hv⟩ := hm
  obtain ⟨B,hB,hw⟩ := hl
  obtain ⟨C,hC,hf⟩ := hs
  intro ε hε
  let R := (256:ℝ)^8 * 40^128 * A^31 * B^6 * C^4 / ε^128
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hv, hw, hf, to_cycle, ht.eventually (eventually_ge_atTop R),
    ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with X h1 h2 h3 h4 h5 h6 h7
  have hx : (2:ℝ) ≤ X := by exact_mod_cast h7
  have hY : (Y X:ℝ)^2 ≤ 8 * X := by
    have hh := Nat.sqrt_le' (2*X)
    have ha : 1 ≤ Nat.sqrt (2*X) := Nat.le_sqrt'.mpr (by omega)
    unfold Y
    exact_mod_cast (show (Nat.sqrt (2*X)+1)^2 ≤ 8*X by nlinarith only [hh,ha])
  have hu : (Y X:ℝ)^2 * ((4*X+1:ℕ):ℝ) ≤ 40 * (X:ℝ)^2 := by
    push_cast
    nlinarith only [hx, mul_le_mul_of_nonneg_right hY (by positivity : 0 ≤ 4*(X:ℝ)+1)]
  have hv0 : 0 ≤ fourth (signal X) := expect_nonneg fun _ _ => by positivity
  have hw0 : 0 ≤ 𝔼 s, (law X s)^2 := expect_nonneg fun _ _ => by positivity
  have hr := cycle_mean (fun _ f => cycle_split f) (fun _ f a b => slice_bound f a b) (signal X)
  have hs0 := box_fourier (spectral X) (signal X) _ h3
  exact compensate hA hB hC (by positivity) hε (by positivity) hw0 hv0 h6 hu h1 h2
    (cycle_scalar h4 hr hs0) h5

end Rect
end
