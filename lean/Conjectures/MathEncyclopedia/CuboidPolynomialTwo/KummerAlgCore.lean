import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCert
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Core Polynomial Identities for Kummer Compatibility

This module verifies the exact polynomial identities over ℚ linking Cantor reduction
formulas for P2-translation and doubling on FCurve to B_P2 and delta.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

/-! ### Algebraic Core Identities for `addP2` and `double` -/

def deg2A (s1 s2 v1 : ℚ) : ℚ :=
  s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16
def deg2B (s1 s2 v1 : ℚ) : ℚ :=
  -s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2
def p2A1 (s1 s2 v1 : ℚ) : ℚ :=
  2*s1 ^ 4 - s1 ^ 3*s2 + 28*s1 ^ 3 - 18*s1 ^ 2*s2 - 152*s1 ^ 2 + s1*s2 ^ 2 + 48*s1*s2 - 2*s1*v1 ^ 2 + 368*s1 + s2*v1 ^ 2 - 96*s2 + 4*v1 ^ 2 - 256
def p2A2 (s1 s2 v1 : ℚ) : ℚ :=
  4*s1 ^ 4 - 2*s1 ^ 3*s2 + 56*s1 ^ 3 - 36*s1 ^ 2*s2 - 320*s1 ^ 2 + 2*s1*s2 ^ 2 + 112*s1*s2 - 4*s1*v1 ^ 2 + 544*s1 - 4*s2 ^ 2 + 2*s2*v1 ^ 2 - 32*s2 + 8*v1 ^ 2 - 320
def p2A3 (s1 s2 v1 : ℚ) : ℚ :=
  8*s1 ^ 4 - 4*s1 ^ 3*s2 + 112*s1 ^ 3 - 72*s1 ^ 2*s2 - 672*s1 ^ 2 + 4*s1*s2 ^ 2 + 192*s1*s2 - 8*s1*v1 ^ 2 + 1216*s1 + 48*s2 ^ 2 + 4*s2*v1 ^ 2 - 128*s2 + 16*v1 ^ 2 - 768
def p2B1 (v1 v0 : ℚ) : ℚ := -4 * v1 - 2 * v0
def p2B2 (s1 s2 v1 v0 : ℚ) : ℚ := -2 * s2 * v1 - 2 * (s1 - 2) * v0
def p2B3 (s1 s2 v1 v0 : ℚ) : ℚ := -2 * s2 * v1 * (s1 - 2) - 2 * (s1 ^ 2 - 2 * s1 - s2) * v0

lemma addP2_deg2_s1_eq (s1 s2 v1 v0 w8 : ℚ)
    (hw8 : w8 ^ 2 = 64) (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    (w8 - 2 * v1 - v0) ^ 2 - (4 - 2 * s1 + s2) ^ 2 * (s1 + 18) = p2A1 s1 s2 v1 + w8 * p2B1 v1 v0 := by
  simp only [deg2A, deg2B] at hA hB
  unfold p2A1 p2B1
  have hw : w8 ^ 2 - 64 = 0 := by linarith
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  linear_combination (1) * hw + (1) * hc0 + (2) * hc1

lemma addP2_deg2_s2_eq (s1 s2 v1 v0 w8 : ℚ)
    (hw8 : w8 ^ 2 = 64) (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    4*s1 ^ 4 - 4*s1 ^ 3*s2 + 56*s1 ^ 3 + s1 ^ 2*s2 ^ 2 - 68*s1 ^ 2*s2 - 320*s1 ^ 2 + 22*s1*s2 ^ 2 + 208*s1*s2 + s1*v0 ^ 2 - 2*s1*v0*w8 - 4*s1*v1 ^ 2 + s1*w8 ^ 2 + 480*s1 - s2 ^ 3 - 20*s2 ^ 2 + 2*s2*v0*v1 + 4*s2*v1 ^ 2 - 2*s2*v1*w8 - 112*s2 - 2*v0 ^ 2 + 4*v0*w8 + 8*v1 ^ 2 - 2*w8 ^ 2 - 192 = p2A2 s1 s2 v1 + w8 * p2B2 s1 s2 v1 v0 := by
  simp only [deg2A, deg2B] at hA hB
  unfold p2A2 p2B2
  have hw : w8 ^ 2 - 64 = 0 := by linarith
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  linear_combination (s1 - 2) * hw + (s1 - 2) * hc0 + (s2) * hc1

lemma addP2_deg2_k3_eq (s1 s2 v1 v0 w8 : ℚ)
    (hw8 : w8 ^ 2 = 64) (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    let d := 4 - 2 * s1 + s2
    let N := w8 - 2 * v1 - v0
    let s1w := N ^ 2 - d ^ 2 * (s1 + 18)
    let s2w := 4*s1 ^ 4 - 4*s1 ^ 3*s2 + 56*s1 ^ 3 + s1 ^ 2*s2 ^ 2 - 68*s1 ^ 2*s2 - 320*s1 ^ 2 + 22*s1*s2 ^ 2 + 208*s1*s2 + s1*v0 ^ 2 - 2*s1*v0*w8 - 4*s1*v1 ^ 2 + s1*w8 ^ 2 + 480*s1 - s2 ^ 3 - 20*s2 ^ 2 + 2*s2*v0*v1 + 4*s2*v1 ^ 2 - 2*s2*v1*w8 - 112*s2 - 2*v0 ^ 2 + 4*v0*w8 + 8*v1 ^ 2 - 2*w8 ^ 2 - 192
    let v1w := -N * s1w + d ^ 2 * (s1 * N - d * v1)
    v1w ^ 2 - (s1w ^ 3 + 16 * d ^ 2 * s1w ^ 2 - d ^ 2 * s1w * s2w - 48 * d ^ 4 * s1w + 48 * d ^ 6) =
      d ^ 4 * (p2A3 s1 s2 v1 + w8 * p2B3 s1 s2 v1 v0) := by
  intro d N s1w s2w v1w
  simp only [deg2A, deg2B] at hA hB
  unfold p2A3 p2B3
  dsimp only [v1w, s1w, s2w, N, d]
  have hw : w8 ^ 2 - 64 = 0 := by linarith
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  have hd2 : (4 - 2 * s1 + s2) ^ 2 * (
      (4*s1 ^ 4 - 4*s1 ^ 3*s2 - 24*s1 ^ 3 + s1 ^ 2*s2 ^ 2 + 12*s1 ^ 2*s2 + 48*s1 ^ 2 + 2*s1*s2 ^ 2 - 32*s1 - s2 ^ 3 - 8*s2 ^ 2 - 16*s2) * (w8 ^ 2 - 64) +
      (4*s1 ^ 4 - 4*s1 ^ 3*s2 - 24*s1 ^ 3 + s1 ^ 2*s2 ^ 2 + 12*s1 ^ 2*s2 + 48*s1 ^ 2 + 2*s1*s2 ^ 2 - 32*s1 - s2 ^ 3 - 8*s2 ^ 2 - 16*s2) * (v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2)) +
      (4*s1 ^ 3*s2 - 4*s1 ^ 2*s2 ^ 2 - 24*s1 ^ 2*s2 + s1*s2 ^ 3 + 16*s1*s2 ^ 2 + 48*s1*s2 - 2*s2 ^ 3 - 16*s2 ^ 2 - 32*s2) * (2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16))) = 0 := by
    rw [hw, hc0, hc1]; ring
  linear_combination hd2

lemma addP2_deg2_biquad_core (s1 s2 v1 v0 : ℚ)
    (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    let d := 4 - 2 * s1 + s2
    let kp : Fin 4 → ℚ := vec4 (d ^ 2) (p2A1 s1 s2 v1 + 8 * p2B1 v1 v0) (p2A2 s1 s2 v1 + 8 * p2B2 s1 s2 v1 v0) (p2A3 s1 s2 v1 + 8 * p2B3 s1 s2 v1 v0)
    let km : Fin 4 → ℚ := vec4 (d ^ 2) (p2A1 s1 s2 v1 - 8 * p2B1 v1 v0) (p2A2 s1 s2 v1 - 8 * p2B2 s1 s2 v1 v0) (p2A3 s1 s2 v1 - 8 * p2B3 s1 s2 v1 v0)
    let k : Fin 4 → ℚ := vec4 1 s1 s2 (v1 ^ 2 - (s1 ^ 3 + 16 * s1 ^ 2 - s1 * s2 - 48 * s1 + 48))
    ∀ i j : Fin 4, kp i * km j + kp j * km i = 2 * d ^ 2 * B_P2 i j k := by
  intro d kp km k i j
  have hv10 : v1 * v0 = deg2A s1 s2 v1 / 2 := by linarith
  have hAB : ∀ (a1 a2 p1 q1 p2 q2 : ℚ),
      (a1 + 8 * (p1 * v1 + q1 * v0)) * (a2 - 8 * (p2 * v1 + q2 * v0)) +
      (a2 + 8 * (p2 * v1 + q2 * v0)) * (a1 - 8 * (p1 * v1 + q1 * v0)) =
      2 * (a1 * a2 - 64 * (p1 * p2 * v1 ^ 2 + (p1 * q2 + p2 * q1) * (deg2A s1 s2 v1 / 2) + q1 * q2 * deg2B s1 s2 v1)) := by
    intro a1 a2 p1 q1 p2 q2
    have h : (p1 * v1 + q1 * v0) * (p2 * v1 + q2 * v0) = p1 * p2 * v1 ^ 2 + (p1 * q2 + p2 * q1) * (v1 * v0) + q1 * q2 * v0 ^ 2 := by ring
    rw [← hv10, ← hB]
    ring
  have hsym : ∀ a b : Fin 4, kp a * km b + kp b * km a = 2 * d ^ 2 * B_P2 a b k → kp b * km a + kp a * km b = 2 * d ^ 2 * B_P2 b a k := by
    intro a b h; rw [B_P2_symm b a k, add_comm]; exact h
  have h00 : kp 0 * km 0 + kp 0 * km 0 = 2 * d ^ 2 * B_P2 0 0 k := by
    dsimp only [kp, km, k, d, B_P2, vec4]; ring
  have h01 : kp 0 * km 1 + kp 1 * km 0 = 2 * d ^ 2 * B_P2 0 1 k := by
    dsimp only [kp, km, k, d, p2A1, p2B1, B_P2, vec4]; ring
  have h02 : kp 0 * km 2 + kp 2 * km 0 = 2 * d ^ 2 * B_P2 0 2 k := by
    dsimp only [kp, km, k, d, p2A2, p2B2, B_P2, vec4]; ring
  have h03 : kp 0 * km 3 + kp 3 * km 0 = 2 * d ^ 2 * B_P2 0 3 k := by
    dsimp only [kp, km, k, d, p2A3, p2B3, B_P2, vec4]; ring
  have h11 : kp 1 * km 1 + kp 1 * km 1 = 2 * d ^ 2 * B_P2 1 1 k := by
    have hstep := hAB (p2A1 s1 s2 v1) (p2A1 s1 s2 v1) (-4) (-2) (-4) (-2)
    have h1 : kp 1 * km 1 + kp 1 * km 1 = 2 * (p2A1 s1 s2 v1 * p2A1 s1 s2 v1 - 64 * ((-4) * (-4) * v1 ^ 2 + ((-4) * (-2) + (-4) * (-2)) * (deg2A s1 s2 v1 / 2) + (-2) * (-2) * deg2B s1 s2 v1)) := by
      rw [← hstep]; dsimp only [kp, km, p2B1, p2B2, p2B3, vec4]; ring
    rw [h1]; dsimp only [d, k, p2A1, p2A2, p2A3, deg2A, deg2B, B_P2, vec4]; ring
  have h12 : kp 1 * km 2 + kp 2 * km 1 = 2 * d ^ 2 * B_P2 1 2 k := by
    have hstep := hAB (p2A1 s1 s2 v1) (p2A2 s1 s2 v1) (-4) (-2) (-2 * s2) (-2 * (s1 - 2))
    have h1 : kp 1 * km 2 + kp 2 * km 1 = 2 * (p2A1 s1 s2 v1 * p2A2 s1 s2 v1 - 64 * ((-4) * (-2 * s2) * v1 ^ 2 + ((-4) * (-2 * (s1 - 2)) + (-2 * s2) * (-2)) * (deg2A s1 s2 v1 / 2) + (-2) * (-2 * (s1 - 2)) * deg2B s1 s2 v1)) := by
      rw [← hstep]; dsimp only [kp, km, p2B1, p2B2, p2B3, vec4]; ring
    rw [h1]; dsimp only [d, k, p2A1, p2A2, p2A3, deg2A, deg2B, B_P2, vec4]; ring
  have h13 : kp 1 * km 3 + kp 3 * km 1 = 2 * d ^ 2 * B_P2 1 3 k := by
    have hstep := hAB (p2A1 s1 s2 v1) (p2A3 s1 s2 v1) (-4) (-2) (-2 * s2 * (s1 - 2)) (-2 * (s1 ^ 2 - 2 * s1 - s2))
    have h1 : kp 1 * km 3 + kp 3 * km 1 = 2 * (p2A1 s1 s2 v1 * p2A3 s1 s2 v1 - 64 * ((-4) * (-2 * s2 * (s1 - 2)) * v1 ^ 2 + ((-4) * (-2 * (s1 ^ 2 - 2 * s1 - s2)) + (-2 * s2 * (s1 - 2)) * (-2)) * (deg2A s1 s2 v1 / 2) + (-2) * (-2 * (s1 ^ 2 - 2 * s1 - s2)) * deg2B s1 s2 v1)) := by
      rw [← hstep]; dsimp only [kp, km, p2B1, p2B2, p2B3, vec4]; ring
    rw [h1]; dsimp only [d, k, p2A1, p2A2, p2A3, deg2A, deg2B, B_P2, vec4]; ring
  have h22 : kp 2 * km 2 + kp 2 * km 2 = 2 * d ^ 2 * B_P2 2 2 k := by
    have hstep := hAB (p2A2 s1 s2 v1) (p2A2 s1 s2 v1) (-2 * s2) (-2 * (s1 - 2)) (-2 * s2) (-2 * (s1 - 2))
    have h1 : kp 2 * km 2 + kp 2 * km 2 = 2 * (p2A2 s1 s2 v1 * p2A2 s1 s2 v1 - 64 * ((-2 * s2) * (-2 * s2) * v1 ^ 2 + ((-2 * s2) * (-2 * (s1 - 2)) + (-2 * s2) * (-2 * (s1 - 2))) * (deg2A s1 s2 v1 / 2) + (-2 * (s1 - 2)) * (-2 * (s1 - 2)) * deg2B s1 s2 v1)) := by
      rw [← hstep]; dsimp only [kp, km, p2B1, p2B2, p2B3, vec4]; ring
    rw [h1]; dsimp only [d, k, p2A1, p2A2, p2A3, deg2A, deg2B, B_P2, vec4]; ring
  have h23 : kp 2 * km 3 + kp 3 * km 2 = 2 * d ^ 2 * B_P2 2 3 k := by
    have hstep := hAB (p2A2 s1 s2 v1) (p2A3 s1 s2 v1) (-2 * s2) (-2 * (s1 - 2)) (-2 * s2 * (s1 - 2)) (-2 * (s1 ^ 2 - 2 * s1 - s2))
    have h1 : kp 2 * km 3 + kp 3 * km 2 = 2 * (p2A2 s1 s2 v1 * p2A3 s1 s2 v1 - 64 * ((-2 * s2) * (-2 * s2 * (s1 - 2)) * v1 ^ 2 + ((-2 * s2) * (-2 * (s1 ^ 2 - 2 * s1 - s2)) + (-2 * s2 * (s1 - 2)) * (-2 * (s1 - 2))) * (deg2A s1 s2 v1 / 2) + (-2 * (s1 - 2)) * (-2 * (s1 ^ 2 - 2 * s1 - s2)) * deg2B s1 s2 v1)) := by
      rw [← hstep]; dsimp only [kp, km, p2B1, p2B2, p2B3, vec4]; ring
    rw [h1]; dsimp only [d, k, p2A1, p2A2, p2A3, deg2A, deg2B, B_P2, vec4]; ring
  have h33 : kp 3 * km 3 + kp 3 * km 3 = 2 * d ^ 2 * B_P2 3 3 k := by
    have hstep := hAB (p2A3 s1 s2 v1) (p2A3 s1 s2 v1) (-2 * s2 * (s1 - 2)) (-2 * (s1 ^ 2 - 2 * s1 - s2)) (-2 * s2 * (s1 - 2)) (-2 * (s1 ^ 2 - 2 * s1 - s2))
    have h1 : kp 3 * km 3 + kp 3 * km 3 = 2 * (p2A3 s1 s2 v1 * p2A3 s1 s2 v1 - 64 * ((-2 * s2 * (s1 - 2)) * (-2 * s2 * (s1 - 2)) * v1 ^ 2 + ((-2 * s2 * (s1 - 2)) * (-2 * (s1 ^ 2 - 2 * s1 - s2)) + (-2 * s2 * (s1 - 2)) * (-2 * (s1 ^ 2 - 2 * s1 - s2))) * (deg2A s1 s2 v1 / 2) + (-2 * (s1 ^ 2 - 2 * s1 - s2)) * (-2 * (s1 ^ 2 - 2 * s1 - s2)) * deg2B s1 s2 v1)) := by
      rw [← hstep]; dsimp only [kp, km, p2B1, p2B2, p2B3, vec4]; ring
    rw [h1]; dsimp only [d, k, p2A1, p2A2, p2A3, deg2A, deg2B, B_P2, vec4]; ring
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 0, 3 => exact h03
  | 1, 0 => exact hsym 0 1 h01
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 1, 3 => exact h13
  | 2, 0 => exact hsym 0 2 h02
  | 2, 1 => exact hsym 1 2 h12
  | 2, 2 => exact h22
  | 2, 3 => exact h23
  | 3, 0 => exact hsym 0 3 h03
  | 3, 1 => exact hsym 1 3 h13
  | 3, 2 => exact hsym 2 3 h23
  | 3, 3 => exact h33

def dblDet (s1 s2 v1 v0 : ℚ) : ℚ := 4 * (s1 * v0 * v1 + s2 * v1 ^ 2 + v0 ^ 2)
def dblR1Num (s1 s2 v1 v0 : ℚ) : ℚ :=
  -2*s1 ^ 3*v1 + 6*s1 ^ 2*v0 - 32*s1 ^ 2*v1 + 8*s1*s2*v1 + 64*s1*v0 + 96*s1*v1 - 4*s2*v0 + 64*s2*v1 - 96*v0 + 2*v1 ^ 3 - 96*v1
def dblR0Num (s1 s2 v1 v0 : ℚ) : ℚ :=
  2*s1 ^ 4*v1 + 2*s1 ^ 3*v0 + 32*s1 ^ 3*v1 - 2*s1 ^ 2*s2*v1 + 32*s1 ^ 2*v0 - 96*s1 ^ 2*v1 - 8*s1*s2*v0 - 96*s1*v0 - 2*s1*v1 ^ 3 + 96*s1*v1 - 4*s2 ^ 2*v1 - 64*s2*v0 - 96*s2*v1 - 2*v0*v1 ^ 2 + 96*v0
def dblNL (s1 s2 v1 : ℚ) : ℚ :=
  let L1 := 3 * s1 ^ 2 + 32 * s1 - 2 * s2 - 48
  let L0 := s1 ^ 3 + 16 * s1 ^ 2 - 4 * s1 * s2 - 48 * s1 - 32 * s2 - v1 ^ 2 + 48
  L0 ^ 2 + s1 * L0 * L1 + s2 * L1 ^ 2
def dblQRem (s1 s2 v1 r0 r1 : ℚ) : ℚ :=
  6*r0*r1*s1 ^ 2 + 64*r0*r1*s1 - 6*r0*r1*s2 - 96*r0*r1 + 2*r0*v1 + 6*r1 ^ 2*s1*s2 + 64*r1 ^ 2*s2 + r1 ^ 2*v1 ^ 2 - 48*r1 ^ 2 - 2*r1*s1*v1 - 32*r1*v1 + s1 ^ 2 + 32*s1 + 2*s2 + 304

lemma double_deg2_delta_0 (s1 s2 v1 v0 : ℚ)
    (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    let _det := dblDet s1 s2 v1 v0
    let r1n := dblR1Num s1 s2 v1 v0
    let _r0n := dblR0Num s1 s2 v1 v0
    let k : Fin 4 → ℚ := vec4 1 s1 s2 (v1 ^ 2 - (s1 ^ 3 + 16 * s1 ^ 2 - s1 * s2 - 48 * s1 + 48))
    delta 0 k = r1n ^ 2 := by
  intro _det r1n _r0n k
  have helim : deg2A s1 s2 v1 ^ 2 - 4 * v1 ^ 2 * deg2B s1 s2 v1 = 0 := by
    rw [← hA, ← hB]; ring
  simp only [deg2A, deg2B] at hA hB helim
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  dsimp only [r1n, k, dblR1Num, delta, vec4]
  linear_combination (-36*s1 ^ 4 - 768*s1 ^ 3 + 48*s1 ^ 2*s2 - 2944*s1 ^ 2 + 512*s1*s2 + 12288*s1 - 16*s2 ^ 2 - 768*s2 - 9216) * hc0 + (12*s1 ^ 5 + 320*s1 ^ 4 - 56*s1 ^ 3*s2 + 1280*s1 ^ 3 - 1024*s1 ^ 2*s2 - 12*s1 ^ 2*v1 ^ 2 - 8640*s1 ^ 2 + 32*s1*s2 ^ 2 - 2944*s1*s2 - 128*s1*v1 ^ 2 + 15360*s1 + 256*s2 ^ 2 + 8*s2*v1 ^ 2 + 5760*s2 + 192*v1 ^ 2 - 9216) * hc1 + (8*s1) * helim

lemma double_deg2_delta_1 (s1 s2 v1 v0 : ℚ)
    (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    let det := dblDet s1 s2 v1 v0
    let r1n := dblR1Num s1 s2 v1 v0
    let r0n := dblR0Num s1 s2 v1 v0
    let k : Fin 4 → ℚ := vec4 1 s1 s2 (v1 ^ 2 - (s1 ^ 3 + 16 * s1 ^ 2 - s1 * s2 - 48 * s1 + 48))
    delta 1 k = det ^ 2 - 2 * r1n * r0n := by
  intro det r1n r0n k
  have helim : deg2A s1 s2 v1 ^ 2 - 4 * v1 ^ 2 * deg2B s1 s2 v1 = 0 := by
    rw [← hA, ← hB]; ring
  simp only [deg2A, deg2B] at hA hB helim
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  dsimp only [det, r1n, r0n, k, dblDet, dblR1Num, dblR0Num, delta, vec4]
  linear_combination (24*s1 ^ 5 + 640*s1 ^ 4 - 96*s1 ^ 3*s2 + 2560*s1 ^ 3 - 1792*s1 ^ 2*s2 - 40*s1 ^ 2*v1 ^ 2 - 17280*s1 ^ 2 + 32*s1*s2 ^ 2 - 6656*s1*s2 - 32*s1*v0*v1 - 256*s1*v1 ^ 2 + 30720*s1 + 256*s2 ^ 2 - 32*s2*v1 ^ 2 + 12288*s2 - 16*v0 ^ 2 + 384*v1 ^ 2 - 18432) * hc0 + (8*s1 ^ 6 + 192*s1 ^ 5 + 28*s1 ^ 4*s2 + 640*s1 ^ 4 + 768*s1 ^ 3*s2 - 4*s1 ^ 3*v1 ^ 2 - 2880*s1 ^ 3 - 112*s1 ^ 2*s2 ^ 2 + 1792*s1 ^ 2*s2 - 1536*s1*s2 ^ 2 - 56*s1*s2*v1 ^ 2 - 16512*s1*s2 - 192*s1*v1 ^ 2 + 9216*s1 + 16*s2 ^ 3 - 3328*s2 ^ 2 - 256*s2*v1 ^ 2 + 21504*s2 - 4*v1 ^ 4 + 384*v1 ^ 2 - 9216) * hc1 + (4*s1 ^ 2 + 16*s2) * helim

lemma double_deg2_delta_2 (s1 s2 v1 v0 : ℚ)
    (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    let det := dblDet s1 s2 v1 v0
    let r1n := dblR1Num s1 s2 v1 v0
    let r0n := dblR0Num s1 s2 v1 v0
    let k : Fin 4 → ℚ := vec4 1 s1 s2 (v1 ^ 2 - (s1 ^ 3 + 16 * s1 ^ 2 - s1 * s2 - 48 * s1 + 48))
    delta 2 k = -(2 * s1 + 16) * det ^ 2 + 2 * v1 * det * r1n + r0n ^ 2 := by
  intro det r1n r0n k
  have helim : deg2A s1 s2 v1 ^ 2 - 4 * v1 ^ 2 * deg2B s1 s2 v1 = 0 := by
    rw [← hA, ← hB]; ring
  simp only [deg2A, deg2B] at hA hB helim
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  dsimp only [det, r1n, r0n, k, dblDet, dblR1Num, dblR0Num, delta, vec4]
  linear_combination (-4*s1 ^ 6 - 128*s1 ^ 5 - 640*s1 ^ 4 + 8*s1 ^ 3*v1 ^ 2 + 5760*s1 ^ 3 + 16*s1 ^ 2*v0*v1 + 128*s1 ^ 2*v1 ^ 2 - 15360*s1 ^ 2 + 32*s1*s2*v1 ^ 2 + 32*s1*v0 ^ 2 - 384*s1*v1 ^ 2 + 18432*s1 + 32*s2*v0*v1 + 256*v0 ^ 2 + 768*v0*v1 - 20*v1 ^ 4 + 1152*v1 ^ 2 - 9216) * hc0 + (-4*s1 ^ 7 - 128*s1 ^ 6 + 12*s1 ^ 5*s2 - 640*s1 ^ 5 + 320*s1 ^ 4*s2 + 16*s1 ^ 4*v1 ^ 2 + 5760*s1 ^ 4 - 8*s1 ^ 3*s2 ^ 2 + 1280*s1 ^ 3*s2 + 256*s1 ^ 3*v1 ^ 2 - 15360*s1 ^ 3 - 128*s1 ^ 2*s2 ^ 2 - 36*s1 ^ 2*s2*v1 ^ 2 - 8640*s1 ^ 2*s2 - 768*s1 ^ 2*v1 ^ 2 + 18432*s1 ^ 2 + 384*s1*s2 ^ 2 - 384*s1*s2*v1 ^ 2 + 15360*s1*s2 - 12*s1*v1 ^ 4 + 768*s1*v1 ^ 2 - 9216*s1 + 24*s2 ^ 2*v1 ^ 2 - 384*s2 ^ 2 + 576*s2*v1 ^ 2 - 9216*s2) * hc1 + (-4*s1 ^ 3 - 64*s1 ^ 2 + 192*s1 + 8*v1 ^ 2 - 384) * helim

lemma double_deg2_delta_3 (s1 s2 v1 v0 : ℚ)
    (hA : 2 * v1 * v0 = deg2A s1 s2 v1) (hB : v0 ^ 2 = deg2B s1 s2 v1) :
    let det := dblDet s1 s2 v1 v0
    let r1n := dblR1Num s1 s2 v1 v0
    let r0n := dblR0Num s1 s2 v1 v0
    let k : Fin 4 → ℚ := vec4 1 s1 s2 (v1 ^ 2 - (s1 ^ 3 + 16 * s1 ^ 2 - s1 * s2 - 48 * s1 + 48))
    let NL := dblNL s1 s2 v1
    delta 3 k = NL ^ 2 - 2 * v1 * r1n * NL - (4 * s1 + 32) * det * NL +
      (6 * s1 ^ 2 + 64 * s1 - 6 * s2 - 96) * r0n * r1n + 2 * v1 * r0n * det +
      (6 * s1 * s2 + 64 * s2 + v1 ^ 2 - 48) * r1n ^ 2 - (2 * s1 + 32) * v1 * r1n * det +
      (s1 ^ 2 + 32 * s1 + 2 * s2 + 304) * det ^ 2 := by
  intro det r1n r0n k NL
  have helim : deg2A s1 s2 v1 ^ 2 - 4 * v1 ^ 2 * deg2B s1 s2 v1 = 0 := by
    rw [← hA, ← hB]; ring
  simp only [deg2A, deg2B] at hA hB helim
  have hc0 : v0 ^ 2 - (-s1 ^ 3*s2 - 16*s1 ^ 2*s2 + 2*s1*s2 ^ 2 + 48*s1*s2 + 16*s2 ^ 2 + s2*v1 ^ 2 - 48*s2) = 0 := by linarith
  have hc1 : 2 * v1 * v0 - (s1 ^ 4 + 16*s1 ^ 3 - 3*s1 ^ 2*s2 - 48*s1 ^ 2 - 32*s1*s2 - s1*v1 ^ 2 + 48*s1 + s2 ^ 2 + 48*s2 - 16) = 0 := by linarith
  dsimp only [det, r1n, r0n, k, NL, dblDet, dblR1Num, dblR0Num, dblNL, delta, vec4]
  linear_combination (-8*s1 ^ 7 - 384*s1 ^ 6 - 4992*s1 ^ 5 - 256*s1 ^ 4*s2 - 60*s1 ^ 4*v1 ^ 2 + 6208*s1 ^ 4 - 48*s1 ^ 3*s2 ^ 2 - 12032*s1 ^ 3*s2 - 1152*s1 ^ 3*v1 ^ 2 + 282624*s1 ^ 3 + 256*s1 ^ 2*s2 ^ 2 + 120*s1 ^ 2*s2*v1 ^ 2 - 124288*s1 ^ 2*s2 - 16*s1 ^ 2*v0 ^ 2 - 2176*s1 ^ 2*v1 ^ 2 - 743424*s1 ^ 2 + 96*s1*s2 ^ 3 + 21760*s1*s2 ^ 2 - 32*s1*s2*v0*v1 + 1536*s1*s2*v1 ^ 2 + 61440*s1*s2 - 512*s1*v0 ^ 2 - 1536*s1*v0*v1 + 64*s1*v1 ^ 4 + 2304*s1*v1 ^ 2 + 626688*s1 + 512*s2 ^ 3 - 32*s2 ^ 2*v1 ^ 2 + 90112*s2 ^ 2 - 32*s2*v0 ^ 2 + 3712*s2*v1 ^ 2 + 79872*s2 - 4864*v0 ^ 2 + 16*v0*v1 ^ 3 - 13056*v0*v1 + 384*v1 ^ 4 - 15360*v1 ^ 2 - 147456) * hc0 + (32*s1 ^ 8 + 1248*s1 ^ 7 - 138*s1 ^ 6*s2 + 12992*s1 ^ 6 - 4352*s1 ^ 5*s2 - 62*s1 ^ 5*v1 ^ 2 - 2912*s1 ^ 5 + 176*s1 ^ 4*s2 ^ 2 - 35040*s1 ^ 4*s2 - 1472*s1 ^ 4*v1 ^ 2 - 291840*s1 ^ 4 + 3712*s1 ^ 3*s2 ^ 2 + 124*s1 ^ 3*s2*v1 ^ 2 + 9280*s1 ^ 3*s2 - 5312*s1 ^ 3*v1 ^ 2 + 1004544*s1 ^ 3 - 120*s1 ^ 2*s2 ^ 3 + 12288*s1 ^ 2*s2 ^ 2 + 2048*s1 ^ 2*s2*v1 ^ 2 + 422400*s1 ^ 2*s2 + 30*s1 ^ 2*v1 ^ 4 + 25536*s1 ^ 2*v1 ^ 2 - 1442304*s1 ^ 2 - 1280*s1*s2 ^ 3 - 32*s1*s2 ^ 2*v1 ^ 2 - 53760*s1*s2 ^ 2 + 6464*s1*s2*v1 ^ 2 - 869376*s1*s2 + 256*s1*v1 ^ 4 - 32256*s1*v1 ^ 2 + 958464*s1 + 32*s2 ^ 4 + 1920*s2 ^ 3 - 128*s2 ^ 2*v1 ^ 2 + 43008*s2 ^ 2 + 8*s2*v1 ^ 4 - 12672*s2*v1 ^ 2 + 516096*s2 - 96*v1 ^ 4 + 9216*v1 ^ 2 - 221184) * hc1 + (17*s1 ^ 4 + 384*s1 ^ 3 - 24*s1 ^ 2*s2 + 1376*s1 ^ 2 - 256*s1*s2 - 16*s1*v1 ^ 2 - 5760*s1 + 16*s2 ^ 2 + 384*s2 - 128*v1 ^ 2 + 6144) * helim

lemma addP2_deg2_u2zero_core (c v1 : ℚ) (_hc2 : 2 - c ≠ 0)
    (hrel : c ^ 4 + 18*c ^ 3 - 12*c ^ 2 - c*v1 ^ 2 + 24*c + 2*v1 ^ 2 - 16*v1 + 32 = 0) :
    let d2 := 2 - c
    let s1n := -c ^ 3 - 16*c ^ 2 + 76*c + v1 ^ 2 - 24*v1 + 64
    let s2n := c ^ 4 + 16*c ^ 3 - 48*c ^ 2 - c*v1 ^ 2 + 112*c + 4*v1 ^ 2 - 48*v1 + 112
    let v1n := -(12 - v1) * s1n + d2 ^ 2 * ((c + 2) * (12 - v1) - d2 * v1)
    let k3n := 4*c ^ 6 + 52*c ^ 5 - 400*c ^ 4 - 4*c ^ 3*v1 ^ 2 + 1056*c ^ 3 + 28*c ^ 2*v1 ^ 2 - 96*c ^ 2*v1 - 1280*c ^ 2 - 64*c*v1 ^ 2 + 384*c*v1 + 320*c + 48*v1 ^ 2 - 384*v1 + 512
    let kp : Fin 4 → ℚ := vec4 (d2 ^ 4) (d2 ^ 2 * s1n) (d2 ^ 2 * s2n) k3n
    let km : Fin 4 → ℚ := vec4 0 1 c (c ^ 2)
    let k : Fin 4 → ℚ := vec4 1 (c + 2) (2 * c) (v1 ^ 2 - ((c + 2) ^ 3 + 16 * (c + 2) ^ 2 - 2 * c * (c + 2) - 48 * (c + 2) + 48))
    (v1n ^ 2 - (s1n ^ 3 + 16 * d2 ^ 2 * s1n ^ 2 - d2 ^ 2 * s1n * s2n - 48 * d2 ^ 4 * s1n + 48 * d2 ^ 6) = d2 ^ 2 * k3n) ∧
    (∀ i j : Fin 4, 128 * (kp i * km j + kp j * km i) = d2 ^ 4 * B_P2 i j k) := by
  intro d2 s1n s2n v1n k3n kp km k
  refine ⟨by dsimp only [v1n, s1n, s2n, k3n, d2]; ring, ?_⟩
  intro i j
  have hsym : ∀ a b : Fin 4, 128 * (kp a * km b + kp b * km a) = d2 ^ 4 * B_P2 a b k → 128 * (kp b * km a + kp a * km b) = d2 ^ 4 * B_P2 b a k := by
    intro a b h; rw [B_P2_symm b a k, add_comm]; exact h
  have h00 : 128 * (kp 0 * km 0 + kp 0 * km 0) = d2 ^ 4 * B_P2 0 0 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    ring
  have h01 : 128 * (kp 0 * km 1 + kp 1 * km 0) = d2 ^ 4 * B_P2 0 1 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    ring
  have h02 : 128 * (kp 0 * km 2 + kp 2 * km 0) = d2 ^ 4 * B_P2 0 2 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    ring
  have h03 : 128 * (kp 0 * km 3 + kp 3 * km 0) = d2 ^ 4 * B_P2 0 3 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    ring
  have h11 : 128 * (kp 1 * km 1 + kp 1 * km 1) = d2 ^ 4 * B_P2 1 1 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    linear_combination (-c ^ 6 - 14*c ^ 5 + 80*c ^ 4 + c ^ 3*v1 ^ 2 - 144*c ^ 3 - 6*c ^ 2*v1 ^ 2 - 16*c ^ 2*v1 + 496*c ^ 2 + 12*c*v1 ^ 2 + 64*c*v1 - 1504*c - 8*v1 ^ 2 - 64*v1 + 1408) * hrel
  have h12 : 128 * (kp 1 * km 2 + kp 2 * km 1) = d2 ^ 4 * B_P2 1 2 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    linear_combination (-2*c ^ 6 - 28*c ^ 5 + 160*c ^ 4 + 2*c ^ 3*v1 ^ 2 - 96*c ^ 3 - 12*c ^ 2*v1 ^ 2 - 32*c ^ 2*v1 - 160*c ^ 2 + 24*c*v1 ^ 2 + 128*c*v1 - 704*c - 16*v1 ^ 2 - 128*v1 + 1280) * hrel
  have h13 : 128 * (kp 1 * km 3 + kp 3 * km 1) = d2 ^ 4 * B_P2 1 3 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    linear_combination (-4*c ^ 6 - 56*c ^ 5 + 512*c ^ 4 + 4*c ^ 3*v1 ^ 2 - 1344*c ^ 3 - 24*c ^ 2*v1 ^ 2 - 64*c ^ 2*v1 + 1984*c ^ 2 + 48*c*v1 ^ 2 + 256*c*v1 - 2944*c - 32*v1 ^ 2 - 256*v1 + 2560) * hrel
  have h22 : 128 * (kp 2 * km 2 + kp 2 * km 2) = d2 ^ 4 * B_P2 2 2 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    linear_combination (-4*c ^ 6 - 56*c ^ 5 + 320*c ^ 4 + 4*c ^ 3*v1 ^ 2 + 192*c ^ 3 - 24*c ^ 2*v1 ^ 2 - 64*c ^ 2*v1 - 2624*c ^ 2 + 48*c*v1 ^ 2 + 256*c*v1 + 3200*c - 32*v1 ^ 2 - 256*v1 - 512) * hrel
  have h23 : 128 * (kp 2 * km 3 + kp 3 * km 2) = d2 ^ 4 * B_P2 2 3 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    linear_combination (-8*c ^ 6 - 112*c ^ 5 + 1024*c ^ 4 + 8*c ^ 3*v1 ^ 2 - 1920*c ^ 3 - 48*c ^ 2*v1 ^ 2 - 128*c ^ 2*v1 - 640*c ^ 2 + 96*c*v1 ^ 2 + 512*c*v1 + 3328*c - 64*v1 ^ 2 - 512*v1 - 1024) * hrel
  have h33 : 128 * (kp 3 * km 3 + kp 3 * km 3) = d2 ^ 4 * B_P2 3 3 k := by
    dsimp only [kp, km, k, s1n, s2n, k3n, d2, B_P2, vec4]
    linear_combination (-16*c ^ 6 - 224*c ^ 5 + 2816*c ^ 4 + 16*c ^ 3*v1 ^ 2 - 8448*c ^ 3 - 96*c ^ 2*v1 ^ 2 - 256*c ^ 2*v1 + 7936*c ^ 2 + 192*c*v1 ^ 2 + 1024*c*v1 + 512*c - 128*v1 ^ 2 - 1024*v1 - 2048) * hrel
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 0, 3 => exact h03
  | 1, 0 => exact hsym 0 1 h01
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 1, 3 => exact h13
  | 2, 0 => exact hsym 0 2 h02
  | 2, 1 => exact hsym 1 2 h12
  | 2, 2 => exact h22
  | 2, 3 => exact h23
  | 3, 0 => exact hsym 0 3 h03
  | 3, 1 => exact hsym 1 3 h13
  | 3, 2 => exact hsym 2 3 h23
  | 3, 3 => exact h33

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
