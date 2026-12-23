import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Ring.Parity

/- Mathematical reference: Taoyu Zhu, Linear Diophantine quadruples for an arithmetic progression,
   Git revision cb90d9b7bb90740d582bab6a845a22676956af96, Sections 2–5. -/

namespace CanonicalQuadruple
open Polynomial

private noncomputable def line (a b : ℤ) : ℤ[X] := C a * X + C b

def Solution (d b : ℤ) : Prop :=
  ∃ A B : Fin 4 → ℤ, (∀ i, A i≠0) ∧ Function.Injective (fun i => (A i,B i)) ∧
    (∀ g : ℕ, (g:ℤ)∣d → (∀ i, g∣(A i).natAbs) → g=1) ∧
    ∀ i j, i≠j → ∃ R : ℤ[X], line (A i) (B i) * line (A j) (B j) + line d b=R^2

private theorem certify (d b : ℤ) (A B : Fin 4 → ℤ) (R S : Fin 4 → Fin 4 → ℤ)
    (hA : ∀ i, A i ≠ 0) (hAB : Function.Injective (fun i => (A i,B i)))
    (hg : Nat.Coprime (A 0).natAbs (A 1).natAbs)
    (h : ∀ i j, i ≠ j →
      (A i*A j = R i j^2) ∧ (A i*B j+A j*B i+d = 2*R i j*S i j) ∧
        (B i*B j+b = S i j^2)) : Solution d b := by
  refine ⟨A,B,hA,hAB,?_,?_⟩
  · intro g _ had
    exact Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd (had 0) (had 1))
  · intro i j hij
    obtain ⟨h₂,h₁,h₀⟩ := h i j hij
    refine ⟨line (R i j) (S i j), ?_⟩
    calc
      _ = C (A i*A j)*X^2 + C (A i*B j+A j*B i+d)*X + C (B i*B j+b) := by
        simp only [line, map_add, map_mul]
        ring
      _ = _ := by rw [h₂,h₁,h₀]; simp only [line,map_pow,map_mul,map_ofNat]; ring

theorem translate {d b : ℤ} (h : Solution d b) (t : ℤ) : Solution d (b+d*t) := by
  obtain ⟨A,B,hA,hAB,hG,hR⟩ := h
  let E := Polynomial.eval₂RingHom C (line 1 t)
  have hline (a b : ℤ) : E (line a b) = line a (b+a*t) := by
    change (C a * X + C b).eval₂ C (line 1 t) = _
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    simp only [line,map_mul,map_add,map_one,one_mul]
    ring
  refine ⟨A,fun i => B i+A i*t,hA,?_,hG,?_⟩
  · intro i j e
    have hAi : A i=A j := congrArg Prod.fst e
    have he := congrArg Prod.snd e
    change B i+A i*t=B j+A j*t at he
    rw [hAi,add_left_inj] at he
    exact hAB (Prod.ext hAi he)
  · intro i j hij
    obtain ⟨R,hR⟩ := hR i j hij
    refine ⟨E R,?_⟩
    have he := congrArg E hR
    rw [map_add,map_mul,map_pow,hline,hline,hline] at he
    exact he


private theorem cert_3_1 : Solution 6 1 := by
  apply certify 6 1 ![4, 1, 1, 9] ![-2, -4, 0, -12]
    ![![0, -2, 2, 6], ![-2, 0, -1, -3], ![2, -1, 0, 3], ![6, -3, 3, 0]]
    ![![0, 3, 1, -5], ![3, 0, -1, 7], ![1, -1, 0, -1], ![-5, 7, -1, 0]] <;> decide


private theorem cert_5_1 : Solution 10 1 := by
  apply certify 10 1 ![9, 4, 1, 25] ![-4, -6, 0, -20]
    ![![0, -6, 3, 15], ![-6, 0, -2, -10], ![3, -2, 0, 5], ![15, -10, 5, 0]]
    ![![0, 5, 1, -9], ![5, 0, -1, 11], ![1, -1, 0, -1], ![-9, 11, -1, 0]] <;> decide


private theorem cert_5_9 : Solution 10 9 := by
  apply certify 10 9 ![9, 4, 25, 1] ![8, 2, 20, 0]
    ![![0, 6, 15, 3], ![6, 0, 10, 2], ![15, 10, 0, 5], ![3, 2, 5, 0]]
    ![![0, 5, 13, 3], ![5, 0, 7, 3], ![13, 7, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_7_1 : Solution 14 1 := by
  apply certify 14 1 ![16, 9, 1, 49] ![-6, -8, 0, -28]
    ![![0, -12, 4, 28], ![-12, 0, -3, -21], ![4, -3, 0, 7], ![28, -21, 7, 0]]
    ![![0, 7, 1, -13], ![7, 0, -1, 15], ![1, -1, 0, -1], ![-13, 15, -1, 0]] <;> decide


private theorem cert_7_9 : Solution 14 9 := by
  apply certify 14 9 ![16, 9, 49, 1] ![10, 4, 28, 0]
    ![![0, 12, 28, 4], ![12, 0, 21, 3], ![28, 21, 0, 7], ![4, 3, 7, 0]]
    ![![0, 7, 17, 3], ![7, 0, 11, 3], ![17, 11, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_7_11 : Solution 14 11 := by
  apply certify 14 11 ![25, 4, 9, 49] ![19, 2, 7, 35]
    ![![0, -10, 15, 35], ![-10, 0, -6, -14], ![15, -6, 0, 21], ![35, -14, 21, 0]]
    ![![0, -7, 12, 26], ![-7, 0, -5, -9], ![12, -5, 0, 16], ![26, -9, 16, 0]] <;> decide


private theorem cert_8_1 : Solution 16 1 := by
  apply certify 16 1 ![9, 1, 4, 16] ![-1, -3, 0, -8]
    ![![0, -3, 6, 12], ![-3, 0, -2, -4], ![6, -2, 0, 8], ![12, -4, 8, 0]]
    ![![0, 2, 1, -3], ![2, 0, -1, 5], ![1, -1, 0, -1], ![-3, 5, -1, 0]] <;> decide


private theorem cert_8_9 : Solution 16 9 := by
  apply certify 16 9 ![9, 1, 16, 4] ![5, -1, 8, 0]
    ![![0, 3, 12, 6], ![3, 0, 4, 2], ![12, 4, 0, 8], ![6, 2, 8, 0]]
    ![![0, 2, 7, 3], ![2, 0, 1, 3], ![7, 1, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_15_1 : Solution 30 1 := by
  apply certify 30 1 ![64, 49, 1, 225] ![-14, -16, 0, -60]
    ![![0, -56, 8, 120], ![-56, 0, -7, -105], ![8, -7, 0, 15], ![120, -105, 15, 0]]
    ![![0, 15, 1, -29], ![15, 0, -1, 31], ![1, -1, 0, -1], ![-29, 31, -1, 0]] <;> decide


private theorem cert_15_19 : Solution 30 19 := by
  apply certify 30 19 ![16, 1, 25, 9] ![10, -1, 15, 3]
    ![![0, 4, 20, 12], ![4, 0, 5, 3], ![20, 5, 0, 15], ![12, 3, 15, 0]]
    ![![0, 3, 13, 7], ![3, 0, 2, 4], ![13, 2, 0, 8], ![7, 4, 8, 0]] <;> decide


private theorem cert_21_1 : Solution 42 1 := by
  apply certify 42 1 ![121, 100, 1, 441] ![-20, -22, 0, -84]
    ![![0, -110, 11, 231], ![-110, 0, -10, -210], ![11, -10, 0, 21], ![231, -210, 21, 0]]
    ![![0, 21, 1, -41], ![21, 0, -1, 43], ![1, -1, 0, -1], ![-41, 43, -1, 0]] <;> decide


private theorem cert_21_25 : Solution 42 25 := by
  apply certify 42 25 ![64, 1, 81, 49] ![38, 0, 48, 28]
    ![![0, 8, 72, 56], ![8, 0, 9, 7], ![72, 9, 0, 63], ![56, 7, 63, 0]]
    ![![0, 5, 43, 33], ![5, 0, 5, 5], ![43, 5, 0, 37], ![33, 5, 37, 0]] <;> decide


private theorem cert_21_37 : Solution 42 37 := by
  apply certify 42 37 ![25, 4, 49, 9] ![22, 2, 42, 6]
    ![![0, 10, 35, 15], ![10, 0, 14, 6], ![35, 14, 0, 21], ![15, 6, 21, 0]]
    ![![0, 9, 31, 13], ![9, 0, 11, 7], ![31, 11, 0, 17], ![13, 7, 17, 0]] <;> decide


private theorem cert_24_1 : Solution 48 1 := by
  apply certify 48 1 ![49, 25, 4, 144] ![-5, -7, 0, -24]
    ![![0, -35, 14, 84], ![-35, 0, -10, -60], ![14, -10, 0, 24], ![84, -60, 24, 0]]
    ![![0, 6, 1, -11], ![6, 0, -1, 13], ![1, -1, 0, -1], ![-11, 13, -1, 0]] <;> decide


private theorem cert_24_25 : Solution 48 25 := by
  apply certify 48 25 ![25, 1, 16, 36] ![12, -2, 8, 12]
    ![![0, -5, 20, 30], ![-5, 0, -4, -6], ![20, -4, 0, 24], ![30, -6, 24, 0]]
    ![![0, -1, 11, 13], ![-1, 0, -3, 1], ![11, -3, 0, 11], ![13, 1, 11, 0]] <;> decide


private theorem cert_35_1 : Solution 70 1 := by
  apply certify 70 1 ![324, 289, 1, 1225] ![-34, -36, 0, -140]
    ![![0, -306, 18, 630], ![-306, 0, -17, -595], ![18, -17, 0, 35], ![630, -595, 35, 0]]
    ![![0, 35, 1, -69], ![35, 0, -1, 71], ![1, -1, 0, -1], ![-69, 71, -1, 0]] <;> decide


private theorem cert_35_9 : Solution 70 9 := by
  apply certify 70 9 ![324, 289, 1225, 1] ![38, 32, 140, 0]
    ![![0, 306, 630, 18], ![306, 0, 595, 17], ![630, 595, 0, 35], ![18, 17, 35, 0]]
    ![![0, 35, 73, 3], ![35, 0, 67, 3], ![73, 67, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_35_11 : Solution 70 11 := by
  apply certify 70 11 ![121, 16, 225, 49] ![19, 2, 35, 7]
    ![![0, 44, 165, 77], ![44, 0, 60, 28], ![165, 60, 0, 105], ![77, 28, 105, 0]]
    ![![0, 7, 26, 12], ![7, 0, 9, 5], ![26, 9, 0, 16], ![12, 5, 16, 0]] <;> decide


private theorem cert_35_29 : Solution 70 29 := by
  apply certify 70 29 ![36, 1, 25, 49] ![14, -2, 10, 14]
    ![![0, -6, 30, 42], ![-6, 0, -5, -7], ![30, -5, 0, 35], ![42, -7, 35, 0]]
    ![![0, -1, 13, 15], ![-1, 0, -3, 1], ![13, -3, 0, 13], ![15, 1, 13, 0]] <;> decide


private theorem cert_35_39 : Solution 70 39 := by
  apply certify 70 39 ![361, 256, 9, 1225] ![197, 138, 5, 665]
    ![![0, -304, 57, 665], ![-304, 0, -48, -560], ![57, -48, 0, 105], ![665, -560, 105, 0]]
    ![![0, -165, 32, 362], ![-165, 0, -27, -303], ![32, -27, 0, 58], ![362, -303, 58, 0]] <;> decide


private theorem cert_35_51 : Solution 70 51 := by
  apply certify 70 51 ![36, 1, 49, 25] ![26, -1, 35, 15]
    ![![0, 6, 42, 30], ![6, 0, 7, 5], ![42, 7, 0, 35], ![30, 5, 35, 0]]
    ![![0, 5, 31, 21], ![5, 0, 4, 6], ![31, 4, 0, 24], ![21, 6, 24, 0]] <;> decide


private theorem cert_40_1 : Solution 80 1 := by
  apply certify 80 1 ![121, 81, 4, 400] ![-9, -11, 0, -40]
    ![![0, -99, 22, 220], ![-99, 0, -18, -180], ![22, -18, 0, 40], ![220, -180, 40, 0]]
    ![![0, 10, 1, -19], ![10, 0, -1, 21], ![1, -1, 0, -1], ![-19, 21, -1, 0]] <;> decide


private theorem cert_40_9 : Solution 80 9 := by
  apply certify 80 9 ![121, 81, 400, 4] ![13, 7, 40, 0]
    ![![0, 99, 220, 22], ![99, 0, 180, 18], ![220, 180, 0, 40], ![22, 18, 40, 0]]
    ![![0, 10, 23, 3], ![10, 0, 17, 3], ![23, 17, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_40_41 : Solution 80 41 := by
  apply certify 80 41 ![49, 9, 16, 100] ![23, 1, 8, 40]
    ![![0, -21, 28, 70], ![-21, 0, -12, -30], ![28, -12, 0, 40], ![70, -30, 40, 0]]
    ![![0, -8, 15, 31], ![-8, 0, -7, -9], ![15, -7, 0, 19], ![31, -9, 19, 0]] <;> decide


private theorem cert_40_49 : Solution 80 49 := by
  apply certify 80 49 ![49, 9, 100, 16] ![30, 4, 60, 8]
    ![![0, 21, 70, 28], ![21, 0, 30, 12], ![70, 30, 0, 40], ![28, 12, 40, 0]]
    ![![0, 13, 43, 17], ![13, 0, 17, 9], ![43, 17, 0, 23], ![17, 9, 23, 0]] <;> decide


private theorem cert_56_1 : Solution 112 1 := by
  apply certify 112 1 ![225, 169, 4, 784] ![-13, -15, 0, -56]
    ![![0, -195, 30, 420], ![-195, 0, -26, -364], ![30, -26, 0, 56], ![420, -364, 56, 0]]
    ![![0, 14, 1, -27], ![14, 0, -1, 29], ![1, -1, 0, -1], ![-27, 29, -1, 0]] <;> decide


private theorem cert_56_9 : Solution 112 9 := by
  apply certify 112 9 ![225, 169, 784, 4] ![17, 11, 56, 0]
    ![![0, 195, 420, 30], ![195, 0, 364, 26], ![420, 364, 0, 56], ![30, 26, 56, 0]]
    ![![0, 14, 31, 3], ![14, 0, 25, 3], ![31, 25, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_56_25 : Solution 112 25 := by
  apply certify 112 25 ![289, 121, 36, 784] ![63, 25, 8, 168]
    ![![0, -187, 102, 476], ![-187, 0, -66, -308], ![102, -66, 0, 168], ![476, -308, 168, 0]]
    ![![0, -40, 23, 103], ![-40, 0, -15, -65], ![23, -15, 0, 37], ![103, -65, 37, 0]] <;> decide


private theorem cert_56_57 : Solution 112 57 := by
  apply certify 112 57 ![81, 25, 16, 196] ![38, 8, 8, 84]
    ![![0, -45, 36, 126], ![-45, 0, -20, -70], ![36, -20, 0, 56], ![126, -70, 56, 0]]
    ![![0, -19, 19, 57], ![-19, 0, -11, -27], ![19, -11, 0, 27], ![57, -27, 27, 0]] <;> decide


private theorem cert_56_65 : Solution 112 65 := by
  apply certify 112 65 ![81, 25, 196, 16] ![47, 13, 112, 8]
    ![![0, 45, 126, 36], ![45, 0, 70, 20], ![126, 70, 0, 56], ![36, 20, 56, 0]]
    ![![0, 26, 73, 21], ![26, 0, 39, 13], ![73, 39, 0, 31], ![21, 13, 31, 0]] <;> decide


private theorem cert_56_81 : Solution 112 81 := by
  apply certify 112 81 ![169, 1, 144, 196] ![122, 0, 104, 140]
    ![![0, -13, 156, 182], ![-13, 0, -12, -14], ![156, -12, 0, 168], ![182, -14, 168, 0]]
    ![![0, -9, 113, 131], ![-9, 0, -9, -9], ![113, -9, 0, 121], ![131, -9, 121, 0]] <;> decide


private theorem cert_105_1 : Solution 210 1 := by
  apply certify 210 1 ![2809, 2704, 1, 11025] ![-104, -106, 0, -420]
    ![![0, -2756, 53, 5565], ![-2756, 0, -52, -5460], ![53, -52, 0, 105], ![5565, -5460, 105, 0]]
    ![![0, 105, 1, -209], ![105, 0, -1, 211], ![1, -1, 0, -1], ![-209, 211, -1, 0]] <;> decide


private theorem cert_105_79 : Solution 210 79 := by
  apply certify 210 79 ![361, 256, 1225, 9] ![135, 94, 455, 3]
    ![![0, 304, 665, 57], ![304, 0, 560, 48], ![665, 560, 0, 105], ![57, 48, 105, 0]]
    ![![0, 113, 248, 22], ![113, 0, 207, 19], ![248, 207, 0, 38], ![22, 19, 38, 0]] <;> decide


private theorem cert_105_109 : Solution 210 109 := by
  apply certify 210 109 ![484, 169, 81, 1225] ![250, 86, 42, 630]
    ![![0, -286, 198, 770], ![-286, 0, -117, -455], ![198, -117, 0, 315], ![770, -455, 315, 0]]
    ![![0, -147, 103, 397], ![-147, 0, -61, -233], ![103, -61, 0, 163], ![397, -233, 163, 0]] <;> decide


private theorem cert_105_121 : Solution 210 121 := by
  apply certify 210 121 ![121, 16, 49, 225] ![68, 6, 28, 120]
    ![![0, -44, 77, 165], ![-44, 0, -28, -60], ![77, -28, 0, 105], ![165, -60, 105, 0]]
    ![![0, -23, 45, 91], ![-23, 0, -17, -29], ![45, -17, 0, 59], ![91, -29, 59, 0]] <;> decide


private theorem cert_105_151 : Solution 210 151 := by
  apply certify 210 151 ![676, 361, 2025, 49] ![486, 259, 1455, 35]
    ![![0, 494, 1170, 182], ![494, 0, 855, 133], ![1170, 855, 0, 315], ![182, 133, 315, 0]]
    ![![0, 355, 841, 131], ![355, 0, 614, 96], ![841, 614, 0, 226], ![131, 96, 226, 0]] <;> decide


private theorem cert_105_169 : Solution 210 169 := by
  apply certify 210 169 ![169, 64, 25, 441] ![132, 46, 20, 336]
    ![![0, -104, 65, 273], ![-104, 0, -40, -168], ![65, -40, 0, 105], ![273, -168, 105, 0]]
    ![![0, -79, 53, 211], ![-79, 0, -33, -125], ![53, -33, 0, 83], ![211, -125, 83, 0]] <;> decide


private theorem cert_120_1 : Solution 240 1 := by
  apply certify 240 1 ![961, 841, 4, 3600] ![-29, -31, 0, -120]
    ![![0, -899, 62, 1860], ![-899, 0, -58, -1740], ![62, -58, 0, 120], ![1860, -1740, 120, 0]]
    ![![0, 30, 1, -59], ![30, 0, -1, 61], ![1, -1, 0, -1], ![-59, 61, -1, 0]] <;> decide


private theorem cert_120_49 : Solution 240 49 := by
  apply certify 240 49 ![121, 1, 100, 144] ![24, -2, 20, 24]
    ![![0, -11, 110, 132], ![-11, 0, -10, -12], ![110, -10, 0, 120], ![132, -12, 120, 0]]
    ![![0, -1, 23, 25], ![-1, 0, -3, 1], ![23, -3, 0, 23], ![25, 1, 23, 0]] <;> decide


private theorem cert_120_121 : Solution 240 121 := by
  apply certify 240 121 ![289, 169, 16, 900] ![138, 76, 8, 420]
    ![![0, -221, 68, 510], ![-221, 0, -52, -390], ![68, -52, 0, 120], ![510, -390, 120, 0]]
    ![![0, -103, 35, 241], ![-103, 0, -27, -179], ![35, -27, 0, 59], ![241, -179, 59, 0]] <;> decide


private theorem cert_120_169 : Solution 240 169 := by
  apply certify 240 169 ![169, 49, 400, 36] ![119, 33, 280, 24]
    ![![0, 91, 260, 78], ![91, 0, 140, 42], ![260, 140, 0, 120], ![78, 42, 120, 0]]
    ![![0, 64, 183, 55], ![64, 0, 97, 31], ![183, 97, 0, 83], ![55, 31, 83, 0]] <;> decide


private theorem cert_168_1 : Solution 336 1 := by
  apply certify 336 1 ![1849, 1681, 4, 7056] ![-41, -43, 0, -168]
    ![![0, -1763, 86, 3612], ![-1763, 0, -82, -3444], ![86, -82, 0, 168], ![3612, -3444, 168, 0]]
    ![![0, 42, 1, -83], ![42, 0, -1, 85], ![1, -1, 0, -1], ![-83, 85, -1, 0]] <;> decide


private theorem cert_168_25 : Solution 336 25 := by
  apply certify 336 25 ![529, 25, 324, 784] ![39, 1, 24, 56]
    ![![0, -115, 414, 644], ![-115, 0, -90, -140], ![414, -90, 0, 504], ![644, -140, 504, 0]]
    ![![0, -8, 31, 47], ![-8, 0, -7, -9], ![31, -7, 0, 37], ![47, -9, 37, 0]] <;> decide


private theorem cert_168_121 : Solution 336 121 := by
  apply certify 336 121 ![289, 121, 784, 36] ![104, 42, 280, 12]
    ![![0, 187, 476, 102], ![187, 0, 308, 66], ![476, 308, 0, 168], ![102, 66, 168, 0]]
    ![![0, 67, 171, 37], ![67, 0, 109, 25], ![171, 109, 0, 59], ![37, 25, 59, 0]] <;> decide


private theorem cert_168_169 : Solution 336 169 := by
  apply certify 336 169 ![529, 361, 16, 1764] ![255, 169, 8, 840]
    ![![0, -437, 92, 966], ![-437, 0, -76, -798], ![92, -76, 0, 168], ![966, -798, 168, 0]]
    ![![0, -208, 47, 463], ![-208, 0, -39, -377], ![47, -39, 0, 83], ![463, -377, 83, 0]] <;> decide


private theorem cert_168_193 : Solution 336 193 := by
  apply certify 336 193 ![625, 121, 1296, 196] ![359, 69, 744, 112]
    ![![0, 275, 900, 350], ![275, 0, 396, 154], ![900, 396, 0, 504], ![350, 154, 504, 0]]
    ![![0, 158, 517, 201], ![158, 0, 227, 89], ![517, 227, 0, 289], ![201, 89, 289, 0]] <;> decide


private theorem cert_168_289 : Solution 336 289 := by
  apply certify 336 289 ![169, 1, 196, 144] ![145, -1, 168, 120]
    ![![0, 13, 182, 156], ![13, 0, 14, 12], ![182, 14, 0, 168], ![156, 12, 168, 0]]
    ![![0, 12, 157, 133], ![12, 0, 11, 13], ![157, 11, 0, 143], ![133, 13, 143, 0]] <;> decide


private theorem cert_280_1 : Solution 560 1 := by
  apply certify 560 1 ![5041, 4761, 4, 19600] ![-69, -71, 0, -280]
    ![![0, -4899, 142, 9940], ![-4899, 0, -138, -9660], ![142, -138, 0, 280], ![9940, -9660, 280, 0]]
    ![![0, 70, 1, -139], ![70, 0, -1, 141], ![1, -1, 0, -1], ![-139, 141, -1, 0]] <;> decide


private theorem cert_280_9 : Solution 560 9 := by
  apply certify 560 9 ![5041, 4761, 19600, 4] ![73, 67, 280, 0]
    ![![0, 4899, 9940, 142], ![4899, 0, 9660, 138], ![9940, 9660, 0, 280], ![142, 138, 280, 0]]
    ![![0, 70, 143, 3], ![70, 0, 137, 3], ![143, 137, 0, 3], ![3, 3, 3, 0]] <;> decide


private theorem cert_280_81 : Solution 560 81 := by
  apply certify 560 81 ![1369, 529, 3600, 196] ![198, 76, 520, 28]
    ![![0, 851, 2220, 518], ![851, 0, 1380, 322], ![2220, 1380, 0, 840], ![518, 322, 840, 0]]
    ![![0, 123, 321, 75], ![123, 0, 199, 47], ![321, 199, 0, 121], ![75, 47, 121, 0]] <;> decide


private theorem cert_280_121 : Solution 560 121 := by
  apply certify 560 121 ![361, 81, 784, 100] ![78, 16, 168, 20]
    ![![0, 171, 532, 190], ![171, 0, 252, 90], ![532, 252, 0, 280], ![190, 90, 280, 0]]
    ![![0, 37, 115, 41], ![37, 0, 53, 21], ![115, 53, 0, 59], ![41, 21, 59, 0]] <;> decide


private theorem cert_280_169 : Solution 560 169 := by
  apply certify 560 169 ![289, 9, 400, 196] ![87, 1, 120, 56]
    ![![0, 51, 340, 238], ![51, 0, 60, 42], ![340, 60, 0, 280], ![238, 42, 280, 0]]
    ![![0, 16, 103, 71], ![16, 0, 17, 15], ![103, 17, 0, 83], ![71, 15, 83, 0]] <;> decide


private theorem cert_280_249 : Solution 560 249 := by
  apply certify 560 249 ![5329, 4489, 36, 19600] ![2361, 1987, 16, 8680]
    ![![0, -4891, 438, 10220], ![-4891, 0, -402, -9380], ![438, -402, 0, 840], ![10220, -9380, 840, 0]]
    ![![0, -2166, 195, 4527], ![-2166, 0, -179, -4153], ![195, -179, 0, 373], ![4527, -4153, 373, 0]] <;> decide


private theorem cert_280_281 : Solution 560 281 := by
  apply certify 560 281 ![1369, 1089, 16, 4900] ![668, 526, 8, 2380]
    ![![0, -1221, 148, 2590], ![-1221, 0, -132, -2310], ![148, -132, 0, 280], ![2590, -2310, 280, 0]]
    ![![0, -593, 75, 1261], ![-593, 0, -67, -1119], ![75, -67, 0, 139], ![1261, -1119, 139, 0]] <;> decide


private theorem cert_280_289 : Solution 560 289 := by
  apply certify 560 289 ![1369, 1089, 4900, 16] ![705, 559, 2520, 8]
    ![![0, 1221, 2590, 148], ![1221, 0, 2310, 132], ![2590, 2310, 0, 280], ![148, 132, 280, 0]]
    ![![0, 628, 1333, 77], ![628, 0, 1187, 69], ![1333, 1187, 0, 143], ![77, 69, 143, 0]] <;> decide


private theorem cert_280_361 : Solution 560 361 := by
  apply certify 560 361 ![841, 1, 900, 784] ![542, 0, 580, 504]
    ![![0, 29, 870, 812], ![29, 0, 30, 28], ![870, 30, 0, 840], ![812, 28, 840, 0]]
    ![![0, 19, 561, 523], ![19, 0, 19, 19], ![561, 19, 0, 541], ![523, 19, 541, 0]] <;> decide


private theorem cert_280_401 : Solution 560 401 := by
  apply certify 560 401 ![289, 9, 196, 400] ![206, 4, 140, 280]
    ![![0, -51, 238, 340], ![-51, 0, -42, -60], ![238, -42, 0, 280], ![340, -60, 280, 0]]
    ![![0, -35, 171, 241], ![-35, 0, -31, -39], ![171, -31, 0, 199], ![241, -39, 199, 0]] <;> decide


private theorem cert_280_449 : Solution 560 449 := by
  apply certify 560 449 ![361, 81, 100, 784] ![287, 61, 80, 616]
    ![![0, -171, 190, 532], ![-171, 0, -90, -252], ![190, -90, 0, 280], ![532, -252, 280, 0]]
    ![![0, -134, 153, 421], ![-134, 0, -73, -195], ![153, -73, 0, 223], ![421, -195, 223, 0]] <;> decide


private theorem cert_280_529 : Solution 560 529 := by
  apply certify 560 529 ![1681, 841, 144, 4900] ![1586, 792, 136, 4620]
    ![![0, -1189, 492, 2870], ![-1189, 0, -348, -2030], ![492, -348, 0, 840], ![2870, -2030, 840, 0]]
    ![![0, -1121, 465, 2707], ![-1121, 0, -329, -1913], ![465, -329, 0, 793], ![2707, -1913, 793, 0]] <;> decide


private theorem cert_840_1 : Solution 1680 1 := by
  apply certify 1680 1 ![44521, 43681, 4, 176400] ![-209, -211, 0, -840]
    ![![0, -44099, 422, 88620], ![-44099, 0, -418, -87780], ![422, -418, 0, 840], ![88620, -87780, 840, 0]]
    ![![0, 210, 1, -419], ![210, 0, -1, 421], ![1, -1, 0, -1], ![-419, 421, -1, 0]] <;> decide


private theorem cert_840_121 : Solution 1680 121 := by
  apply certify 1680 121 ![841, 1, 784, 900] ![60, -2, 56, 60]
    ![![0, -29, 812, 870], ![-29, 0, -28, -30], ![812, -28, 0, 840], ![870, -30, 840, 0]]
    ![![0, -1, 59, 61], ![-1, 0, -3, 1], ![59, -3, 0, 59], ![61, 1, 59, 0]] <;> decide


private theorem cert_840_169 : Solution 1680 169 := by
  apply certify 1680 169 ![961, 121, 400, 1764] ![95, 9, 40, 168]
    ![![0, -341, 620, 1302], ![-341, 0, -220, -462], ![620, -220, 0, 840], ![1302, -462, 840, 0]]
    ![![0, -32, 63, 127], ![-32, 0, -23, -41], ![63, -23, 0, 83], ![127, -41, 83, 0]] <;> decide


private theorem cert_840_289 : Solution 1680 289 := by
  apply certify 1680 289 ![1681, 841, 4900, 144] ![289, 143, 840, 24]
    ![![0, 1189, 2870, 492], ![1189, 0, 2030, 348], ![2870, 2030, 0, 840], ![492, 348, 840, 0]]
    ![![0, 204, 493, 85], ![204, 0, 347, 61], ![493, 347, 0, 143], ![85, 61, 143, 0]] <;> decide


private theorem cert_840_361 : Solution 1680 361 := by
  apply certify 1680 361 ![3481, 961, 8100, 784] ![748, 206, 1740, 168]
    ![![0, 1829, 5310, 1652], ![1829, 0, 2790, 868], ![5310, 2790, 0, 2520], ![1652, 868, 2520, 0]]
    ![![0, 393, 1141, 355], ![393, 0, 599, 187], ![1141, 599, 0, 541], ![355, 187, 541, 0]] <;> decide


private theorem cert_840_529 : Solution 1680 529 := by
  apply certify 1680 529 ![2809, 289, 1296, 4900] ![884, 90, 408, 1540]
    ![![0, -901, 1908, 3710], ![-901, 0, -612, -1190], ![1908, -612, 0, 2520], ![3710, -1190, 2520, 0]]
    ![![0, -283, 601, 1167], ![-283, 0, -193, -373], ![601, -193, 0, 793], ![1167, -373, 793, 0]] <;> decide


private theorem cert_840_841 : Solution 1680 841 := by
  apply certify 1680 841 ![11449, 10609, 16, 44100] ![5673, 5251, 8, 21840]
    ![![0, -11021, 428, 22470], ![-11021, 0, -412, -21630], ![428, -412, 0, 840], ![22470, -21630, 840, 0]]
    ![![0, -5458, 215, 11131], ![-5458, 0, -207, -10709], ![215, -207, 0, 419], ![11131, -10709, 419, 0]] <;> decide


private theorem cert_840_961 : Solution 1680 961 := by
  apply certify 1680 961 ![1369, 529, 196, 3600] ![779, 297, 112, 2040]
    ![![0, -851, 518, 2220], ![-851, 0, -322, -1380], ![518, -322, 0, 840], ![2220, -1380, 840, 0]]
    ![![0, -482, 297, 1261], ![-482, 0, -185, -779], ![297, -185, 0, 479], ![1261, -779, 479, 0]] <;> decide


private theorem cert_840_1009 : Solution 1680 1009 := by
  apply certify 1680 1009 ![2209, 1369, 100, 7056] ![1318, 812, 60, 4200]
    ![![0, -1739, 470, 3948], ![-1739, 0, -370, -3108], ![470, -370, 0, 840], ![3948, -3108, 840, 0]]
    ![![0, -1035, 283, 2353], ![-1035, 0, -223, -1847], ![283, -223, 0, 503], ![2353, -1847, 503, 0]] <;> decide


private theorem cert_840_1129 : Solution 1680 1129 := by
  apply certify 1680 1129 ![5329, 4489, 19600, 36] ![3579, 3013, 13160, 24]
    ![![0, 4891, 10220, 438], ![4891, 0, 9380, 402], ![10220, 9380, 0, 840], ![438, 402, 840, 0]]
    ![![0, 3284, 6863, 295], ![3284, 0, 6297, 271], ![6863, 6297, 0, 563], ![295, 271, 563, 0]] <;> decide


private theorem cert_840_1201 : Solution 1680 1201 := by
  apply certify 1680 1201 ![9409, 6889, 32400, 196] ![6726, 4924, 23160, 140]
    ![![0, 8051, 17460, 1358], ![8051, 0, 14940, 1162], ![17460, 14940, 0, 2520], ![1358, 1162, 2520, 0]]
    ![![0, 5755, 12481, 971], ![5755, 0, 10679, 831], ![12481, 10679, 0, 1801], ![971, 831, 1801, 0]] <;> decide


private theorem cert_840_1369 : Solution 1680 1369 := by
  apply certify 1680 1369 ![6241, 3721, 324, 19600] ![5083, 3029, 264, 15960]
    ![![0, -4819, 1422, 11060], ![-4819, 0, -1098, -8540], ![1422, -1098, 0, 2520], ![11060, -8540, 2520, 0]]
    ![![0, -3924, 1159, 9007], ![-3924, 0, -895, -6953], ![1159, -895, 0, 2053], ![9007, -6953, 2053, 0]] <;> decide


set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_3 : ∀ z : Fin 6, Int.gcd 6 ((z.val : ℤ)^2 % 6)=1 →
    (z.val : ℤ)^2 % 6=1 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_5 : ∀ z : Fin 10, Int.gcd 10 ((z.val : ℤ)^2 % 10)=1 →
    (z.val : ℤ)^2 % 10=1 ∨ (z.val : ℤ)^2 % 10=9 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_7 : ∀ z : Fin 14, Int.gcd 14 ((z.val : ℤ)^2 % 14)=1 →
    (z.val : ℤ)^2 % 14=1 ∨ (z.val : ℤ)^2 % 14=9 ∨ (z.val : ℤ)^2 % 14=11 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_8 : ∀ z : Fin 16, Int.gcd 16 ((z.val : ℤ)^2 % 16)=1 →
    (z.val : ℤ)^2 % 16=1 ∨ (z.val : ℤ)^2 % 16=9 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_15 : ∀ z : Fin 30, Int.gcd 30 ((z.val : ℤ)^2 % 30)=1 →
    (z.val : ℤ)^2 % 30=1 ∨ (z.val : ℤ)^2 % 30=19 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_21 : ∀ z : Fin 42, Int.gcd 42 ((z.val : ℤ)^2 % 42)=1 →
    (z.val : ℤ)^2 % 42=1 ∨ (z.val : ℤ)^2 % 42=25 ∨ (z.val : ℤ)^2 % 42=37 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_24 : ∀ z : Fin 48, Int.gcd 48 ((z.val : ℤ)^2 % 48)=1 →
    (z.val : ℤ)^2 % 48=1 ∨ (z.val : ℤ)^2 % 48=25 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_35 : ∀ z : Fin 70, Int.gcd 70 ((z.val : ℤ)^2 % 70)=1 →
    (z.val : ℤ)^2 % 70=1 ∨ (z.val : ℤ)^2 % 70=9 ∨ (z.val : ℤ)^2 % 70=11 ∨ (z.val : ℤ)^2 % 70=29 ∨ (z.val : ℤ)^2 % 70=39 ∨ (z.val : ℤ)^2 % 70=51 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_40 : ∀ z : Fin 80, Int.gcd 80 ((z.val : ℤ)^2 % 80)=1 →
    (z.val : ℤ)^2 % 80=1 ∨ (z.val : ℤ)^2 % 80=9 ∨ (z.val : ℤ)^2 % 80=41 ∨ (z.val : ℤ)^2 % 80=49 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_56 : ∀ z : Fin 112, Int.gcd 112 ((z.val : ℤ)^2 % 112)=1 →
    (z.val : ℤ)^2 % 112=1 ∨ (z.val : ℤ)^2 % 112=9 ∨ (z.val : ℤ)^2 % 112=25 ∨ (z.val : ℤ)^2 % 112=57 ∨ (z.val : ℤ)^2 % 112=65 ∨ (z.val : ℤ)^2 % 112=81 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_105 : ∀ z : Fin 210, Int.gcd 210 ((z.val : ℤ)^2 % 210)=1 →
    (z.val : ℤ)^2 % 210=1 ∨ (z.val : ℤ)^2 % 210=79 ∨ (z.val : ℤ)^2 % 210=109 ∨ (z.val : ℤ)^2 % 210=121 ∨ (z.val : ℤ)^2 % 210=151 ∨ (z.val : ℤ)^2 % 210=169 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_120 : ∀ z : Fin 240, Int.gcd 240 ((z.val : ℤ)^2 % 240)=1 →
    (z.val : ℤ)^2 % 240=1 ∨ (z.val : ℤ)^2 % 240=49 ∨ (z.val : ℤ)^2 % 240=121 ∨ (z.val : ℤ)^2 % 240=169 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_168_block : ∀ (a : Fin 6) (b : Fin 56), Int.gcd 336 ((((a.val*56+b.val : ℕ):ℤ)^2) % 336)=1 →
    (((a.val*56+b.val : ℕ):ℤ)^2) % 336=1 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 336=25 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 336=121 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 336=169 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 336=193 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 336=289 := by decide

private theorem residues_168 (z : Fin 336) : Int.gcd 336 ((z.val : ℤ)^2 % 336)=1 →
    (z.val : ℤ)^2 % 336=1 ∨ (z.val : ℤ)^2 % 336=25 ∨ (z.val : ℤ)^2 % 336=121 ∨ (z.val : ℤ)^2 % 336=169 ∨ (z.val : ℤ)^2 % 336=193 ∨ (z.val : ℤ)^2 % 336=289 := by
  let a : Fin 6 := ⟨z.val/56, by have := z.isLt; omega⟩
  let b : Fin 56 := ⟨z.val % 56, by omega⟩
  have he : a.val*56+b.val=z.val := by
    dsimp [a,b]
    omega
  simpa only [he] using residues_168_block a b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_280_block : ∀ (a : Fin 10) (b : Fin 56), Int.gcd 560 ((((a.val*56+b.val : ℕ):ℤ)^2) % 560)=1 →
    (((a.val*56+b.val : ℕ):ℤ)^2) % 560=1 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=9 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=81 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=121 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=169 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=249 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=281 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=289 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=361 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=401 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=449 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 560=529 := by decide

private theorem residues_280 (z : Fin 560) : Int.gcd 560 ((z.val : ℤ)^2 % 560)=1 →
    (z.val : ℤ)^2 % 560=1 ∨ (z.val : ℤ)^2 % 560=9 ∨ (z.val : ℤ)^2 % 560=81 ∨ (z.val : ℤ)^2 % 560=121 ∨ (z.val : ℤ)^2 % 560=169 ∨ (z.val : ℤ)^2 % 560=249 ∨ (z.val : ℤ)^2 % 560=281 ∨ (z.val : ℤ)^2 % 560=289 ∨ (z.val : ℤ)^2 % 560=361 ∨ (z.val : ℤ)^2 % 560=401 ∨ (z.val : ℤ)^2 % 560=449 ∨ (z.val : ℤ)^2 % 560=529 := by
  let a : Fin 10 := ⟨z.val/56, by have := z.isLt; omega⟩
  let b : Fin 56 := ⟨z.val % 56, by omega⟩
  have he : a.val*56+b.val=z.val := by
    dsimp [a,b]
    omega
  simpa only [he] using residues_280_block a b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem residues_840_block : ∀ (a : Fin 30) (b : Fin 56), Int.gcd 1680 ((((a.val*56+b.val : ℕ):ℤ)^2) % 1680)=1 →
    (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=1 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=121 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=169 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=289 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=361 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=529 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=841 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=961 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=1009 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=1129 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=1201 ∨ (((a.val*56+b.val : ℕ):ℤ)^2) % 1680=1369 := by decide

private theorem residues_840 (z : Fin 1680) : Int.gcd 1680 ((z.val : ℤ)^2 % 1680)=1 →
    (z.val : ℤ)^2 % 1680=1 ∨ (z.val : ℤ)^2 % 1680=121 ∨ (z.val : ℤ)^2 % 1680=169 ∨ (z.val : ℤ)^2 % 1680=289 ∨ (z.val : ℤ)^2 % 1680=361 ∨ (z.val : ℤ)^2 % 1680=529 ∨ (z.val : ℤ)^2 % 1680=841 ∨ (z.val : ℤ)^2 % 1680=961 ∨ (z.val : ℤ)^2 % 1680=1009 ∨ (z.val : ℤ)^2 % 1680=1129 ∨ (z.val : ℤ)^2 % 1680=1201 ∨ (z.val : ℤ)^2 % 1680=1369 := by
  let a : Fin 30 := ⟨z.val/56, by have := z.isLt; omega⟩
  let b : Fin 56 := ⟨z.val % 56, by omega⟩
  have he : a.val*56+b.val=z.val := by
    dsimp [a,b]
    omega
  simpa only [he] using residues_840_block a b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem supported_steps_block :
    ∀ (a b : Fin 29), 
      1<(a.val*29+b.val) → 840 % (a.val*29+b.val)=0 → ((a.val*29+b.val) % 2=1 ∨ (a.val*29+b.val) % 8=0) →
      (a.val*29+b.val) ∈ ([3, 5, 7, 8, 15, 21, 24, 35, 40, 56, 105, 120, 168, 280, 840] : List ℕ) := by decide

private theorem supported_steps (m : Fin 841) (h : 1<m.val) (h840 : m.val∣840)
    (hpar : m.val % 2=1 ∨ 8∣m.val) : m.val ∈ ([3, 5, 7, 8, 15, 21, 24, 35, 40, 56, 105, 120, 168, 280, 840] : List ℕ) := by
  let a : Fin 29 := ⟨m.val/29, by have := m.isLt; omega⟩
  let b : Fin 29 := ⟨m.val % 29, by omega⟩
  have he : a.val*29+b.val=m.val := by
    dsimp [a,b]
    omega
  have h' := supported_steps_block a b
  rw [he] at h'
  exact h' h (Nat.mod_eq_zero_of_dvd h840) (hpar.imp id Nat.mod_eq_zero_of_dvd)

private theorem base_from_square (m : ℕ) (hm : 1<m) (hm840 : m∣840)
    (hmpar : m % 2=1 ∨ 8∣m) (z : ℤ) (hz : 0≤z) (hlt : z<2*(m:ℤ))
    (hc : Int.gcd (2*(m:ℤ)) (z^2 % (2*(m:ℤ)))=1) :
    Solution (2*(m:ℤ)) (z^2 % (2*(m:ℤ))) := by
  let i : Fin 841 := ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm840)⟩
  have hclass := supported_steps i hm hm840 hmpar
  change m ∈ ([3, 5, 7, 8, 15, 21, 24, 35, 40, 56, 105, 120, 168, 280, 840] : List ℕ) at hclass
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hclass
  have hzv := Int.toNat_of_nonneg hz
  have hlt' : z.toNat<2*m := by omega
  let w : Fin (2*m) := ⟨z.toNat,hlt'⟩
  change (w.val : ℤ)=z at hzv
  rw [← hzv] at hc ⊢
  rcases hclass with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact (residues_3 w hc) ▸ cert_3_1

  · rcases residues_5 w hc with e1 | e9

    · exact e1 ▸ cert_5_1

    · exact e9 ▸ cert_5_9

  · rcases residues_7 w hc with e1 | e9 | e11

    · exact e1 ▸ cert_7_1

    · exact e9 ▸ cert_7_9

    · exact e11 ▸ cert_7_11

  · rcases residues_8 w hc with e1 | e9

    · exact e1 ▸ cert_8_1

    · exact e9 ▸ cert_8_9

  · rcases residues_15 w hc with e1 | e19

    · exact e1 ▸ cert_15_1

    · exact e19 ▸ cert_15_19

  · rcases residues_21 w hc with e1 | e25 | e37

    · exact e1 ▸ cert_21_1

    · exact e25 ▸ cert_21_25

    · exact e37 ▸ cert_21_37

  · rcases residues_24 w hc with e1 | e25

    · exact e1 ▸ cert_24_1

    · exact e25 ▸ cert_24_25

  · rcases residues_35 w hc with e1 | e9 | e11 | e29 | e39 | e51

    · exact e1 ▸ cert_35_1

    · exact e9 ▸ cert_35_9

    · exact e11 ▸ cert_35_11

    · exact e29 ▸ cert_35_29

    · exact e39 ▸ cert_35_39

    · exact e51 ▸ cert_35_51

  · rcases residues_40 w hc with e1 | e9 | e41 | e49

    · exact e1 ▸ cert_40_1

    · exact e9 ▸ cert_40_9

    · exact e41 ▸ cert_40_41

    · exact e49 ▸ cert_40_49

  · rcases residues_56 w hc with e1 | e9 | e25 | e57 | e65 | e81

    · exact e1 ▸ cert_56_1

    · exact e9 ▸ cert_56_9

    · exact e25 ▸ cert_56_25

    · exact e57 ▸ cert_56_57

    · exact e65 ▸ cert_56_65

    · exact e81 ▸ cert_56_81

  · rcases residues_105 w hc with e1 | e79 | e109 | e121 | e151 | e169

    · exact e1 ▸ cert_105_1

    · exact e79 ▸ cert_105_79

    · exact e109 ▸ cert_105_109

    · exact e121 ▸ cert_105_121

    · exact e151 ▸ cert_105_151

    · exact e169 ▸ cert_105_169

  · rcases residues_120 w hc with e1 | e49 | e121 | e169

    · exact e1 ▸ cert_120_1

    · exact e49 ▸ cert_120_49

    · exact e121 ▸ cert_120_121

    · exact e169 ▸ cert_120_169

  · rcases residues_168 w hc with e1 | e25 | e121 | e169 | e193 | e289

    · exact e1 ▸ cert_168_1

    · exact e25 ▸ cert_168_25

    · exact e121 ▸ cert_168_121

    · exact e169 ▸ cert_168_169

    · exact e193 ▸ cert_168_193

    · exact e289 ▸ cert_168_289

  · rcases residues_280 w hc with e1 | e9 | e81 | e121 | e169 | e249 | e281 | e289 | e361 | e401 | e449 | e529

    · exact e1 ▸ cert_280_1

    · exact e9 ▸ cert_280_9

    · exact e81 ▸ cert_280_81

    · exact e121 ▸ cert_280_121

    · exact e169 ▸ cert_280_169

    · exact e249 ▸ cert_280_249

    · exact e281 ▸ cert_280_281

    · exact e289 ▸ cert_280_289

    · exact e361 ▸ cert_280_361

    · exact e401 ▸ cert_280_401

    · exact e449 ▸ cert_280_449

    · exact e529 ▸ cert_280_529

  · rcases residues_840 w hc with e1 | e121 | e169 | e289 | e361 | e529 | e841 | e961 | e1009 | e1129 | e1201 | e1369

    · exact e1 ▸ cert_840_1

    · exact e121 ▸ cert_840_121

    · exact e169 ▸ cert_840_169

    · exact e289 ▸ cert_840_289

    · exact e361 ▸ cert_840_361

    · exact e529 ▸ cert_840_529

    · exact e841 ▸ cert_840_841

    · exact e961 ▸ cert_840_961

    · exact e1009 ▸ cert_840_1009

    · exact e1129 ▸ cert_840_1129

    · exact e1201 ▸ cert_840_1201

    · exact e1369 ▸ cert_840_1369


theorem canonical_sufficient (m : ℕ) (hm : 1<m) (hm840 : m∣840) (hmpar : m % 2=1 ∨ 8∣m)
    (b : ℤ) (hb : Int.gcd (2*(m:ℤ)) b=1)
    (hbs : ∃ z : ℤ, (2*(m:ℤ)) ∣ b-z^2) : Solution (2*(m:ℤ)) b := by
  let D : ℤ := 2*(m:ℤ)
  have hD : 0<D := by dsimp [D]; omega
  have hg : Int.gcd D (b % D)=1 := by rw [Int.gcd_comm,Int.gcd_emod,Int.gcd_comm,hb]
  obtain ⟨z,hz⟩ := hbs
  have he : z^2 ≡ b [ZMOD D] := Int.modEq_iff_dvd.mpr hz
  have hze : z % D ≡ z [ZMOD D] := Int.emod_emod ..
  have hr : ((z % D)^2) % D = b % D := (hze.pow 2).trans he
  have hbase : Solution D (b % D) := by
    rw [← hr]
    apply base_from_square m hm hm840 hmpar (z % D)
      (Int.emod_nonneg z hD.ne') (Int.emod_lt_of_pos z hD)
    change Int.gcd D (((z % D)^2) % D)=1
    rwa [hr]
  simpa only [Int.emod_add_mul_ediv b D] using translate hbase (b/D)

end CanonicalQuadruple

namespace OrdinaryQuadruple.Graph

variable {K : Type*} [Field K] [CharZero K]

def minus (u v : K × K) : K := u.1*v.2-v.1*u.2
def plus (u v : K × K) : K := u.1*v.2+v.1*u.2
def squares (u : K × K) : K × K := (u.1^2,u.2^2)
def flip (u : K × K) : K × K := (u.1,-u.2)
def comb (x y : K) (u v : K × K) : K × K := (x*u.1+y*v.1,x*u.2+y*v.2)

private theorem det_ne_zero {u v : K × K} {n : K} (hn : n ≠ 0)
    (h : minus u v ^ 2 = n^2) : minus u v ≠ 0 := by
  intro hz
  exact (pow_ne_zero 2 hn) (by simpa [hz] using h.symm)

private theorem squares_of_pair (n : K) (u v : K)
    (hu : u^2=n^2) (hv : v^2=n^2) : (u*v)^2=(n^2)^2 := by
  rw [mul_pow, hu, hv, pow_two (n^2)]

/-- The three Plücker products cannot all have the same nonzero square. -/
theorem not_all_minus (n : K) (hn : n ≠ 0) (a b c d : K × K)
    (hab : minus a b ^ 2 = n^2) (hac : minus a c ^ 2 = n^2)
    (had : minus a d ^ 2 = n^2) (hbc : minus b c ^ 2 = n^2)
    (hbd : minus b d ^ 2 = n^2) (hcd : minus c d ^ 2 = n^2) : False := by
  let x := minus a b * minus c d
  let y := minus a c * minus b d
  let z := minus a d * minus b c
  have hz : z ≠ 0 := mul_ne_zero (det_ne_zero hn had) (det_ne_zero hn hbc)
  have hPl : x-y+z=0 := by dsimp [x,y,z,minus]; ring1
  have hx : x^2=z^2 := (squares_of_pair n _ _ hab hcd).trans (squares_of_pair n _ _ had hbc).symm
  have hy : y^2=z^2 := (squares_of_pair n _ _ hac hbd).trans (squares_of_pair n _ _ had hbc).symm
  apply hz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hx with h | h <;> rw [h] at hPl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy with h' | h' <;> rw [h'] at hPl
  · linear_combination hPl
  · linear_combination (1/3 : K) * hPl
  · linear_combination -hPl
  · linear_combination hPl

private theorem plus_product (a b c d : K × K) :
    plus a b * plus c d - plus a c * plus b d = -(minus a d * minus b c) := by
  simp only [plus,minus]
  ring1

private theorem plus_symm (a b : K × K) : plus a b = plus b a := by
  simp only [plus, add_comm]

private theorem same_squares_of_zero_det (n : K) (hn : n ≠ 0) (a b c : K × K)
    (ha : a.1≠0) (_hb : b.1≠0)
    (hdet : minus a b = 0) (hac : plus a c ^ 2 = n^2) (hbc : plus b c ^ 2 = n^2) :
    squares a = squares b := by
  have hd : a.1*b.2=b.1*a.2 := sub_eq_zero.mp hdet
  have hc : b.1 * plus a c = a.1 * plus b c := by
    dsimp [plus]
    linear_combination -c.1 * hd
  have hsq := congrArg (fun x : K => x^2) hc
  change (b.1 * plus a c)^2 = (a.1 * plus b c)^2 at hsq
  rw [mul_pow,mul_pow,hac,hbc] at hsq
  have hfst := mul_right_cancel₀ (pow_ne_zero 2 hn) hsq
  have hbranch := congrArg (fun x : K => x^2) hd
  change (a.1*b.2)^2 = (b.1*a.2)^2 at hbranch
  rw [mul_pow,mul_pow,hfst] at hbranch
  exact Prod.ext hfst.symm (mul_left_cancel₀ (pow_ne_zero 2 ha) hbranch).symm

/-- Three equal-magnitude pairing products force a repeated squared vector. -/
theorem not_all_plus (n : K) (hn : n ≠ 0) (a b c d : K × K)
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (hab : plus a b ^ 2 = n^2) (hac : plus a c ^ 2 = n^2)
    (had : plus a d ^ 2 = n^2) (hbc : plus b c ^ 2 = n^2)
    (hbd : plus b d ^ 2 = n^2) (hcd : plus c d ^ 2 = n^2)
    (hab' : squares a ≠ squares b) (hac' : squares a ≠ squares c)
    (had' : squares a ≠ squares d) (hbc' : squares b ≠ squares c)
    (hbd' : squares b ≠ squares d) (hcd' : squares c ≠ squares d) : False := by
  let x := plus a b * plus c d
  let y := plus a c * plus b d
  let z := plus a d * plus b c
  have hx := (squares_of_pair n _ _ hab hcd).trans (squares_of_pair n _ _ had hbc).symm
  have hy := (squares_of_pair n _ _ hac hbd).trans (squares_of_pair n _ _ had hbc).symm
  have key (v w q r : K × K) (e : plus v w * plus q r = plus v q * plus w r) :
      minus v r = 0 ∨ minus w q = 0 := by
    have h := plus_product v w q r
    rw [e, sub_self, eq_comm, neg_eq_zero] at h
    exact mul_eq_zero.mp h
  rcases eq_or_eq_neg_of_sq_eq_sq x z hx with hx' | hx'
  · have he : plus a b * plus d c = plus a d * plus b c := by
      rw [plus_symm d c]
      exact hx'
    rcases key a b d c he with hz | hz
    · exact hac' (same_squares_of_zero_det n hn a c d ha hc hz had hcd)
    · exact hbd' (same_squares_of_zero_det n hn b d a hb hd hz (by rwa [plus_symm]) (by rwa [plus_symm]))
  · rcases eq_or_eq_neg_of_sq_eq_sq y z hy with hy' | hy'
    · have he : plus a c * plus d b = plus a d * plus c b := by
        rw [plus_symm d b, plus_symm c b]
        exact hy'
      rcases key a c d b he with hz | hz
      · exact hab' (same_squares_of_zero_det n hn a b d ha hb hz had hbd)
      · exact hcd' (same_squares_of_zero_det n hn c d a hc hd hz (by rwa [plus_symm]) (by rwa [plus_symm]))
    · have he : x = y := hx'.trans hy'.symm
      rcases key a b c d he with hz | hz
      · exact had' (same_squares_of_zero_det n hn a d b ha hd hz hab (by rwa [plus_symm]))
      · exact hbc' (same_squares_of_zero_det n hn b c a hb hc hz (by rwa [plus_symm]) (by rwa [plus_symm]))

private theorem basis_coeff (n : K) (hn : n ≠ 0) (a b c : K × K)
    (hab : minus a b ^ 2 = n^2) (hac : minus a c ^ 2 = n^2)
    (hcb : minus c b ^ 2 = n^2) :
    ∃ x y : K, (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) ∧ c=comb x y a b := by
  have h := det_ne_zero hn hab
  obtain ⟨x,hx,ex⟩ : ∃ x : K, (x=1 ∨ x= -1) ∧ minus c b=x*minus a b := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hcb.trans hab.symm) with e | e
    · exact ⟨1, Or.inl rfl, by simpa using e⟩
    · exact ⟨-1, Or.inr rfl, by simpa using e⟩
  obtain ⟨y,hy,ey⟩ : ∃ y : K, (y=1 ∨ y= -1) ∧ minus a c=y*minus a b := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hac.trans hab.symm) with e | e
    · exact ⟨1, Or.inl rfl, by simpa using e⟩
    · exact ⟨-1, Or.inr rfl, by simpa using e⟩
  refine ⟨x,y,hx,hy,Prod.ext ?_ ?_⟩
  · apply mul_right_cancel₀ h
    dsimp [minus,comb] at *
    linear_combination a.1*ex+b.1*ey
  · apply mul_right_cancel₀ h
    dsimp [minus,comb] at *
    linear_combination a.2*ex+b.2*ey

/-- Five determinant edges and one sum edge recover the two base slopes. -/
theorem mixed (n : K) (hn : n ≠ 0) (a b c d : K × K)
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (hab : minus a b ^ 2 = n^2) (hac : minus a c ^ 2 = n^2)
    (had : minus a d ^ 2 = n^2) (hbc : minus b c ^ 2 = n^2)
    (hbd : minus b d ^ 2 = n^2) (hcd : plus c d ^ 2 = n^2)
    (hac' : squares a ≠ squares c) (had' : squares a ≠ squares d)
    (hbc' : squares b ≠ squares c) (hbd' : squares b ≠ squares d)
    (hcd' : squares c ≠ squares d) :
    a.1^2 ≠ b.1^2 ∧ (2*(a.1*a.2-b.1*b.2))^2=n^2 ∧ a.2≠0 ∧ b.2≠0 := by
  have rev (u v : K × K) (e : minus u v ^ 2=n^2) : minus v u ^ 2=n^2 := by
    have h : minus v u = -minus u v := by simp only [minus]; ring1
    simpa only [h, neg_sq] using e
  obtain ⟨x,y,hx,hy,rfl⟩ := basis_coeff n hn a b c hab hac (rev b c hbc)
  obtain ⟨z,w,hz,hw,rfl⟩ := basis_coeff n hn a b d hab had (rev b d hbd)
  constructor
  · intro hf
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hf with e | e <;>
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
      first
        | apply hcd'; apply Prod.ext <;> dsimp [squares,comb] <;> ring1
        | apply hc; dsimp [comb]; rw [e]; ring1
        | apply hd; dsimp [comb]; rw [e]; ring1
  · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
      first
        | exfalso; apply hcd'; apply Prod.ext <;> dsimp [squares,comb] <;> ring1
        | skip
    all_goals
      have hw : (2*(a.1*a.2-b.1*b.2))^2=n^2 := by
        refine Eq.trans ?_ hcd
        dsimp [plus,comb]
        ring1
      refine ⟨hw, ?_, ?_⟩
      · intro e
        have hf : a.1^2*b.2^2=(2*b.1)^2*b.2^2 := by
          dsimp [minus] at hab
          rw [e] at hab hw
          linear_combination hab-hw
        have hb2 : b.2≠0 := by
          intro f
          apply pow_ne_zero 2 hn
          dsimp [minus] at hab
          simp [e,f] at hab
          exact hab.symm
        have hs := mul_right_cancel₀ (pow_ne_zero 2 hb2) hf
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h | h
        all_goals
          first
            | apply hbc'; apply Prod.ext <;> dsimp [squares,comb] <;> simp only [h,e] <;> ring1
            | apply hbd'; apply Prod.ext <;> dsimp [squares,comb] <;> simp only [h,e] <;> ring1
      · intro e
        have hf : b.1^2*a.2^2=(2*a.1)^2*a.2^2 := by
          dsimp [minus] at hab
          rw [e] at hab hw
          linear_combination hab-hw
        have ha2 : a.2≠0 := by
          intro f
          apply pow_ne_zero 2 hn
          dsimp [minus] at hab
          simp [e,f] at hab
          exact hab.symm
        have hs := mul_right_cancel₀ (pow_ne_zero 2 ha2) hf
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h | h
        all_goals
          first
            | apply hac'; apply Prod.ext <;> dsimp [squares,comb] <;> simp only [h,e] <;> ring1
            | apply had'; apply Prod.ext <;> dsimp [squares,comb] <;> simp only [h,e] <;> ring1

private theorem minus_rev_sq (a b : K × K) : minus b a ^ 2 = minus a b ^ 2 := by
  dsimp [minus]
  ring1

@[simp] private theorem minus_flip_left (a b : K × K) :
    minus (flip a) b ^ 2 = plus a b ^ 2 := by
  dsimp [minus,flip,plus]
  ring1

@[simp] private theorem minus_flip_right (a b : K × K) :
    minus a (flip b) ^ 2 = plus a b ^ 2 := by
  dsimp [minus,flip,plus]
  ring1

@[simp] private theorem plus_flip_left (a b : K × K) :
    plus (flip a) b ^ 2 = minus a b ^ 2 := by
  dsimp [minus,flip,plus]
  ring1

@[simp] private theorem plus_flip_right (a b : K × K) :
    plus a (flip b) ^ 2 = minus a b ^ 2 := by
  dsimp [minus,flip,plus]
  ring1

@[simp] private theorem squares_flip (a : K × K) : squares (flip a) = squares a := by
  simp [squares,flip]

def Edge (n : K) (a b : K × K) : Prop :=
  minus a b ^ 2 = n^2 ∨ plus a b ^ 2 = n^2

private theorem edge_flip_left {n : K} {a b : K × K} (h : Edge n a b) :
    Edge n (flip a) b := by
  unfold Edge at *
  simpa only [minus_flip_left,plus_flip_left,or_comm] using h

private theorem edge_flip_right {n : K} {a b : K × K} (h : Edge n a b) :
    Edge n a (flip b) := by
  unfold Edge at *
  simpa only [minus_flip_right,plus_flip_right,or_comm] using h

theorem exists_base (n : K) (hn : n ≠ 0) (V : Fin 4 → K × K)
    (hnz : ∀ i, (V i).1 ≠ 0) (hinj : Function.Injective fun i => squares (V i))
    (hE : ∀ i j, i ≠ j → Edge n (V i) (V j)) :
    ∃ i j : Fin 4, i ≠ j ∧ ∃ a b : K × K, squares a=squares (V i) ∧
      squares b=squares (V j) ∧ a.1^2 ≠ b.1^2 ∧
      minus a b ^ 2=n^2 ∧ (2*(a.1*a.2-b.1*b.2))^2=n^2 ∧ a.2≠0 ∧ b.2≠0 ∧
      ∀ t, t=i ∨ t=j ∨ ∃ x y : K, (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) ∧
        (V t).1^2 = (x*a.1+y*b.1)^2 := by
  classical
  let W : Fin 4 → K × K := fun i =>
    if i = 0 ∨ minus (V 0) (V i) ^ 2 = n^2 then V i else flip (V i)
  have hW0 : W 0 = V 0 := by simp [W]
  have hWs (i : Fin 4) : squares (W i)=squares (V i) := by
    dsimp [W]
    split <;> simp
  have hWn (i : Fin 4) : (W i).1 ≠ 0 := by
    dsimp [W]
    split <;> exact hnz i
  have hWi (i j : Fin 4) (h : i ≠ j) : squares (W i) ≠ squares (W j) := by
    rw [hWs,hWs]
    exact fun e => h (hinj e)
  have hWE (i j : Fin 4) (h : i ≠ j) : Edge n (W i) (W j) := by
    dsimp [W]
    split <;> split
    · exact hE _ _ h
    · exact edge_flip_right (hE _ _ h)
    · exact edge_flip_left (hE _ _ h)
    · exact edge_flip_left (edge_flip_right (hE _ _ h))
  have hWm (i : Fin 4) (hi : i ≠ 0) : minus (W 0) (W i) ^ 2=n^2 := by
    rw [hW0]
    by_cases h : minus (V 0) (V i) ^ 2=n^2
    · simpa only [W, if_pos (Or.inr h)] using h
    · have hh := Or.resolve_left (hE 0 i (Ne.symm hi)) h
      simpa only [W, if_neg (not_or_intro hi h), minus_flip_right] using hh
  have hab := hWm 1 (by decide)
  have hac := hWm 2 (by decide)
  have had := hWm 3 (by decide)
  have rev (i j : Fin 4) (h : minus (W i) (W j) ^ 2=n^2) : minus (W j) (W i) ^ 2=n^2 :=
    (minus_rev_sq (W i) (W j)).trans h
  have finish (i j k l : Fin 4) (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (z : K×K)
      (hz : squares z=squares (W l)) (hzn : z.1≠0)
      (hcover : ∀ t : Fin 4, t=i ∨ t=j ∨ t=k ∨ t=l)
      (e₁ : minus (W i) (W j) ^ 2=n^2) (e₂ : minus (W i) (W k) ^ 2=n^2)
      (e₃ : minus (W i) z ^ 2=n^2) (e₄ : minus (W j) (W k) ^ 2=n^2)
      (e₅ : minus (W j) z ^ 2=n^2) (e₆ : plus (W k) z ^ 2=n^2) :
      ∃ i j : Fin 4, i≠j ∧ ∃ a b : K×K, squares a=squares (V i) ∧
        squares b=squares (V j) ∧ a.1^2≠b.1^2 ∧
        minus a b ^ 2=n^2 ∧ (2*(a.1*a.2-b.1*b.2))^2=n^2 ∧ a.2≠0 ∧ b.2≠0 ∧
      ∀ t, t=i ∨ t=j ∨ ∃ x y : K, (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) ∧
        (V t).1^2 = (x*a.1+y*b.1)^2 := by
    have hh := mixed n hn (W i) (W j) (W k) z (hWn i) (hWn j) (hWn k) hzn
      e₁ e₂ e₃ e₄ e₅ e₆ (hWi i k hik) (by rw [hz]; exact hWi i l hil)
      (hWi j k hjk) (by rw [hz]; exact hWi j l hjl) (by rw [hz]; exact hWi k l hkl)
    refine ⟨i,j,hij,W i,W j,hWs i,hWs j,hh.1,e₁,hh.2.1,hh.2.2.1,hh.2.2.2,?_⟩
    intro t
    rcases hcover t with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨x,y,hx,hy,he⟩ := basis_coeff n hn (W i) (W j) (W t) e₁ e₂
        ((minus_rev_sq (W j) (W t)).trans e₄)
      exact Or.inr (Or.inr ⟨x,y,hx,hy,show (V t).1^2 = _ from
        (congrArg Prod.fst (hWs t)).symm.trans
          (congrArg (fun v : K×K => v.1^2) he)⟩)
    · obtain ⟨x,y,hx,hy,he⟩ := basis_coeff n hn (W i) (W j) z e₁ e₃
        ((minus_rev_sq (W j) z).trans e₅)
      exact Or.inr (Or.inr ⟨x,y,hx,hy,show (V t).1^2 = _ from
        (congrArg Prod.fst ((hz.trans (hWs t)))).symm.trans
          (congrArg (fun v : K×K => v.1^2) he)⟩)
  rcases hWE 1 2 (by decide) with hbc | hbc <;>
    rcases hWE 1 3 (by decide) with hbd | hbd <;>
    rcases hWE 2 3 (by decide) with hcd | hcd
  · exact False.elim (not_all_minus n hn _ _ _ _ hab hac had hbc hbd hcd)
  · exact finish 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (W 3) rfl (hWn 3) (by decide) hab hac had hbc hbd hcd
  · exact finish 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (W 3) rfl (hWn 3) (by decide) hac hab had
      (rev 1 2 hbc) hcd hbd
  · exact finish 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (flip (W 3)) (by simp) (hWn 3) (by decide)
      hbc (rev 0 1 hab) (by simpa using hbd) (rev 0 2 hac) (by simpa using hcd) (by simpa using had)
  · exact finish 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (W 2) rfl (hWn 2) (by decide) had hab hac
      (rev 1 3 hbd) (rev 2 3 hcd) hbc
  · exact finish 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (flip (W 2)) (by simp) (hWn 2) (by decide)
      hbd (rev 0 1 hab) (by simpa using hbc) (rev 0 3 had)
      (by simpa only [minus_flip_right, plus_symm (W 3) (W 2)] using hcd) (by simpa using hac)
  · exact finish 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (flip (W 1)) (by simp) (hWn 1) (by decide)
      hcd (rev 0 2 hac) (by simpa only [minus_flip_right, plus_symm (W 2) (W 1)] using hbc)
      (rev 0 3 had) (by simpa only [minus_flip_right, plus_symm (W 3) (W 1)] using hbd)
      (by simpa using hab)
  · have le (i : Fin 4) (h : minus (W 0) (W i) ^ 2=n^2) :
        plus (flip (W 0)) (W i) ^ 2=n^2 := by simpa using h
    exact False.elim (not_all_plus n hn (flip (W 0)) (W 1) (W 2) (W 3)
      (hWn 0) (hWn 1) (hWn 2) (hWn 3) (le 1 hab) (le 2 hac) (le 3 had) hbc hbd hcd
      (by simpa using hWi 0 1 (by decide)) (by simpa using hWi 0 2 (by decide))
      (by simpa using hWi 0 3 (by decide)) (hWi 1 2 (by decide)) (hWi 1 3 (by decide)) (hWi 2 3 (by decide)))

end OrdinaryQuadruple.Graph







namespace OrdinaryQuadruple

section
variable {K : Type*} [Field K]

/-- Identities that convert an edge square into a signed determinant. -/
theorem edge_labels (A B C D n b j l p q α β : K)
    (h₂ : A*C=j^2) (h₁ : A*D+C*B+n=2*j*l) (h₀ : B*D+b=l^2)
    (hp : p^2=A) (hq : q^2=C) (ha : α^2=b*A-n*B) (hb : β^2=b*C-n*D) :
    (p*β-q*α)^2=n^2 ∨ (p*β+q*α)^2=n^2 := by
  have hdiscr : (A*D+C*B+n)^2-4*(A*C)*(B*D+b)=0 := by
    rw [h₁, h₂, h₀]
    ring
  have hprod : ((p*β-q*α)^2-n^2)*((p*β+q*α)^2-n^2)=0 := calc
    _ = (p^2*β^2+q^2*α^2-n^2)^2-4*p^2*q^2*α^2*β^2 := by ring
    _ = (A*(b*C-n*D)+C*(b*A-n*B)-n^2)^2-4*A*C*(b*A-n*B)*(b*C-n*D) := by
      rw [hp,hq,ha,hb]
    _ = n^2*((A*D+C*B+n)^2-4*(A*C)*(B*D+b)) := by ring
    _ = 0 := by rw [hdiscr, mul_zero]
  exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp

theorem edge_coordinate_square (A B C D n b j l : K)
    (h₂ : A*C=j^2) (h₁ : A*D+C*B+n=2*j*l) (h₀ : B*D+b=l^2) :
    A*(b*A-n*B)=(A*l-B*j)^2 ∧ C*(b*C-n*D)=(C*l-D*j)^2 := by
  constructor
  · linear_combination B^2 * h₂ - A*B * h₁ + A^2 * h₀
  · linear_combination D^2 * h₂ - C*D * h₁ + C^2 * h₀

theorem pair_reconstruction (p q α β m : K)
    (hd : (p*β-q*α)^2=(2*m)^2) (hw : (p*α-q*β)^2=m^2) :
    (p^2-q^2)*(α^2-β^2) = -3*m^2 := by
  linear_combination hw - hd

end

end OrdinaryQuadruple

namespace OrdinaryQuadruple

/-- Scaling both coordinates by a common square-root factor scales the edge
equations by the square of that factor. The coordinates can then be rational. -/
theorem scaled_edge_labels {K : Type*} [Field K] (t A B C D n b j l p q α β : K)
    (h₂ : A*C=j^2) (h₁ : A*D+C*B+n=2*j*l) (h₀ : B*D+b=l^2)
    (hp : p^2=t*A) (hq : q^2=t*C) (ha : α^2=t*(b*A-n*B)) (hb : β^2=t*(b*C-n*D)) :
    Graph.Edge (t*n) (p,α) (q,β) := by
  have hdiscr : (A*D+C*B+n)^2-4*(A*C)*(B*D+b)=0 := by rw [h₁,h₂,h₀]; ring
  have hprod : ((p*β-q*α)^2-(t*n)^2)*((p*β+q*α)^2-(t*n)^2)=0 := calc
    _ = (p^2*β^2+q^2*α^2-(t*n)^2)^2-4*p^2*q^2*α^2*β^2 := by ring
    _ = (t*A*(t*(b*C-n*D))+t*C*(t*(b*A-n*B))-(t*n)^2)^2 -
          4*(t*A)*(t*C)*(t*(b*A-n*B))*(t*(b*C-n*D)) := by rw [hp,hq,ha,hb]
    _ = t^4*n^2*((A*D+C*B+n)^2-4*(A*C)*(B*D+b)) := by ring
    _ = 0 := by rw [hdiscr,mul_zero]
  exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp

def EdgeCoefficients (n b A B C D : ℤ) : Prop :=
  ∃ j l : ℤ, j≠0 ∧ A*C=j^2 ∧ A*D+C*B+n=2*j*l ∧ B*D+b=l^2

def CoefficientQuadruple (n b : ℤ) (A B : Fin 4 → ℤ) : Prop :=
  (∀ i, A i≠0) ∧ Function.Injective (fun i => (A i,B i)) ∧
    (∀ i j, i≠j → EdgeCoefficients n b (A i) (B i) (A j) (B j))

theorem normalize_signs {n b : ℤ} {A B : Fin 4 → ℤ} (h : CoefficientQuadruple n b A B) :
    ∃ A' B' : Fin 4 → ℤ, (∀ i, 0<A' i) ∧ (∀ i, (A' i).natAbs=(A i).natAbs) ∧ CoefficientQuadruple n b A' B' := by
  obtain ⟨hnz,hinj,hE⟩ := h
  have hpos (i : Fin 4) : 0 < A 0 * A i := by
    by_cases e : i=0
    · subst i
      exact mul_self_pos.mpr (hnz 0)
    · obtain ⟨j,l,hj,he,_,_⟩ := hE 0 i (Ne.symm e)
      rw [he,pow_two]
      exact mul_self_pos.mpr hj
  by_cases hs : 0<A 0
  · exact ⟨A,B,fun i => pos_of_mul_pos_right (hpos i) hs.le,fun _ => rfl,hnz,hinj,hE⟩
  · have hn : A 0<0 := lt_of_le_of_ne (le_of_not_gt hs) (hnz 0)
    refine ⟨fun i => -A i,fun i => -B i,?_,?_,?_,?_,?_⟩
    · exact fun i => neg_pos.mpr (neg_of_mul_pos_right (hpos i) hn.le)
    · intro i; simp
    · exact fun i => neg_ne_zero.mpr (hnz i)
    · intro i j e
      exact hinj (Prod.ext (neg_injective (congrArg Prod.fst e))
        (neg_injective (congrArg Prod.snd e)))
    · intro i j hij
      obtain ⟨a,c,ha,hac,hmid,hconst⟩ := hE i j hij
      exact ⟨a,c,ha,by simpa using hac,by simpa using hmid,by simpa using hconst⟩

theorem rational_coords {n b : ℤ} {A B : Fin 4 → ℤ} (h : CoefficientQuadruple n b A B)
    (hn : n≠0) (s : ℤ) (hs : s=A 0) :
    ∃ V : Fin 4 → ℚ × ℚ,
      (∀ i, Graph.squares (V i) =
        ((s:ℚ)*(A i:ℚ),(s:ℚ)*((b:ℚ)*(A i:ℚ)-(n:ℚ)*(B i:ℚ)))) ∧
      (∀ i, (V i).1≠0) ∧ Function.Injective (fun i => Graph.squares (V i)) ∧
      (∀ i j, i≠j → Graph.Edge ((s:ℚ)*(n:ℚ)) (V i) (V j)) := by
  classical
  obtain ⟨hnz,hinj,hE⟩ := h
  have hs0 : (s:ℚ) ≠ 0 := by exact_mod_cast hs ▸ hnz 0
  have hPc (i : Fin 4) : ∃ p : ℚ, p^2=(s:ℚ)*(A i:ℚ) := by
    by_cases hi : i=0
    · subst i
      exact ⟨s, by rw [hs, pow_two]⟩
    · obtain ⟨j,l,_,he,_,_⟩ := hE 0 i (Ne.symm hi)
      exact ⟨j, by rw [hs]; exact_mod_cast he.symm⟩
  choose P hP using hPc
  have hpn (i : Fin 4) : P i≠0 := by
    intro e
    exact mul_ne_zero hs0 (by exact_mod_cast hnz i : (A i:ℚ)≠0) (by simpa [e] using (hP i).symm)
  have hTc (i : Fin 4) : ∃ α : ℚ, α^2=(s:ℚ)*((b:ℚ)*(A i:ℚ)-(n:ℚ)*(B i:ℚ)) := by
    obtain ⟨k,hik⟩ : ∃ k : Fin 4, i≠k := by
      by_cases hi : i=0
      · exact ⟨1,hi ▸ (by decide : (0:Fin 4)≠1)⟩
      · exact ⟨0,hi⟩
    obtain ⟨j,l,_,h₂,h₁,h₀⟩ := hE i k hik
    have hEq := (edge_coordinate_square (K:=ℚ) (A i) (B i) (A k) (B k) n b j l
      (by exact_mod_cast h₂) (by exact_mod_cast h₁) (by exact_mod_cast h₀)).1
    refine ⟨(s:ℚ)*((A i:ℚ)*l-(B i:ℚ)*j)/(P i), ?_⟩
    rw [div_pow, mul_pow, ← hEq]
    apply (div_eq_iff (pow_ne_zero 2 (hpn i))).mpr
    rw [hP i]
    ring
  choose T hT using hTc
  refine ⟨fun i => (P i,T i),fun i => Prod.ext (hP i) (hT i),hpn,?_,?_⟩
  · intro i j e
    have hA := mul_left_cancel₀ hs0 ((hP i).symm.trans ((congrArg Prod.fst e).trans (hP j)))
    have hB := mul_left_cancel₀ hs0 ((hT i).symm.trans ((congrArg Prod.snd e).trans (hT j)))
    rw [hA,sub_right_inj] at hB
    exact hinj (Prod.ext (by exact_mod_cast hA)
      (by exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hn : (n:ℚ)≠0) hB))
  · intro i k hik
    obtain ⟨j,l,_,h₂,h₁,h₀⟩ := hE i k hik
    exact scaled_edge_labels (s:ℚ) (A i) (B i) (A k) (B k) n b j l (P i) (P k) (T i) (T k)
      (by exact_mod_cast h₂) (by exact_mod_cast h₁) (by exact_mod_cast h₀)
      (hP i) (hP k) (hT i) (hT k)

end OrdinaryQuadruple


namespace OrdinaryQuadruple

private theorem signed_pair_identities
    (s m b A B C D j : ℤ) (hs : s≠0)
    (h₂ : A*C=j^2) (p q α β : ℚ)
    (hp : p^2=(s:ℚ)*A) (hq : q^2=(s:ℚ)*C)
    (ha : α^2=(s:ℚ)*((b:ℚ)*A-2*(m:ℚ)*B))
    (hb : β^2=(s:ℚ)*((b:ℚ)*C-2*(m:ℚ)*D))
    (hd : Graph.minus (p,α) (q,β) ^ 2 = ((s:ℚ)*(2*(m:ℚ)))^2)
    (hw : (2*(p*α-q*β))^2=((s:ℚ)*(2*(m:ℚ)))^2) :
    ∃ r : ℤ, (r=j ∨ r= -j) ∧
      (A-C)^2*(b*A-2*m*B)=m^2*(A+4*C-4*r) ∧
      (A-C)^2*(b*C-2*m*D)=m^2*(4*A+C-4*r) := by
  let d := p*β-q*α
  let w := p*α-q*β
  change d^2=((s:ℚ)*(2*(m:ℚ)))^2 at hd
  change (2*w)^2=((s:ℚ)*(2*(m:ℚ)))^2 at hw
  have hws : w^2=((s:ℚ)*(m:ℚ))^2 := by linear_combination (1/4 : ℚ)*hw
  have hds : d=2*w ∨ d= -(2*w) := eq_or_eq_neg_of_sq_eq_sq _ _ (hd.trans hw.symm)
  have hpq : (p*q)^2=((s:ℚ)*(j:ℚ))^2 := by
    rw [mul_pow,hp,hq]
    have h₂' : (A:ℚ)*(C:ℚ)=(j:ℚ)^2 := by exact_mod_cast h₂
    calc _ = (s:ℚ)^2*((A:ℚ)*(C:ℚ)) := by ring
      _ = _ := by rw [h₂']; ring
  have hsign : ∃ ε : ℚ, ε^2=1 ∧ d=ε*(2*w) := by
    rcases hds with h | h
    · exact ⟨1,by norm_num,by simpa using h⟩
    · exact ⟨-1,by norm_num,by simpa using h⟩
  obtain ⟨ε,hε,hdε⟩ := hsign
  have hρsq : (-ε*p*q)^2=((s:ℚ)*(j:ℚ))^2 := by
    rw [mul_pow,mul_pow,neg_sq,hε,one_mul,← mul_pow,hpq]
  obtain ⟨r,hrj,hr⟩ : ∃ r : ℤ, (r=j ∨ r= -j) ∧ (s:ℚ)*(r:ℚ) = -ε*p*q := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hρsq with e | e
    · exact ⟨j,Or.inl rfl,e.symm⟩
    · exact ⟨-j,Or.inr rfl,by simpa using e.symm⟩
  have hα : (p^2-q^2)^2*α^2=w^2*(p^2+4*q^2-4*(s:ℚ)*(r:ℚ)) := calc
    _ = ((p^2-q^2)*α)^2 := by ring
    _ = (p*w+q*d)^2 := by congr 1; dsimp [d,w]; ring
    _ = _ := by rw [hdε]; linear_combination 4*w^2*hr+4*w^2*q^2*hε
  have hβ : (p^2-q^2)^2*β^2=w^2*(4*p^2+q^2-4*(s:ℚ)*(r:ℚ)) := calc
    _ = ((p^2-q^2)*β)^2 := by ring
    _ = (q*w+p*d)^2 := by congr 1; dsimp [d,w]; ring
    _ = _ := by rw [hdε]; linear_combination 4*w^2*hr+4*w^2*p^2*hε
  rw [hp,hq,ha,hws] at hα
  rw [hp,hq,hb,hws] at hβ
  have hs3 : (s:ℚ)^3≠0 := pow_ne_zero 3 (by exact_mod_cast hs)
  refine ⟨r,hrj,?_,?_⟩
  · have hcast : ((A:ℚ)-C)^2*((b:ℚ)*A-2*(m:ℚ)*B) =
        (m:ℚ)^2*((A:ℚ)+4*C-4*r) :=
      mul_left_cancel₀ hs3 (by linear_combination hα)
    exact_mod_cast hcast
  · have hcast : ((A:ℚ)-C)^2*((b:ℚ)*C-2*(m:ℚ)*D) =
        (m:ℚ)^2*(4*(A:ℚ)+C-4*r) :=
      mul_left_cancel₀ hs3 (by linear_combination hβ)
    exact_mod_cast hcast

/-- Only a base pair is needed for the obstruction. The coefficient equations
supply its square root, even though the graph has already identified its sign. -/
theorem select_integer_pair (m b : ℤ) (hm : m≠0) (A B : Fin 4 → ℤ)
    (hp : ∀ i, 0<A i) (h : CoefficientQuadruple (2*m) b A B) :
    ∃ i j r l : ℤ, ∃ a c : Fin 4,
      i = A a ∧ j = A c ∧ i≠j ∧
      i*j=r^2 ∧ i*B c+j*B a+2*m=2*r*l ∧
      b*i-2*m*B a≠0 ∧ b*j-2*m*B c≠0 ∧
      (i-j)^2*(b*i-2*m*B a)=m^2*(i+4*j-4*r) ∧
      (i-j)^2*(b*j-2*m*B c)=m^2*(4*i+j-4*r) ∧
      (∀ g : ℤ, g∣i → g∣j → g∣r → ∀ t, g∣A t) := by
  let s := A 0
  have hs : s≠0 := (hp 0).ne'
  obtain ⟨V,hV,hvn,hvi,hve⟩ := rational_coords h (mul_ne_zero two_ne_zero hm) s rfl
  have hsg : (s:ℚ)*(↑(2*m):ℚ)≠0 := by
    exact_mod_cast mul_ne_zero hs (mul_ne_zero two_ne_zero hm)
  obtain ⟨i,j,hij,a,c,ha,hc,hac,hd,hw,han,hcn,hspan⟩ :=
    Graph.exists_base ((s:ℚ)*((2*m:ℤ):ℚ)) hsg V hvn hvi hve
  have hsa := ha.trans (hV i)
  have hsc := hc.trans (hV j)
  have ha1 : a.1^2=(s:ℚ)*(A i:ℚ) := congrArg Prod.fst hsa
  have hc1 : c.1^2=(s:ℚ)*(A j:ℚ) := congrArg Prod.fst hsc
  have ha2 : a.2^2=(s:ℚ)*((b:ℚ)*(A i:ℚ)-2*(m:ℚ)*(B i:ℚ)) := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using (show a.2^2 = _ from congrArg Prod.snd hsa)
  have hc2 : c.2^2=(s:ℚ)*((b:ℚ)*(A j:ℚ)-2*(m:ℚ)*(B j:ℚ)) := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using (show c.2^2 = _ from congrArg Prod.snd hsc)
  have hnA : A i≠A j := by
    intro e
    exact hac (by rw [ha1,hc1,e])
  have hT : b*A i-2*m*B i≠0 := by
    intro e
    have e' : (b:ℚ)*(A i:ℚ)-2*(m:ℚ)*(B i:ℚ)=0 := by exact_mod_cast e
    exact pow_ne_zero 2 han (by rw [ha2,e',mul_zero])
  have hU : b*A j-2*m*B j≠0 := by
    intro e
    have e' : (b:ℚ)*(A j:ℚ)-2*(m:ℚ)*(B j:ℚ)=0 := by exact_mod_cast e
    exact pow_ne_zero 2 hcn (by rw [hc2,e',mul_zero])
  obtain ⟨k,l,_,h₂,h₁,_⟩ := h.2.2 i j hij
  obtain ⟨r,hr,hf,hg⟩ := signed_pair_identities s m b (A i) (B i) (A j) (B j) k hs h₂
    a.1 c.1 a.2 c.2 ha1 hc1 ha2 hc2
    (by simpa only [Int.cast_mul,Int.cast_ofNat] using hd)
    (by simpa only [Int.cast_mul,Int.cast_ofNat] using hw)
  have hs0 : (s:ℚ)≠0 := by exact_mod_cast hs
  have h₂q : (A i:ℚ)*(A j:ℚ)=(k:ℚ)^2 := by exact_mod_cast h₂
  have hcross : (a.1*c.1)^2=((s:ℚ)*(k:ℚ))^2 := by
    rw [mul_pow,ha1,hc1]
    calc _ = (s:ℚ)^2*((A i:ℚ)*(A j:ℚ)) := by ring
      _ = _ := by rw [h₂q]; ring
  obtain ⟨k',hk',hecross⟩ : ∃ k' : ℤ, (k'=k ∨ k'= -k) ∧ a.1*c.1=(s:ℚ)*(k':ℚ) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hcross with e | e
    · exact ⟨k,Or.inl rfl,e⟩
    · exact ⟨-k,Or.inr rfl,by simpa using e⟩
  have hcontent (g : ℤ) (hgi : g∣A i) (hgj : g∣A j) (hgk : g∣k) (t : Fin 4) : g∣A t := by
    rcases hspan t with rfl | rfl | ⟨x,y,hx,hy,he⟩
    · exact hgi
    · exact hgj
    obtain ⟨e,he'⟩ : ∃ e : ℤ, x*y=(e:ℚ) := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ⟨1,by norm_num⟩
      · exact ⟨-1,by norm_num⟩
      · exact ⟨-1,by norm_num⟩
      · exact ⟨1,by norm_num⟩
    have hxx : x^2=1 := by rcases hx with rfl | rfl <;> norm_num
    have hyy : y^2=1 := by rcases hy with rfl | rfl <;> norm_num
    have hcoord : (V t).1^2=(s:ℚ)*(A t:ℚ) := congrArg Prod.fst (hV t)
    have hAt : (s:ℚ)*(A t:ℚ)=(s:ℚ)*((A i:ℚ)+(A j:ℚ)+2*(e:ℚ)*(k':ℚ)) := calc
      _ = (x*a.1+y*c.1)^2 := hcoord.symm.trans he
      _ = x^2*a.1^2+y^2*c.1^2+2*(x*y)*(a.1*c.1) := by ring
      _ = _ := by rw [hxx,hyy,ha1,hc1,he',hecross]; ring
    have hInt : A t=A i+A j+2*e*k' := by exact_mod_cast mul_left_cancel₀ hs0 hAt
    obtain ⟨ki,hei⟩ := hgi
    obtain ⟨kj,hej⟩ := hgj
    obtain ⟨kk,hek⟩ := hgk
    rcases hk' with rfl | rfl
    · exact ⟨ki+kj+2*e*kk, by rw [hInt,hei,hej,hek]; ring⟩
    · exact ⟨ki+kj-2*e*kk, by rw [hInt,hei,hej,hek]; ring⟩
  rcases hr with hr | hr
  · subst r
    exact ⟨A i,A j,k,l,i,j,rfl,rfl,hnA,h₂,h₁,hT,hU,hf,hg,hcontent⟩
  · subst r
    refine ⟨A i,A j,-k,-l,i,j,rfl,rfl,hnA,?_,?_,hT,hU,hf,hg,?_⟩
    · simpa [h₂]
    · simpa [h₁]
    · intro g hi hj hk
      obtain ⟨k0,h0⟩ := hk
      exact hcontent g hi hj ⟨-k0, by linear_combination -h0⟩

end OrdinaryQuadruple

namespace OrdinaryQuadruple

open Polynomial

private noncomputable def revLine (a b : ℤ) : ℤ[X] := C a * X + C b

private noncomputable def trinomial (a b c : ℤ) : ℤ[X] :=
  C a * X^2+C b*X+C c

private theorem expand_revLine (A B C' D n b : ℤ) :
    revLine A B * revLine C' D + revLine n b =
      trinomial (A*C') (A*D+C'*B+n) (B*D+b) := by
  simp only [revLine,trinomial,map_add,map_mul]
  ring

private theorem expand_revSq (j l : ℤ) :
    revLine j l ^ 2 = trinomial (j^2) (2*j*l) (l^2) := by
  simp only [revLine,trinomial,map_pow,map_ofNat,map_mul]
  ring

private theorem coeff_two_tri (a b c : ℤ) : (trinomial a b c).coeff 2 = a := by
  simp only [trinomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private theorem coeff_one_tri (a b c : ℤ) : (trinomial a b c).coeff 1 = b := by
  simp only [trinomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private theorem coeff_zero_tri (a b c : ℤ) : (trinomial a b c).coeff 0 = c := by
  simp only [trinomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem edge_coefficients {A B C' D n b : ℤ} (hA : A≠0) (hC : C'≠0)
    (R : ℤ[X]) (h : revLine A B * revLine C' D + revLine n b = R^2) :
    ∃ j l : ℤ, j≠0 ∧ A*C'=j^2 ∧ A*D+C'*B+n=2*j*l ∧ B*D+b=l^2 := by
  rw [expand_revLine] at h
  have hdeg : (trinomial (A*C') (A*D+C'*B+n) (B*D+b)).natDegree=2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      simp only [trinomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        h0,h1,h2,Ne.symm h1,Ne.symm h2,if_false,mul_zero,add_zero]
    · rw [coeff_two_tri]
      exact mul_ne_zero hA hC
  rw [h, natDegree_pow] at hdeg
  obtain ⟨j,hj,l,hRl⟩ := natDegree_eq_one.mp (by omega : R.natDegree=1)
  obtain rfl : R = revLine j l := hRl.symm
  rw [expand_revSq] at h
  refine ⟨j,l,hj, ?_, ?_, ?_⟩
  · simpa only [coeff_two_tri] using congrArg (fun p : ℤ[X] => p.coeff 2) h
  · simpa only [coeff_one_tri] using congrArg (fun p : ℤ[X] => p.coeff 1) h
  · simpa only [coeff_zero_tri] using congrArg (fun p : ℤ[X] => p.coeff 0) h

end OrdinaryQuadruple

namespace CanonicalQuadruple

private theorem dvd_common_of_coprime {d m a b : ℤ} (h : IsCoprime a b)
    (ha : d ∣ m*a) (hb : d ∣ m*b) : d ∣ m := by
  obtain ⟨x,y,he⟩ := h
  have hh := dvd_add (ha.mul_left x) (hb.mul_left y)
  convert hh using 1
  linear_combination -m * he

private theorem coprime_sub_sq (u v : ℤ) (h : IsCoprime u v) :
    IsCoprime (u-v) (u^2) := by
  obtain ⟨a,b,hab⟩ := h
  refine IsCoprime.pow_right (n := 2) ⟨-b,a+b,?_⟩
  linear_combination hab

private theorem coprime_add_sq (u v : ℤ) (h : IsCoprime u v) :
    IsCoprime (u+v) (u^2) := by
  obtain ⟨a,b,hab⟩ := h
  refine IsCoprime.pow_right (n := 2) ⟨b,a-b,?_⟩
  linear_combination hab

private theorem int_square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  have he : a % 2 ≡ a [ZMOD 2] := Int.emod_emod .. 
  have he' := he.pow 2
  change ((a % 2)^2) % 2 = a^2 % 2 at he'
  have h : a % 2=0 ∨ a % 2=1 := by omega
  rcases h with ha | ha <;> rw [ha] at he' ⊢ <;> norm_num at he' ⊢ <;> omega

private theorem odd_square_mod_eight (a : ℤ) (h : a % 2=1) : a^2 % 8 = 1 := by
  have he : a % 8 ≡ a [ZMOD 8] := Int.emod_emod ..
  have he' := he.pow 2
  change ((a % 8)^2) % 8 = a^2 % 8 at he'
  have hh : a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 := by omega
  rcases hh with ha | ha | ha | ha <;> rw [ha] at he' <;> norm_num at he' <;> omega

private theorem eight_dvd_of_two_dvd (u v : ℤ) (huv : IsCoprime u v)
    (h : 2 ∣ u^2-v^2) : 8 ∣ u^2-v^2 := by
  have he : v^2 ≡ u^2 [ZMOD 2] := Int.modEq_iff_dvd.mpr h
  change v^2 % 2=u^2 % 2 at he
  rw [int_square_mod_two, int_square_mod_two] at he
  have ho : u % 2=1 := by
    by_contra hh
    have hu : (2:ℤ) ∣ u := by omega
    have hv : (2:ℤ) ∣ v := by omega
    have h1 := dvd_common_of_coprime (m := 1) huv (by simpa using hu) (by simpa using hv)
    norm_num at h1
  have hv : v % 2=1 := he.trans ho
  apply Int.modEq_iff_dvd.mp
  change v^2 % 8=u^2 % 8
  rw [odd_square_mod_eight v hv,odd_square_mod_eight u ho]

private theorem coprime_eight_three : IsCoprime (8:ℤ) 3 := ⟨-1,3,by decide⟩

private theorem normalized_factor (m b u v B D : ℤ) (hm : 0<m)
    (hΔ : 0<u^2-v^2) (hc : IsCoprime u v) (hb : IsCoprime m b)
    (hT : (u^2-v^2)^2*(b*u^2-2*m*B)=(m*(u-2*v))^2)
    (hU : (u^2-v^2)^2*(b*v^2-2*m*D)=(m*(2*u-v))^2) :
    ∃ f : ℤ, (f=1 ∨ f=3) ∧ u^2-v^2=f*m ∧
      f∣u-2*v ∧ f^2*(b*u^2-2*m*B)=(u-2*v)^2 := by
  let Δ := u^2-v^2
  change 0<Δ at hΔ
  change Δ^2*(b*u^2-2*m*B)=(m*(u-2*v))^2 at hT
  change Δ^2*(b*v^2-2*m*D)=(m*(2*u-v))^2 at hU
  have hL : Δ∣m*(u-2*v) := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,hT.symm⟩
  have hR : Δ∣m*(2*u-v) := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,hU.symm⟩
  have hdu : Δ ∣ (3*m)*u := by convert dvd_sub (hR.mul_left (2:ℤ)) hL using 1; ring
  have hdv : Δ ∣ (3*m)*v := by convert dvd_sub hR (hL.mul_left (2:ℤ)) using 1; ring
  obtain ⟨q,hq⟩ := dvd_common_of_coprime hc hdu hdv
  have hpq : 0<q := pos_of_mul_pos_left (by rw [mul_comm q Δ,← hq]; omega) hΔ.le
  have hq3m : q ∣ 3*m := ⟨Δ, by rw [hq,mul_comm]⟩
  have eq9 (T s : ℤ) (he : Δ^2*T=(m*s)^2) : 9*T=q^2*s^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
    calc
      _ = (3*m)^2*T := by ring
      _ = q^2*(Δ^2*T) := by rw [hq]; ring
      _ = _ := by rw [he]; ring
  have hT' := eq9 _ _ hT
  have hU' := eq9 _ _ hU
  have qdiv (a C s : ℤ) (h : 9*(b*a^2-2*m*C)=q^2*s^2) : q ∣ (9*b)*a^2 := by
    refine ⟨q*s^2+Δ*(6*C),?_⟩
    linear_combination h+(6*C)*hq
  have hd9b := dvd_common_of_coprime (hc.pow (m:=2) (n:=2)) (qdiv u B _ hT') (qdiv v D _ hU')
  have hq9 := dvd_common_of_coprime hb (show q∣9*m from hq3m.trans ⟨3,by ring⟩) hd9b
  have hqnat : q.toNat∣(3:ℕ)^2 := by
    apply Int.natCast_dvd_natCast.mp
    simpa [Int.toNat_of_nonneg hpq.le] using hq9
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hqnat
  have hqsmall : q=1 ∨ q=3 ∨ q=9 := by
    interval_cases k <;> norm_num at he <;> omega
  have hthree : ¬ q=9 := by
    intro e
    subst q
    have hm3 : m=3*Δ := by omega
    have hTu : b*u^2-2*m*B=(3*(u-2*v))^2 := by linarith only [hT']
    have hUv : b*v^2-2*m*D=(3*(2*u-v))^2 := by linarith only [hU']
    have h3b := dvd_common_of_coprime (hc.pow (m:=2) (n:=2))
      (show (3:ℤ)∣b*u^2 from ⟨3*(u-2*v)^2+2*Δ*B,by linear_combination hTu+2*B*hm3⟩)
      (show (3:ℤ)∣b*v^2 from ⟨3*(2*u-v)^2+2*Δ*D,by linear_combination hUv+2*D*hm3⟩)
    have h1 := dvd_common_of_coprime (m:=1) hb
      (by simpa using (show (3:ℤ)∣m from ⟨Δ,hm3⟩)) (by simpa using h3b)
    norm_num at h1
  have hfD (f : ℤ) (he : Δ=f*m) : f∣u-2*v := by
    rw [he,mul_comm] at hL
    obtain ⟨c,hc'⟩ := hL
    exact ⟨c,mul_left_cancel₀ hm.ne' (by linear_combination hc')⟩
  have hfT (f : ℤ) (he : Δ=f*m) : f^2*(b*u^2-2*m*B)=(u-2*v)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
    rw [he] at hT
    linear_combination hT
  rcases hqsmall with h | h | h
  · have he : Δ=3*m := by rw [h,mul_one] at hq; exact hq.symm
    exact ⟨3,Or.inr rfl,he,hfD 3 he,hfT 3 he⟩
  · have he : Δ=1*m := by rw [h] at hq; omega
    exact ⟨1,Or.inl rfl,he,hfD 1 he,hfT 1 he⟩
  · exact (hthree h).elim

private theorem coprime_two_of_odd (u : ℤ) (h : u % 2=1) : IsCoprime (2:ℤ) u :=
  ⟨(1-u)/2,1,by omega⟩

private theorem odd_pair_of_even_difference (u v : ℤ) (huv : IsCoprime u v)
    (h : 2 ∣ u^2-v^2) : u % 2=1 ∧ v % 2=1 := by
  have he : v^2 ≡ u^2 [ZMOD 2] := Int.modEq_iff_dvd.mpr h
  change v^2 % 2=u^2 % 2 at he
  rw [int_square_mod_two,int_square_mod_two] at he
  have ho : u % 2=1 := by
    by_contra hh
    have hu : (2:ℤ)∣u := by omega
    have hv : (2:ℤ)∣v := by omega
    have h1 := dvd_common_of_coprime (m:=1) huv (by simpa using hu) (by simpa using hv)
    norm_num at h1
  exact ⟨ho,he.trans ho⟩

theorem canonical_divisibility (m b u v B D : ℤ) (hm : 0<m)
    (hp : 0<u-v) (hq : 0<u+v) (hv : v≠0) (hc : IsCoprime u v) (hb : IsCoprime m b)
    (hne : u-2*v≠0)
    (hT : (u^2-v^2)^2*(b*u^2-2*m*B)=(m*(u-2*v))^2)
    (hU : (u^2-v^2)^2*(b*v^2-2*m*D)=(m*(2*u-v))^2) :
    1<m ∧ (m % 2=1 ∨ 8∣m) ∧
      ((if 2∣m then 16*m else m)∣(b-1)*(b-9) ∨
       (if 2∣m then 16*m else m)∣(9*b-1)*(b-1)) := by
  have hdiff : u^2-v^2=(u-v)*(u+v) := by ring
  have hΔ : 0<u^2-v^2 := hdiff.symm ▸ mul_pos hp hq
  obtain ⟨f,hf,hfm,hfdiv,heq⟩ := normalized_factor m b u v B D hm hΔ hc hb hT hU
  have hf0 : f≠0 := by rcases hf with rfl|rfl <;> decide
  have hfl : f∣3 := by rcases hf with rfl|rfl <;> decide
  have hup : f∣u+v := by convert dvd_add hfdiv (hfl.mul_right v) using 1; ring
  obtain ⟨t,ht⟩ := hup
  have hmt : m=(u-v)*t := by
    apply mul_left_cancel₀ hf0
    rw [hdiff,ht] at hfm
    linear_combination -hfm
  let E := 4-f
  let z := E*u-2*t
  have hfz : f*z=u-2*v := by
    dsimp [z,E]
    rcases hf with h | h
    · rw [h] at ht ⊢
      linear_combination 2*ht
    · rw [h] at ht ⊢
      linear_combination 2*ht
  have hZ : b*u^2-2*m*B=z^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hf0)
    rw [← hfz] at heq
    linear_combination heq
  have hM1 : 1<m := by
    by_contra hm1
    have he : m=1 := by omega
    have he' : (u-v)*(u+v) = 1 ∨ (u-v)*(u+v)=3 := by
      rw [← hdiff,hfm,he]
      omega
    have hmax : (u-v)*(u+v)≤3 := by omega
    have hm1' : u-v≤3 := by
      nlinarith [mul_nonneg (show 0≤u-v by omega) (show 0≤u+v-1 by omega)]
    have hm2' : u+v≤3 := by
      nlinarith [mul_nonneg (show 0≤u-v-1 by omega) (show 0≤u+v by omega)]
    have hu0 : 1≤u := by omega
    have hu1 : u≤3 := by omega
    have hv0 : -1≤v := by omega
    have hv1 : v≤1 := by omega
    interval_cases u <;> interval_cases v <;>
      first | (norm_num at he'; done) | (norm_num at hv; done) |
        (norm_num at hne; done) | (norm_num at hfm hfdiv; omega)
  let L : ℤ := if 2∣m then 4 else 1
  have hL4 : L∣4 := by dsimp [L]; split <;> decide
  have hA : IsCoprime (u-v) (u^2) := coprime_sub_sq u v hc
  have hB : IsCoprime t (u^2) := (coprime_add_sq u v hc).of_isCoprime_of_dvd_left ⟨f,by rw [ht,mul_comm]⟩
  have haux : (m % 2=1 ∨ 8∣m) ∧ IsCoprime L (u^2) ∧ L*(u-v)∣2*m ∧ L*t∣2*m := by
    by_cases hm2 : 2∣m
    · have delta2 : 2∣u^2-v^2 := by rw [hfm]; exact hm2.mul_left _
      obtain ⟨huo,hvo⟩ := odd_pair_of_even_difference u v hc delta2
      have ha2 : 2∣u-v := by omega
      have ht2 : 2∣t := by rcases hf with h|h <;> rw [h] at ht <;> omega
      have h8Δ := eight_dvd_of_two_dvd u v hc delta2
      have h8m : 8∣m := by
        rw [hfm] at h8Δ
        rcases hf with rfl|rfl
        · simpa using h8Δ
        · exact coprime_eight_three.dvd_of_dvd_mul_left h8Δ
      have heL : L=4 := if_pos hm2
      refine ⟨Or.inr h8m,?_,?_,?_⟩
      · rw [heL]
        exact (coprime_two_of_odd u huo).pow (m:=2) (n:=2)
      · obtain ⟨t',ht'⟩ := ht2
        refine ⟨t',?_⟩
        rw [heL,hmt,ht']
        ring
      · obtain ⟨a,ha⟩ := ha2
        refine ⟨a,?_⟩
        rw [heL,hmt,ha]
        ring
    · have heL : L=1 := if_neg hm2
      refine ⟨Or.inl (by omega),?_,?_,?_⟩
      · rw [heL]; exact isCoprime_one_left
      · exact ⟨2*t,by rw [heL,hmt]; ring⟩
      · exact ⟨2*(u-v),by rw [heL,hmt]; ring⟩
  obtain ⟨hpar,hL,ha2m,ht2m⟩ := haux
  have ha : L*(u-v)∣f^2*b-1 := by
    apply (hL.mul_left hA).dvd_of_dvd_mul_right
    have hh₁ := ha2m.mul_right (f^2*B)
    have hh₂ := (mul_dvd_mul_right hL4 (u-v)).mul_right v
    convert dvd_sub hh₁ hh₂ using 1
    linear_combination heq
  have ht' : L*t∣b-E^2 := by
    apply (hL.mul_left hB).dvd_of_dvd_mul_right
    have hh₁ := ht2m.mul_right B
    have hh₂ := (mul_dvd_mul_right hL4 t).mul_right (E*u-t)
    convert dvd_sub hh₁ hh₂ using 1
    dsimp [z] at hZ
    linear_combination hZ
  have hprod := mul_dvd_mul ha ht'
  have hel : (L*(u-v))*(L*t) = (if 2∣m then 16*m else m) := by
    by_cases h2 : 2∣m <;> simp only [L,h2,if_true,if_false] <;> rw [hmt] <;> ring
  rw [hel] at hprod
  refine ⟨hM1,hpar,?_⟩
  rcases hf with h | h
  · left
    simpa [E,h] using hprod
  · right
    simpa [E,h] using hprod

end CanonicalQuadruple

namespace CanonicalQuadruple

private theorem lift_unit (n d x : ℕ) (hn : n≠0) (hx : d.Coprime x) :
    ∃ z : ℕ, n.Coprime z ∧ z ≡ x [MOD d] := by
  classical
  let ps := n.primeFactorsList.filter fun p => ¬p∣d
  let P := ps.prod
  have coprime_prod (l : List ℕ) (h : ∀ p ∈ l, d.Coprime p) : d.Coprime l.prod := by
    induction l with
    | nil => exact Nat.coprime_one_right d
    | cons p l ih =>
      exact (h p (by simp)).mul_right (ih (fun q hq => h q (by simp [hq])))
  have hP : d.Coprime P := by
    apply coprime_prod
    intro p hp
    have hp' := List.mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactorsList hp'.1).coprime_iff_not_dvd.mpr (of_decide_eq_true hp'.2)).symm
  obtain ⟨z,hzd,hzP⟩ := Nat.chineseRemainder hP x 1
  refine ⟨z,?_,hzd⟩
  by_contra h
  obtain ⟨p,hp,hpn,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  by_cases hpd : p∣d
  · exact (hp.coprime_iff_not_dvd.mp (hx.of_dvd_left hpd)) ((hzd.dvd_iff hpd).mp hpz)
  · have hpP : p∣P := List.dvd_prod (List.mem_filter.mpr
      ⟨(Nat.mem_primeFactorsList hn).mpr ⟨hp,hpn⟩,decide_eq_true hpd⟩)
    exact hp.not_dvd_one ((hzP.dvd_iff hpP).mp hpz)

private def P₁ (b : ℤ) : ℤ := (b-1)*(b-9)
private def P₃ (b : ℤ) : ℤ := (9*b-1)*(b-1)

private theorem modEq_P₁ {n a b : ℤ} (h : a ≡ b [ZMOD n]) : P₁ a ≡ P₁ b [ZMOD n] :=
  (h.sub Int.ModEq.rfl).mul (h.sub Int.ModEq.rfl)

private theorem modEq_P₃ {n a b : ℤ} (h : a ≡ b [ZMOD n]) : P₃ a ≡ P₃ b [ZMOD n] :=
  ((Int.ModEq.rfl.mul h).sub Int.ModEq.rfl).mul (h.sub Int.ModEq.rfl)

private def DivCriterion (m : ℕ) (z : ℤ) : Prop :=
  (if 2∣(m:ℤ) then 16*(m:ℤ) else (m:ℤ))∣P₁ (z^2) ∨
  (if 2∣(m:ℤ) then 16*(m:ℤ) else (m:ℤ))∣P₃ (z^2)

private theorem local_test (m d x : ℕ) (hm : 0<m) (hd : d∣m) (hx : d.Coprime x)
    (h : ∀ z : ℕ, (2*m).Coprime z → DivCriterion m z) :
    (d:ℤ)∣P₁ ((x:ℤ)^2) ∨ (d:ℤ)∣P₃ ((x:ℤ)^2) := by
  obtain ⟨z,hz,hzx⟩ := lift_unit (2*m) d x (by omega) hx
  have he : (z:ℤ)^2 ≡ (x:ℤ)^2 [ZMOD (d:ℤ)] := (Int.natCast_modEq_iff.mpr hzx).pow 2
  have hd' : (d:ℤ)∣(if 2∣(m:ℤ) then 16*(m:ℤ) else (m:ℤ)) := by
    have hd0 : (d:ℤ)∣(m:ℤ) := by exact_mod_cast hd
    split
    · exact hd0.mul_left _
    · exact hd0
  exact (h z hz).imp (fun h₁ => (modEq_P₁ he).dvd_iff.mp (hd'.trans h₁))
    (fun h₃ => (modEq_P₃ he).dvd_iff.mp (hd'.trans h₃))

private theorem not_twentyfive (m : ℕ) (hm : 0<m) (h : ∀ z : ℕ, (2*m).Coprime z → DivCriterion m z) :
    ¬ 25∣m := by
  intro hd
  have hbad := local_test m 25 2 hm hd (by decide) h
  norm_num [P₁,P₃] at hbad

private theorem not_sixteen (m : ℕ) (hm : 0<m) (h : ∀ z : ℕ, (2*m).Coprime z → DivCriterion m z) :
    ¬ 16∣m := by
  intro hd
  obtain ⟨z,hz,hzx⟩ := lift_unit (2*m) 16 7 (by omega) (by decide)
  have hzx' : (7:ℤ) ≡ (z:ℤ) [ZMOD 16] := (Int.natCast_modEq_iff.mpr hzx).symm
  obtain ⟨k,hk⟩ := hzx'.dvd
  have hzs : (z:ℤ)^2=17+32*(1+7*k+8*k^2) := by
    have he : (z:ℤ)=7+16*k := by omega
    rw [he]
    ring
  let y := 1+7*k+8*k^2
  change (z:ℤ)^2=17+32*y at hzs
  have h1 : P₁ ((z:ℤ)^2)-128=256*(3*y+4*y^2) := by rw [hzs]; unfold P₁; ring
  have h3 : P₃ ((z:ℤ)^2)-128=256*(9+37*y+36*y^2) := by rw [hzs]; unfold P₃; ring
  have hd' : (16:ℤ)∣(m:ℤ) := by exact_mod_cast hd
  have h2 : (2:ℤ)∣(m:ℤ) := (by decide : (2:ℤ)∣16).trans hd'
  have h256 : (256:ℤ)∣16*(m:ℤ) := by change (16:ℤ)*16∣16*(m:ℤ); exact mul_dvd_mul dvd_rfl hd'
  have hh := h z hz
  unfold DivCriterion at hh
  rw [if_pos h2] at hh
  rcases hh with hh | hh
  · have hbad := dvd_sub (h256.trans hh) (show (256:ℤ)∣P₁ ((z:ℤ)^2)-128 from ⟨_,h1⟩)
    norm_num at hbad
  · have hbad := dvd_sub (h256.trans hh) (show (256:ℤ)∣P₃ ((z:ℤ)^2)-128 from ⟨_,h3⟩)
    norm_num at hbad

private theorem odd_without_five (m d : ℕ) (hm : 0<m) (hd : d∣m) (hd2 : ¬ 2∣d)
    (hd5 : ¬ 5∣d) (h : ∀ z : ℕ, (2*m).Coprime z → DivCriterion m z) : d∣21 := by
  have hx := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hd5).symm
  have hbad := local_test m d 5 hm hd hx h
  change (d:ℤ)∣384 ∨ (d:ℤ)∣5376 at hbad
  have htwo := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hd2).symm
  rcases hbad with e | e
  · have e' : d∣2^7*3 := by exact_mod_cast e
    have h3 := (htwo.pow_right 7).dvd_of_dvd_mul_left e'
    exact h3.trans (by decide)
  · have e' : d∣2^8*21 := by exact_mod_cast e
    exact (htwo.pow_right 8).dvd_of_dvd_mul_left e'

theorem canonical_global (m : ℕ) (hm : 0<m) (hpar : m % 2=1 ∨ 8∣m)
    (h : ∀ z : ℕ, (2*m).Coprime z → DivCriterion m z) : m∣840 := by
  have hn16 := not_sixteen m hm h
  have hn25 := not_twentyfive m hm h
  obtain ⟨a,r,ha,hr,he⟩ : ∃ a r : ℕ, (a=1 ∨ a=8) ∧ ¬2∣r ∧ m=a*r := by
    rcases hpar with hp | hp
    · exact ⟨1,m,Or.inl rfl,by omega,by simp⟩
    · obtain ⟨r,hr⟩ := hp
      exact ⟨8,r,Or.inr rfl,by omega,hr⟩
  obtain ⟨c,d,hc,hd5,he'⟩ : ∃ c d : ℕ, (c=1 ∨ c=5) ∧ ¬5∣d ∧ r=c*d := by
    by_cases hh : 5∣r
    · obtain ⟨d,hd⟩ := hh
      refine ⟨5,d,Or.inr rfl,?_,hd⟩
      intro hd5
      apply hn25
      obtain ⟨t,ht⟩ := hd5
      refine ⟨a*t,?_⟩
      rw [he,hd,ht]
      ring
    · exact ⟨1,r,Or.inl rfl,hh,by simp⟩
  have hde : d∣r := ⟨c,by rw [he',mul_comm]⟩
  have hd : d∣m := hde.trans ⟨a,by rw [he,mul_comm]⟩
  have hd2 : ¬2∣d := fun h2 => hr (h2.trans hde)
  have hd21 := odd_without_five m d hm hd hd2 hd5 h
  have ha8 : a∣8 := by rcases ha with rfl|rfl <;> decide
  have hc5 : c∣5 := by rcases hc with rfl|rfl <;> decide
  rw [he,he']
  exact mul_dvd_mul ha8 (mul_dvd_mul hc5 hd21)

end CanonicalQuadruple

namespace CanonicalQuadruple

open OrdinaryQuadruple

private theorem positive_square (A C r : ℤ) (ha : 0<A) (hcop : IsCoprime A C) (h : A*C=r^2) :
    ∃ u : ℤ, 0<u ∧ A=u^2 := by
  obtain ⟨z,hz | hz⟩ := Int.sq_of_isCoprime hcop h
  · by_cases ep : 0<z
    · exact ⟨z,ep,hz⟩
    · refine ⟨-z, ?_, by simpa using hz⟩
      have hn : z≠0 := by
        intro e
        simp [e] at hz
        omega
      omega
  · nlinarith [sq_nonneg z]

private theorem base_to_criterion (m b A B C D r : ℤ) (hm : 0<m)
    (hC : 0<C) (hAC : C<A) (hcop : IsCoprime A C) (hb : IsCoprime m b)
    (h₂ : A*C=r^2) (hne : b*A-2*m*B≠0)
    (hT : (A-C)^2*(b*A-2*m*B)=m^2*(A+4*C-4*r))
    (hU : (A-C)^2*(b*C-2*m*D)=m^2*(4*A+C-4*r)) :
    1<m ∧ (m % 2=1 ∨ 8∣m) ∧
      ((if 2∣m then 16*m else m)∣P₁ b ∨ (if 2∣m then 16*m else m)∣P₃ b) := by
  obtain ⟨u,hu,hAu⟩ := positive_square A C r (hC.trans hAC) hcop h₂
  obtain ⟨v0,hv0,hCv0⟩ := positive_square C A r hC hcop.symm (mul_comm C A ▸ h₂)
  have hsq : (u*v0)^2=r^2 := by rw [mul_pow,← hAu,← hCv0,h₂]
  obtain ⟨v,hCv,hrv,hv⟩ : ∃ v : ℤ, C=v^2 ∧ r=u*v ∧ v≠0 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with e | e
    · exact ⟨v0,hCv0,e.symm,hv0.ne'⟩
    · exact ⟨-v0,by simpa using hCv0,by simpa using (congrArg Neg.neg e).symm,neg_ne_zero.mpr hv0.ne'⟩
  have huv : IsCoprime u v := by
    obtain ⟨x,y,e⟩ := hcop
    rw [hAu,hCv] at e
    exact ⟨x*u,y*v,by linear_combination e⟩
  have hvu : v^2<u^2 := by rwa [hAu,hCv] at hAC
  have hp : 0<u-v ∧ 0<u+v := by
    constructor
    · by_contra hh
      nlinarith [mul_nonneg (show 0≤v-u by omega) (show 0≤v+u by omega)]
    · by_contra hh
      nlinarith [mul_nonneg (show 0≤-v-u by omega) (show 0≤-v+u by omega)]
  rw [hAu,hCv,hrv] at hT hU
  have hT' : (u^2-v^2)^2*(b*u^2-2*m*B)=(m*(u-2*v))^2 := by linear_combination hT
  have hU' : (u^2-v^2)^2*(b*v^2-2*m*D)=(m*(2*u-v))^2 := by linear_combination hU
  have hne' : u-2*v≠0 := by
    intro e
    rw [e,mul_zero,zero_pow two_ne_zero] at hT'
    apply hne
    rw [hAu]
    exact (mul_eq_zero.mp hT').resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hvu.ne'))
  exact canonical_divisibility m b u v B D hm hp.1 hp.2 hv huv hb hne' hT' hU'

theorem canonical_for_offset (m b : ℤ) (hm : 0<m) (hb : IsCoprime (2*m) b)
    (h : Solution (2*m) b) :
    1<m ∧ (m % 2=1 ∨ 8∣m) ∧
      ((if 2∣m then 16*m else m)∣P₁ b ∨ (if 2∣m then 16*m else m)∣P₃ b) := by
  obtain ⟨A,B,hA,hAB,hG,hR⟩ := h
  have hc : CoefficientQuadruple (2*m) b A B := by
    refine ⟨hA,hAB,?_⟩
    intro i j hij
    obtain ⟨R,hR'⟩ := hR i j hij
    exact edge_coefficients (hA i) (hA j) R hR'
  obtain ⟨A',B',hAp,habs,hc'⟩ := normalize_signs hc
  obtain ⟨i,j,r,l,a,c,rfl,rfl,hn,h₂,h₁,hT,hU,hα,hβ,hspan⟩ :=
    select_integer_pair m b hm.ne' A' B' hAp hc'
  let g : ℕ := Int.gcd (A' a) (A' c)
  have hga : (g:ℤ)∣A' a := Int.gcd_dvd_left .. 
  have hgc : (g:ℤ)∣A' c := Int.gcd_dvd_right ..
  have hgr : (g:ℤ)∣r := (Int.pow_dvd_pow_iff two_ne_zero).mp (by
    rw [pow_two,← h₂]; exact mul_dvd_mul hga hgc)
  have hgm : (g:ℤ)∣2*m := by
    have hh := dvd_sub (hgr.mul_left (2*l))
      (dvd_add (hga.mul_right (B' c)) (hgc.mul_right (B' a)))
    convert hh using 1
    linear_combination h₁
  have hg1 : g=1 := hG g hgm (fun t => by
    rw [← habs t]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hspan g hga hgc hgr t)))
  have hcop : IsCoprime (A' a) (A' c) := Int.isCoprime_iff_gcd_eq_one.mpr hg1
  have hb' := hb.of_isCoprime_of_dvd_left (show m∣2*m from dvd_mul_left ..)
  rcases lt_or_gt_of_ne hn with hh | hh
  · apply base_to_criterion m b (A' c) (B' c) (A' a) (B' a) r hm (hAp a) hh hcop.symm hb'
      (by rwa [mul_comm]) hU
    · linear_combination hβ
    · linear_combination hα
  · exact base_to_criterion m b (A' a) (B' a) (A' c) (B' c) r hm (hAp c) hh hcop hb' h₂ hT hα hβ

theorem canonical_necessary (m : ℕ) (hm : 0<m)
    (h : ∀ b : ℤ, Int.gcd (2*(m:ℤ)) b=1 →
      (∃ z : ℤ, (2*(m:ℤ))∣b-z^2) → Solution (2*(m:ℤ)) b) :
    1<m ∧ m∣840 ∧ (m % 2=1 ∨ 8∣m) := by
  have hmI : 0<(m:ℤ) := by exact_mod_cast hm
  have hcrit (z : ℕ) (hz : (2*m).Coprime z) :
      1<(m:ℤ) ∧ ((m:ℤ) % 2=1 ∨ (8:ℤ)∣(m:ℤ)) ∧ DivCriterion m z := by
    have he : IsCoprime (2*(m:ℤ)) ((z:ℤ)^2) := by
      have hz' : IsCoprime (↑(2*m):ℤ) (z:ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hz)
      have hh : IsCoprime (2*(m:ℤ)) (z:ℤ) := by exact_mod_cast hz'
      exact hh.pow_right
    exact canonical_for_offset m ((z:ℤ)^2) hmI he
      (h ((z:ℤ)^2) (Int.isCoprime_iff_gcd_eq_one.mp he) ⟨z,by rw [sub_self]; exact dvd_zero _⟩)
  obtain ⟨h1,hp,_⟩ := hcrit 1 (Nat.coprime_one_right _)
  have hpar : m % 2=1 ∨ 8∣m := hp.imp (fun hh => by exact_mod_cast hh) (fun hh => by exact_mod_cast hh)
  exact ⟨by exact_mod_cast h1,canonical_global m hm hpar (fun z hz => (hcrit z hz).2.2),hpar⟩

end CanonicalQuadruple

namespace Conjectures.CenterManuscripts

open CanonicalQuadruple

theorem QuadCanonicalClassification : (by
  classical
  exact ∀ m : ℕ, 0 < m → ((∀ b : ℤ, Int.gcd (2*(m:ℤ)) b = 1 → (∃ z : ℤ, (2*(m:ℤ)) ∣ b-z^2) → ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ g : ℕ, g ∣ 2*m → (∀ i, g ∣ (A i).natAbs) → g = 1) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2)) ↔ (1 < m ∧ m ∣ 840 ∧ (Odd m ∨ 8 ∣ m)))) := by
  intro m hm
  constructor
  · intro h
    obtain ⟨h1,h840,hpar⟩ := canonical_necessary m hm (fun b hb hbs => by
      obtain ⟨A,B,hA,hAB,hG,hR⟩ := h b hb hbs
      exact ⟨A,B,hA,hAB,fun g hg hAll => hG g (by exact_mod_cast hg) hAll,hR⟩)
    exact ⟨h1,h840,hpar.imp Nat.odd_iff.mpr id⟩
  · intro h b hb hbs
    obtain ⟨A,B,hA,hAB,hG,hR⟩ := canonical_sufficient m h.1 h.2.1
      (h.2.2.imp Nat.odd_iff.mp id) b hb hbs
    exact ⟨A,B,hA,hAB,fun g hg hAll => hG g (by exact_mod_cast hg) hAll,hR⟩

end Conjectures.CenterManuscripts
