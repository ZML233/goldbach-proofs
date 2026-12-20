import Conjectures.Erdos.P114.M0536
import Conjectures.Erdos.P114.M0019
import Conjectures.Erdos.P114.M0020
section
open Finset
namespace EHP.Certificates.SmallDegreeStrips
def box7 : ℕ → ℚ
  | 1 => 553/512
  | 2 => 133/500
  | 3 => 263/1000
  | 4 => 33/50
  | 5 => 3/10
  | 7 => 1
  | _ => 0
theorem boxVariance7 :
    variancePolynomialMajorant (fun i : Fin 5 => box7 (i.val+1)) SignedVariance.terms7 < 2 := by
  decide +kernel
def row7_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def row7_1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 7, 9, 11, 13, 15, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 32, 33, 34, 35, 36, 36, 37, 37, 38, 39, 39, 39, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 43, 43]
def row7_2 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 8, 10, 13, 15, 17, 20, 21, 23, 25, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 51, 52]
def row7_3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 11, 14, 16, 19, 21, 23, 25, 27, 29, 30, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 47, 48, 49, 49, 50, 51, 51, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 55, 56]
def row7_4 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 7, 10, 13, 16, 18, 21, 23, 25, 27, 29, 31, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 55, 56, 56, 56, 57, 57, 57, 57, 57, 57, 58, 59]
def row7_5 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 4, 8, 11, 14, 17, 20, 22, 25, 27, 29, 31, 33, 34, 36, 38, 39, 41, 42, 43, 44, 45, 47, 48, 48, 49, 50, 51, 52, 53, 53, 54, 54, 55, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60]
def row7_6 : Array ℕ := #[0, 0, 0, 0, 0, 0, 1, 5, 9, 12, 15, 18, 21, 23, 26, 28, 30, 32, 34, 35, 37, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 50, 51, 52, 53, 54, 54, 55, 56, 56, 57, 57, 58, 58, 58, 59, 59, 59, 59, 60, 60, 60, 60, 60, 61, 61]
def row7_7 : Array ℕ := #[0, 0, 0, 0, 0, 0, 1, 5, 9, 13, 16, 19, 21, 24, 26, 28, 30, 32, 34, 36, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 53, 54, 55, 56, 56, 57, 57, 58, 58, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 61, 61, 62]
def height7 (x y : ℕ) : ℕ :=
  match x with
  | 0 => row7_0[y]?.getD 0
  | 1 => row7_1[y]?.getD 0
  | 2 => row7_2[y]?.getD 0
  | 3 => row7_3[y]?.getD 0
  | 4 => row7_4[y]?.getD 0
  | 5 => row7_5[y]?.getD 0
  | 6 => row7_6[y]?.getD 0
  | 7 => row7_7[y]?.getD 0
  | _ => 0
def valid7 (x y : ℕ) : Prop :=
  0 < height7 x y → sliceProductTest 6 box7 ((height7 x y : ℚ)/256)
    (stripSineLower 16 x) (box7 1*stripSineLower 112 y)
instance (x y : ℕ) : Decidable (valid7 x y) := by
  unfold valid7 sliceProductTest
  infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row0 : ∀ y : Fin 112, valid7 0 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row1 : ∀ y : Fin 112, valid7 1 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row2 : ∀ y : Fin 112, valid7 2 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row3 : ∀ y : Fin 112, valid7 3 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row4 : ∀ y : Fin 112, valid7 4 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row5 : ∀ y : Fin 112, valid7 5 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row6 : ∀ y : Fin 112, valid7 6 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid7_row7 : ∀ y : Fin 112, valid7 7 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem heightsChecked7 : ∀ x : Fin 16, ∀ y : Fin 112, valid7 x.val y.val := by
  rintro ⟨x,hx⟩ y
  interval_cases x
  · exact valid7_row0 y
  · exact valid7_row1 y
  · exact valid7_row2 y
  · exact valid7_row3 y
  · exact valid7_row4 y
  · exact valid7_row5 y
  · exact valid7_row6 y
  · exact valid7_row7 y
  · simp [valid7, height7]
  · simp [valid7, height7]
  · simp [valid7, height7]
  · simp [valid7, height7]
  · simp [valid7, height7]
  · simp [valid7, height7]
  · simp [valid7, height7]
  · simp [valid7, height7]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase0 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+0) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase1 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+1) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase2 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+2) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase3 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+3) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase4 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+4) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase5 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+5) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase6 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+6) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase7 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+7) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase8 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+8) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase9 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+9) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase10 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+10) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase11 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+11) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase12 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+12) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase13 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+13) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase14 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+14) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase15 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+15) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase16 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+16) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase17 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+17) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase18 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+18) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase19 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+19) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase20 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+20) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase21 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+21) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase22 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+22) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase23 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+23) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase24 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+24) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase25 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+25) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase26 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+26) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase27 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+27) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase28 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+28) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase29 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+29) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase30 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+30) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase31 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+31) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase32 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+32) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase33 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+33) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase34 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+34) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase35 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+35) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase36 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+36) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase37 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+37) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase38 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+38) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase39 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+39) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase40 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+40) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase41 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+41) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase42 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+42) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase43 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+43) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase44 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+44) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase45 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+45) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase46 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+46) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase47 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+47) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase48 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+48) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase49 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+49) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase50 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+50) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase51 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+51) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase52 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+52) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase53 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+53) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase54 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+54) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase55 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+55) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase56 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+56) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase57 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+57) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase58 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+58) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase59 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+59) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase60 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+60) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase61 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+61) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase62 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+62) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase63 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+63) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase64 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+64) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase65 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+65) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase66 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+66) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase67 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+67) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase68 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+68) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase69 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+69) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase70 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+70) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase71 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+71) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase72 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+72) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase73 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+73) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase74 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+74) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase75 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+75) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase76 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+76) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase77 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+77) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase78 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+78) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase79 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+79) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase80 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+80) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase81 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+81) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase82 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+82) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase83 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+83) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase84 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+84) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase85 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+85) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase86 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+86) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase87 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+87) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase88 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+88) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase89 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+89) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase90 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+90) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase91 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+91) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase92 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+92) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase93 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+93) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase94 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+94) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase95 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+95) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase96 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+96) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase97 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+97) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase98 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+98) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase99 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+99) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase100 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+100) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase101 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+101) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase102 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+102) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase103 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+103) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase104 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+104) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase105 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+105) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase106 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+106) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase107 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+107) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase108 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+108) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase109 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+109) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase110 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+110) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase111 : 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+111) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem areaChecked7 : ∀ k : Fin 112, 3371 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+k.val) 2) := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_phase0
  · exact area7_phase1
  · exact area7_phase2
  · exact area7_phase3
  · exact area7_phase4
  · exact area7_phase5
  · exact area7_phase6
  · exact area7_phase7
  · exact area7_phase8
  · exact area7_phase9
  · exact area7_phase10
  · exact area7_phase11
  · exact area7_phase12
  · exact area7_phase13
  · exact area7_phase14
  · exact area7_phase15
  · exact area7_phase16
  · exact area7_phase17
  · exact area7_phase18
  · exact area7_phase19
  · exact area7_phase20
  · exact area7_phase21
  · exact area7_phase22
  · exact area7_phase23
  · exact area7_phase24
  · exact area7_phase25
  · exact area7_phase26
  · exact area7_phase27
  · exact area7_phase28
  · exact area7_phase29
  · exact area7_phase30
  · exact area7_phase31
  · exact area7_phase32
  · exact area7_phase33
  · exact area7_phase34
  · exact area7_phase35
  · exact area7_phase36
  · exact area7_phase37
  · exact area7_phase38
  · exact area7_phase39
  · exact area7_phase40
  · exact area7_phase41
  · exact area7_phase42
  · exact area7_phase43
  · exact area7_phase44
  · exact area7_phase45
  · exact area7_phase46
  · exact area7_phase47
  · exact area7_phase48
  · exact area7_phase49
  · exact area7_phase50
  · exact area7_phase51
  · exact area7_phase52
  · exact area7_phase53
  · exact area7_phase54
  · exact area7_phase55
  · exact area7_phase56
  · exact area7_phase57
  · exact area7_phase58
  · exact area7_phase59
  · exact area7_phase60
  · exact area7_phase61
  · exact area7_phase62
  · exact area7_phase63
  · exact area7_phase64
  · exact area7_phase65
  · exact area7_phase66
  · exact area7_phase67
  · exact area7_phase68
  · exact area7_phase69
  · exact area7_phase70
  · exact area7_phase71
  · exact area7_phase72
  · exact area7_phase73
  · exact area7_phase74
  · exact area7_phase75
  · exact area7_phase76
  · exact area7_phase77
  · exact area7_phase78
  · exact area7_phase79
  · exact area7_phase80
  · exact area7_phase81
  · exact area7_phase82
  · exact area7_phase83
  · exact area7_phase84
  · exact area7_phase85
  · exact area7_phase86
  · exact area7_phase87
  · exact area7_phase88
  · exact area7_phase89
  · exact area7_phase90
  · exact area7_phase91
  · exact area7_phase92
  · exact area7_phase93
  · exact area7_phase94
  · exact area7_phase95
  · exact area7_phase96
  · exact area7_phase97
  · exact area7_phase98
  · exact area7_phase99
  · exact area7_phase100
  · exact area7_phase101
  · exact area7_phase102
  · exact area7_phase103
  · exact area7_phase104
  · exact area7_phase105
  · exact area7_phase106
  · exact area7_phase107
  · exact area7_phase108
  · exact area7_phase109
  · exact area7_phase110
  · exact area7_phase111
end EHP.Certificates.SmallDegreeStrips
end
section
open Finset
namespace EHP.Certificates.SmallDegreeStrips
def box6 : ℕ → ℚ
  | 1 => 849/512
  | 2 => 3/5
  | 3 => 1/4
  | 4 => 1/4
  | 6 => 1
  | _ => 0
theorem boxVariance6 :
    variancePolynomialMajorant (fun i : Fin 4 => box6 (i.val+1)) SignedVariance.terms6 < 2 := by
  decide +kernel
def heights6 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 8, 10, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 29,
    0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 11, 13, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 29, 30, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 34,
    0, 0, 0, 0, 0, 0, 0, 4, 7, 11, 13, 16, 18, 20, 22, 24, 25, 26, 27, 29, 29, 30, 31, 32, 32, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 36,
    0, 0, 0, 0, 0, 0, 1, 5, 9, 12, 15, 17, 20, 22, 23, 25, 26, 28, 29, 30, 31, 32, 32, 33, 34, 34, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37,
    0, 0, 0, 0, 0, 0, 2, 6, 10, 13, 16, 18, 20, 22, 24, 26, 27, 28, 29, 31, 32, 32, 33, 34, 34, 35, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38]
def height6 (x y : ℕ) : ℕ :=
  if y < 36 then heights6[36*x+y]?.getD 0 else 0
def valid6 (x y : ℕ) : Prop :=
  0 < height6 x y → sliceProductTest 5 box6 ((height6 x y : ℚ)/128)
    (stripSineLower 12 x) (box6 1*stripSineLower 72 y)
instance (x y : ℕ) : Decidable (valid6 x y) := by
  unfold valid6 sliceProductTest
  infer_instance
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row0 : ∀ y : Fin 72, valid6 0 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row1 : ∀ y : Fin 72, valid6 1 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row2 : ∀ y : Fin 72, valid6 2 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row3 : ∀ y : Fin 72, valid6 3 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row4 : ∀ y : Fin 72, valid6 4 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row5 : ∀ y : Fin 72, valid6 5 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row6 : ∀ y : Fin 72, valid6 6 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row7 : ∀ y : Fin 72, valid6 7 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row8 : ∀ y : Fin 72, valid6 8 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row9 : ∀ y : Fin 72, valid6 9 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row10 : ∀ y : Fin 72, valid6 10 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem valid6_row11 : ∀ y : Fin 72, valid6 11 y.val := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
theorem heightsChecked6 : ∀ x : Fin 12, ∀ y : Fin 72, valid6 x.val y.val := by
  rintro ⟨x,hx⟩ y
  interval_cases x
  · exact valid6_row0 y
  · exact valid6_row1 y
  · exact valid6_row2 y
  · exact valid6_row3 y
  · exact valid6_row4 y
  · exact valid6_row5 y
  · exact valid6_row6 y
  · exact valid6_row7 y
  · exact valid6_row8 y
  · exact valid6_row9 y
  · exact valid6_row10 y
  · exact valid6_row11 y
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase0 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+0) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase1 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+1) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase2 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+2) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase3 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+3) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase4 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+4) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase5 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+5) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase6 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+6) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase7 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+7) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase8 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+8) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase9 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+9) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase10 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+10) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase11 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+11) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase12 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+12) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase13 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+13) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase14 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+14) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase15 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+15) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase16 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+16) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase17 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+17) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase18 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+18) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase19 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+19) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase20 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+20) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase21 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+21) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase22 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+22) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase23 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+23) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase24 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+24) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase25 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+25) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase26 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+26) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase27 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+27) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase28 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+28) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase29 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+29) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase30 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+30) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase31 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+31) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase32 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+32) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase33 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+33) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase34 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+34) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase35 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+35) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase36 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+36) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase37 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+37) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase38 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+38) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase39 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+39) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase40 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+40) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase41 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+41) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase42 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+42) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase43 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+43) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase44 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+44) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase45 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+45) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase46 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+46) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase47 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+47) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase48 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+48) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase49 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+49) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase50 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+50) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase51 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+51) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase52 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+52) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase53 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+53) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase54 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+54) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase55 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+55) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase56 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+56) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase57 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+57) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase58 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+58) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase59 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+59) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase60 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+60) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase61 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+61) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase62 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+62) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase63 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+63) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase64 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+64) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase65 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+65) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase66 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+66) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase67 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+67) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase68 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+68) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase69 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+69) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase70 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+70) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem area6_phase71 : 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+71) 2) := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
theorem areaChecked6 : ∀ k : Fin 72, 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+k.val) 2) := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_phase0
  · exact area6_phase1
  · exact area6_phase2
  · exact area6_phase3
  · exact area6_phase4
  · exact area6_phase5
  · exact area6_phase6
  · exact area6_phase7
  · exact area6_phase8
  · exact area6_phase9
  · exact area6_phase10
  · exact area6_phase11
  · exact area6_phase12
  · exact area6_phase13
  · exact area6_phase14
  · exact area6_phase15
  · exact area6_phase16
  · exact area6_phase17
  · exact area6_phase18
  · exact area6_phase19
  · exact area6_phase20
  · exact area6_phase21
  · exact area6_phase22
  · exact area6_phase23
  · exact area6_phase24
  · exact area6_phase25
  · exact area6_phase26
  · exact area6_phase27
  · exact area6_phase28
  · exact area6_phase29
  · exact area6_phase30
  · exact area6_phase31
  · exact area6_phase32
  · exact area6_phase33
  · exact area6_phase34
  · exact area6_phase35
  · exact area6_phase36
  · exact area6_phase37
  · exact area6_phase38
  · exact area6_phase39
  · exact area6_phase40
  · exact area6_phase41
  · exact area6_phase42
  · exact area6_phase43
  · exact area6_phase44
  · exact area6_phase45
  · exact area6_phase46
  · exact area6_phase47
  · exact area6_phase48
  · exact area6_phase49
  · exact area6_phase50
  · exact area6_phase51
  · exact area6_phase52
  · exact area6_phase53
  · exact area6_phase54
  · exact area6_phase55
  · exact area6_phase56
  · exact area6_phase57
  · exact area6_phase58
  · exact area6_phase59
  · exact area6_phase60
  · exact area6_phase61
  · exact area6_phase62
  · exact area6_phase63
  · exact area6_phase64
  · exact area6_phase65
  · exact area6_phase66
  · exact area6_phase67
  · exact area6_phase68
  · exact area6_phase69
  · exact area6_phase70
  · exact area6_phase71
end EHP.Certificates.SmallDegreeStrips
end
