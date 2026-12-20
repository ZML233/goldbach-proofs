import Conjectures.Erdos.P114.M0536
import Conjectures.Erdos.P114.M0019
import Conjectures.Erdos.P114.M2761
section
open Finset
namespace EHP.Certificates.SmallDegreeMomentStrips
def box7 : ℕ → ℚ
  | 1 => 435/512
  | 2 => 59/200
  | 3 => 267/1000
  | 4 => 33/50
  | 5 => 21/50
  | 7 => 1
  | _ => 0
theorem boxVariance7 :
    variancePolynomialMajorant (fun i : Fin 5 => box7 (i.val+1)) SignedVariance.terms7 < 2 := by
  decide +kernel
def row7_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def row7_1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 4, 4, 5, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 21, 22, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 32, 33]
def row7_2 : Array ℕ := #[0, 0, 0, 4, 7, 9, 10, 11, 13, 13, 14, 15, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 40]
def row7_3 : Array ℕ := #[0, 0, 6, 10, 13, 16, 18, 19, 20, 22, 23, 24, 24, 25, 26, 26, 27, 28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 31, 32, 32, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 44]
def row7_4 : Array ℕ := #[0, 3, 9, 14, 18, 21, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 46, 47]
def row7_5 : Array ℕ := #[0, 4, 11, 17, 21, 24, 27, 29, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53]
def row7_6 : Array ℕ := #[0, 5, 12, 18, 23, 26, 29, 32, 34, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58]
def row7_7 : Array ℕ := #[0, 5, 13, 19, 24, 27, 31, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 57, 58, 58, 58, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 62]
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
  0 < height7 x y → firstDerivativeMomentTest 6 box7 ((height7 x y : ℚ)/256)
    (stripSineLower 16 x) (box7 1*stripSineLower 112 y)
instance (x y : ℕ) : Decidable (valid7 x y) := by
  unfold valid7 firstDerivativeMomentTest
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
private theorem area7_phase0 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+0) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase1 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+1) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase2 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+2) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase3 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+3) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase4 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+4) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase5 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+5) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase6 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+6) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase7 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+7) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase8 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+8) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase9 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+9) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase10 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+10) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase11 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+11) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase12 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+12) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase13 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+13) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase14 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+14) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase15 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+15) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase16 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+16) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase17 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+17) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase18 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+18) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase19 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+19) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase20 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+20) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase21 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+21) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase22 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+22) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase23 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+23) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase24 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+24) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase25 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+25) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase26 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+26) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase27 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+27) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase28 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+28) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase29 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+29) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase30 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+30) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase31 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+31) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase32 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+32) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase33 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+33) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase34 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+34) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase35 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+35) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase36 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+36) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase37 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+37) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase38 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+38) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase39 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+39) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase40 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+40) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase41 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+41) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase42 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+42) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase43 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+43) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase44 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+44) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase45 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+45) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase46 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+46) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase47 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+47) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase48 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+48) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase49 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+49) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase50 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+50) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase51 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+51) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase52 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+52) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase53 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+53) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase54 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+54) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase55 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+55) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase56 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+56) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase57 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+57) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase58 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+58) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase59 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+59) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase60 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+60) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase61 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+61) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase62 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+62) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase63 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+63) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase64 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+64) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase65 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+65) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase66 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+66) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase67 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+67) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase68 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+68) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase69 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+69) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase70 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+70) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase71 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+71) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase72 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+72) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase73 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+73) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase74 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+74) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase75 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+75) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase76 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+76) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase77 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+77) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase78 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+78) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase79 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+79) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase80 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+80) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase81 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+81) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase82 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+82) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase83 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+83) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase84 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+84) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase85 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+85) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase86 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+86) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase87 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+87) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase88 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+88) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase89 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+89) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase90 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+90) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase91 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+91) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase92 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+92) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase93 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+93) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase94 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+94) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase95 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+95) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase96 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+96) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase97 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+97) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase98 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+98) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase99 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+99) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase100 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+100) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase101 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+101) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase102 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+102) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase103 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+103) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase104 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+104) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase105 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+105) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase106 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+106) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase107 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+107) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase108 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+108) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase109 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+109) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase110 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+110) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area7_phase111 : 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+111) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem areaChecked7 : ∀ k : Fin 112, 3375 ≤ ∑ i ∈ range 112, height7 (stripAngleMargin 16 i 1) (stripAngleMargin 112 (i+k.val) 2) := by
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
end EHP.Certificates.SmallDegreeMomentStrips
end
section
open Finset
namespace EHP.Certificates.SmallDegreeMomentStrips
def box6 : ℕ → ℚ
  | 1 => 603/512
  | 2 => 553/1000
  | 3 => 2/5
  | 4 => 2/5
  | 6 => 1
  | _ => 0
theorem boxVariance6 :
    variancePolynomialMajorant (fun i : Fin 4 => box6 (i.val+1)) SignedVariance.terms6 < 2 := by
  decide +kernel
def row6_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def row6_1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 5, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 13, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25]
def row6_2 : Array ℕ := #[0, 0, 0, 1, 6, 8, 11, 12, 14, 15, 16, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 27, 28, 29, 29, 30, 31, 32, 32, 33, 33, 34, 34, 34, 34, 35, 35, 35, 37]
def row6_3 : Array ℕ := #[0, 0, 3, 8, 12, 15, 17, 20, 21, 23, 24, 26, 27, 28, 29, 29, 30, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 43]
def row6_4 : Array ℕ := #[0, 0, 6, 12, 16, 19, 22, 25, 27, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 47, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50]
def row6_5 : Array ℕ := #[0, 1, 8, 14, 18, 22, 26, 29, 31, 33, 35, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 55, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58]
def row6_6 : Array ℕ := #[0, 2, 9, 15, 20, 24, 28, 31, 34, 36, 39, 41, 42, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 55, 56, 57, 57, 58, 59, 59, 60, 60, 61, 61, 61, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 64, 64]
def row6_7 : Array ℕ := #[0, 2, 9, 16, 21, 25, 29, 32, 35, 38, 40, 42, 44, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 60, 61, 61, 62, 63, 63, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67]
def height6 (x y : ℕ) : ℕ :=
  match x with
  | 0 => row6_0[y]?.getD 0
  | 1 => row6_1[y]?.getD 0
  | 2 => row6_2[y]?.getD 0
  | 3 => row6_3[y]?.getD 0
  | 4 => row6_4[y]?.getD 0
  | 5 => row6_5[y]?.getD 0
  | 6 => row6_6[y]?.getD 0
  | 7 => row6_7[y]?.getD 0
  | _ => 0
def valid6 (x y : ℕ) : Prop :=
  0 < height6 x y → firstDerivativeMomentTest 5 box6 ((height6 x y : ℚ)/256)
    (stripSineLower 16 x) (box6 1*stripSineLower 96 y)
instance (x y : ℕ) : Decidable (valid6 x y) := by
  unfold valid6 firstDerivativeMomentTest
  infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row0 : ∀ y : Fin 96, valid6 0 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row1 : ∀ y : Fin 96, valid6 1 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row2 : ∀ y : Fin 96, valid6 2 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row3 : ∀ y : Fin 96, valid6 3 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row4 : ∀ y : Fin 96, valid6 4 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row5 : ∀ y : Fin 96, valid6 5 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row6 : ∀ y : Fin 96, valid6 6 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid6_row7 : ∀ y : Fin 96, valid6 7 y.val := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem heightsChecked6 : ∀ x : Fin 16, ∀ y : Fin 96, valid6 x.val y.val := by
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
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase0 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+0) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase1 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+1) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase2 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+2) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase3 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+3) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase4 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+4) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase5 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+5) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase6 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+6) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase7 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+7) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase8 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+8) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase9 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+9) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase10 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+10) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase11 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+11) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase12 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+12) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase13 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+13) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase14 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+14) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase15 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+15) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase16 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+16) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase17 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+17) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase18 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+18) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase19 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+19) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase20 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+20) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase21 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+21) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase22 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+22) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase23 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+23) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase24 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+24) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase25 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+25) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase26 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+26) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase27 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+27) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase28 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+28) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase29 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+29) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase30 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+30) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase31 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+31) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase32 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+32) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase33 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+33) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase34 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+34) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase35 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+35) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase36 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+36) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase37 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+37) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase38 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+38) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase39 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+39) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase40 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+40) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase41 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+41) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase42 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+42) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase43 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+43) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase44 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+44) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase45 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+45) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase46 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+46) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase47 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+47) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase48 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+48) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase49 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+49) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase50 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+50) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase51 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+51) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase52 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+52) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase53 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+53) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase54 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+54) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase55 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+55) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase56 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+56) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase57 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+57) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase58 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+58) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase59 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+59) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase60 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+60) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase61 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+61) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase62 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+62) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase63 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+63) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase64 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+64) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase65 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+65) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase66 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+66) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase67 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+67) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase68 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+68) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase69 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+69) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase70 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+70) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase71 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+71) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase72 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+72) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase73 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+73) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase74 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+74) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase75 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+75) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase76 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+76) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase77 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+77) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase78 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+78) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase79 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+79) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase80 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+80) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase81 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+81) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase82 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+82) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase83 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+83) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase84 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+84) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase85 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+85) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase86 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+86) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase87 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+87) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase88 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+88) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase89 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+89) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase90 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+90) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase91 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+91) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase92 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+92) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase93 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+93) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase94 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+94) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem area6_phase95 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+95) 2) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem areaChecked6 : ∀ k : Fin 96, 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+k.val) 2) := by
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
  · exact area6_phase72
  · exact area6_phase73
  · exact area6_phase74
  · exact area6_phase75
  · exact area6_phase76
  · exact area6_phase77
  · exact area6_phase78
  · exact area6_phase79
  · exact area6_phase80
  · exact area6_phase81
  · exact area6_phase82
  · exact area6_phase83
  · exact area6_phase84
  · exact area6_phase85
  · exact area6_phase86
  · exact area6_phase87
  · exact area6_phase88
  · exact area6_phase89
  · exact area6_phase90
  · exact area6_phase91
  · exact area6_phase92
  · exact area6_phase93
  · exact area6_phase94
  · exact area6_phase95
end EHP.Certificates.SmallDegreeMomentStrips
end
