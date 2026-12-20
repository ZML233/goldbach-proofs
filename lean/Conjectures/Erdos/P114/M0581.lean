import Conjectures.Erdos.P114.M0552
section
namespace EHP.Certificates.NonicDescentStrips
def row7 : Array ℕ := #[0, 0, 0, 4, 22, 36, 46, 54, 61, 67, 74, 79, 84, 88, 92, 95, 98, 101, 103, 106, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 119, 120, 120, 120, 120, 122, 123]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked7 : ∀ y : Fin 37, NonicDescentHeight 7 y (row7.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row6 : Array ℕ := #[0, 0, 0, 2, 21, 34, 44, 53, 60, 67, 73, 79, 83, 88, 91, 95, 98, 100, 103, 105, 107, 109, 111, 112, 113, 115, 116, 117, 117, 118, 119, 119, 119, 120, 120, 121, 123]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked6 : ∀ y : Fin 37, NonicDescentHeight 6 y (row6.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row5 : Array ℕ := #[0, 0, 0, 0, 18, 31, 41, 49, 58, 66, 72, 78, 82, 87, 90, 94, 97, 99, 102, 104, 106, 108, 110, 111, 112, 114, 115, 116, 117, 117, 118, 118, 118, 119, 119, 120, 122]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked5 : ∀ y : Fin 37, NonicDescentHeight 5 y (row5.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row4 : Array ℕ := #[0, 0, 0, 0, 13, 26, 37, 48, 57, 64, 71, 76, 81, 85, 89, 92, 95, 98, 100, 103, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 116, 117, 117, 117, 117, 119, 120]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked4 : ∀ y : Fin 37, NonicDescentHeight 4 y (row4.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row3 : Array ℕ := #[0, 0, 0, 0, 4, 20, 34, 45, 55, 62, 69, 74, 79, 83, 87, 90, 93, 96, 98, 100, 102, 104, 106, 107, 109, 110, 111, 112, 113, 113, 114, 114, 115, 115, 115, 116, 118]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked3 : ∀ y : Fin 37, NonicDescentHeight 3 y (row3.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row2 : Array ℕ := #[0, 0, 0, 0, 0, 16, 30, 42, 51, 59, 65, 71, 75, 80, 83, 87, 90, 92, 95, 97, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 110, 111, 111, 111, 111, 113, 114]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked2 : ∀ y : Fin 37, NonicDescentHeight 2 y (row2.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row1 : Array ℕ := #[0, 0, 0, 0, 0, 7, 23, 35, 44, 52, 59, 64, 69, 73, 77, 80, 83, 86, 88, 91, 92, 94, 96, 97, 99, 100, 101, 102, 103, 103, 104, 104, 104, 105, 105, 106, 108]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked1 : ∀ y : Fin 37, NonicDescentHeight 1 y (row1.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
namespace EHP.Certificates.NonicDescentStrips
def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked0 : ∀ y : Fin 37, NonicDescentHeight 0 y (row0.getD y 0) := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
section
open Finset
namespace EHP.Certificates.NonicDescentStrips
def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => (row0.getD y 0)
  | 1 => (row1.getD y 0)
  | 2 => (row2.getD y 0)
  | 3 => (row3.getD y 0)
  | 4 => (row4.getD y 0)
  | 5 => (row5.getD y 0)
  | 6 => (row6.getD y 0)
  | 7 => (row7.getD y 0)
  | _ => 0
theorem height_checked (x y : ℕ) (hx : x < 8) (hy : y < 37) :
    NonicDescentHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩
def cellHeight (k i : ℕ) : ℕ := height (stripGridX i) (stripGridY k i)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem area_checked : ∀ k : Fin 36, 9661 ≤ ∑ i ∈ range 144, cellHeight k i := by
  decide +kernel
end EHP.Certificates.NonicDescentStrips
end
