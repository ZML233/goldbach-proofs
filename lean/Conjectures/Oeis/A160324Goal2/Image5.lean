import Conjectures.Oeis.A160324Goal2.Eval
import Conjectures.Oeis.A160324Goal2.Certified5

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem image5 (v : Vec) (k x1 x2 x3 x4 : Int)
    (h1 : 60*x1 = -10 + 16*k + 2*v.x + 2*v.y + 6*v.z)
    (h2 : 60*x2 = 0 + 12*k - 6*v.x)
    (h3 : 60*x3 = 40 + 8*k + v.x - 5*v.y)
    (h4 : 60*x4 = -30 + 24*k + 3*v.x + 3*v.y - 6*v.z) :
    10*(L 4 x4 + L 5 x3 + L 6 x1 + L 7 (x3 - 1) + L 8 x2) = norm v + G5 k := by
  have he : 3600*(10*(L 4 x4 + L 5 x3 + L 6 x1 + L 7 (x3 - 1) + L 8 x2)) =
      (40*((60*x4)*(60*x4)) - 1200*(60*x4)) +
      (50*((60*x3)*(60*x3)) - 1800*(60*x3)) +
      (60*((60*x1)*(60*x1)) - 2400*(60*x1)) +
      (70*((60*x3)*(60*x3)) - 11400*(60*x3)) +
      (80*((60*x2)*(60*x2)) - 3600*(60*x2)) + 432000 := by
    unfold L
    grind
  rw [h1,h2,h3,h4] at he
  have hf :
      (40*((-30 + 24*k + 3*v.x + 3*v.y - 6*v.z)*(-30 + 24*k + 3*v.x + 3*v.y - 6*v.z)) - 1200*(-30 + 24*k + 3*v.x + 3*v.y - 6*v.z)) +
      (50*((40 + 8*k + v.x - 5*v.y)*(40 + 8*k + v.x - 5*v.y)) - 1800*(40 + 8*k + v.x - 5*v.y)) +
      (60*((-10 + 16*k + 2*v.x + 2*v.y + 6*v.z)*(-10 + 16*k + 2*v.x + 2*v.y + 6*v.z)) - 2400*(-10 + 16*k + 2*v.x + 2*v.y + 6*v.z)) +
      (70*((40 + 8*k + v.x - 5*v.y)*(40 + 8*k + v.x - 5*v.y)) - 11400*(40 + 8*k + v.x - 5*v.y)) +
      (80*((0 + 12*k - 6*v.x)*(0 + 12*k - 6*v.x)) - 3600*(0 + 12*k - 6*v.x)) + 432000 = 3600*(norm v + G5 k) := by
    unfold norm G5
    grind
  have heq := he.trans hf
  omega

set_option maxHeartbeats 0 in
theorem large5 (n : Nat) (hn : 6000000 ≤ n) (h₀ : Three) :
    Rep 4 5 n := by
  obtain ⟨k,hk,hp,hb,ha⟩ := slice5 (n:Int) (by omega)
  obtain ⟨v,hv,hf⟩ := ready5 ha h₀ hp
  obtain ⟨hX,hY,hZ⟩ := norm_bound v k (by rw [hv]; exact hb) (by omega)
  simp only [fits5,Bool.and_eq_true,beq_iff_eq] at hf
  let x1 := (-10 + 16*k + 2*v.x + 2*v.y + 6*v.z) / 60
  have h1 : 60*x1 = -10 + 16*k + 2*v.x + 2*v.y + 6*v.z := by unfold x1; omega
  have h1p : 0 ≤ x1 := by omega
  let x2 := (0 + 12*k - 6*v.x) / 60
  have h2 : 60*x2 = 0 + 12*k - 6*v.x := by unfold x2; omega
  have h2p : 0 ≤ x2 := by omega
  let x3 := (40 + 8*k + v.x - 5*v.y) / 60
  have h3 : 60*x3 = 40 + 8*k + v.x - 5*v.y := by unfold x3; omega
  have h3p : 1 ≤ x3 := by omega
  let x4 := (-30 + 24*k + 3*v.x + 3*v.y - 6*v.z) / 60
  have h4 : 60*x4 = -30 + 24*k + 3*v.x + 3*v.y - 6*v.z := by unfold x4; omega
  have h4p : 0 ≤ x4 := by omega
  have hi := image5 v k x1 x2 x3 x4 h1 h2 h3 h4
  rw [hv] at hi
  apply realize [x4,x3,x1,(x3 - 1),x2] rfl
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx <;> omega
  · change L 4 x4 + (L 5 x3 + (L 6 x1 + (L 7 (x3 - 1) + (L 8 x2 + 0)))) = 2*(n:Int)

    omega

end SeriesPolygonal
