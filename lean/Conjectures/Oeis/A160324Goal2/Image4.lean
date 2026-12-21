import Conjectures.Oeis.A160324Goal2.Eval
import Conjectures.Oeis.A160324Goal2.Certified4

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem image4 (v : Vec) (k x1 x2 x3 x4 : Int)
    (h1 : 12*x1 = 5 + 10*k + 2*v.x + v.y - 3*v.z)
    (h2 : 16*x2 = 7 + 10*k - 2*v.x + 3*v.y + 3*v.z)
    (h3 : 8*x3 = 3 + 2*k - 2*v.x - v.y - v.z)
    (h4 : 24*x4 = 11 + 10*k + 2*v.x - 5*v.y + 3*v.z) :
    2*(L 3 x1 + L 4 x2 + L 5 x3 + L 6 x4) = norm v + G4 k := by
  have he : 2304*(2*(L 3 x1 + L 4 x2 + L 5 x3 + L 6 x4)) =
      (96*((12*x1)*(12*x1)) - 384*(12*x1)) +
      (72*((16*x2)*(16*x2)) - 576*(16*x2)) +
      (360*((8*x3)*(8*x3)) - 1728*(8*x3)) +
      (48*((24*x4)*(24*x4)) - 768*(24*x4)) + 0 := by
    unfold L
    grind
  rw [h1,h2,h3,h4] at he
  have hf :
      (96*((5 + 10*k + 2*v.x + v.y - 3*v.z)*(5 + 10*k + 2*v.x + v.y - 3*v.z)) - 384*(5 + 10*k + 2*v.x + v.y - 3*v.z)) +
      (72*((7 + 10*k - 2*v.x + 3*v.y + 3*v.z)*(7 + 10*k - 2*v.x + 3*v.y + 3*v.z)) - 576*(7 + 10*k - 2*v.x + 3*v.y + 3*v.z)) +
      (360*((3 + 2*k - 2*v.x - v.y - v.z)*(3 + 2*k - 2*v.x - v.y - v.z)) - 1728*(3 + 2*k - 2*v.x - v.y - v.z)) +
      (48*((11 + 10*k + 2*v.x - 5*v.y + 3*v.z)*(11 + 10*k + 2*v.x - 5*v.y + 3*v.z)) - 768*(11 + 10*k + 2*v.x - 5*v.y + 3*v.z)) + 0 = 2304*(norm v + G4 k) := by
    unfold norm G4
    grind
  have heq := he.trans hf
  omega

set_option maxHeartbeats 0 in
theorem large4 (n : Nat) (hn : 6000000 ≤ n) (h₀ : Three) :
    Rep 3 4 n := by
  obtain ⟨k,hk,hp,hb,ha⟩ := slice4 (n:Int) (by omega)
  obtain ⟨v,hv,hf⟩ := ready4 ha h₀ hp
  obtain ⟨hX,hY,hZ⟩ := norm_bound v k (by rw [hv]; omega) (by omega)
  have hz := cauchy v k (by rw [hv]; exact hb) (by omega)
  simp only [fits4,Bool.and_eq_true,beq_iff_eq] at hf
  let x1 := (5 + 10*k + 2*v.x + v.y - 3*v.z) / 12
  have h1 : 12*x1 = 5 + 10*k + 2*v.x + v.y - 3*v.z := by unfold x1; omega
  have h1p : 0 ≤ x1 := by omega
  let x2 := (7 + 10*k - 2*v.x + 3*v.y + 3*v.z) / 16
  have h2 : 16*x2 = 7 + 10*k - 2*v.x + 3*v.y + 3*v.z := by unfold x2; omega
  have h2p : 0 ≤ x2 := by omega
  let x3 := (3 + 2*k - 2*v.x - v.y - v.z) / 8
  have h3 : 8*x3 = 3 + 2*k - 2*v.x - v.y - v.z := by unfold x3; omega
  have h3p : 0 ≤ x3 := by omega
  let x4 := (11 + 10*k + 2*v.x - 5*v.y + 3*v.z) / 24
  have h4 : 24*x4 = 11 + 10*k + 2*v.x - 5*v.y + 3*v.z := by unfold x4; omega
  have h4p : 0 ≤ x4 := by omega
  have hi := image4 v k x1 x2 x3 x4 h1 h2 h3 h4
  rw [hv] at hi
  apply realize [x1,x2,x3,x4] rfl
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx <;> omega
  · change L 3 x1 + (L 4 x2 + (L 5 x3 + (L 6 x4 + 0))) = 2*(n:Int)

    omega

end SeriesPolygonal
