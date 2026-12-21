import Conjectures.Oeis.A160324Goal2.Eval
import Conjectures.Oeis.A160324Goal2.Certified6

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem image6 (v : Vec) (k x1 x2 x3 x4 : Int)
    (h1 : 48*x1 = 144 + 120*k + 6*v.x + 6*v.y + 6*v.z)
    (h2 : 48*x2 = 132 + 108*k + 3*v.x - 9*v.y + 3*v.z)
    (h3 : 48*x3 = 120 + 180*k - 7*v.x + v.y + v.z)
    (h4 : 48*x4 = 204 + 180*k + 5*v.x + v.y - 11*v.z) :
    2*(L 5 x3 + L 6 x4 + L 7 (x3 + 3) + L 9 x1 + L 10 x2) = norm v + G6 k := by
  have he : 2304*(2*(L 5 x3 + L 6 x4 + L 7 (x3 + 3) + L 9 x1 + L 10 x2)) =
      (10*((48*x3)*(48*x3)) - 288*(48*x3)) +
      (12*((48*x4)*(48*x4)) - 384*(48*x4)) +
      (14*((48*x3)*(48*x3)) + 3552*(48*x3)) +
      (18*((48*x1)*(48*x1)) - 672*(48*x1)) +
      (20*((48*x2)*(48*x2)) - 768*(48*x2)) + 221184 := by
    unfold L
    grind
  rw [h1,h2,h3,h4] at he
  have hf :
      (10*((120 + 180*k - 7*v.x + v.y + v.z)*(120 + 180*k - 7*v.x + v.y + v.z)) - 288*(120 + 180*k - 7*v.x + v.y + v.z)) +
      (12*((204 + 180*k + 5*v.x + v.y - 11*v.z)*(204 + 180*k + 5*v.x + v.y - 11*v.z)) - 384*(204 + 180*k + 5*v.x + v.y - 11*v.z)) +
      (14*((120 + 180*k - 7*v.x + v.y + v.z)*(120 + 180*k - 7*v.x + v.y + v.z)) + 3552*(120 + 180*k - 7*v.x + v.y + v.z)) +
      (18*((144 + 120*k + 6*v.x + 6*v.y + 6*v.z)*(144 + 120*k + 6*v.x + 6*v.y + 6*v.z)) - 672*(144 + 120*k + 6*v.x + 6*v.y + 6*v.z)) +
      (20*((132 + 108*k + 3*v.x - 9*v.y + 3*v.z)*(132 + 108*k + 3*v.x - 9*v.y + 3*v.z)) - 768*(132 + 108*k + 3*v.x - 9*v.y + 3*v.z)) + 221184 = 2304*(norm v + G6 k) := by
    unfold norm G6
    grind
  have heq := he.trans hf
  omega

set_option maxHeartbeats 0 in
theorem large6 (n : Nat) (hn : 6000000 ≤ n) (h₀ : Three) :
    Rep 5 6 n := by
  obtain ⟨s,hs,hcon⟩ := split6 n
  obtain ⟨k,hk,hp,hb,ha⟩ := slice6 ((n:Int) - P 8 s) (by omega) hcon
  obtain ⟨v,hv,hf⟩ := ready6 ha h₀ hp
  obtain ⟨hX,hY,hZ⟩ := norm_bound v (6*k) (by rw [hv]; exact hb) (by omega)
  simp only [fits6,Bool.and_eq_true,beq_iff_eq] at hf
  let x1 := (144 + 120*k + 6*v.x + 6*v.y + 6*v.z) / 48
  have h1 : 48*x1 = 144 + 120*k + 6*v.x + 6*v.y + 6*v.z := by unfold x1; omega
  have h1p : 0 ≤ x1 := by omega
  let x2 := (132 + 108*k + 3*v.x - 9*v.y + 3*v.z) / 48
  have h2 : 48*x2 = 132 + 108*k + 3*v.x - 9*v.y + 3*v.z := by unfold x2; omega
  have h2p : 0 ≤ x2 := by omega
  let x3 := (120 + 180*k - 7*v.x + v.y + v.z) / 48
  have h3 : 48*x3 = 120 + 180*k - 7*v.x + v.y + v.z := by unfold x3; omega
  have h3p : 0 ≤ x3 := by omega
  let x4 := (204 + 180*k + 5*v.x + v.y - 11*v.z) / 48
  have h4 : 48*x4 = 204 + 180*k + 5*v.x + v.y - 11*v.z := by unfold x4; omega
  have h4p : 0 ≤ x4 := by omega
  have hi := image6 v k x1 x2 x3 x4 h1 h2 h3 h4
  rw [hv] at hi
  apply realize [x3,x4,(x3 + 3),(s:Int),x1,x2] rfl
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> omega
  · change L 5 x3 + (L 6 x4 + (L 7 (x3 + 3) + (L 8 (s:Int) + (L 9 x1 + (L 10 x2 + 0))))) = 2*(n:Int)
    have hs : L 8 s = 2*(P 8 s:Int) := from_nat 8 s
    omega

end SeriesPolygonal
