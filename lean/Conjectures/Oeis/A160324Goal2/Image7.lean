import Conjectures.Oeis.A160324Goal2.Eval
import Conjectures.Oeis.A160324Goal2.Certified7

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem image7 (v : Vec) (k x1 x2 x3 x4 : Int)
    (h1 : 92*x1 = 70 + 336*k + 14*v.x + 12*v.y + 4*v.z)
    (h2 : 92*x2 = 66 + 280*k + 4*v.x - 13*v.y + 11*v.z)
    (h3 : 92*x3 = 104 + 720*k - 16*v.x + 6*v.y + 2*v.z)
    (h4 : 92*x4 = 76 + 420*k + 6*v.x - 8*v.y - 18*v.z) :
    2*(L 7 x3 + L 8 x4 + L 10 x1 + L 12 x2) = norm v + G7 k := by
  have he : 8464*(2*(L 7 x3 + L 8 x4 + L 10 x1 + L 12 x2)) =
      (14*((92*x3)*(92*x3)) - 920*(92*x3)) +
      (16*((92*x4)*(92*x4)) - 1104*(92*x4)) +
      (20*((92*x1)*(92*x1)) - 1472*(92*x1)) +
      (24*((92*x2)*(92*x2)) - 1840*(92*x2)) + 0 := by
    unfold L
    grind
  rw [h1,h2,h3,h4] at he
  have hf :
      (14*((104 + 720*k - 16*v.x + 6*v.y + 2*v.z)*(104 + 720*k - 16*v.x + 6*v.y + 2*v.z)) - 920*(104 + 720*k - 16*v.x + 6*v.y + 2*v.z)) +
      (16*((76 + 420*k + 6*v.x - 8*v.y - 18*v.z)*(76 + 420*k + 6*v.x - 8*v.y - 18*v.z)) - 1104*(76 + 420*k + 6*v.x - 8*v.y - 18*v.z)) +
      (20*((70 + 336*k + 14*v.x + 12*v.y + 4*v.z)*(70 + 336*k + 14*v.x + 12*v.y + 4*v.z)) - 1472*(70 + 336*k + 14*v.x + 12*v.y + 4*v.z)) +
      (24*((66 + 280*k + 4*v.x - 13*v.y + 11*v.z)*(66 + 280*k + 4*v.x - 13*v.y + 11*v.z)) - 1840*(66 + 280*k + 4*v.x - 13*v.y + 11*v.z)) + 0 = 8464*(norm v + G7 k) := by
    unfold norm G7
    grind
  have heq := he.trans hf
  omega

set_option maxHeartbeats 0 in
theorem large7 (n : Nat) (hn : 6000000 ≤ n) (h₀ : Three) :
    Rep 7 6 n := by
  obtain ⟨s,t,hst,hcon⟩ := split7 n
  obtain ⟨k,hk,hp,hb,ha⟩ := slice7 ((n:Int) - P 9 s - P 11 t) (by omega) hcon
  obtain ⟨v,hv,hf⟩ := ready7 ha h₀ hp
  obtain ⟨hX,hY,hZ⟩ := norm_bound v (10*k) (by rw [hv]; exact hb) (by omega)
  simp only [fits7,Bool.and_eq_true,beq_iff_eq] at hf
  let x1 := (70 + 336*k + 14*v.x + 12*v.y + 4*v.z) / 92
  have h1 : 92*x1 = 70 + 336*k + 14*v.x + 12*v.y + 4*v.z := by unfold x1; omega
  have h1p : 0 ≤ x1 := by omega
  let x2 := (66 + 280*k + 4*v.x - 13*v.y + 11*v.z) / 92
  have h2 : 92*x2 = 66 + 280*k + 4*v.x - 13*v.y + 11*v.z := by unfold x2; omega
  have h2p : 0 ≤ x2 := by omega
  let x3 := (104 + 720*k - 16*v.x + 6*v.y + 2*v.z) / 92
  have h3 : 92*x3 = 104 + 720*k - 16*v.x + 6*v.y + 2*v.z := by unfold x3; omega
  have h3p : 0 ≤ x3 := by omega
  let x4 := (76 + 420*k + 6*v.x - 8*v.y - 18*v.z) / 92
  have h4 : 92*x4 = 76 + 420*k + 6*v.x - 8*v.y - 18*v.z := by unfold x4; omega
  have h4p : 0 ≤ x4 := by omega
  have hi := image7 v k x1 x2 x3 x4 h1 h2 h3 h4
  rw [hv] at hi
  apply realize [x3,x4,(s:Int),x1,(t:Int),x2] rfl
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> omega
  · change L 7 x3 + (L 8 x4 + (L 9 (s:Int) + (L 10 x1 + (L 11 (t:Int) + (L 12 x2 + 0))))) = 2*(n:Int)
    have hs : L 9 s = 2*(P 9 s:Int) := from_nat 9 s
    have ht : L 11 t = 2*(P 11 t:Int) := from_nat 11 t
    omega

end SeriesPolygonal
