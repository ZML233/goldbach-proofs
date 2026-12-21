import Conjectures.Oeis.A160324Goal2.Group

-- SPDX-License-Identifier: Apache-2.0
-- Affine substitutions give full arithmetic progressions. Small
-- constant coordinates supply every remaining residue.

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem affine9_0 (x y z r0 r1 : Int) :
    evalZ ((8:Nat):Int) [y+2,x+1,3*z,x+2,z,r0,x,2*y,r1] =
      34*(L 1 x + L 2 y + L 3 z) + 48 + L 13 r0 + L 16 r1 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bridge9 (n : Nat) (hn : 1000 ≤ n) (h : Universal 1) : Rep 8 9 n := by
  have table : ∀ i : Fin 34,
      (∃ r0 : Fin 13, ∃ r1 : Fin 11,
        (24 + P 13 r0.val + P 16 r1.val) % 34 = i.val ∧ 24 + P 13 r0.val + P 16 r1.val ≤ 1000) := by decide +kernel
  have cases' := table ⟨n % 34,by omega⟩
  refine id ?_
  · obtain ⟨r0,r1,hr,hc⟩ := cases'
    change (24 + P 13 r0.val + P 16 r1.val) % 34 = n % 34 at hr
    let C := 24 + P 13 r0.val + P 16 r1.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 34 = n % 34 := hr
    let t := (n-C)/34
    have he : 34*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 1 x + L 2 y + L 3 z = 2*(t:Int) at hi
    have ep13 : L 13 (r0.val:Int) = 2*(P 13 r0.val:Int) := from_nat 13 _
    have ep16 : L 16 (r1.val:Int) = 2*(P 16 r1.val:Int) := from_nat 16 _
    apply realize [y+2,x+1,3*z,x+2,z,(r0.val:Int),x,2*y,(r1.val:Int)] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine9_0,hi]
      unfold C at he
      omega

set_option maxHeartbeats 0 in
theorem affine10_0 (x y z r0 : Int) :
    evalZ ((9:Nat):Int) [x+4,2*x,z,z+1,2*z,y+2,r0,y,2*y,2*z] =
      49*(L 1 x + L 2 y + L 3 z) + 150 + L 15 r0 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
theorem affine10_1 (x y z r0 r1 r2 : Int) :
    evalZ ((9:Nat):Int) [x+4,2*x,r0,z,r1,y+2,3*z,y,2*y,r2] =
      49*(L 1 x + L 2 y + L 3 z) + 148 + L 11 r0 + L 13 r1 + L 18 r2 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bridge10 (n : Nat) (hn : 1000 ≤ n) (h : Universal 1) : Rep 9 10 n := by
  have table : ∀ i : Fin 49,
      (∃ r0 : Fin 5,
        (75 + P 15 r0.val) % 49 = i.val ∧ 75 + P 15 r0.val ≤ 1000) ∨
      (∃ r0 : Fin 7, ∃ r1 : Fin 7, ∃ r2 : Fin 5,
        (74 + P 11 r0.val + P 13 r1.val + P 18 r2.val) % 49 = i.val ∧ 74 + P 11 r0.val + P 13 r1.val + P 18 r2.val ≤ 1000) := by decide +kernel
  have cases' := table ⟨n % 49,by omega⟩
  rcases cases' with cases' | cases'
  · obtain ⟨r0,hr,hc⟩ := cases'
    change (75 + P 15 r0.val) % 49 = n % 49 at hr
    let C := 75 + P 15 r0.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 49 = n % 49 := hr
    let t := (n-C)/49
    have he : 49*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 1 x + L 2 y + L 3 z = 2*(t:Int) at hi
    have ep15 : L 15 (r0.val:Int) = 2*(P 15 r0.val:Int) := from_nat 15 _
    apply realize [x+4,2*x,z,z+1,2*z,y+2,(r0.val:Int),y,2*y,2*z] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine10_0,hi]
      unfold C at he
      omega
  · obtain ⟨r0,r1,r2,hr,hc⟩ := cases'
    change (74 + P 11 r0.val + P 13 r1.val + P 18 r2.val) % 49 = n % 49 at hr
    let C := 74 + P 11 r0.val + P 13 r1.val + P 18 r2.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 49 = n % 49 := hr
    let t := (n-C)/49
    have he : 49*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 1 x + L 2 y + L 3 z = 2*(t:Int) at hi
    have ep11 : L 11 (r0.val:Int) = 2*(P 11 r0.val:Int) := from_nat 11 _
    have ep13 : L 13 (r1.val:Int) = 2*(P 13 r1.val:Int) := from_nat 13 _
    have ep18 : L 18 (r2.val:Int) = 2*(P 18 r2.val:Int) := from_nat 18 _
    apply realize [x+4,2*x,(r0.val:Int),z,(r1.val:Int),y+2,3*z,y,2*y,(r2.val:Int)] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine10_1,hi]
      unfold C at he
      omega

set_option maxHeartbeats 0 in
theorem affine11_0 (x y z r0 r1 r2 : Int) :
    evalZ ((10:Nat):Int) [y,y,z,y+1,2*z,x+1,r0,y,r1,x,r2] =
      17*(L 2 x + L 3 y + L 4 z) + 4 + L 16 r0 + L 18 r1 + L 20 r2 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bridge11 (n : Nat) (hn : 1000 ≤ n) (h : Universal 2) : Rep 10 11 n := by
  have table : ∀ i : Fin 17,
      (∃ r0 : Fin 2, ∃ r1 : Fin 5, ∃ r2 : Fin 4,
        (2 + P 16 r0.val + P 18 r1.val + P 20 r2.val) % 17 = i.val ∧ 2 + P 16 r0.val + P 18 r1.val + P 20 r2.val ≤ 1000) := by decide +kernel
  have cases' := table ⟨n % 17,by omega⟩
  refine id ?_
  · obtain ⟨r0,r1,r2,hr,hc⟩ := cases'
    change (2 + P 16 r0.val + P 18 r1.val + P 20 r2.val) % 17 = n % 17 at hr
    let C := 2 + P 16 r0.val + P 18 r1.val + P 20 r2.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 17 = n % 17 := hr
    let t := (n-C)/17
    have he : 17*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 2 x + L 3 y + L 4 z = 2*(t:Int) at hi
    have ep16 : L 16 (r0.val:Int) = 2*(P 16 r0.val:Int) := from_nat 16 _
    have ep18 : L 18 (r1.val:Int) = 2*(P 18 r1.val:Int) := from_nat 18 _
    have ep20 : L 20 (r2.val:Int) = 2*(P 20 r2.val:Int) := from_nat 20 _
    apply realize [y,y,z,y+1,2*z,x+1,(r0.val:Int),y,(r1.val:Int),x,(r2.val:Int)] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine11_0,hi]
      unfold C at he
      omega

set_option maxHeartbeats 0 in
theorem affine12_0 (x y z r0 r1 r2 : Int) :
    evalZ ((11:Nat):Int) [r0,r1,r2,z+1,y+1,x+1,y,z,z,x,z,y] =
      18*(L 2 x + L 3 y + L 4 z) + 6 + L 11 r0 + L 12 r1 + L 13 r2 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bridge12 (n : Nat) (hn : 1000 ≤ n) (h : Universal 2) : Rep 11 12 n := by
  have table : ∀ i : Fin 18,
      (∃ r0 : Fin 3, ∃ r1 : Fin 4, ∃ r2 : Fin 4,
        (3 + P 11 r0.val + P 12 r1.val + P 13 r2.val) % 18 = i.val ∧ 3 + P 11 r0.val + P 12 r1.val + P 13 r2.val ≤ 1000) := by decide +kernel
  have cases' := table ⟨n % 18,by omega⟩
  refine id ?_
  · obtain ⟨r0,r1,r2,hr,hc⟩ := cases'
    change (3 + P 11 r0.val + P 12 r1.val + P 13 r2.val) % 18 = n % 18 at hr
    let C := 3 + P 11 r0.val + P 12 r1.val + P 13 r2.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 18 = n % 18 := hr
    let t := (n-C)/18
    have he : 18*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 2 x + L 3 y + L 4 z = 2*(t:Int) at hi
    have ep11 : L 11 (r0.val:Int) = 2*(P 11 r0.val:Int) := from_nat 11 _
    have ep12 : L 12 (r1.val:Int) = 2*(P 12 r1.val:Int) := from_nat 12 _
    have ep13 : L 13 (r2.val:Int) = 2*(P 13 r2.val:Int) := from_nat 13 _
    apply realize [(r0.val:Int),(r1.val:Int),(r2.val:Int),z+1,y+1,x+1,y,z,z,x,z,y] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine12_0,hi]
      unfold C at he
      omega

set_option maxHeartbeats 0 in
theorem affine13_0 (x y z r0 r1 r2 r3 : Int) :
    evalZ ((12:Nat):Int) [r0,r1,r2,z+1,y+1,x+1,y,z,z,x,z,y,r3] =
      19*(L 2 x + L 3 y + L 4 z) + 6 + L 12 r0 + L 13 r1 + L 14 r2 + L 24 r3 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bridge13 (n : Nat) (hn : 1000 ≤ n) (h : Universal 2) : Rep 12 13 n := by
  have table : ∀ i : Fin 19,
      (∃ r0 : Fin 3, ∃ r1 : Fin 4, ∃ r2 : Fin 3, ∃ r3 : Fin 3,
        (3 + P 12 r0.val + P 13 r1.val + P 14 r2.val + P 24 r3.val) % 19 = i.val ∧ 3 + P 12 r0.val + P 13 r1.val + P 14 r2.val + P 24 r3.val ≤ 1000) := by decide +kernel
  have cases' := table ⟨n % 19,by omega⟩
  refine id ?_
  · obtain ⟨r0,r1,r2,r3,hr,hc⟩ := cases'
    change (3 + P 12 r0.val + P 13 r1.val + P 14 r2.val + P 24 r3.val) % 19 = n % 19 at hr
    let C := 3 + P 12 r0.val + P 13 r1.val + P 14 r2.val + P 24 r3.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 19 = n % 19 := hr
    let t := (n-C)/19
    have he : 19*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 2 x + L 3 y + L 4 z = 2*(t:Int) at hi
    have ep12 : L 12 (r0.val:Int) = 2*(P 12 r0.val:Int) := from_nat 12 _
    have ep13 : L 13 (r1.val:Int) = 2*(P 13 r1.val:Int) := from_nat 13 _
    have ep14 : L 14 (r2.val:Int) = 2*(P 14 r2.val:Int) := from_nat 14 _
    have ep24 : L 24 (r3.val:Int) = 2*(P 24 r3.val:Int) := from_nat 24 _
    apply realize [(r0.val:Int),(r1.val:Int),(r2.val:Int),z+1,y+1,x+1,y,z,z,x,z,y,(r3.val:Int)] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine13_0,hi]
      unfold C at he
      omega

set_option maxHeartbeats 0 in
theorem affine14_0 (x y z r0 r1 r2 r3 r4 : Int) :
    evalZ ((13:Nat):Int) [r0,r1,r2,r3,z+1,y+1,x+1,y,z,z,x,z,y,r4] =
      21*(L 2 x + L 3 y + L 4 z) + 6 + L 13 r0 + L 14 r1 + L 15 r2 + L 16 r3 + L 26 r4 := by
  simp only [evalZ,L]
  grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bridge14 (n : Nat) (hn : 1000 ≤ n) (h : Universal 2) : Rep 13 14 n := by
  have table : ∀ i : Fin 21,
      (∃ r0 : Fin 3, ∃ r1 : Fin 3, ∃ r2 : Fin 3, ∃ r3 : Fin 2, ∃ r4 : Fin 3,
        (3 + P 13 r0.val + P 14 r1.val + P 15 r2.val + P 16 r3.val + P 26 r4.val) % 21 = i.val ∧ 3 + P 13 r0.val + P 14 r1.val + P 15 r2.val + P 16 r3.val + P 26 r4.val ≤ 1000) := by decide +kernel
  have cases' := table ⟨n % 21,by omega⟩
  refine id ?_
  · obtain ⟨r0,r1,r2,r3,r4,hr,hc⟩ := cases'
    change (3 + P 13 r0.val + P 14 r1.val + P 15 r2.val + P 16 r3.val + P 26 r4.val) % 21 = n % 21 at hr
    let C := 3 + P 13 r0.val + P 14 r1.val + P 15 r2.val + P 16 r3.val + P 26 r4.val
    have hC : C ≤ n := by unfold C; omega
    have hR : C % 21 = n % 21 := hr
    let t := (n-C)/21
    have he : 21*t+C = n := by unfold t; omega
    obtain ⟨x,y,z,hx,hy,hz,hi⟩ := as_integers h t
    change L 2 x + L 3 y + L 4 z = 2*(t:Int) at hi
    have ep13 : L 13 (r0.val:Int) = 2*(P 13 r0.val:Int) := from_nat 13 _
    have ep14 : L 14 (r1.val:Int) = 2*(P 14 r1.val:Int) := from_nat 14 _
    have ep15 : L 15 (r2.val:Int) = 2*(P 15 r2.val:Int) := from_nat 15 _
    have ep16 : L 16 (r3.val:Int) = 2*(P 16 r3.val:Int) := from_nat 16 _
    have ep26 : L 26 (r4.val:Int) = 2*(P 26 r4.val:Int) := from_nat 26 _
    apply realize [(r0.val:Int),(r1.val:Int),(r2.val:Int),(r3.val:Int),z+1,y+1,x+1,y,z,z,x,z,y,(r4.val:Int)] rfl
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rw [affine14_0,hi]
      unfold C at he
      omega

end SeriesPolygonal
