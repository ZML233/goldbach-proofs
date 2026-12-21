import Conjectures.Oeis.A160324Goal2.Bounds

-- SPDX-License-Identifier: Apache-2.0
-- Choose a slice close enough to the boundary of the ellipsoid that
-- every inverse image lies in the nonnegative orthant.

namespace SeriesPolygonal

def Allowed4 (k N : Int) := (k % 24,N % 96) ∈
  [(3,86),(8,38),(19,78),(12,38),(11,86),(4,30),(15,86),(5,38),(7,78),(0,38),(2,86),(1,30)]

def G4 (k : Int) := 10*(k*k) + 6*k - 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem slice4 (n : Int) (hn : 5995000 ≤ n) :
    ∃ k : Int, 1488 ≤ k ∧ 0 ≤ 4*n - G4 k ∧ 6 * (4*n - G4 k) ≤ 4*(k*k) ∧ Allowed4 k (4*n - G4 k) := by
  have table : ∀ i : Fin 24, ∃ j : Fin 48,
      Allowed4 j.val (4*(i.val:Int) - G4 j.val) := by
    unfold Allowed4 G4
    decide +kernel
  obtain ⟨j,hj⟩ := table ⟨(n % 24).toNat,by omega⟩
  change Allowed4 (j.val:Int) (4*((n % 24).toNat:Int) - G4 j.val) at hj
  rw [show ((n % 24).toNat:Int) = n % 24 by omega] at hj
  let e : Int := 1488 + j.val
  have he₁ : 1488 ≤ e := by unfold e; omega
  have he₂ : e ≤ 1535 := by unfold e; omega
  have hb : G4 e ≤ 4*n := by
    have he' := Int.mul_self_lt_mul_self (show 0 ≤ e by omega) (show e < 1536 by omega)
    unfold G4
    omega
  have hg (x : Int) (hx : e ≤ x) : x ≤ G4 x := by
    have hi := Int.mul_nonneg (show 0 ≤ x-1488 by omega) (show 0 ≤ x by omega)
    rw [show (x-1488)*x = x*x-1488*x by grind] at hi
    unfold G4
    omega
  obtain ⟨k,hk,hd,hl,hu⟩ := position G4 (4*n) e 48 (by decide) (by omega) hb hg
  refine ⟨k,by omega,by omega,?_,?_⟩
  · have hi := Int.mul_nonneg (show 0 ≤ k-1488 by omega) (show 0 ≤ k by omega)
    rw [show (k-1488)*k = k*k-1488*k by grind] at hi
    rw [show G4 (k+48) = G4 k + 960*k + 23328 by unfold G4; grind] at hu
    omega
  · obtain ⟨t,ht⟩ := hd
    have he : k = (j.val:Int) + 48*(31+t) := by unfold e at ht; omega
    have hr : D 96 (4*n - G4 k) (4*(n % 24) - G4 j.val) := by
      let u := 31+t
      refine ⟨n/24 - 3*u - 10*u*j.val - 240*u*u,?_⟩
      have hn' := Int.emod_add_mul_ediv n 24
      unfold G4 u
      grind
    unfold Allowed4 at hj ⊢
    rw [show k % 24 = (j.val:Int) % 24 by omega,hr.mod]
    exact hj

def Allowed5 (k N : Int) := (k % 15,N % 120) ∈
  [(0,65),(1,9),(2,41),(3,41),(4,9),(5,65),(6,89),(7,81),(8,41),(9,89),(10,105),(11,89),(12,41),(13,81),(14,89)]

def G5 (k : Int) := 16*(k*k) - 60*k + 55

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem slice5 (n : Int) (hn : 5995000 ≤ n) :
    ∃ k : Int, 204 ≤ k ∧ 0 ≤ 20*n - G5 k ∧ 20*n - G5 k ≤ k*k ∧ Allowed5 k (20*n - G5 k) := by
  let e : Int := 204 + n % 6
  have he₁ : 204 ≤ e := by unfold e; omega
  have he₂ : e ≤ 209 := by unfold e; omega
  have hb : G5 e ≤ 20*n := by
    have he' := Int.mul_self_lt_mul_self (show 0 ≤ e by omega) (show e < 210 by omega)
    unfold G5
    omega
  have hg (x : Int) (hx : e ≤ x) : x ≤ G5 x := by
    have hi := Int.mul_nonneg (show 0 ≤ x-204 by omega) (show 0 ≤ x by omega)
    rw [show (x-204)*x = x*x-204*x by grind] at hi
    unfold G5
    omega
  obtain ⟨k,hk,hd,hl,hu⟩ := position G5 (20*n) e 6 (by decide) (by omega) hb hg
  refine ⟨k,by omega,by omega,?_,?_⟩
  · have hi := Int.mul_nonneg (show 0 ≤ k-204 by omega) (show 0 ≤ k by omega)
    rw [show (k-204)*k = k*k-204*k by grind] at hi
    rw [show G5 (k+6) = G5 k + 192*k + 216 by unfold G5; grind] at hu
    omega
  · have table : ∀ i : Fin 15, Allowed5 i.val (80*(i.val:Int) - 55 - 16*((i.val:Int)*i.val)) := by
      unfold Allowed5
      decide +kernel
    let l := k % 15
    have hl : 0 ≤ l ∧ l < 15 := by unfold l; omega
    have h := table ⟨l.toNat,by omega⟩
    change Allowed5 (l.toNat:Int) (80*(l.toNat:Int)-55-16*((l.toNat:Int)*l.toNat)) at h
    rw [Int.toNat_of_nonneg hl.1] at h
    obtain ⟨t,ht⟩ := hd
    unfold e at ht
    obtain ⟨u,hu⟩ := D.ofMod (show n % 6 = k % 6 by omega)
    have hr : D 120 (20*n - G5 k) (80*l - 55 - 16*(l*l)) := by
      let v := k / 15
      refine ⟨u+10*v-4*l*v-30*v*v,?_⟩
      have he : k = l + 15*v := by unfold l v; omega
      unfold G5
      grind
    unfold Allowed5 at h ⊢
    rw [show k % 15 = l % 15 by unfold l; omega,hr.mod]
    exact h

def Allowed6 (k N : Int) := (k % 4,N % 48) ∈
  [(0,38),(1,38),(2,38),(3,38)]

def G6 (k : Int) := 720*(k*k) + 1504*k + 826

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem slice6 (n : Int) (hn : 5995000 ≤ n) (hn₄ : n % 4 = 0) :
    ∃ k : Int, 126 ≤ k ∧ 0 ≤ 4*n - G6 k ∧ 4*n - G6 k ≤ 6*k*(6*k) ∧ Allowed6 k (4*n - G6 k) := by
  let e : Int := 126 + (n / 4) % 3
  have he₁ : 126 ≤ e := by unfold e; omega
  have he₂ : e ≤ 128 := by unfold e; omega
  have hb : G6 e ≤ 4*n := by
    have he' := Int.mul_self_lt_mul_self (show 0 ≤ e by omega) (show e < 129 by omega)
    unfold G6
    omega
  have hg (x : Int) (hx : e ≤ x) : x ≤ G6 x := by
    have hi := Int.mul_nonneg (show 0 ≤ x-126 by omega) (show 0 ≤ x by omega)
    rw [show (x-126)*x = x*x-126*x by grind] at hi
    unfold G6
    omega
  obtain ⟨k,hk,hd,hl,hu⟩ := position G6 (4*n) e 3 (by decide) (by omega) hb hg
  refine ⟨k,by omega,by omega,?_,?_⟩
  · have hi := Int.mul_nonneg (show 0 ≤ k-126 by omega) (show 0 ≤ k by omega)
    rw [show (k-126)*k = k*k-126*k by grind] at hi
    rw [show G6 (k+3) = G6 k + 4320*k + 10992 by unfold G6; grind] at hu
    rw [show 6*k*(6*k) = 36*(k*k) by grind]
    omega
  · have table : ∀ i : Fin 4, Allowed6 i.val 38 := by
      unfold Allowed6
      decide +kernel
    obtain ⟨t,ht⟩ := hd
    unfold e at ht
    obtain ⟨u,hu⟩ := D.ofMod (show n % 12 = (4*k) % 12 by omega)
    have hr : D 48 (4*n - G6 k) 38 := by
      refine ⟨u-18-31*k-15*k*k,?_⟩
      unfold G6
      grind
    have h := table ⟨(k % 4).toNat,by omega⟩
    change Allowed6 ((k % 4).toNat:Int) 38 at h
    unfold Allowed6 at h ⊢
    rw [show k % 4 = ((k % 4).toNat:Int) % 4 by omega,hr.mod]
    exact h

def Allowed7 (k N : Int) := (k % 23,N % 184) ∈
  [(0,67),(1,171),(2,43),(3,51),(4,11),(5,107),(6,155),(7,155),(8,107),(9,11),(10,51),(11,43),(12,171),(13,67),(14,99),(15,83),(16,19),(17,91),(18,115),(19,91),(20,19),(21,83),(22,99)]

def G7 (k : Int) := 1680*(k*k) + 332*k + 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem slice7 (n : Int) (hn : 5995000 ≤ n) (hn₂₃ : n % 23 = 18) :
    ∃ k : Int, 70 ≤ k ∧ 0 ≤ 4*n - G7 k ∧ 4*n - G7 k ≤ 10*k*(10*k) ∧ Allowed7 k (4*n - G7 k) := by
  let e : Int := 70 + (n / 23) % 2
  have he₁ : 70 ≤ e := by unfold e; omega
  have he₂ : e ≤ 71 := by unfold e; omega
  have hb : G7 e ≤ 4*n := by
    have he' := Int.mul_self_lt_mul_self (show 0 ≤ e by omega) (show e < 72 by omega)
    unfold G7
    omega
  have hg (x : Int) (hx : e ≤ x) : x ≤ G7 x := by
    have hi := Int.mul_nonneg (show 0 ≤ x-70 by omega) (show 0 ≤ x by omega)
    rw [show (x-70)*x = x*x-70*x by grind] at hi
    unfold G7
    omega
  obtain ⟨k,hk,hd,hl,hu⟩ := position G7 (4*n) e 2 (by decide) (by omega) hb hg
  refine ⟨k,by omega,by omega,?_,?_⟩
  · have hi := Int.mul_nonneg (show 0 ≤ k-70 by omega) (show 0 ≤ k by omega)
    rw [show (k-70)*k = k*k-70*k by grind] at hi
    rw [show G7 (k+2) = G7 k + 6720*k + 7384 by unfold G7; grind] at hu
    rw [show 10*k*(10*k) = 100*(k*k) by grind]
    omega
  · have table : ∀ i : Fin 23, Allowed7 i.val (67-240*(i.val:Int)-1680*((i.val:Int)*i.val)) := by
      unfold Allowed7
      decide +kernel
    let l := k % 23
    have hl : 0 ≤ l ∧ l < 23 := by unfold l; omega
    have h := table ⟨l.toNat,by omega⟩
    change Allowed7 (l.toNat:Int) (67-240*(l.toNat:Int)-1680*((l.toNat:Int)*l.toNat)) at h
    rw [Int.toNat_of_nonneg hl.1] at h
    obtain ⟨t,ht⟩ := hd
    unfold e at ht
    obtain ⟨u,hu⟩ := D.ofMod (show n % 46 = (18+23*k) % 46 by omega)
    have hr : D 184 (4*n - G7 k) (67-240*l-1680*(l*l)) := by
      let v := k / 23
      refine ⟨u-30*v-420*l*v-4830*v*v,?_⟩
      have he : k = l + 23*v := by unfold l v; omega
      unfold G7
      grind
    unfold Allowed7 at h ⊢
    rw [show k % 23 = l % 23 by unfold l; omega,hr.mod]
    exact h

end SeriesPolygonal
