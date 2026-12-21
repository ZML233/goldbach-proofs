import Conjectures.Oeis.A160324Goal2.Orbit

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

theorem abs_residue (x q : Int) (hq : 0 < q) :
    ∃ y : Int, y*y = x*x ∧ y % q ≤ q / 2 := by
  by_cases h : x % q ≤ q / 2
  · exact ⟨x,rfl,h⟩
  · refine ⟨-x, by grind, ?_⟩
    have hh : ¬ q ∣ x := fun e => h (by rw [Int.emod_eq_zero_of_dvd e]; omega)
    rw [Int.neg_emod,ite_eq_right hh,Int.natAbs_of_nonneg (by omega)]
    have := Int.emod_lt_of_pos x hq
    omega

theorem canonical (v : Vec) (q : Int) (hq : 0 < q) :
    ∃ w : Vec, norm w = norm v ∧ w.x % q ≤ w.y % q ∧
      w.y % q ≤ w.z % q ∧ w.z % q ≤ q/2 := by
  obtain ⟨x,hx,ex⟩ := abs_residue v.x q hq
  obtain ⟨y,hy,ey⟩ := abs_residue v.y q hq
  obtain ⟨z,hz,ez⟩ := abs_residue v.z q hq
  by_cases h : x % q ≤ y % q
  · by_cases h' : y % q ≤ z % q
    · exact ⟨⟨x,y,z⟩,by unfold norm; grind,h,h',ez⟩
    · by_cases h'' : x % q ≤ z % q
      · exact ⟨⟨x,z,y⟩,by unfold norm; grind,h'',by change z % q ≤ y % q; omega,ey⟩
      · exact ⟨⟨z,x,y⟩,by unfold norm; grind,by change z % q ≤ x % q; omega,h,ey⟩
  · have hyx : y % q ≤ x % q := by omega
    by_cases h' : x % q ≤ z % q
    · exact ⟨⟨y,x,z⟩,by unfold norm; grind,hyx,h',ez⟩
    · by_cases h'' : y % q ≤ z % q
      · exact ⟨⟨y,z,x⟩,by unfold norm; grind,h'',by change z % q ≤ x % q; omega,ex⟩
      · exact ⟨⟨z,y,x⟩,by unfold norm; grind,by change z % q ≤ y % q; omega,hyx,ex⟩

def upto (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && upto f n

theorem upto_valid {f : Nat → Bool} {n m : Nat}
    (h : upto f n = true) (hm : m ≤ n) : f m = true := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact h
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    by_cases h' : m = n+1
    · exact h' ▸ h.1
    · exact ih h.2 (by omega)

def verify (B M R : Nat) (g : Vec → Bool) :=
  upto (fun z =>
    upto (fun y =>
      upto (fun x =>
        if (x*x+y*y+z*z) % M == R then g ⟨x,y,z⟩ else true) y) z) B

theorem verify_valid {B M R : Nat} {g : Vec → Bool}
    (h : verify B M R g = true) (x y z : Nat) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ B) (hs : (x*x+y*y+z*z) % M = R) : g ⟨x,y,z⟩ = true := by
  unfold verify at h
  have h1 := upto_valid h hz
  have h2 := upto_valid h1 hyz
  have h' := upto_valid h2 hxy
  simp only [hs,beq_self_eq_true,ite_true] at h'
  exact h'

theorem transfer_checked {q : Int} {M R B : Nat} {f g : Vec → Bool}
    (hq : 0 < q) (hb : q / 2 = (B:Int)) (h₂ : (M:Int) ∣ 2*q) (h₃ : (M:Int) ∣ q*q)
    (ht : Transfer q f g) (hc : verify B M R g = true)
    (v : Vec) (hv : norm v % M = (R:Int)) : Witness f v := by
  obtain ⟨w,hw,hx,hy,hz⟩ := canonical v q hq
  let x := (w.x % q).toNat
  let y := (w.y % q).toNat
  let z := (w.z % q).toNat
  have ex : (x:Int) = w.x % q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have ey : (y:Int) = w.y % q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have ez : (z:Int) = w.z % q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h : Same q w ⟨x,y,z⟩ := by
    simp only [Same,ex,ey,ez]
    exact ⟨⟨w.x/q,(Int.emod_add_mul_ediv _ _).symm⟩,
      ⟨w.y/q,(Int.emod_add_mul_ediv _ _).symm⟩,⟨w.z/q,(Int.emod_add_mul_ediv _ _).symm⟩⟩
  have hN := h.norm_mod h₂ h₃
  have hs : (x*x+y*y+z*z) % M = R := by
    rw [hw,hv] at hN
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul]
    exact hN.symm
  exact (ht _ _ h (verify_valid hc x y z (by omega) (by omega) (by omega) hs)).move hw

end SeriesPolygonal
