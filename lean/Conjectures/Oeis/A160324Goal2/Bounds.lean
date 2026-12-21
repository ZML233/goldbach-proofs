import Conjectures.Oeis.A160324Goal2.Packed

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

def Three := ∀ n : Int, 0 ≤ n → n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ v : Vec, norm v = n

def Ready (n : Int) (f : Vec → Bool) :=
  Three → 0 ≤ n → ∃ v : Vec, norm v = n ∧ f v = true

theorem verified {q : Int} {M R B : Nat} {f g : Vec → Bool}
    (hq : 0 < q) (hb : q / 2 = (B:Int)) (h₂ : (M:Int) ∣ 2*q) (h₃ : (M:Int) ∣ q*q)
    (ht : Transfer q f g) (hc : verify B M R g = true)
    (h₄ : (4:Int) ∣ M) (h₈ : (8:Int) ∣ M)
    (hR : (R:Int) % 4 ≠ 0) (hS : (R:Int) % 8 ≠ 7)
    {n : Int} (hn : n % M = (R:Int)) : Ready n f := by
  intro h₀ hp
  have e₄ := Int.emod_emod_of_dvd n h₄
  have e₈ := Int.emod_emod_of_dvd n h₈
  rw [hn] at e₄ e₈
  obtain ⟨v,hv⟩ := h₀ n hp (by rw [← e₄]; exact hR) (by rw [← e₈]; exact hS)
  obtain ⟨w,hw,hf⟩ := transfer_checked hq hb h₂ h₃ ht hc v (by rw [hv,hn])
  exact ⟨w,hw.trans hv,hf⟩

theorem Ready.lift {f g : Vec → Bool} {n : Int} (h : Ready n f)
    (hg : ∀ v, f v = true → g v = true) : Ready n g := by
  intro h₀ hn
  obtain ⟨v,hv,he⟩ := h h₀ hn
  exact ⟨v,hv,hg v he⟩

theorem same_self (q : Int) (v : Vec) : Same q v v := ⟨D.refl _ _,D.refl _ _,D.refl _ _⟩

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have he : 0 ≤ -x := by omega
    have h' := Int.mul_nonneg he he
    rw [show -x * -x = x*x by grind] at h'
    exact h'

theorem bound_sq (x y : Int) (h : x*x ≤ y*y) (hy : 0 ≤ y) :
    -y ≤ x ∧ x ≤ y := by
  constructor
  · by_cases he : y < -x
    · have hi := Int.mul_self_lt_mul_self hy he
      rw [show -x * -x = x*x by grind] at hi
      omega
    · omega
  · by_cases he : y < x
    · have hi := Int.mul_self_lt_mul_self hy he
      omega
    · omega

theorem norm_bound (v : Vec) (r : Int) (h : norm v ≤ r*r) (hr : 0 ≤ r) :
    (-r ≤ v.x ∧ v.x ≤ r) ∧ (-r ≤ v.y ∧ v.y ≤ r) ∧ (-r ≤ v.z ∧ v.z ≤ r) := by
  have hx := sq_nonneg v.x
  have hy := sq_nonneg v.y
  have hz := sq_nonneg v.z
  unfold norm at h
  exact ⟨bound_sq _ _ (by omega) hr,bound_sq _ _ (by omega) hr,bound_sq _ _ (by omega) hr⟩

theorem cauchy (v : Vec) (r : Int) (h : 6 * norm v ≤ 4*(r*r)) (hr : 0 ≤ r) :
    2*v.x+v.y+v.z ≤ 2*r := by
  have h₁ := sq_nonneg (v.x-2*v.y)
  have h₂ := sq_nonneg (v.x-2*v.z)
  have h₃ := sq_nonneg (v.y-v.z)
  have he : (2*v.x+v.y+v.z)*(2*v.x+v.y+v.z) + (v.x-2*v.y)*(v.x-2*v.y) +
      (v.x-2*v.z)*(v.x-2*v.z) + (v.y-v.z)*(v.y-v.z) = 6 * norm v := by
    unfold norm
    grind
  exact (bound_sq _ _ (by rw [show 2*r*(2*r) = 4*(r*r) by grind]; omega) (by omega)).2

theorem cross (f : Nat → Int) (s : Int) (l : Nat) (hl : f 0 ≤ s) (hu : s < f l) :
    ∃ j : Nat, f j ≤ s ∧ s < f (j+1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : s < f l
    · exact ih h
    · exact ⟨l,by omega,hu⟩

theorem position (g : Int → Int) (s e d : Int) (hd : 1 ≤ d) (he : 0 ≤ e)
    (hb : g e ≤ s) (hg : ∀ x, e ≤ x → x ≤ g x) :
    ∃ k : Int, e ≤ k ∧ D d k e ∧ g k ≤ s ∧ s < g (k+d) := by
  have hm (j : Nat) : (j:Int) ≤ d*j := by
    have h := Int.mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ (j:Int) by omega)
    rw [show (d-1)*j = d*j - j by grind] at h
    omega
  let f := fun j : Nat => g (e+d*j)
  have hu : s < f (s.toNat+1) := by
    have h := hm (s.toNat+1)
    apply Int.lt_of_lt_of_le _ (hg _ (by omega))
    omega
  obtain ⟨j,hl,hr⟩ := cross f s _ (by change g (e+d*(0:Nat)) ≤ s; simpa using hb) hu
  refine ⟨e+d*j,by have := hm j; omega,⟨j,rfl⟩,hl,?_⟩
  unfold f at hr
  rw [show e + d*((↑(j+1)):Int) = e + d*j + d by simp only [Int.natCast_add]; grind] at hr
  exact hr

end SeriesPolygonal
