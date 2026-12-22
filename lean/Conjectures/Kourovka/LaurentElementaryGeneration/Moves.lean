import Conjectures.Kourovka.LaurentElementaryGeneration.Basic

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ}

theorem Bad.flip (h : Bad A B) : Bad B A := by
  obtain ⟨U,V,d,g⟩ := h
  refine ⟨V,U,by simpa using d.neg,fun k => g ?_⟩
  simpa [box,swap,mul₂] using exchange.mul k

theorem Bad.shear (h : Bad A B) (P : Poly) : Bad (A+P*B) B := by
  obtain ⟨U,V,d,g⟩ := h
  refine ⟨U+P*V,V,?_,fun k => g ?_⟩
  · rwa [show (A+P*B)*V - B*(U+P*V) = A*V - B*U by ring]
  · simpa only [box,up,mul₂,map_neg,map_add,map_mul,one_mul,zero_mul,zero_add,neg_mul,add_neg_cancel_right] using (upper (-P)).mul k

theorem Bad.minus (h : Bad A B) (P : Poly) : Bad A (B-P*A) := by
  simpa [sub_eq_add_neg] using (h.flip.shear (-P)).flip

theorem Bad.times (h : Bad A B) (e : IsCoprime a b) : Bad (lin a b * A) B := by
  obtain ⟨U,V,d,g⟩ := h
  refine ⟨lin a b * U,V,?_,fun k => g ?_⟩
  · rw [show lin a b * A * V - B*(lin a b * U) = lin a b*(A*V-B*U) by ring]
    exact Split.cons e d
  · have z := (Gen.neg (lin_mem e)).mul k
    simpa [box,diag₁,mul₂,inc_ne (lin_ne e)] using z

theorem Bad.mulX (h : Bad A B) : Bad A (X*B) := by
  simpa [lin] using (h.flip.times (show IsCoprime (1:ℤ) 0 from ⟨1,0,by ring⟩)).flip

theorem Bad.opposite (h : Bad A B) : Bad (-A) B := by
  simpa [lin] using h.times (show IsCoprime (0:ℤ) (-1) from ⟨0,-1,by ring⟩)

theorem Bad.divide (h : Bad (lin a b*A) B) (e : IsCoprime a b) : Bad A B := by
  obtain ⟨U,V,d,g⟩ := h
  refine ⟨U,lin a b * V,?_,fun k => g ?_⟩
  · rwa [show A*(lin a b*V) - B*U = lin a b*A*V-B*U by ring]
  · have z := ((Gen.pos (lin_mem e)).mul k).mul (right_scale (Gen.neg (lin_mem e)))
    have hn := inc_ne (lin_ne e)
    have y (x : F) : inc (lin a b) * x * (inc (lin a b))⁻¹ = x := by
      field_simp
    simpa only [box,diag₁,diag₂,mul₂,map_mul,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,y] using z

theorem Bad.cancel (h : Bad (lin a b*A) (lin a b*B)) (e : IsCoprime a b) :
    Bad A B :=
  ((h.divide e).flip.divide e).flip

lemma no_one (h : Bad 1 B) : False := by
  have t := h.minus B
  rw [mul_one,sub_self] at t
  obtain ⟨U,V,d,g⟩ := t
  simp only [one_mul,zero_mul,sub_zero] at d
  apply g
  simpa only [diag₂,up,mul₂,box,map_one,map_zero,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero] using (right_scale (product_split d)).mul (upper U)

theorem Bad.transform (h : Bad A B) (e : IsCoprime a b) (P : Poly) :
    Bad A (lin a b*B-P*A) :=
  (h.flip.times e).flip.minus P

variable {s : ℤ}

/-- Choose a linear combination attaining the greatest common divisor
with its first multiplier coprime to an auxiliary modulus. -/
lemma choose_pair (h : IsCoprime a b) (g : IsCoprime s b) :
    ∃ i j : ℤ, IsCoprime i (j*s) ∧ i*a+j*b=1 := by
  obtain ⟨u,v,q⟩ := h
  obtain ⟨w,z,e⟩ := g
  let i := u+b*z*(1-u)
  let j := v-a*z*(1-u)
  have y : i*a+j*b=1 := by
    dsimp only [i,j]
    linear_combination q
  have p : IsCoprime i j := ⟨a,b,by rw [mul_comm a,mul_comm b,y]⟩
  have r : IsCoprime i s := by
    refine ⟨1,w*(1-u),?_⟩
    dsimp only [i]
    linear_combination (1-u)*e
  exact ⟨i,j,p.mul_right r,y⟩

lemma reduce_coeff (ha : 0 < a) (hb : IsCoprime s b)
    (h : ∀ i j : ℤ, IsCoprime i (j*s) → 0 < i*a+j*b → a ≤ i*a+j*b) :
    a ∣ b := by
  have g := Int.gcd_pos_of_ne_zero_left b ha.ne'
  let d : ℤ := Int.gcd a b
  have hd : 0 < d := by unfold d; exact_mod_cast g
  obtain ⟨x,y,cop,hx,hy⟩ := Int.exists_gcd_one g
  have e := Int.isCoprime_iff_gcd_eq_one.mpr cop
  have c : IsCoprime s y := hb.of_isCoprime_of_dvd_right ⟨d,hy⟩
  obtain ⟨i,j,w,z⟩ := choose_pair e c
  have l : i*a+j*b=d := by
    change a = x*d at hx
    change b = y*d at hy
    linear_combination i*hx + j*hy + d*z
  have r := h i j w (l.symm ▸ hd)
  rw [l] at r
  have v := Int.le_of_dvd ha (show d ∣ a from Int.gcd_dvd_left _ _)
  exact (show d = a from le_antisymm v r) ▸ (show d ∣ b from Int.gcd_dvd_right _ _)

lemma ratio_at (a b : ℤ) : ∃ r k : ℤ, IsCoprime r k ∧ r*b=k*a := by
  by_cases y : Int.gcd a b = 0
  · have t := Int.gcd_eq_zero_iff.mp y
    exact ⟨1,0,⟨1,0,by ring⟩,by simp [t]⟩
  obtain ⟨r,k,c,d,f⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero y)
  refine ⟨r,k,Int.isCoprime_iff_gcd_eq_one.mpr c,?_⟩
  linear_combination r*f - k*d

lemma primitive_shift (e : IsCoprime a b) (s : ℤ) : IsCoprime a (b-a*s) := by
  obtain ⟨c,d,r⟩ := e
  exact ⟨c+d*s,d,by linear_combination r⟩

end Reduction
end LaurentSteps

