import Conjectures.Oeis.A160324Goal2.Base

-- SPDX-License-Identifier: Apache-2.0
-- Signed permutations and a reflection in the plane normal to (1,1,1).

namespace SeriesPolygonal

structure Vec where
  x : Int
  y : Int
  z : Int

def norm (v : Vec) := v.x*v.x + v.y*v.y + v.z*v.z

def D (q a b : Int) := ∃ k : Int, a = b + q*k

namespace D

theorem refl (q x : Int) : D q x x := ⟨0,by grind⟩

theorem mod {q a b : Int} (h : D q a b) : a % q = b % q := by
  obtain ⟨k,h⟩ := h
  rw [h,Int.add_mul_emod_self_left]

theorem ofMod {q a b : Int} (h : a % q = b % q) : D q a b := by
  refine ⟨a / q - b / q,?_⟩
  have h₁ := Int.emod_add_mul_ediv a q
  have h₂ := Int.emod_add_mul_ediv b q
  grind

theorem neg {q a b : Int} (h : D q a b) : D q (-a) (-b) := by
  obtain ⟨k,h⟩ := h
  exact ⟨-k,by grind⟩

theorem add {q a b u v : Int} (h : D q a b) (h' : D q u v) : D q (a+u) (b+v) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,h'⟩ := h'
  exact ⟨k+l,by grind⟩

theorem square {q m a b : Int} (h : D q a b) (h₂ : m ∣ 2*q) (h₃ : m ∣ q*q) :
    D m (a*a) (b*b) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨r,hr⟩ := h₂
  obtain ⟨s,hs⟩ := h₃
  exact ⟨r*b*k+s*k*k,by grind⟩

theorem down {q a b : Int} (h : D (3*q) a b) : D q a b := by
  obtain ⟨k,h⟩ := h
  exact ⟨3*k,by grind⟩

end D

def Same (q : Int) (a b : Vec) := D q a.x b.x ∧ D q a.y b.y ∧ D q a.z b.z

theorem Same.norm_mod {q m : Int} {a b : Vec} (h : Same q a b)
    (h₂ : m ∣ 2*q) (h₃ : m ∣ q*q) : norm a % m = norm b % m :=
  ((h.1.square h₂ h₃).add (h.2.1.square h₂ h₃) |>.add (h.2.2.square h₂ h₃)).mod

theorem Same.down {q : Int} {a b : Vec} (h : Same (3*q) a b) : Same q a b :=
  ⟨h.1.down,h.2.1.down,h.2.2.down⟩

def Witness (f : Vec → Bool) (v : Vec) := ∃ w : Vec, norm w = norm v ∧ f w = true

theorem Witness.move {f : Vec → Bool} {v w : Vec} (h : Witness f v)
    (he : norm v = norm w) : Witness f w := by
  obtain ⟨z,hz,hf⟩ := h
  exact ⟨z,hz.trans he,hf⟩

def Stable (q : Int) (f : Vec → Bool) :=
  ∀ a b, Same q a b → f b = true → Witness f a

def signs (f : Vec → Bool) (v : Vec) :=
  let x := v.x
  let y := v.y
  let z := v.z
  f ⟨x,y,z⟩ || f ⟨x,y,-z⟩ || f ⟨x,-y,z⟩ || f ⟨x,-y,-z⟩ ||
  f ⟨-x,y,z⟩ || f ⟨-x,y,-z⟩ || f ⟨-x,-y,z⟩ || f ⟨-x,-y,-z⟩

def perms (f : Vec → Bool) (v : Vec) :=
  let x := v.x
  let y := v.y
  let z := v.z
  f ⟨x,y,z⟩ || f ⟨x,z,y⟩ || f ⟨y,x,z⟩ || f ⟨y,z,x⟩ || f ⟨z,x,y⟩ || f ⟨z,y,x⟩

def search (f : Vec → Bool) := perms (signs f)

def flip (v : Vec) : Vec :=
  let t := 2 * ((v.x + v.y + v.z) / 3)
  ⟨v.x-t, v.y-t, v.z-t⟩

def attempt (f : Vec → Bool) (v : Vec) :=
  ((v.x+v.y+v.z) % 3 == 0) && search f (flip v)

def explore (f : Vec → Bool) (v : Vec) :=
  let x := v.x
  let y := v.y
  let z := v.z
  search f v || attempt f ⟨x,y,z⟩ || attempt f ⟨x,y,-z⟩ ||
  attempt f ⟨x,-y,z⟩ || attempt f ⟨x,-y,-z⟩

def Transfer (q : Int) (f g : Vec → Bool) :=
  ∀ a b, Same q a b → g b = true → Witness f a

theorem signs_valid {q : Int} {f g : Vec → Bool} (hf : Transfer q f g) :
    Transfer q f (signs g) := by
  intro a b h ht
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [signs,Bool.or_eq_true] at ht
  rcases ht with ((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht
  · exact (hf ⟨a.x,a.y,a.z⟩ ⟨b.x,b.y,b.z⟩ ⟨h₁,h₂,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.x,a.y,-a.z⟩ ⟨b.x,b.y,-b.z⟩ ⟨h₁,h₂,h₃.neg⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.x,-a.y,a.z⟩ ⟨b.x,-b.y,b.z⟩ ⟨h₁,h₂.neg,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.x,-a.y,-a.z⟩ ⟨b.x,-b.y,-b.z⟩ ⟨h₁,h₂.neg,h₃.neg⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨-a.x,a.y,a.z⟩ ⟨-b.x,b.y,b.z⟩ ⟨h₁.neg,h₂,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨-a.x,a.y,-a.z⟩ ⟨-b.x,b.y,-b.z⟩ ⟨h₁.neg,h₂,h₃.neg⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨-a.x,-a.y,a.z⟩ ⟨-b.x,-b.y,b.z⟩ ⟨h₁.neg,h₂.neg,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨-a.x,-a.y,-a.z⟩ ⟨-b.x,-b.y,-b.z⟩ ⟨h₁.neg,h₂.neg,h₃.neg⟩ ht).move (by unfold norm; grind)

theorem perms_valid {q : Int} {f g : Vec → Bool} (hf : Transfer q f g) :
    Transfer q f (perms g) := by
  intro a b h ht
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [perms,Bool.or_eq_true] at ht
  rcases ht with ((((ht | ht) | ht) | ht) | ht) | ht
  · exact (hf ⟨a.x,a.y,a.z⟩ ⟨b.x,b.y,b.z⟩ ⟨h₁,h₂,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.x,a.z,a.y⟩ ⟨b.x,b.z,b.y⟩ ⟨h₁,h₃,h₂⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.y,a.x,a.z⟩ ⟨b.y,b.x,b.z⟩ ⟨h₂,h₁,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.y,a.z,a.x⟩ ⟨b.y,b.z,b.x⟩ ⟨h₂,h₃,h₁⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.z,a.x,a.y⟩ ⟨b.z,b.x,b.y⟩ ⟨h₃,h₁,h₂⟩ ht).move (by unfold norm; grind)
  · exact (hf ⟨a.z,a.y,a.x⟩ ⟨b.z,b.y,b.x⟩ ⟨h₃,h₂,h₁⟩ ht).move (by unfold norm; grind)

theorem search_valid {q : Int} {f : Vec → Bool} (hf : Stable q f) :
    Transfer q f (search f) := perms_valid (signs_valid hf)

theorem flip_norm (v : Vec) (h : (v.x+v.y+v.z) % 3 = 0) : norm (flip v) = norm v := by
  have he := Int.emod_add_mul_ediv (v.x+v.y+v.z) 3
  have he' : v.x+v.y+v.z = 3*((v.x+v.y+v.z)/3) := by omega
  simp only [flip,norm]
  grind

theorem attempt_valid {q : Int} {f : Vec → Bool} (hf : Stable q f) :
    Transfer (3*q) f (attempt f) := by
  intro a b h ht
  rw [attempt,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  have es := Int.emod_add_mul_ediv (b.x+b.y+b.z) 3
  have ha : a.x+a.y+a.z = 3*((b.x+b.y+b.z) / 3 + q*(i+j+k)) := by
    have := ht.1
    grind
  have hd : (a.x+a.y+a.z) / 3 = (b.x+b.y+b.z)/3 + q*(i+j+k) := by omega
  have hu : Same q (flip a) (flip b) := by
    simp only [Same,flip,hd]
    exact ⟨⟨3*i-2*(i+j+k),by grind⟩,⟨3*j-2*(i+j+k),by grind⟩,
      ⟨3*k-2*(i+j+k),by grind⟩⟩
  exact (search_valid hf _ _ hu ht.2).move (flip_norm a (by omega))

theorem explore_valid {q : Int} {f : Vec → Bool} (hf : Stable q f) :
    Transfer (3*q) f (explore f) := by
  intro a b h ht
  simp only [explore,Bool.or_eq_true] at ht
  have hh := attempt_valid hf
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact search_valid hf a b ⟨h₁.down,h₂.down,h₃.down⟩ ht
  · exact (hh ⟨a.x,a.y,a.z⟩ ⟨b.x,b.y,b.z⟩ ⟨h₁,h₂,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hh ⟨a.x,a.y,-a.z⟩ ⟨b.x,b.y,-b.z⟩ ⟨h₁,h₂,h₃.neg⟩ ht).move (by unfold norm; grind)
  · exact (hh ⟨a.x,-a.y,a.z⟩ ⟨b.x,-b.y,b.z⟩ ⟨h₁,h₂.neg,h₃⟩ ht).move (by unfold norm; grind)
  · exact (hh ⟨a.x,-a.y,-a.z⟩ ⟨b.x,-b.y,-b.z⟩ ⟨h₁,h₂.neg,h₃.neg⟩ ht).move (by unfold norm; grind)

end SeriesPolygonal
