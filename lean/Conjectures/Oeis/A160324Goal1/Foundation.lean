import Conjectures.Oeis.A240088.Reduction
import Conjectures.Oeis.A240088.Words
import Mathlib

-- SPDX-License-Identifier: Apache-2.0

section
/-! Relating the bounded count to the signed ternary form.
The two completed squares are (6k - 1)² and (4j - 1)². -/

namespace Polygonal456
open Polygonal345

def poly (k x : ℕ) := (k - 2) * (x * (x - 1) / 2) + x

def Has (n : ℕ) := ∃ i k j : ℕ, i ^ 2 + poly 5 k + poly 6 j = n

noncomputable def count (n : ℕ) : ℕ :=
  let bound := n.sqrt + 2
  ∑ i ∈ Finset.range bound, ∑ k ∈ Finset.range bound, ∑ j ∈ Finset.range bound,
    if i ^ 2 + poly 5 k + poly 6 j = n then 1 else 0

lemma twice (k x : ℕ) : 2 * poly k x = (k - 2) * (x * (x-1)) + 2 * x := by
  unfold poly
  rw [mul_add,mul_left_comm 2 (k-2),Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]

lemma poly_bound (k x : ℕ) (hk : 4 ≤ k) : x * x ≤ poly k x := by
  have ht := twice k x
  have hh := Nat.mul_le_mul_right (x * (x-1)) (show 2 ≤ k-2 by omega)
  have he : x * (x-1) + x = x * x := by
    cases x with
    | zero => rfl
    | succ x => rw [Nat.add_sub_cancel]; ring
  omega

lemma counted (n : ℕ) (h : Has n) : 0 < count n := by
  obtain ⟨i,k,j,he⟩ := h
  have hk := poly_bound 5 k (by decide)
  have hj := poly_bound 6 j (by decide)
  have H (x : ℕ) (hx : x*x ≤ n) : x < n.sqrt + 2 := by
    have := Nat.le_sqrt.mpr hx
    omega
  unfold count
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), Finset.mem_range]
  refine ⟨i,H i (by rw [← sq]; omega),k,H k (by omega),j,H j (by omega),?_⟩
  rw [ite_eq_left he]
  decide

lemma completed (i k j n : ℕ) :
    i ^ 2 + poly 5 k + poly 6 j = n ↔
    (6 * (k:ℤ) - 1)^2 + 3 * (4 * (j:ℤ) - 1)^2 + 24 * (i:ℤ)^2 = 24 * (n:ℤ) + 4 := by
  have h5 : 2 * poly 5 k + k = 3 * k^2 := by
    rw [twice]
    cases k with
    | zero => decide
    | succ k => rw [Nat.add_sub_cancel]; norm_num; ring
  have h6 : 2 * poly 6 j + 2*j = 4 * j^2 := by
    rw [twice]
    cases j with
    | zero => decide
    | succ j => rw [Nat.add_sub_cancel]; norm_num; ring
  have h5' : 2 * (poly 5 k:ℤ) + k = 3 * (k:ℤ)^2 := by exact_mod_cast h5
  have h6' : 2 * (poly 6 j:ℤ) + 2*j = 4 * (j:ℤ)^2 := by exact_mod_cast h6
  constructor
  · intro he
    have he' : (i:ℤ)^2 + poly 5 k + poly 6 j = n := by exact_mod_cast he
    linarith only [h5',h6',he']
  · intro he
    suffices (i:ℤ)^2 + poly 5 k + poly 6 j = n by exact_mod_cast this
    linarith only [h5',h6',he]

def Good (x b : ℤ) : Prop := x ≤ 3*b+1 ∧ (|x+b| = 1 ∨ |x+b| % 4 = 3)

lemma has_of_good {n : ℕ} {x b y : ℤ} (h : Sol n x b y) (hg : Good x b) : Has n := by
  obtain ⟨hl,ht⟩ := hg
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (4 * (j:ℤ) - 1)^2 = (x+b)^2 := by
    rw [← sq_abs]
    rcases ht with ht|ht
    · exact ⟨0,by rw [ht]; decide⟩
    · refine ⟨((|x+b|+1)/4).toNat,?_⟩
      have : 4 * (((|x+b|+1)/4).toNat:ℤ) - 1 = |x+b| := by have := abs_nonneg (x+b); omega
      rw [this]
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 6 * (k:ℤ) - 1 = -x + 3*b :=
    ⟨((-x+3*b+1)/6).toNat, by have := (parity h.1).1; have := h.2; omega⟩
  refine ⟨y.natAbs,k,j,(completed ..).mpr ?_⟩
  rw [hk,hj,Int.natAbs_sq]
  have he := h.1
  unfold Q at he
  linarith only [he]

theorem has_iff (n : ℕ) : Has n ↔ ∃ x b y : ℤ, Sol n x b y ∧ Good x b := by
  constructor
  · rintro ⟨i,k,j,h⟩
    have he := (completed ..).mp h
    let a := 6 * (k:ℤ) - 1
    let c := 4 * (j:ℤ) - 1
    obtain ⟨v,hv,ht⟩ : ∃ v : ℤ, (v = c ∨ v = -c) ∧ (a+v) % 4 = 0 := by
      by_cases h4 : (a+c) % 4 = 0
      · exact ⟨_,Or.inl rfl,h4⟩
      · exact ⟨_,Or.inr rfl,by unfold a c at *; omega⟩
    obtain ⟨b,hb⟩ : ∃ b : ℤ, 4*b = a+v := ⟨(a+v)/4,by omega⟩
    have h₁ : 6 * (k:ℤ) - 1 = 4*b-v := by unfold a at hb; omega
    have h₂ : (4 * (j:ℤ)-1)^2 = v^2 := by change c^2 = v^2; rcases hv with rfl|rfl <;> ring
    refine ⟨v-b,b,i,⟨?_,by omega⟩,by omega,?_⟩
    · rw [h₁,h₂] at he
      unfold Q
      linarith only [he]
    · rw [sub_add_cancel]
      have hv' : |v| = |c| := by rcases hv with rfl|rfl <;> simp
      rw [hv', abs_eq_max_neg]
      unfold c
      omega
  · rintro ⟨x,b,y,h,hg⟩
    exact has_of_good h hg

end Polygonal456
end

section
/-!
A frame argument for Linnik's basic lemma on pairs of points on the sphere.
See Ellenberg, Michel and Venkatesh, *Linnik's ergodic method and the
distribution of integer points on spheres*, §2 and the discussion of
representing binary forms. Here the two orthogonal columns come from
the half-sum and half-difference of a pair. The proof uses elementary
congruences and the cross product.
-/

namespace Polygonal456.Frame
open Polygonal345.Plane

/-- The three coordinates are used with the ordinary Euclidean dot product. -/
def eu (u : V) := u.dot u

lemma eu_eq (u : V) : eu u = u.x^2 + u.b^2 + u.y^2 := by
  simp only [eu,V.dot,sq]

lemma comm (u v : V) : u.dot v = v.dot u := by unfold V.dot; ring

lemma scalar (u v : V) (s : ℤ) : (V.scale s u).dot v = s * u.dot v := by
  rw [comm,V.dot_scale,comm]

lemma eu_scale (u : V) (s : ℤ) : eu (V.scale s u) = s^2 * eu u := by
  rw [eu,scalar,V.dot_scale,eu,sq,mul_assoc]

lemma primitive {u : V} (hu : 0 < eu u) :
    ∃ d : ℕ, 0 < d ∧ ∃ v x : V, u = V.scale d v ∧ v.dot x = 1 := by
  let c := Int.gcd u.x u.b
  let d := Int.gcd (c:ℤ) u.y
  have hc : (d:ℤ) ∣ c := Int.gcd_dvd_left _ _
  have h₁ : (d:ℤ) ∣ u.x := hc.trans (Int.gcd_dvd_left _ _)
  have h₂ : (d:ℤ) ∣ u.b := hc.trans (Int.gcd_dvd_right _ _)
  have h₃ : (d:ℤ) ∣ u.y := Int.gcd_dvd_right _ _
  have hd : 0 < d := by
    by_contra! hh
    have he : d = 0 := by omega
    simp only [he,Nat.cast_zero,zero_dvd_iff] at h₁ h₂ h₃
    simp [eu_eq,h₁,h₂,h₃] at hu
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨e,he⟩ := h₃
  let v : V := ⟨a,b,e⟩
  let t := Int.gcdA (c:ℤ) u.y
  let x : V := ⟨Int.gcdA u.x u.b*t,Int.gcdB u.x u.b*t,Int.gcdB (c:ℤ) u.y⟩
  have hm : u.dot x = d := by
    change u.x*(Int.gcdA u.x u.b*t) + u.b*(Int.gcdB u.x u.b*t) + u.y*Int.gcdB (c:ℤ) u.y = d
    rw [← mul_assoc,← mul_assoc,← add_mul,← Int.gcd_eq_gcd_ab]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  have hv : u = V.scale d v := by
    obtain ⟨_,_,_⟩ := u
    simpa only [V.scale, v, V.mk.injEq] using And.intro ha (And.intro hb he)
  refine ⟨d, hd, v, x, hv, mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) ?_⟩
  rw [mul_one,← scalar,← hv,hm]

lemma lagrange (u v x y : V) :
    (cross u v).dot (cross x y) = u.dot x * v.dot y - u.dot y * v.dot x := by
  simp only [V.dot,cross]
  ring

lemma triple (u v : V) (h : u.dot v = 0) :
    cross u (cross u v) = V.scale (-eu u) v := by
  simp only [cross,V.scale,eu,V.dot,V.mk.injEq] at *
  exact ⟨by linear_combination u.x*h, by linear_combination u.b*h, by linear_combination u.y*h⟩

lemma cross_flip (u v : V) (x : V) : (cross v u).dot x = -(cross u v).dot x := by
  simp only [cross,V.dot]
  ring

lemma resolution (u v x y : V) (h : u.dot v = 0) :
    eu v * (u.dot x * u.dot y) + eu u * (v.dot x * v.dot y) +
      (cross u v).dot x * (cross u v).dot y = eu u * eu v * x.dot y := by
  simp only [cross,eu,V.dot] at *
  linear_combination (u.x*y.x + u.b*y.b + u.y*y.y) * (v.x*x.x + v.b*x.b + v.y*x.y) * h +
    (v.x*y.x + v.b*y.b + v.y*y.y) * (u.x*x.x + u.b*x.b + u.y*x.y) * h -
    (x.x*y.x + x.b*y.b + x.y*y.y) * (u.x*v.x+u.b*v.b+u.y*v.y) * h

structure Pair (a b : ℤ) where
  u : V
  v : V
  X : V
  Y : V
  hu : eu u = a
  hv : eu v = b
  orth : u.dot v = 0
  hx : u.dot X = 1
  hy : v.dot Y = 1

namespace Pair
variable {a b g m n : ℤ}

def C (p : Pair a b) := cross p.u p.v
def r (p : Pair a b) := p.C.dot p.X
def s (p : Pair a b) := p.C.dot p.Y
def h (p : Pair a b) := p.v.dot p.X

def rev (p : Pair a b) : Pair b a :=
  ⟨p.v,p.u,p.Y,p.X,p.hv,p.hu,(comm _ _).trans p.orth,p.hy,p.hx⟩

lemma resolve (p : Pair a b) (x y : V) :
    b * (p.u.dot x * p.u.dot y) + a * (p.v.dot x * p.v.dot y) +
      p.C.dot x * p.C.dot y = a * b * x.dot y := by
  simpa only [p.hu,p.hv,C] using resolution _ _ x y p.orth

lemma r_eq (p : Pair a b) : b + a*p.h^2 + p.r^2 = a*b*eu p.X := by
  simpa only [p.hx,mul_one,sq,h,r,eu] using p.resolve p.X p.X

lemma root_r (p : Pair a b) : a ∣ p.r^2 + b := by
  exact ⟨b * eu p.X - p.h^2,by linear_combination p.r_eq⟩

lemma root_s (p : Pair a b) : b ∣ p.s^2 + a := by
  have h₁ : p.rev.r = -p.s := cross_flip _ _ _
  simpa only [h₁,neg_sq] using p.rev.root_r

lemma line_r (p : Pair a b) (z : V) : a ∣ p.C.dot z - p.r * p.u.dot z := by
  have eq := lagrange p.u p.C p.X z
  rw [p.hx,one_mul] at eq
  have hc : cross p.u p.C = V.scale (-a) p.v := by rw [C,triple _ _ p.orth,p.hu]
  rw [hc,scalar] at eq
  exact ⟨-p.v.dot (cross p.X z),by unfold r; linear_combination -eq⟩

lemma line_s (p : Pair a b) (z : V) : b ∣ p.C.dot z - p.s * p.v.dot z := by
  have h := p.rev.line_r z
  change b ∣ (cross p.v p.u).dot z - (cross p.v p.u).dot p.Y * p.v.dot z at h
  rw [cross_flip p.u, cross_flip p.u, neg_mul, ← neg_sub',dvd_neg] at h
  exact h

variable (p : Pair a b) (hg : Squarefree g) (ha : g ∣ a) (hb : g ∣ b)
include hg ha hb

lemma divides (z : V) : g ∣ p.C.dot z := by
  apply (hg.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
  rw [sq,eq_sub_of_add_eq' (p.resolve z z)]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)
    (dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _))

lemma line_h (z : V) : g ∣ p.v.dot z - p.h * p.u.dot z := by
  have eq := lagrange p.u p.v p.X z
  rw [p.hx,one_mul,mul_comm (p.u.dot z)] at eq
  rw [h,← eq]
  exact p.divides hg ha hb _

lemma h_unit : IsCoprime p.h g := by
  obtain ⟨w,hw⟩ := p.line_h hg ha hb p.Y
  rw [p.hy] at hw
  exact ⟨p.u.dot p.Y,w,by linarith⟩

omit ha hb in
lemma root_h (hg0 : g ≠ 0) (ea : a = g*m) (eb : b = g*n) : g ∣ m*p.h^2+n := by
  obtain ⟨w,hw⟩ := p.divides hg ⟨m,ea⟩ ⟨n,eb⟩ p.X
  have hw' : p.r = g*w := hw
  refine ⟨m*n*eu p.X-w^2,mul_left_cancel₀ hg0 ?_⟩
  have he := p.r_eq
  subst a b
  rw [hw'] at he
  linear_combination he

omit hg ha hb

lemma coprime_part (hg : Squarefree g) (hg0 : g ≠ 0) (ea : a = g*m) (eb : b = g*n)
    (hc : IsCoprime m n) (p : Pair a b) : IsCoprime m g := by
  have h := p.root_h hg hg0 ea eb
  rw [add_comm] at h
  exact (hc.add_mul_left_right (p.h^2)).of_isCoprime_of_dvd_right h

/-- Scaled matrix element between the orthogonal frames of two pairs. -/
def entry (p q : Pair a b) (x y : V) :=
  b * (p.u.dot x * q.u.dot y) + a * (p.v.dot x * q.v.dot y) + p.C.dot x * q.C.dot y

lemma product_lift {d w z u v r s t : ℤ} (ha : d ∣ z-r*w) (hb : d ∣ v-s*u)
    (hr : r ≡ s [ZMOD d]) (hc : d ∣ r^2+t) :
    d ∣ t*(w*u)+z*v := by
  have hv : r*u ≡ v [ZMOD d] :=
    (hr.mul_right u).trans (Int.modEq_iff_dvd.mpr hb)
  have hm := ((Int.modEq_iff_dvd.mpr ha).mul hv).dvd
  convert dvd_add (dvd_mul_of_dvd_left hc (w*u)) hm using 1
  ring

lemma divides_m (p q : Pair a b) (x y : V) (hm : m ∣ a) (hr : p.r ≡ q.r [ZMOD m]) :
    m ∣ p.entry q x y := by
  have hd := product_lift (hm.trans (p.line_r x)) (hm.trans (q.line_r y)) hr (hm.trans p.root_r)
  unfold entry
  rw [add_right_comm]
  exact dvd_add hd (dvd_mul_of_dvd_left hm _)

lemma divides_n (p q : Pair a b) (x y : V) (hn : n ∣ b) (hs : p.s ≡ q.s [ZMOD n]) :
    n ∣ p.entry q x y := by
  have hd := product_lift (hn.trans (p.line_s x)) (hn.trans (q.line_s y)) hs (hn.trans p.root_s)
  unfold entry
  rw [add_assoc]
  exact dvd_add (dvd_mul_of_dvd_left hn _) hd

lemma divides_g (p q : Pair a b) (x y : V) (hg : Squarefree g) (hg0 : g ≠ 0)
    (ea : a = g*m) (eb : b = g*n) (hh : p.h ≡ q.h [ZMOD g]) :
    g^2 ∣ p.entry q x y := by
  have ha : g ∣ a := ⟨m,ea⟩
  have hb : g ∣ b := ⟨n,eb⟩
  have ht := ((Int.modEq_iff_dvd.mpr (p.line_h hg ha hb x)).mul
    ((hh.mul_right _).trans (Int.modEq_iff_dvd.mpr (q.line_h hg ha hb y)))).dvd
  have hu := dvd_add (dvd_mul_of_dvd_left (p.root_h hg hg0 ea eb) (p.u.dot x * q.u.dot y))
    (dvd_mul_of_dvd_right ht m)
  have hv := mul_dvd_mul (p.divides hg ha hb x) (q.divides hg ha hb y)
  subst a b
  rw [sq]
  convert dvd_add (mul_dvd_mul_left g hu) hv using 1
  unfold entry
  ring

lemma integral (p q : Pair a b) (x y : V) (hg : Squarefree g) (hg0 : g ≠ 0)
    (ea : a = g*m) (eb : b = g*n) (hc : IsCoprime m n)
    (hr : p.r ≡ q.r [ZMOD m]) (hs : p.s ≡ q.s [ZMOD n]) (hh : p.h ≡ q.h [ZMOD g]) :
    a*b ∣ p.entry q x y := by
  have hm := p.coprime_part hg hg0 ea eb hc
  have hn := p.rev.coprime_part hg hg0 eb ea hc.symm
  have h₁ := p.divides_m q x y ⟨g,by rw [mul_comm]; exact ea⟩ hr
  have h₂ := p.divides_n q x y ⟨g,by rw [mul_comm]; exact eb⟩ hs
  have h₃ := p.divides_g q x y hg hg0 ea eb hh
  convert (hm.mul_left hn).pow_right.mul_dvd (hc.mul_dvd h₁ h₂) h₃ using 1
  rw [ea,eb]
  ring

/-- The row functional of the transition between the frames. -/
def row (p q : Pair a b) (x : V) :=
  ((V.scale (b * p.u.dot x) q.u).plus (V.scale (a * p.v.dot x) q.v)).plus
    (V.scale (p.C.dot x) q.C)

lemma row_dot (p q : Pair a b) (x y : V) : (p.row q x).dot y = p.entry q x y := by
  simp only [row,V.dot_plus,scalar,entry,mul_assoc]

lemma cross_u (p : Pair a b) : p.C.dot p.u = 0 := by simp only [C,cross,V.dot]; ring
lemma cross_v (p : Pair a b) : p.C.dot p.v = 0 := by simp only [C,cross,V.dot]; ring

lemma cross_c (p : Pair a b) : p.C.dot p.C = a*b := by
  rw [C,lagrange, p.orth, zero_mul,sub_zero]
  exact congrArg₂ (· * ·) p.hu p.hv

lemma row_u (p q : Pair a b) (x : V) : (p.row q x).dot q.u = a*b * p.u.dot x := by
  rw [row_dot,entry,comm q.v q.u,q.orth,q.cross_u,show q.u.dot q.u = a from q.hu]
  ring

lemma row_v (p q : Pair a b) (x : V) : (p.row q x).dot q.v = a*b * p.v.dot x := by
  rw [row_dot,entry,q.orth,q.cross_v,show q.v.dot q.v = b from q.hv]
  ring

lemma row_c (p q : Pair a b) (x : V) : (p.row q x).dot q.C = a*b * p.C.dot x := by
  rw [row_dot,entry,comm q.u q.C,comm q.v q.C,q.cross_u,q.cross_v,q.cross_c]
  ring

lemma row_norm (p q : Pair a b) (x : V) : eu (p.row q x) = (a*b)^2 * eu x := by
  rw [eu,row_dot,entry, comm q.u,comm q.v,comm q.C,row_u,row_v,row_c,eu]
  linear_combination (a*b) * p.resolve x x

def ex : V := ⟨1,0,0⟩
def eb : V := ⟨0,1,0⟩
def ey : V := ⟨0,0,1⟩

lemma isometry (p q : Pair a b) (hab : a*b ≠ 0)
    (hi : ∀ x y : V, a*b ∣ p.entry q x y) (x : V) (hx : eu x = 1) :
    ∃ w : V, eu w = 1 ∧ w.dot q.u = x.dot p.u ∧ w.dot q.v = x.dot p.v := by
  have hv (y : V) : a*b ∣ (p.row q x).dot y := by rw [row_dot]; exact hi _ _
  obtain ⟨s,hs⟩ := hv ex
  obtain ⟨t,ht⟩ := hv eb
  obtain ⟨r,hr⟩ := hv ey
  simp only [ex,eb,ey,V.dot,mul_one,mul_zero,zero_add,add_zero] at hs ht hr
  let w : V := ⟨s,t,r⟩
  have hw : p.row q x = V.scale (a*b) w := by
    generalize p.row q x = y at hs ht hr ⊢
    obtain ⟨_,_,_⟩ := y
    exact (V.mk.injEq ..).mpr ⟨hs,ht,hr⟩
  have he := p.row_norm q x
  have hu := p.row_u q x
  have hv' := p.row_v q x
  rw [hw,eu_scale,hx] at he
  rw [hw,scalar,comm p.u] at hu
  rw [hw,scalar,comm p.v] at hv'
  exact ⟨w,mul_left_cancel₀ (pow_ne_zero _ hab) he,mul_left_cancel₀ hab hu,mul_left_cancel₀ hab hv'⟩

end Pair

noncomputable def units : Finset V := by
  classical
  exact {⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩,⟨0,0,-1⟩}

lemma unit_mem {w : V} (hw : eu w = 1) : w ∈ units := by
  classical
  obtain ⟨x,b,y⟩ := w
  simp only [eu_eq] at hw
  have l (u : ℤ) (h : u^2 ≤ 1) : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hx,hx'⟩ := l x (by linarith [sq_nonneg b,sq_nonneg y])
  obtain ⟨hb,hb'⟩ := l b (by linarith [sq_nonneg x,sq_nonneg y])
  obtain ⟨hy,hy'⟩ := l y (by linarith [sq_nonneg x,sq_nonneg b])
  interval_cases x <;> interval_cases b <;> interval_cases y <;>
    norm_num [units] at *

lemma units_card : units.card ≤ 6 := by
  classical
  unfold units
  repeat' first | apply Nat.le_trans (Finset.card_insert_le _ _) | apply Nat.succ_le_succ
  simp

end Polygonal456.Frame
end

section
/-! Divisor labels for the residue constraints of an orthogonal frame. -/
namespace Polygonal456.Frame
open Polygonal345.Plane Finset

def tag (d r x : ℤ) : ℕ × Bool := ((x-r).gcd d, decide (2*(x % d) < d))

def tags (d : ℤ) := d.natAbs.divisors ×ˢ (univ : Finset Bool)

lemma tag_mem {d : ℤ} (hd : 0 < d) (r x : ℤ) : tag d r x ∈ tags d := by
  refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,Int.natAbs_pos.mpr hd.ne' |>.ne'⟩,mem_univ _⟩
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact Int.gcd_dvd_right _ _

lemma plus_dvd {d x r : ℤ} (h : d ∣ x^2-r^2) :
    d ∣ (↑((x-r).gcd d):ℤ) * (x+r) := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm (x-r),mul_comm (x-r) (x+r),← sq_sub_sq]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma tag_eq {d r x y : ℤ} (hd : 0 < d) (hc : IsCoprime d r)
    (hx : d ∣ x^2-r^2) (hy : d ∣ y^2-r^2) (he : tag d r x = tag d r y) :
    x ≡ y [ZMOD d] := by
  simp only [tag,Prod.mk.injEq] at he
  let f : ℤ := (x-r).gcd d
  have h₁ : f ∣ x-r := Int.gcd_dvd_left _ _
  have h₂ : f ∣ y-r := by unfold f; rw [he.1]; exact Int.gcd_dvd_left _ _
  have h₃ : f ∣ x-y := by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₂
  have g₁ : d ∣ f*(x+r) := plus_dvd hx
  have g₂ : d ∣ f*(y+r) := by unfold f; rw [he.1]; exact plus_dvd hy
  have g₃ : d ∣ f*(x-y) := by simpa only [← mul_sub,add_sub_add_right_eq_sub] using dvd_sub g₁ g₂
  have gd : d ∣ 2*(x-y) := by
    apply hc.dvd_of_dvd_mul_left
    have ha := g₁.trans (mul_dvd_mul h₃ (dvd_refl _))
    have hb := g₃.trans (mul_dvd_mul h₁ (dvd_refl _))
    convert dvd_sub ha hb using 1
    ring
  have hm : d ∣ 2*(x % d-y % d) := by
    have e := ((Int.mod_modEq x d).sub (Int.mod_modEq y d)).mul_left 2
    exact Int.modEq_zero_iff_dvd.mp (e.trans (Int.modEq_zero_iff_dvd.mpr gd))
  have hx₀ := Int.emod_nonneg x hd.ne'
  have hy₀ := Int.emod_nonneg y hd.ne'
  have hx₁ := Int.emod_lt_of_pos x hd
  have hy₁ := Int.emod_lt_of_pos y hd
  have hb := he.2
  simp only [decide_eq_decide] at hb
  have hz : 2*(x % d-y % d) = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by omega)
  exact show x % d = y % d by omega

lemma tag_root {d x y r a b : ℤ} (hd : 0 < d) (ha : IsCoprime d a) (hb : IsCoprime d b)
    (hr : d ∣ a*r^2+b) (hx : d ∣ a*x^2+b) (hy : d ∣ a*y^2+b)
    (he : tag d r x = tag d r y) : x ≡ y [ZMOD d] := by
  have hc : IsCoprime d r := by
    obtain ⟨u,v,hv⟩ := hb
    obtain ⟨w,hw⟩ := hr
    exact ⟨u+v*w,-v*a*r,by linear_combination hv - v*hw⟩
  apply tag_eq hd hc _ _ he
  · exact ha.dvd_of_dvd_mul_left (by rw [mul_sub,← add_sub_add_right_eq_sub _ _ b]; exact dvd_sub hx hr)
  · exact ha.dvd_of_dvd_mul_left (by rw [mul_sub,← add_sub_add_right_eq_sub _ _ b]; exact dvd_sub hy hr)

namespace Pair
variable {a b m n g : ℤ}

def labels (m n g : ℤ) := (tags m) ×ˢ (tags n) ×ˢ (tags g)
def label (m n g : ℤ) (p q : Pair a b) :=
  (tag m p.r q.r,tag n p.s q.s,tag g p.h q.h)

lemma label_mem (hm : 0 < m) (hn : 0 < n) (hg : 0 < g) (p q : Pair a b) :
    label m n g p q ∈ labels m n g :=
  mem_product.mpr ⟨tag_mem hm _ _,mem_product.mpr ⟨tag_mem hn _ _,tag_mem hg _ _⟩⟩

lemma label_eq (hm : 0 < m) (hn : 0 < n) (hg : 0 < g) (hs : Squarefree g)
    (ea : a = g*m) (eb : b = g*n) (hc : IsCoprime m n) (p q t : Pair a b)
    (he : label m n g p q = label m n g p t) :
    ∀ x y, a*b ∣ q.entry t x y := by
  have ha := p.coprime_part hs hg.ne' ea eb hc
  have hb := p.rev.coprime_part hs hg.ne' eb ea hc.symm
  have cm : IsCoprime m b := by rw [eb]; exact ha.mul_right hc
  have cn : IsCoprime n a := by rw [ea]; exact hb.mul_right hc.symm
  have mr (v : Pair a b) : m ∣ 1*v.r^2+b := by
    rw [one_mul]
    exact dvd_trans (by rw [ea]; exact dvd_mul_left _ _) v.root_r
  have nr (v : Pair a b) : n ∣ 1*v.s^2+a := by
    rw [one_mul]
    exact dvd_trans (by rw [eb]; exact dvd_mul_left _ _) v.root_s
  have gr (v : Pair a b) := v.root_h hs hg.ne' ea eb
  simp only [label,Prod.mk.injEq] at he
  exact fun x y => q.integral t x y hs hg.ne' ea eb hc
    (tag_root hm (isCoprime_one_right) cm (mr p) (mr q) (mr t) he.1)
    (tag_root hn (isCoprime_one_right) cn (nr p) (nr q) (nr t) he.2.1)
    (tag_root hg ha.symm hb.symm (gr p) (gr q) (gr t) he.2.2)

variable {ι : Type*}

def code (p : Pair a b) := ((p.u.x,p.v.x),(p.u.b,p.v.b),(p.u.y,p.v.y))

lemma bound_equal (s : Finset ι) (f : ι → Pair a b) (hab : a*b ≠ 0)
    (hf : ∀ i j, (f i).u = (f j).u → (f i).v = (f j).v → i = j)
    (hi : ∀ i ∈ s, ∀ j ∈ s, ∀ x y, a*b ∣ (f i).entry (f j) x y) : s.card ≤ 216 := by
  classical
  obtain he|⟨j,hj⟩ := s.eq_empty_or_nonempty
  · simp [he]
  let T := units.image fun w => (w.dot (f j).u,w.dot (f j).v)
  have hm (i : ι) (h : i ∈ s) (x : V) (hx : eu x = 1) :
      (x.dot (f i).u,x.dot (f i).v) ∈ T := by
    obtain ⟨w,hw,hu,hv⟩ := (f i).isometry (f j) hab (hi i h j hj) x hx
    exact mem_image.mpr ⟨w,unit_mem hw,Prod.ext hu hv⟩
  have ht : T.card ≤ 6 := card_image_le.trans units_card
  calc
    _ ≤ (T ×ˢ T ×ˢ T).card := by
      apply card_le_card_of_injOn (fun i => (f i).code)
      · intro i h
        apply mem_product.mpr
        refine ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩
        · simpa only [code,ex,V.dot,one_mul,zero_mul,add_zero] using hm i h ex (by decide)
        · simpa only [code,eb,V.dot,one_mul,zero_mul,zero_add,add_zero] using hm i h eb (by decide)
        · simpa only [code,ey,V.dot,one_mul,zero_mul,zero_add] using hm i h ey (by decide)
      · intro i _ k _ h
        simp only [code,Prod.mk.injEq] at h
        exact hf i k ((V.mk.injEq ..).mpr ⟨h.1.1,h.2.1.1,h.2.2.1⟩)
          ((V.mk.injEq ..).mpr ⟨h.1.2,h.2.1.2,h.2.2.2⟩)
    _ ≤ 6 * (6 * 6) := by
      rw [card_product,card_product]
      exact Nat.mul_le_mul ht (Nat.mul_le_mul ht ht)
    _ = 216 := rfl

lemma bound [Fintype ι] (f : ι → Pair a b) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ i j, (f i).u = (f j).u → (f i).v = (f j).v → i = j)
    (hs : ∀ d : ℤ, d ∣ a → d ∣ b → Squarefree d)
    {D : ℕ} (hd : ∀ d : ℤ, 0 < d → (d ∣ a ∨ d ∣ b) → d.natAbs.divisors.card ≤ D) :
    Fintype.card ι ≤ 1728 * D^3 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let g : ℤ := Int.gcd a b
    have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left b ha.ne'
    have hga : g ∣ a := Int.gcd_dvd_left _ _
    have hgb : g ∣ b := Int.gcd_dvd_right _ _
    obtain ⟨m,ea⟩ := hga
    obtain ⟨n,eb⟩ := hgb
    have hm : 0 < m := pos_of_mul_pos_right (ea ▸ ha) hg.le
    have hn : 0 < n := pos_of_mul_pos_right (eb ▸ hb) hg.le
    have hc : IsCoprime m n := by
      refine ⟨a.gcdA b,a.gcdB b,mul_left_cancel₀ hg.ne' ?_⟩
      have h : g = a*a.gcdA b+b*a.gcdB b := Int.gcd_eq_gcd_ab _ _
      conv_rhs at h => lhs; lhs; rw [ea]
      conv_rhs at h => rhs; lhs; rw [eb]
      linear_combination -h
    let p := f h.some
    have ht : (labels m n g).card ≤ (D*2) * (D*2) * (D*2) := by
      have dm := hd m hm (.inl ⟨g,by rw [mul_comm]; exact ea⟩)
      have dn := hd n hn (.inr ⟨g,by rw [mul_comm]; exact eb⟩)
      have dg := hd g hg (.inl ⟨m,ea⟩)
      simp only [labels,tags,card_product,card_univ,Fintype.card_bool,mul_assoc]
      gcongr
    rw [← card_univ]
    calc
      _ ≤ 216 * (labels m n g).card := by
        refine card_le_mul_card_image_of_maps_to (f := fun i => label m n g p (f i))
          (fun _ _ => label_mem hm hn hg _ _) 216 fun t _ => ?_
        apply bound_equal _ f (mul_pos ha hb).ne' hf
        intro i hi j hj
        exact label_eq hm hn hg (hs g ⟨m,ea⟩ ⟨n,eb⟩) ea eb hc p (f i) (f j)
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      _ ≤ 216 * ((D*2) * (D*2) * (D*2)) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

end Pair

def quot (a : ℤ) (d : ℕ) := a / (d:ℤ)^2

lemma split_vector {u : V} {a : ℤ} (ha : 0 < a) (hu : eu u = a) :
    ∃ d ∈ a.natAbs.divisors, 0 < d ∧ 0 < quot a d ∧ quot a d ∣ a ∧
      ∃ v x : V, u = V.scale d v ∧ v.dot x = 1 ∧ eu v = quot a d := by
  obtain ⟨d,hd,v,x,hv,hx⟩ := primitive (hu.symm ▸ ha)
  rw [hv,eu_scale] at hu
  have hn : (d:ℤ) ≠ 0 := by omega
  have hm : (d:ℤ) ∣ a := ⟨d*eu v,by rw [← hu,sq,mul_assoc]⟩
  have he : quot a d = eu v := by
    unfold quot
    rw [← hu,Int.mul_ediv_cancel_left _ (pow_ne_zero _ hn)]
  have hh : d ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hm
  refine ⟨d,Nat.mem_divisors.mpr ⟨hh,by omega⟩,hd,?_,?_,v,x,hv,hx,he.symm⟩
  · rw [he]
    exact pos_of_mul_pos_right (hu.symm ▸ ha) (sq_nonneg _)
  · rw [he,← hu]
    exact dvd_mul_left _ _

variable {ι : Type*}

lemma count_frames [Fintype ι] (u v : ι → V) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ i, eu (u i) = a) (hv : ∀ i, eu (v i) = b) (ho : ∀ i, (u i).dot (v i) = 0)
    (hf : ∀ i j, u i = u j → v i = v j → i = j)
    (hs : Squarefree (a+b))
    {D : ℕ} (hd : ∀ d : ℤ, 0 < d → d ≤ a+b → d.natAbs.divisors.card ≤ D) :
    Fintype.card ι ≤ 1728 * D^5 := by
  classical
  have work (i : ι) :
      ∃ z ∈ a.natAbs.divisors ×ˢ b.natAbs.divisors, 0 < quot a z.1 ∧ 0 < quot b z.2 ∧
        quot a z.1 ∣ a ∧ quot b z.2 ∣ b ∧
        ∃ p : Pair (quot a z.1) (quot b z.2), u i = V.scale z.1 p.u ∧ v i = V.scale z.2 p.v := by
    obtain ⟨d,dm,dp,dq,da,w,x,hw,hx,he⟩ := split_vector ha (hu i)
    obtain ⟨e,em,ep,eq,eb,t,y,ht,hy,hh⟩ := split_vector hb (hv i)
    have ort : w.dot t = 0 := by
      have h := ho i
      rw [hw,ht,scalar,V.dot_scale] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by omega))).resolve_left (by omega)
    exact ⟨(d,e),mem_product.mpr ⟨dm,em⟩,dq,eq,da,eb,⟨w,t,x,y,he,hh,ort,hx,hy⟩,hw,ht⟩
  choose z hz hza hzb hda hdb hp using work
  have hw (c : ℕ × ℕ) (i : ι) (he : z i = c) :
      ∃ p : Pair (quot a c.1) (quot b c.2), u i = V.scale c.1 p.u ∧ v i = V.scale c.2 p.v :=
    he ▸ hp i
  rw [← card_univ]
  calc
    _ ≤ 1728 * D^3 * (a.natAbs.divisors ×ˢ b.natAbs.divisors).card := by
      refine card_le_mul_card_image_of_maps_to (f := z) (fun i _ => hz i) _ fun c _ => ?_
      let S := univ.filter fun i => z i = c
      change S.card ≤ _
      obtain he|⟨j,hj⟩ := S.eq_empty_or_nonempty
      · simp [he]
      have hj' : z j = c := (mem_filter.mp hj).2
      have h₁ : 0 < quot a c.1 := by rw [← hj']; exact hza j
      have h₂ : 0 < quot b c.2 := by rw [← hj']; exact hzb j
      have h₃ : quot a c.1 ∣ a := by rw [← hj']; exact hda j
      have h₄ : quot b c.2 ∣ b := by rw [← hj']; exact hdb j
      choose p hpu hpv using (fun i : ↥S => hw c i.1 (mem_filter.mp i.2).2)
      rw [← Fintype.card_coe]
      refine Pair.bound p h₁ h₂ ?_ ?_ ?_
      · intro i k h t
        exact Subtype.ext (hf _ _ (by rw [hpu i,hpu k,h]) (by rw [hpv i,hpv k,t]))
      · intro d h t e he
        exact hs e (he.trans (dvd_add (h.trans h₃) (t.trans h₄)))
      · intro d h t
        apply hd _ h
        rcases t with t|t
        · exact (Int.le_of_dvd ha (t.trans h₃)).trans (by omega)
        · exact (Int.le_of_dvd hb (t.trans h₄)).trans (by omega)
    _ ≤ 1728 * D^3 * (D*D) := by
      rw [card_product]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hd a ha (by omega)) (hd b hb (by omega)))
    _ = _ := by ring

open Polygonal345

def lift (v : V) : V := ⟨v.x-v.b+2*v.y,v.x+v.b-2*v.y,-2*v.b-2*v.y⟩

lemma lift_inj : Function.Injective lift := by
  rintro ⟨x,b,y⟩ ⟨t,d,z⟩ he
  simp only [lift,V.mk.injEq] at *
  omega

lemma lift_dot (v w : V) : (lift v).dot (lift w) = 2 * innerQ v w := by
  simp only [lift,V.dot,innerQ]
  ring

variable {n : ℕ} {v w : V}

lemma decompose (hv : Point n v) (hw : Point n w) :
    ∃ u t : V, lift v = u.plus t ∧ lift w = u.plus (V.scale (-1) t) := by
  let s := lift v
  let r := lift w
  have ev := (parity hv.1).1
  have ew := (parity hw.1).1
  refine ⟨⟨(s.x+r.x)/2,(s.b+r.b)/2,(s.y+r.y)/2⟩,⟨(s.x-r.x)/2,(s.b-r.b)/2,(s.y-r.y)/2⟩,?_⟩
  simp only [s,r,lift,V.plus,V.scale,V.mk.injEq]
  omega

lemma lengths (hv : Point n v) (hw : Point n w)
    {u t : V} (he : lift v = u.plus t) (hf : lift w = u.plus (V.scale (-1) t)) :
    eu u = 6*(n:ℤ)+1+innerQ v w ∧ eu t = 6*(n:ℤ)+1-innerQ v w ∧ u.dot t = 0 := by
  have ht (z : V) (h : Point n z) : (lift z).dot (lift z) = 2 * (6*(n:ℤ)+1) := by
    rw [lift_dot,← h.1]
    simp only [innerQ,Q,sq,mul_assoc]
  have h₁ := ht v hv
  have h₂ := ht w hw
  have h₃ := lift_dot v w
  rw [he] at h₁
  rw [hf] at h₂
  rw [he,hf] at h₃
  simp only [V.dot,V.plus,V.scale,eu] at h₁ h₂ h₃ ⊢
  constructor
  · linarith only [h₁,h₂,h₃]
  constructor
  · linarith only [h₁,h₂,h₃]
  · linarith only [h₁,h₂]

lemma inner_small (hv : Point n v) (hw : Point n w) (hne : v ≠ w) :
    0 < 6*(n:ℤ)+1+innerQ v w ∧ 0 < 6*(n:ℤ)+1-innerQ v w := by
  obtain ⟨u,t,he,hf⟩ := decompose hv hw
  have hu := (lengths hv hw he hf).1
  have hu' : 0 ≤ eu u := by rw [eu_eq]; positivity
  have hmod := inner_mod hv hw
  have he' : ¬6*(n:ℤ)+1 ≤ innerQ v w := fun h => hne (inner_eq hv hw h)
  omega

lemma squarefree_twice (h : Squarefree (6*n+1)) : Squarefree (2 * (6*(n:ℤ)+1)) := by
  have hsf : Squarefree (2*(6*n+1)) :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)),
      Nat.squarefree_two,h⟩
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    Int.squarefree_natCast.mpr hsf

theorem count_inner (s : Finset (ι × ι)) (f : ι → V) (hf : Function.Injective f)
    (hp : ∀ i, Point n (f i)) (hs : Squarefree (6*n+1)) (c : ℤ)
    (hc : ∀ z ∈ s, z.1 ≠ z.2 ∧ innerQ (f z.1) (f z.2) = c)
    {D : ℕ} (hd : ∀ d : ℤ, 0 < d → d ≤ 2 * (6*(n:ℤ)+1) → d.natAbs.divisors.card ≤ D) :
    s.card ≤ 1728 * D^5 := by
  classical
  obtain he|⟨j,hj⟩ := s.eq_empty_or_nonempty
  · simp [he]
  have h := inner_small (hp _) (hp _) (hf.ne (hc j hj).1)
  rw [(hc j hj).2] at h
  choose u t hu ht using (fun i : ↥s => decompose (hp i.val.1) (hp i.val.2))
  have hl (i : ↥s) := lengths (hp _) (hp _) (hu i) (ht i)
  have he : 6*(n:ℤ)+1+c+(6*(n:ℤ)+1-c) = 2 * (6*(n:ℤ)+1) := by ring
  rw [← Fintype.card_coe]
  refine count_frames u t _ _ h.1 h.2 ?_ ?_ (fun i => (hl i).2.2) ?_ ?_ ?_
  · intro i
    rw [(hl i).1,(hc _ i.2).2]
  · intro i
    rw [(hl i).2.1,(hc _ i.2).2]
  · intro i k hu' ht'
    exact Subtype.ext (Prod.ext (hf (lift_inj (by rw [hu i,hu k,hu',ht'])))
      (hf (lift_inj (by rw [ht i,ht k,hu',ht']))))
  · rw [he]; exact squarefree_twice hs
  · rw [he]; exact hd

end Polygonal456.Frame
end

section
/-! At the first disagreement in the backward itinerary, the lifted pair
has a nonzero difference modulo three. In the coordinates below, its
three components modulo three agree up to fixed signs. The parity of the
midpoint and its affine congruence then fix the signed permutation. -/

namespace Polygonal456.Frame
open Polygonal345 Plane

structure Positioned (u t : V) : Prop where
  first : u.x % 2 = 1
  second : u.b % 2 = 1
  third : u.y % 2 = 0
  line₁ : (u.x + u.y) % 3 = 1
  line₂ : (u.b - u.y) % 3 = 1
  ray₁ : (t.x + t.y) % 3 = 0
  ray₂ : (t.b - t.y) % 3 = 0
  unit : t.y % 3 ≠ 0

variable {u t v w : V}

lemma positioned_unique (h : Positioned u t) (k : Positioned v w)
    (hb : decide (t.y % 3 = 1) = decide (w.y % 3 = 1))
    (hr : ∀ x : V, eu x = 1 → ∃ y ∈ units, y.dot v = x.dot u ∧ y.dot w = x.dot t) :
    u = v ∧ t = w := by
  classical
  obtain ⟨u₁,u₂,u₃,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨v₁,v₂,v₃,k₁,k₂,k₃,k₄,k₅⟩ := k
  rw [decide_eq_decide] at hb
  have hy : u.y = v.y ∧ t.y = w.y := by
    obtain ⟨a,ha,hu,ht⟩ := hr Pair.ey (by decide)
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Pair.ey,V.dot] at hu ht <;> omega
  have hx : u.x = v.x ∧ t.x = w.x := by
    obtain ⟨a,ha,hu,ht⟩ := hr Pair.ex (by decide)
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Pair.ex,V.dot] at hu ht <;> omega
  have hc : u.b = v.b ∧ t.b = w.b := by
    obtain ⟨a,ha,hu,ht⟩ := hr Pair.eb (by decide)
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Pair.eb,V.dot] at hu ht <;> omega
  cases u; cases v; cases t; cases w
  exact ⟨(V.mk.injEq ..).mpr ⟨hx.1,hc.1,hy.1⟩,(V.mk.injEq ..).mpr ⟨hx.2,hc.2,hy.2⟩⟩

lemma positioned_mod (h : Positioned u t) (x : V) :
    (3:ℤ) ∣ (cross u t).dot x + t.dot x := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄,_⟩ := h
  have hl : u.x ≡ 1-u.y [ZMOD 3] := by unfold Int.ModEq; omega
  have hr : u.b ≡ 1+u.y [ZMOD 3] := by unfold Int.ModEq; omega
  have hm : t.x ≡ -t.y [ZMOD 3] := by unfold Int.ModEq; omega
  have hn : t.b ≡ t.y [ZMOD 3] := by unfold Int.ModEq; omega
  have he : (cross u t).dot x ≡ -(t.dot x) [ZMOD 3] := by
    unfold V.dot cross
    dsimp only
    have a : u.b*t.y - u.y*t.b ≡ -t.x [ZMOD 3] := by
      refine ((hr.mul_right _).sub (hn.mul_left _)).trans ?_
      ring_nf
      unfold Int.ModEq; omega
    have b : u.y*t.x - u.x*t.y ≡ -t.b [ZMOD 3] := by
      refine ((hm.mul_left _).sub (hl.mul_right _)).trans ?_
      ring_nf
      unfold Int.ModEq; omega
    have c : u.x*t.b - u.b*t.x ≡ -t.y [ZMOD 3] := by
      refine ((hl.mul hn).sub (hr.mul hm)).trans ?_
      exact Int.modEq_iff_dvd.mpr ⟨-t.y,by ring⟩
    refine (((a.mul_right _).add (b.mul_right _)).add (c.mul_right _)).trans ?_
    ring_nf
    exact Int.ModEq.refl _
  simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp he.symm

end Polygonal456.Frame
end

section
/-! Encoding the local choices of roots and the contents by a single
divisor for each vector. The part of a modulus on which a root changes
sign is a unitary divisor. Hence the content can be recovered as the
gcd of the encoded divisor and its complement. -/

namespace Polygonal456.Frame

structure Split (d u : ℤ) : Prop where
  pos : 0 < u
  odd : ¬(2:ℤ) ∣ u
  part : ∃ v : ℤ, d = u*v ∧ IsCoprime u v

variable {d u v k a b c r x y : ℤ}

lemma Split.dvd (h : Split d u) : u ∣ d := by
  obtain ⟨w,hw,_⟩ := h.part
  exact ⟨w,hw⟩

lemma Split.mul (h : Split d u) (g : Split k v) (hd : IsCoprime d k) :
    Split (d*k) (u*v) := by
  obtain ⟨p,hp,hc⟩ := h.part
  obtain ⟨q,hq,he⟩ := g.part
  rw [hp,hq] at hd ⊢
  refine ⟨mul_pos h.pos g.pos,?_,⟨p*q,by ring,?_⟩⟩
  · have := h.odd
    have := g.odd
    rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod]
    rw [show u % 2 = 1 by omega,show v % 2 = 1 by omega]
    decide
  · exact (hc.mul_right hd.of_mul_left_left.of_mul_right_right).mul_left
      (hd.of_mul_left_right.of_mul_right_left.symm.mul_right he)

lemma product_unique {u' v' : ℤ} (hm : IsCoprime d k)
    (hu : Split d u) (hv : Split k v) (hu' : Split d u') (hv' : Split k v')
    (he : u*v = u'*v') : u = u' ∧ v = v' := by
  have aux {a b p q : ℤ} (h₁ : Split d a) (h₂ : Split k q) (he' : a*b = p*q) : a ∣ p :=
    ((hm.of_isCoprime_of_dvd_left h₁.dvd).of_isCoprime_of_dvd_right h₂.dvd).dvd_of_dvd_mul_right
      ⟨b,he'.symm⟩
  have hh := Int.dvd_antisymm hu.pos.le hu'.pos.le (aux hu hv' he) (aux hu' hv he.symm)
  exact ⟨hh,mul_left_cancel₀ hu.pos.ne' (he.trans (by rw [hh]))⟩

structure Choice (d r x u : ℤ) : Prop extends Split d u where
  plus : u ∣ x+r
  minus : ∃ v, d = u*v ∧ v ∣ x-r
  three : ((3:ℤ) ∣ d → (3:ℤ) ∣ x-r) → ¬(3:ℤ) ∣ u

lemma Choice.equal (h : Choice d r x u) (g : Choice d r y u) : x ≡ y [ZMOD d] := by
  obtain ⟨p,hp,hc⟩ := h.part
  obtain ⟨q,hq,hx⟩ := h.minus
  obtain ⟨z,hz,hy⟩ := g.minus
  have eq : q = p := mul_left_cancel₀ h.pos.ne' (hq.symm.trans hp)
  have ez : z = p := mul_left_cancel₀ h.pos.ne' (hz.symm.trans hp)
  rw [eq] at hx
  rw [ez] at hy
  apply Int.modEq_iff_dvd.mpr
  rw [hp]
  apply hc.mul_dvd
  · simpa only [add_sub_add_right_eq_sub] using dvd_sub g.plus h.plus
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub hy hx

lemma choice_exists (hd : 0 < d) (h4 : ¬(4:ℤ) ∣ d) (ha : IsCoprime d a) (hb : IsCoprime d b)
    (hr : d ∣ a*r^2+b) (hx : d ∣ a*x^2+b) : ∃ u, Choice d r x u := by
  have hc : IsCoprime d r := by
    obtain ⟨i,j,hj⟩ := hb
    obtain ⟨w,hw⟩ := hr
    exact ⟨i+j*w,-j*a*r,by linear_combination hj - j*hw⟩
  have hm : d ∣ x^2-r^2 := ha.dvd_of_dvd_mul_left
    (by rw [mul_sub,← add_sub_add_right_eq_sub _ _ b]; exact dvd_sub hx hr)
  let e := (x-r).gcd d
  have he : 0 < (e:ℤ) := by
    have hh : e ≠ 0 := by
      intro h
      have hl : (e:ℤ) ∣ d := Int.gcd_dvd_right _ _
      rw [h,Nat.cast_zero,zero_dvd_iff] at hl
      omega
    omega
  have hl : (e:ℤ) ∣ d := Int.gcd_dvd_right _ _
  obtain ⟨s,hs⟩ := hl
  have hsp : 0 < s := pos_of_mul_pos_right (hs ▸ hd) he.le
  have hp : s ∣ x+r := by
    have hh : d ∣ (e:ℤ)*(x+r) := plus_dvd hm
    rw [hs] at hh
    exact (mul_dvd_mul_iff_left he.ne').mp hh
  have ht : (e:ℤ) ∣ x-r := Int.gcd_dvd_left _ _
  have ho : ¬(2:ℤ) ∣ s := by
    intro h
    have h₂ : (2:ℤ) ∣ x+r := h.trans hp
    have h₃ : (2:ℤ) ∣ d := h.trans (dvd_of_mul_left_dvd (show (e:ℤ)*s ∣ d from ⟨1,by simpa using hs⟩))
    have hh : (2:ℕ) ∣ e := Int.dvd_gcd (by norm_num; omega) (by norm_num; exact h₃)
    exact h4 (hs.symm ▸ mul_dvd_mul (show (2:ℤ) ∣ e by omega) h)
  have hc' : IsCoprime s e := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    let f := s.gcd (e:ℤ)
    have hf : (f:ℤ) ∣ s := Int.gcd_dvd_left _ _
    have hf' : (f:ℤ) ∣ e := Int.gcd_dvd_right _ _
    have hd' : (f:ℤ) ∣ d := hf.trans ⟨e,by rw [mul_comm]; exact hs⟩
    have hh : (f:ℤ) ∣ 2 := (hc.of_isCoprime_of_dvd_left hd').dvd_of_dvd_mul_right (by
      simpa only [show x+r-(x-r) = 2*r by ring] using dvd_sub (hf.trans hp) (hf'.trans ht))
    have hh' := Int.le_of_dvd (by decide : (0:ℤ) < 2) hh
    change f = 1
    rcases show f=0 ∨ f=1 ∨ f=2 by omega with h|h|h
    · rw [h,Nat.cast_zero,zero_dvd_iff] at hh
      contradiction
    · exact h
    · rw [h] at hf
      exact (ho hf).elim
  refine ⟨s,⟨⟨hsp,ho,e,by rw [mul_comm]; exact hs,hc'⟩,hp,
    ⟨e,by rw [mul_comm]; exact hs,ht⟩,?_⟩⟩
  intro h h₃
  have hh : (3:ℤ) ∣ d := h₃.trans ⟨e,by rw [mul_comm]; exact hs⟩
  have hz : (3:ℕ) ∣ e := Int.dvd_gcd (h hh) hh
  have hh' := hc'.of_isCoprime_of_dvd_left h₃
  exact (by decide : ¬IsUnit (3:ℤ)) (hh'.isUnit_of_dvd (by omega))

end Polygonal456.Frame
end

section
namespace Polygonal456.Frame
open Polygonal345 Plane

variable {a b c d k m n u v : ℤ}

lemma Split.trans (h : Split a u) (ha : a ∣ b) (hc : IsCoprime u (b / a)) (he : 0 < a) :
    Split b u := by
  obtain ⟨x,hx,hh⟩ := h.part
  obtain ⟨l,hl⟩ := ha
  rw [hl,Int.mul_ediv_cancel_left _ he.ne'] at hc
  exact ⟨h.pos,h.odd,x*l,by rw [hl,hx,mul_assoc],hh.mul_right hc⟩

lemma cross_scale (c d : ℤ) (u t : V) :
    cross (V.scale c u) (V.scale d t) = V.scale (c*d) (cross u t) := by
  simp only [cross,V.scale,V.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

namespace Pair

lemma s_congruent (p q : Pair a b) (hc : ¬(3:ℤ) ∣ c) (hd : ¬(3:ℤ) ∣ d)
    (hp : Positioned (V.scale c p.u) (V.scale d p.v))
    (hq : Positioned (V.scale c q.u) (V.scale d q.v)) : (3:ℤ) ∣ p.s - q.s := by
  have aux (t : Pair a b) (ht : Positioned (V.scale c t.u) (V.scale d t.v)) :
      (3:ℤ) ∣ c * t.s + 1 := by
    have hh := positioned_mod ht t.Y
    rw [cross_scale,scalar,scalar,t.hy,mul_one] at hh
    apply (primeToThree (by omega : d % 3 ≠ 0)).dvd_of_dvd_mul_left
    unfold s C
    rwa [show d * (c * (cross t.u t.v).dot t.Y + 1) = c*d * (cross t.u t.v).dot t.Y + d by ring]
  apply (primeToThree (by omega : c % 3 ≠ 0)).dvd_of_dvd_mul_left
  simpa only [add_sub_add_right_eq_sub,mul_sub] using dvd_sub (aux p hp) (aux q hq)

variable {ι : Type*}

theorem encode (f : ι → Pair a b) (ha : 0 < a) (hb : 0 < b)
    (h₄ : ¬(4:ℤ) ∣ a) (k₄ : ¬(4:ℤ) ∣ b)
    (hc : ¬(3:ℤ) ∣ c) (hd : ¬(3:ℤ) ∣ d)
    (hp : ∀ i, Positioned (V.scale c (f i).u) (V.scale d (f i).v))
    (hs : ∀ z : ℤ, z ∣ a → z ∣ b → Squarefree z) :
    ∃ φ ψ : ι → ℤ, (∀ i, Split a (φ i) ∧ Split b (ψ i) ∧ (¬(3:ℤ) ∣ ψ i) ∧ IsCoprime (ψ i) a) ∧
    ∀ i j, φ i = φ j → ψ i = ψ j →
      decide ((V.scale d (f i).v).y % 3 = 1) = decide ((V.scale d (f j).v).y % 3 = 1) →
      V.scale c (f i).u = V.scale c (f j).u ∧ V.scale d (f i).v = V.scale d (f j).v := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun _ => 0,fun _ => 0,fun i => (h.false i).elim,fun i => (h.false i).elim⟩
  | inr h =>
    let g : ℤ := Int.gcd a b
    have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left b ha.ne'
    have hga : g ∣ a := Int.gcd_dvd_left _ _
    have hgb : g ∣ b := Int.gcd_dvd_right _ _
    obtain ⟨m,ea⟩ := hga
    obtain ⟨n,eb⟩ := hgb
    have hm : 0 < m := pos_of_mul_pos_right (ea ▸ ha) hg.le
    have hn : 0 < n := pos_of_mul_pos_right (eb ▸ hb) hg.le
    have hmn : IsCoprime m n := by
      refine ⟨a.gcdA b,a.gcdB b,mul_left_cancel₀ hg.ne' ?_⟩
      have h : g = a*a.gcdA b+b*a.gcdB b := Int.gcd_eq_gcd_ab _ _
      conv_rhs at h => lhs; lhs; rw [ea]
      conv_rhs at h => rhs; lhs; rw [eb]
      linear_combination -h
    have hsg := hs _ ⟨m,ea⟩ ⟨n,eb⟩
    let p := f h.some
    have hmg := p.coprime_part hsg hg.ne' ea eb hmn
    have hng := p.rev.coprime_part hsg hg.ne' eb ea hmn.symm
    have hmb : IsCoprime m b := by rw [eb]; exact hmg.mul_right hmn
    have hna : IsCoprime n a := by rw [ea]; exact hng.mul_right hmn.symm
    have dma : m ∣ a := ⟨g,by rw [mul_comm]; exact ea⟩
    have dnb : n ∣ b := ⟨g,by rw [mul_comm]; exact eb⟩
    have mr (v : Pair a b) : m ∣ 1*v.r^2+b := by rw [one_mul]; exact dma.trans v.root_r
    have nr (v : Pair a b) : n ∣ 1*v.s^2+a := by rw [one_mul]; exact dnb.trans v.root_s
    have gr (v : Pair a b) := v.root_h hsg hg.ne' ea eb
    choose α hα using fun i => choice_exists hm (fun h => h₄ (h.trans dma))
      isCoprime_one_right hmb (mr p) (mr (f i))
    choose β hβ using fun i => choice_exists hn (fun h => k₄ (h.trans dnb))
      isCoprime_one_right hna (nr p) (nr (f i))
    choose γ hγ using fun i => choice_exists hg (fun h => h₄ (h.trans ⟨m,ea⟩))
      hmg.symm hng.symm (gr p) (gr (f i))
    refine ⟨fun i => γ i * α i,β,?_,?_⟩
    · intro i
      refine ⟨ea.symm ▸ (hγ i).toSplit.mul (hα i).toSplit hmg.symm,?_,
        (hβ i).three (fun _ => s_congruent _ _ hc hd (hp i) (hp h.some)),
        hna.of_isCoprime_of_dvd_left (hβ i).dvd⟩
      apply (hβ i).toSplit.trans dnb _ hn
      rw [eb,Int.mul_ediv_cancel _ hn.ne']
      exact hng.of_isCoprime_of_dvd_left (hβ i).dvd
    · intro i j h₁ h₂ h₃
      have hh := product_unique hmg.symm (hγ i).toSplit (hα i).toSplit
        (hγ j).toSplit (hα j).toSplit h₁
      have hr : (f i).r ≡ (f j).r [ZMOD m] :=
        (hα i).equal (by rw [hh.2]; exact hα j)
      have ht : (f i).s ≡ (f j).s [ZMOD n] :=
        (hβ i).equal (by rw [h₂]; exact hβ j)
      have hv : (f i).h ≡ (f j).h [ZMOD g] :=
        (hγ i).equal (by rw [hh.1]; exact hγ j)
      apply positioned_unique (hp i) (hp j) h₃
      intro x hx
      obtain ⟨y,hy,h₁,h₂⟩ := (f i).isometry (f j) (mul_pos ha hb).ne'
        (fun u v => (f i).integral (f j) u v hsg hg.ne' ea eb hmn hr ht hv) x hx
      exact ⟨y,unit_mem hy,by rw [V.dot_scale,h₁,V.dot_scale],by rw [V.dot_scale,h₂,V.dot_scale]⟩

end Pair
end Polygonal456.Frame
end

section
namespace Polygonal456.Frame
open Polygonal345 Plane Finset

variable {ι : Type*} {a b A B u v t : ℤ} {c d : ℕ}

def readContent (A : ℤ) (z : ℤ) : ℕ := z.gcd (A/z)

lemma read_back (hc : 0 < c) (he : A = (c:ℤ)^2 * a) (hu : Split a u) :
    readContent A (c*u) = c := by
  obtain ⟨w,hw,hc'⟩ := hu.part
  have ht : 0 < (c:ℤ) * u := mul_pos (by omega) hu.pos
  have hh : A = c*u*(c*w) := by rw [he,hw]; ring
  rw [readContent,hh,Int.mul_ediv_cancel_left _ ht.ne',Int.gcd_mul_left,
    Int.isCoprime_iff_gcd_eq_one.mp hc',mul_one,Int.natAbs_natCast]

lemma joint_dvd (he : A = (c:ℤ)^2 * a) (hu : Split a u) : (c:ℤ)*u ∣ A := by
  obtain ⟨w,hw⟩ := hu.dvd
  exact ⟨c*w,by rw [he,hw]; ring⟩

lemma unbind (hc : 0 < c) (hd : 0 < d) (he : A = (c:ℤ)^2 * a)
    (hf : A = (d:ℤ)^2 * b) (hu : Split a u) (hv : Split b v)
    (h : (c:ℤ)*u = d*v) : c = d ∧ u = v := by
  have hh := read_back hc he hu
  rw [h,read_back hd hf hv] at hh
  subst d
  exact ⟨rfl,mul_left_cancel₀ (by omega : (c:ℤ) ≠ 0) h⟩

lemma odd_code (he : A = (c:ℤ)^2 * a) (ha : ¬(4:ℤ) ∣ A) (hu : Split a u) :
    ¬(2:ℤ) ∣ (c:ℤ)*u := by
  intro h
  have hc := (Int.prime_two.dvd_or_dvd h).resolve_right hu.odd
  rw [he,sq] at ha
  exact ha (dvd_mul_of_dvd_left (mul_dvd_mul hc hc) a)

def Packet (A B F G : ℤ) : Prop :=
  ∃ a b c d u v : ℤ, Nonempty (Pair a b) ∧ A=c^2*a ∧ B=d^2*b ∧
    F=c*u ∧ G=d*v ∧ u ∣ a ∧ v ∣ b ∧ IsCoprime v a

lemma bind (U T : ι → V) (ha : 0 < A) (hb : 0 < B)
    (h₄ : ¬(4:ℤ) ∣ A) (k₄ : ¬(4:ℤ) ∣ B)
    (hu : ∀ i, eu (U i) = A) (ht : ∀ i, eu (T i) = B)
    (ho : ∀ i, (U i).dot (T i) = 0) (hp : ∀ i, Positioned (U i) (T i))
    (hs : ∀ z : ℤ, z ∣ A → z ∣ B → Squarefree z) :
    ∃ F G : ι → ℤ, (∀ i, 0 < F i ∧ 0 < G i ∧ F i ∣ A ∧ G i ∣ B ∧
      ¬(2:ℤ) ∣ F i ∧ ¬(2:ℤ) ∣ G i ∧ (¬(3:ℤ) ∣ G i) ∧ Packet A B (F i) (G i)) ∧
      ∀ i j, F i = F j → G i = G j →
        decide ((T i).y % 3 = 1) = decide ((T j).y % 3 = 1) → U i = U j ∧ T i = T j := by
  classical
  have work (i : ι) :
      ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ 0 < quot A c ∧ 0 < quot B d ∧
        A = (c:ℤ)^2 * quot A c ∧ B = (d:ℤ)^2 * quot B d ∧
        ¬(3:ℤ) ∣ c ∧ ¬(3:ℤ) ∣ d ∧
        ∃ p : Pair (quot A c) (quot B d), U i = V.scale c p.u ∧ T i = V.scale d p.v := by
    obtain ⟨c,_,hc,hq,_,w,x,hw,hx,he⟩ := split_vector ha (hu i)
    obtain ⟨d,_,hd,hr,_,v,y,hv,hy,hh⟩ := split_vector hb (ht i)
    have hor : w.dot v = 0 := by
      have e := ho i
      rw [hw,hv,scalar,V.dot_scale] at e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by omega))).resolve_left (by omega)
    refine ⟨c,d,hc,hd,hq,hr,?_,?_,?_,?_,⟨w,v,x,y,he,hh,hor,hx,hy⟩,hw,hv⟩
    · exact (hu i).symm.trans (by rw [hw,eu_scale,he])
    · exact (ht i).symm.trans (by rw [hv,eu_scale,hh])
    · intro h
      have hl := (hp i).line₁
      rw [hw] at hl
      simp only [V.scale,← mul_add] at hl
      have := dvd_mul_of_dvd_left h (w.x+w.y)
      omega
    · intro h
      have hl := (hp i).unit
      rw [hv] at hl
      exact hl (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left h v.y))
  choose c d hc hd hq hr he hh h3 k3 hp' using work
  let S (z t : ℕ) := {i : ι // c i = z ∧ d i = t}
  have forContent (z t : ℕ) :
      ∃ φ ψ : ι → ℤ, (∀ i, c i = z → d i = t →
        Split (quot A z) (φ i) ∧ Split (quot B t) (ψ i) ∧ (¬(3:ℤ) ∣ ψ i) ∧ IsCoprime (ψ i) (quot A z)) ∧
      ∀ i j, c i = z → d i = t → c j = z → d j = t → φ i = φ j → ψ i = ψ j →
        decide ((T i).y % 3 = 1) = decide ((T j).y % 3 = 1) → U i = U j ∧ T i = T j := by
    cases isEmpty_or_nonempty (S z t) with
    | inl h =>
      exact ⟨fun _ => 0,fun _ => 0,fun i ih ik => (h.false ⟨i,ih,ik⟩).elim,
        fun i _ ih ik => (h.false ⟨i,ih,ik⟩).elim⟩
    | inr h =>
      obtain ⟨j,rfl,rfl⟩ := h.some
      have h₁ : quot A (c j) ∣ A := ⟨_,by rw [mul_comm]; exact he j⟩
      have h₂ : quot B (d j) ∣ B := ⟨_,by rw [mul_comm]; exact hh j⟩
      have w (i : S (c j) (d j)) :
          ∃ p : Pair (quot A (c j)) (quot B (d j)),
            U i.val = V.scale (c j) p.u ∧ T i.val = V.scale (d j) p.v := by
        obtain ⟨i,hi,hj⟩ := i
        dsimp only
        rw [← hi,← hj]
        exact hp' i
      choose f hf hg using w
      obtain ⟨p,q,pq,hpq⟩ := Pair.encode f (hq j) (hr j) (fun l => h₄ (l.trans h₁))
        (fun l => k₄ (l.trans h₂)) (h3 j) (k3 j)
        (fun i => by rw [← hf i,← hg i]; exact hp _) (fun z l u => hs z (l.trans h₁) (u.trans h₂))
      let ext (i : ι) : S (c j) (d j) :=
        if h : c i = c j ∧ d i = d j then ⟨i,h⟩ else ⟨j,rfl,rfl⟩
      refine ⟨p ∘ ext,q ∘ ext,fun i _ _ => pq (ext i),?_⟩
      intro i k hki hdi hkk hdk hα hβ hγ
      have e₁ : (ext i).val = i := by simp [ext,hki,hdi]
      have e₂ : (ext k).val = k := by simp [ext,hkk,hdk]
      have hη := hpq (ext i) (ext k) hα hβ
      rw [← hf,← hf,← hg,← hg,e₁,e₂] at hη
      exact hη hγ
  choose φ ψ spec inj using forContent
  have hkey (i : ι) := spec (c i) (d i) i rfl rfl
  refine ⟨fun i => (c i:ℤ)*φ (c i) (d i) i,fun i => (d i:ℤ)*ψ (c i) (d i) i,?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃,h₅⟩ := hkey i
    obtain ⟨p,_⟩ := hp' i
    exact ⟨mul_pos (by exact_mod_cast hc i) h₁.pos,mul_pos (by exact_mod_cast hd i) h₂.pos,
      joint_dvd (he i) h₁,joint_dvd (hh i) h₂,odd_code (he i) h₄ h₁,odd_code (hh i) k₄ h₂,
      fun h => h₃ ((Int.prime_three.dvd_or_dvd h).resolve_left (k3 i)),
      ⟨_,_,(c i:ℤ),(d i:ℤ),_,_,⟨p⟩,he i,hh i,rfl,rfl,h₁.dvd,h₂.dvd,h₅⟩⟩
  · intro i j hi hj
    obtain ⟨h₁,h₂⟩ := unbind (hc i) (hc j) (he i) (he j) (hkey i).1 (hkey j).1 hi
    obtain ⟨h₃,h₄⟩ := unbind (hd i) (hd j) (hh i) (hh j) (hkey i).2.1 (hkey j).2.1 hj
    rw [h₁,h₃] at h₂ h₄
    exact inj _ _ i j h₁ h₃ rfl rfl h₂ h₄

end Polygonal456.Frame
end

section
/-! Prime exponents in the two divisor indices. At a prime dividing both
norms, at most one of the two exponents can vary. At an inert prime
neither can vary. -/

namespace Polygonal456.Frame

def level (p : ℕ) (x : ℤ) := x.natAbs.factorization p

variable {A B F G x y a b c d u v : ℤ} {p N : ℕ}

lemma level_mul (p : ℕ) (h : x*y ≠ 0) :
    level p (x*y) = level p x + level p y := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  simp only [level, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx)
    (Int.natAbs_ne_zero.mpr hy), Finsupp.add_apply]

lemma level_sq (p : ℕ) (he : A = c^2*a) (ha : A ≠ 0) :
    level p A = 2*level p c + level p a := by
  rw [he,level_mul p (he ▸ ha)]
  simp [level,Int.natAbs_pow,Nat.factorization_pow]

lemma level_zero (h : ¬(p:ℤ) ∣ x) : level p x = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr h)

lemma power_level (hp : p.Prime) (hx : x ≠ 0) (k : ℕ) :
    (p:ℤ)^k ∣ x ↔ k ≤ level p x := by
  rw [← Nat.cast_pow,Int.natCast_dvd,hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]
  rfl

lemma level_pos (hp : p.Prime) (hx : x ≠ 0) :
    (p:ℤ) ∣ x ↔ 1 ≤ level p x := by simpa using power_level hp hx 1

lemma level_le (p : ℕ) (ha : A ≠ 0) (h : F ∣ A) : level p F ≤ level p A := by
  obtain ⟨z,hz⟩ := h
  rw [hz,level_mul p (hz ▸ ha)]
  omega

lemma level_pair (p : ℕ) (ha : A ≠ 0) (he : A = c^2*a) (hf : F = c*u) (hu : u ∣ a) :
    level p A = 2*level p c + level p a ∧
    level p c ≤ level p F ∧ level p F ≤ level p c + level p a := by
  have hca := mul_ne_zero_iff.mp (show c^2*a ≠ 0 from he ▸ ha)
  have hc : c ≠ 0 := fun t => hca.1 (by rw [t];decide)
  have hu' : u ≠ 0 := ne_zero_of_dvd_ne_zero hca.2 hu
  have := level_le p hca.2 hu
  rw [hf,level_mul p (mul_ne_zero hc hu')]
  exact ⟨level_sq p he ha,by omega,by omega⟩

def picked (N p : ℕ) := ∃ r : ℤ, (p:ℤ) ∣ r^2 + 2*N

lemma rooted (he : A + y^2 * B = 2*N) (hf : B=d^2*b)
    (hg : (p:ℤ) ∣ A) (hr : (p:ℤ) ∣ x^2+b) : picked N p := by
  refine ⟨y*d*x,?_⟩
  rw [← he,hf,show (y*d*x)^2+(A+y^2*(d^2*b))=A+(y*d)^2*(x^2+b) by ring]
  exact dvd_add hg (dvd_mul_of_dvd_right hr _)

lemma rooted' (he : A + y^2 * B = 2*N) (hf : A=c^2*a)
    (hg : (p:ℤ) ∣ B) (hr : (p:ℤ) ∣ x^2+a) : picked N p := by
  refine ⟨c*x,?_⟩
  rw [← he,hf,show (c*x)^2+(c^2*a+y^2*B) = c^2*(x^2+a) + y^2*B by ring]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hg _)

lemma no_root (hA : A ≠ 0) (hB : B ≠ 0) (he : A + y^2 * B = 2*N)
    (hf : Packet A B F G) (hn : ¬ picked N p) :
    2 * level p F = level p A ∧ 2 * level p G = level p B := by
  obtain ⟨a,b,c,d,u,v,⟨q⟩,ha,hb,hf,hg,hu,hv,_⟩ := hf
  have h₁ : ¬(p:ℤ) ∣ a := fun h =>
    hn (rooted he hb (by rw [ha]; exact dvd_mul_of_dvd_right h _) (h.trans q.root_r))
  have h₂ : ¬(p:ℤ) ∣ b := fun h =>
    hn (rooted' he ha (by rw [hb]; exact dvd_mul_of_dvd_right h _) (h.trans q.root_s))
  have := level_pair p hA ha hf hu
  have := level_pair p hB hb hg hv
  have := level_zero h₁
  have := level_zero h₂
  omega

lemma drop_sq (hp : p.Prime) (ha : (p:ℤ) ∣ b) (hb : ¬(p:ℤ)^2 ∣ b)
    (hr : a ∣ x^2+b) : ¬(p:ℤ)^2 ∣ a := by
  intro h
  have he := h.trans hr
  have ht := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans he
  have hx := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ((dvd_add_left ha).mp ht)
  exact hb ((dvd_add_right (pow_dvd_pow_of_dvd hx 2)).mp he)


def Narrow (A B F G : ℕ) : Prop :=
  (2*F=A ∧ B=1 ∧ G≤1) ∨ (2*G=B ∧ A=1 ∧ F≤1) ∨
    ((2*F+1=A ∨ 2*F=A+1) ∧ 2*G+1=B)

lemma Narrow.unique {a b f g r s : ℕ} (h : Narrow a b f g) (h' : Narrow a b r s)
    (he : (f+g) % 2=(r+s) % 2) : f=r ∧ g=s := by unfold Narrow at *; omega

lemma nonzero_level {p : ℕ} (_hp : p.Prime) (h : 1 ≤ level p a) : (p:ℤ) ∣ a := by
  by_contra ht
  have := level_zero ht
  omega

lemma exact_one (hp : p.Prime) (ha : a ≠ 0) (h : level p a = 1) :
    (p:ℤ) ∣ a ∧ ¬(p:ℤ)^2 ∣ a :=
  ⟨nonzero_level hp h.ge,by rw [power_level hp ha,h];decide⟩

lemma ram_level (hp : p.Prime) (hA : A ≠ 0) (hB : B ≠ 0)
    (h1 : 1 ≤ level p A) (h2 : 1 ≤ level p B) (h3 : level p A = 1 ∨ level p B = 1)
    (ht : Packet A B F G) : Narrow (level p A) (level p B) (level p F) (level p G) := by
  obtain ⟨a,b,c,d,u,v,⟨q⟩,ha,hb,hf,hg,hu,hv,hm⟩ := ht
  have ha0 := (mul_ne_zero_iff.mp (show c^2*a ≠ 0 from ha ▸ hA)).2
  have hb0 := (mul_ne_zero_iff.mp (show d^2*b ≠ 0 from hb ▸ hB)).2
  have hfa := level_pair p hA ha hf hu
  have hgb := level_pair p hB hb hg hv
  have h4 : level p a ≤ 1 ∧ level p b ≤ 1 := by
    rcases h3 with h|h
    · obtain ⟨ha',ha''⟩ := exact_one hp ha0 (by omega)
      have ht := drop_sq hp ha' ha'' q.root_s
      rw [power_level hp hb0] at ht
      omega
    · obtain ⟨hb',hb''⟩ := exact_one hp hb0 (by omega)
      have ht := drop_sq hp hb' hb'' q.root_r
      rw [power_level hp ha0] at ht
      omega
  by_cases hx : level p a = 0
  · exact Or.inl (by omega)
  by_cases hy : level p b = 0
  · exact Or.inr (Or.inl (by omega))
  have hpa := nonzero_level hp (show 1 ≤ level p a by omega)
  have hvp : ¬ (p:ℤ) ∣ v := fun h =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit ((hm.of_isCoprime_of_dvd_left h).isUnit_of_dvd hpa)
  have hg0 : G ≠ 0 := by
    rw [hg]
    apply mul_ne_zero _ (ne_zero_of_dvd_ne_zero hb0 hv)
    intro hd
    rw [hd] at hb
    simp [hb] at hB
  rw [hg, level_mul p (hg ▸ hg0),level_zero hvp]
  exact Or.inr (Or.inr (by omega))

lemma small_root (hp : p.Prime) (h₁ : (p:ℤ) ∣ a) (h₂ : (p:ℤ) ∣ b)
    (q : Pair a b) : (p:ℤ)^2 ∣ a*q.h^2+b := by
  have ht := h₁.trans q.root_r
  have hh := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ((dvd_add_left h₂).mp ht)
  rw [show a*q.h^2+b=a*b*eu q.X-q.r^2 by linear_combination q.r_eq]
  exact dvd_sub (dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul h₁ h₂) _)
    (pow_dvd_pow_of_dvd hh 2)

lemma ram_root (hp : p.Prime) (hA : A ≠ 0) (hB : B ≠ 0)
    (h1 : level p A = 1) (h2 : level p B = 1) (ht : Packet A B F G) (y : ℤ) :
    ∃ r : ℤ, (p:ℤ)^2 ∣ A*r^2 + y^2*B := by
  obtain ⟨a,b,c,d,u,v,⟨q⟩,ha,hb,_,_,_,_,_⟩ := ht
  have := level_sq p ha hA
  have := level_sq p hb hB
  have hc : ¬ (p:ℤ) ∣ c := fun h =>
    (exact_one hp hA h1).2 (by rw [ha];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _)
  obtain ⟨s,t,hs⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hc
  have ht := small_root hp (nonzero_level hp (show 1 ≤ level p a by omega))
    (nonzero_level hp (show 1 ≤ level p b by omega)) q
  have hc' : (p:ℤ) ∣ (c*t)^2-1 :=
    ⟨-s*(c*t+1),by linear_combination (c*t+1)*hs⟩
  have hpa := nonzero_level hp (show 1 ≤ level p a by omega)
  refine ⟨t*y*d*q.h,?_⟩
  rw [ha,hb,show c^2*a*(t*y*d*q.h)^2+y^2*(d^2*b) =
    (y*d)^2*((a*q.h^2+b)+a*((c*t)^2-1)*q.h^2) by ring]
  apply dvd_mul_of_dvd_right
  apply dvd_add ht
  exact dvd_mul_of_dvd_left (by rw [sq];exact mul_dvd_mul hpa hc') _

end Polygonal456.Frame
end

section
/-! The local factors are stated in terms of h and D, where h + D = N
and D is half the difference of the norm and the inner product. -/

noncomputable section
namespace Polygonal456.Frame
open scoped Classical

def allowed (p h D : ℕ) :=
  p^2 ∣ h ∨ p^2 ∣ D ∨ ∃ r : ℤ, (p:ℤ)^2 ∣ h*r^2 + D

def toll (h D p : ℕ) : ℕ :=
  if p ∣ h+D then if p ∣ D then if allowed p h D then 2 else 0 else 1
  else if picked (h+D) p then (h.factorization p + D.factorization p + 1)
  else if (p ∣ h → p^2 ∣ h) ∧ (p ∣ D → p^2 ∣ D) then 1 else 0

def coupon (h D p f g : ℕ) : ℕ :=
  if p ∣ h+D then (f+g) % 2 else if picked (h+D) p then f+g else 0

def places (h D : ℕ) := (h*D).primeFactors.filter fun p => 3 < p

def price (h D : ℕ) := ∏ p ∈ places h D, toll h D p

variable {h D p : ℕ} {A B F G y : ℤ}

lemma large_not_dvd (_hp : p.Prime) (hl : 3 < p) : ¬(p:ℤ) ∣ 2 ∧ ¬(p:ℤ) ∣ 3 := by
  constructor <;> intro ht <;> have := Int.le_of_dvd (by decide) ht <;> omega

lemma aux_level (hp : p.Prime) (hl : 3 < p) (hh : 0 < h)
    (he : y^2*A = 2*h) (hz : ¬(p:ℤ) ∣ y) :
    A ≠ 0 ∧ level p A = h.factorization p := by
  have eu := level_sq p he.symm (by omega)
  rw [level_zero hz,level_mul p (by omega),level_zero (large_not_dvd hp hl).1] at eu
  exact ⟨(mul_ne_zero_iff.mp (show y^2*A ≠ 0 by omega)).2,
    by simpa only [zero_add,mul_zero,level,Int.natAbs_natCast] using eu.symm⟩

lemma common_prime (hp : p.Prime) (hl : 3 < p) (hh : 0 < h) (hd : 0 < D)
    (hs : Squarefree (h+D)) (hh1 : p ∣ h+D) (hd1 : p ∣ D)
    (hA : A = 2*h) (hB : y^2*B=2*D) (hz : ¬(p:ℤ) ∣ y)
    (hf : Packet A B F G) :
    allowed p h D ∧ Narrow (h.factorization p) (D.factorization p) (level p F) (level p G) := by
  have hA0 : A ≠ 0 := by omega
  obtain ⟨hB0,eb⟩ := aux_level hp hl hd hB hz
  have ht : ¬ (p:ℤ) ∣ 2 := (large_not_dvd hp hl).1
  have ea : level p A = h.factorization p := by
    rw [hA,level_mul p (hA ▸ hA0), level_zero ht,zero_add,level,Int.natAbs_natCast]
  have hh2 := (Nat.dvd_add_left hd1).mp hh1
  have h₁ := (level_pos hp hA0).mp (hA.symm ▸ dvd_mul_of_dvd_right (by exact_mod_cast hh2) (2:ℤ))
  have h₂ : 1 ≤ level p B := by
    rw [eb,← hp.pow_dvd_iff_le_factorization hd.ne',pow_one]; exact hd1
  have h₃ : level p A = 1 ∨ level p B = 1 := by
    by_contra! hx
    have ha : p^2 ∣ h := (hp.pow_dvd_iff_le_factorization hh.ne').mpr (by omega)
    have hb : p^2 ∣ D := (hp.pow_dvd_iff_le_factorization hd.ne').mpr (by omega)
    exact hp.not_isUnit (hs p (by simpa only [sq] using dvd_add ha hb))
  refine ⟨?_,by rw [← ea,← eb];exact ram_level hp hA0 hB0 h₁ h₂ h₃ hf⟩
  by_cases hha : p^2 ∣ h
  · exact Or.inl hha
  by_cases hda : p^2 ∣ D
  · exact Or.inr (Or.inl hda)
  rw [hp.pow_dvd_iff_le_factorization hh.ne'] at hha
  rw [hp.pow_dvd_iff_le_factorization hd.ne'] at hda
  obtain ⟨r,hr⟩ := ram_root hp hA0 hB0 (by omega) (by omega) hf y
  rw [hA,hB,mul_assoc,← mul_add] at hr
  exact Or.inr (Or.inr ⟨r, ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    ht).pow_left.dvd_of_dvd_mul_left hr⟩)

def feasible (h D p f g : ℕ) : Prop :=
  f ≤ h.factorization p ∧ g ≤ D.factorization p ∧
  (p ∣ h+D → p ∣ D → allowed p h D ∧ Narrow (h.factorization p) (D.factorization p) f g) ∧
  (¬ picked (h+D) p → 2*f = h.factorization p ∧ 2*g = D.factorization p)

lemma feasible_code (hp : p.Prime) (hl : 3 < p) (hh : 0 < h) (hd : 0 < D)
    (hs : Squarefree (h+D)) (hA : A = 2*h) (hB : y^2*B = 2*D) (hz : ¬(p:ℤ) ∣ y)
    (hf : Packet A B F G) (hu : F ∣ A) (hv : G ∣ B) :
    feasible h D p (level p F) (level p G) := by
  have hA0 : A ≠ 0 := by omega
  have ea : level p A = h.factorization p := by
    rw [hA, level_mul p (hA ▸ hA0),level_zero (large_not_dvd hp hl).1,zero_add,
      level,Int.natAbs_natCast]
  obtain ⟨hB0,eb⟩ := aux_level hp hl hd hB hz
  refine ⟨ea ▸ level_le p hA0 hu,eb ▸ level_le p hB0 hv,
    fun h1 h2 => common_prime hp hl hh hd hs h1 h2 hA hB hz hf,fun hn => ?_⟩
  rw [← ea,← eb]
  exact no_root hA0 hB0 (y := y) (by push_cast;omega) hf hn

variable {f g r s : ℕ}

lemma feasible.below (z : feasible h D p f g) (hp : p.Prime)
    (hh : 0 < h) (hd : 0 < D) :
    coupon h D p f g < toll h D p := by
  unfold coupon toll
  by_cases hm : p ∣ h+D
  · rw [ite_eq_left hm,ite_eq_left hm]
    by_cases ha : p ∣ D
    · rw [ite_eq_left ha,ite_eq_left (z.2.2.1 hm ha).1];omega
    have hb : ¬p ∣ h := fun t => ha ((Nat.dvd_add_right t).mp hm)
    rw [ite_eq_right ha]
    obtain ⟨h1,h2,_⟩ := z
    rw [Nat.factorization_eq_zero_of_not_dvd ha] at h2
    rw [Nat.factorization_eq_zero_of_not_dvd hb] at h1
    omega
  rw [ite_eq_right hm,ite_eq_right hm]
  by_cases hu : picked (h+D) p
  · rw [ite_eq_left hu,ite_eq_left hu]
    exact Nat.lt_succ_of_le (Nat.add_le_add z.1 z.2.1)
  obtain ⟨hf,hg⟩ := z.2.2.2 hu
  have aux {a t : ℕ} (ha : 0 < a) (he : 2*t=a.factorization p) (h : p ∣ a) : p^2 ∣ a := by
    have h1 := (hp.pow_dvd_iff_le_factorization (k:=1) ha.ne').mp (by simpa)
    exact (hp.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
  rw [ite_eq_right hu,ite_eq_right hu,ite_eq_left (And.intro (aux hh hf) (aux hd hg))]
  decide

lemma feasible.unique (z : feasible h D p f g) (w : feasible h D p r s)
    (he : coupon h D p f g = coupon h D p r s) : f=r ∧ g=s := by
  by_cases hq : p ∣ h ∧ p ∣ D
  · have hm := dvd_add hq.1 hq.2
    exact (z.2.2.1 hm hq.2).2.unique (w.2.2.1 hm hq.2).2 (by simpa [coupon,hm] using he)
  have hc : p ∣ h+D → ¬p ∣ D := fun hm hd => hq ⟨(Nat.dvd_add_left hd).mp hm,hd⟩
  have hh : h.factorization p = 0 ∨ D.factorization p = 0 :=
    (not_and_or.mp hq).imp Nat.factorization_eq_zero_of_not_dvd Nat.factorization_eq_zero_of_not_dvd
  obtain ⟨hf,hg,_,hu⟩ := z
  obtain ⟨hr,hs,_,hv⟩ := w
  by_cases hm : p ∣ h+D
  · have h3 := Nat.factorization_eq_zero_of_not_dvd (hc hm)
    have h4 := Nat.factorization_eq_zero_of_not_dvd
      (show ¬p ∣ h from fun ht => hc hm ((Nat.dvd_add_right ht).mp hm))
    omega
  by_cases ht : picked (h+D) p
  · simp only [coupon,ite_eq_right hm,ite_eq_left ht] at he
    omega
  · have := hu ht
    have := hv ht
    omega

end Polygonal456.Frame
end
end

section
/-! Estimates on progressions, including the common rounding error when
several classes have the same modulus. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

def cell (m q r : ℕ) := (Ioc 0 m).filter (fun i => i ≡ r [MOD q])

def mass (m q r : ℕ) (f : ℕ → ℝ) := ∑ i ∈ cell m q r, f i

def hit (q r i : ℕ) : ℝ := if i ≡ r [MOD q] then 1 else 0

variable {m q r s p i : ℕ} {f g : ℕ → ℝ}

lemma mem_cell : i ∈ cell m q r ↔ 0 < i ∧ i ≤ m ∧ i ≡ r [MOD q] := by
  simp only [cell,mem_filter,mem_Ioc,and_assoc]

lemma card_cell (m r : ℕ) (hq : 0 < q) :
    m/q ≤ (cell m q r).card ∧ (cell m q r).card ≤ m/q+1 := by
  constructor
  · obtain ⟨a,ha,ha',haq⟩ : ∃ a, 0 < a ∧ a ≤ q ∧ a ≡ r [MOD q] := by
      have hl := Nat.mod_lt r hq
      by_cases h : r % q=0
      · exact ⟨q,hq,le_rfl,show q % q=r % q by rw [Nat.mod_self,h]⟩
      · exact ⟨r % q,by omega,hl.le,Nat.mod_mod _ _⟩
    rw [← card_range (m/q)]
    refine card_le_card_of_injOn (fun i => a+q*i) ?_ ?_
    · intro i hi
      have hb := Nat.mul_le_mul_left q (show i+1 ≤ m/q from mem_range.mp hi)
      rw [Nat.mul_add,Nat.mul_one] at hb
      have hr : a+q*i ≡ a [MOD q] := by simp [Nat.ModEq,Nat.add_mul_mod_self_left]
      exact mem_cell.mpr ⟨by dsimp only;omega,by dsimp only; have := Nat.mul_div_le m q;omega,hr.trans haq⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  · rw [← card_range (m/q+1)]
    refine card_le_card_of_injOn (fun i => i/q) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_cell.mp hi).2.1))
    · intro i hi j hj he
      have hc := (mem_cell.mp hi).2.2.trans (mem_cell.mp hj).2.2.symm
      change i % q=j % q at hc
      change i/q=j/q at he
      rw [← Nat.mod_add_div i q,hc,he,Nat.mod_add_div]

lemma mass_const (m q r : ℕ) (c : ℝ) : mass m q r (fun _ => c) = (cell m q r).card*c := by
  rw [mass,sum_const,nsmul_eq_mul]

lemma mass_one (m r : ℕ) (hq : 0 < q) :
    |mass m q r (fun _ => 1) - (m:ℝ)/q| ≤ 1 := by
  obtain ⟨h1,h2⟩ := card_cell m r hq
  have hl : (m:ℝ)/q < ((m/q:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    have h := Nat.mod_add_div m q
    have hv : m < (m/q+1)*q := by
      rw [Nat.add_mul,Nat.one_mul,mul_comm (m/q)]
      have := Nat.mod_lt m hq
      omega
    exact_mod_cast hv
  have hu : ((m/q:ℕ):ℝ) ≤ (m:ℝ)/q := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self m q
  rw [mass_const,mul_one,abs_le]
  constructor <;> linarith [show ((m/q:ℕ):ℝ) ≤ (cell m q r).card by exact_mod_cast h1,
    show ((cell m q r).card:ℝ) ≤ ((m/q:ℕ):ℝ)+1 by exact_mod_cast h2]

lemma hits (m r s : ℕ) (hc : q.Coprime p) (f : ℕ → ℝ) :
    mass m q r (fun i => hit p s i * f i) =
    mass m (q*p) (Nat.chineseRemainder hc r s).val f := by
  simp only [mass,hit,ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1
  ext i
  have hr := (Nat.chineseRemainder hc r s).property
  simp only [mem_filter,mem_cell,← Nat.modEq_and_modEq_iff_modEq_mul hc, and_assoc]
  exact and_congr_right' (and_congr_right' (and_congr
    ⟨fun h => h.trans hr.1.symm,fun h => h.trans hr.1⟩
    ⟨fun h => h.trans hr.2.symm,fun h => h.trans hr.2⟩))

lemma mass_hit (m r s : ℕ) (hc : q.Coprime p) :
    mass m q r (hit p s) = (cell m (q*p) (Nat.chineseRemainder hc r s).val).card := by
  simpa [mass_const] using hits m r s hc (fun _ => 1)

lemma same_period (m r s t : ℕ) (hq : 0 < q) (hp : 0 < p) (hc : q.Coprime p) :
    |mass m q r (hit p s) - mass m q r (hit p t)| ≤ 1 := by
  rw [mass_hit m r s hc,mass_hit m r t hc,abs_le]
  have h := mul_pos hq hp
  obtain ⟨h1,h2⟩ := card_cell m (Nat.chineseRemainder hc r s).val h
  obtain ⟨h3,h4⟩ := card_cell m (Nat.chineseRemainder hc r t).val h
  constructor
  · rw [neg_le_sub_iff_le_add,add_comm]
    exact_mod_cast (show (cell m (q*p) (Nat.chineseRemainder hc r t).val).card ≤
      1+(cell m (q*p) (Nat.chineseRemainder hc r s).val).card by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (cell m (q*p) (Nat.chineseRemainder hc r s).val).card ≤
      1+(cell m (q*p) (Nat.chineseRemainder hc r t).val).card by omega)

lemma mono {m q r : ℕ} (h : ∀ i ∈ cell m q r, f i ≤ g i) :
    mass m q r f ≤ mass m q r g := sum_le_sum h

end Polygonal456.Sieve
end
end

section
/-! When p divides the norm, the allowed offsets divisible by p occupy
at most (p+1)/2 residue classes modulo p². The parameter is the square
of an element of the residue field. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset Polygonal456.Frame

variable {p N C m d h : ℕ}

section
variable [Fact p.Prime]

def fieldClass (M c a : ZMod p) : ZMod p :=
  if a=1 then M/c else -(M*a)/(c*(1-a))

lemma field_solve (M c u z : ZMod p) (hm : M ≠ 0) (hc : c ≠ 0)
    (hz : z+c*u=M) (ht : z=0 ∨ c*u=0 ∨ ∃ r : ZMod p, z*r^2+c*u=0) :
    ∃ r : ZMod p, u = fieldClass M c (r^2) := by
  by_cases h : z=0
  · refine ⟨1,?_⟩
    rw [fieldClass,one_pow,ite_eq_left rfl,eq_div_iff hc,mul_comm,← hz,h,zero_add]
  obtain ⟨r,hr⟩ : ∃ r : ZMod p, z*r^2+c*u=0 := by
    rcases ht.resolve_left h with hh|hh
    · exact ⟨0,by simp [hh]⟩
    · exact hh
  have h1 : r^2 ≠ 1 := by
    intro he
    rw [he,mul_one,hz] at hr
    exact hm hr
  refine ⟨r,?_⟩
  rw [fieldClass,ite_eq_right h1,eq_div_iff (mul_ne_zero hc (sub_ne_zero.mpr h1.symm))]
  linear_combination hr - r^2*hz

lemma half_repr (r : ZMod p) : ∃ a ∈ range (p/2+1), r^2=(a:ZMod p)^2 := by
  by_cases h : r.val ≤ p/2
  · exact ⟨r.val,mem_range.mpr (by omega),by rw [ZMod.natCast_zmod_val]⟩
  have hn : (-r).val ≤ p/2 := by
    rw [ZMod.neg_val]
    split <;> omega
  exact ⟨(-r).val,mem_range.mpr (by omega),by rw [ZMod.natCast_zmod_val,neg_sq]⟩

lemma project (m C : ℕ) (hm : ¬ p ∣ m) (hc : ¬p ∣ C)
    (hp : 0 < p) :
    ∃ R : Finset ℕ, R.card = p/2+1 ∧ (∀ i ∈ R, i < p) ∧
      ∀ d h : ℕ, h + C*d = p*m → p ∣ d → allowed p h (C*d) →
        ∃ i ∈ R, d ≡ p*i [MOD p^2] := by
  let f (a : ℕ) := (fieldClass (m:ZMod p) C ((a:ZMod p)^2)).val
  let S := (range (p/2+1)).image f
  have hl : S ⊆ range p := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (ZMod.val_lt _)
  have ht : S.card ≤ p/2+1 := card_image_le.trans (by rw [card_range])
  obtain ⟨R,hr,hR,hcard⟩ := exists_subsuperset_card_eq hl ht (by rw [card_range];omega)
  refine ⟨R,hcard,fun i hi => mem_range.mp (hR hi),?_⟩
  rintro _ h he ⟨d,rfl⟩ ha
  have h₁ : p ∣ h := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp
    (he.symm ▸ dvd_mul_right p m)
  obtain ⟨z,rfl⟩ := h₁
  have hz : z + C*d = m := Nat.eq_of_mul_eq_mul_left hp (by
    rw [mul_add,mul_left_comm p C];exact he)
  have H : (z:ZMod p)=0 ∨ (C:ZMod p)*d=0 ∨
      ∃ r : ZMod p, (z:ZMod p)*r^2+(C:ZMod p)*d=0 := by
    rcases ha with h|h|⟨r,hr⟩
    · rw [sq,mul_dvd_mul_iff_left hp.ne'] at h
      exact Or.inl ((ZMod.natCast_eq_zero_iff ..).mpr h)
    · rw [sq,mul_left_comm C p,mul_dvd_mul_iff_left hp.ne'] at h
      exact Or.inr (Or.inl (by rw [← Nat.cast_mul];exact (ZMod.natCast_eq_zero_iff ..).mpr h))
    · push_cast at hr
      rw [mul_left_comm (C:ℤ) p, mul_assoc, ← mul_add, sq (p:ℤ),
        mul_dvd_mul_iff_left (show (p:ℤ) ≠ 0 by omega)] at hr
      refine Or.inr (Or.inr ⟨r,?_⟩)
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
        using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
  obtain ⟨r,hr'⟩ := field_solve (m:ZMod p) C d z (mt (ZMod.natCast_eq_zero_iff ..).mp hm)
    (mt (ZMod.natCast_eq_zero_iff ..).mp hc) (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hz) H
  obtain ⟨a,ha,heq⟩ := half_repr r
  rw [heq] at hr'
  refine ⟨f a,hr (mem_image_of_mem _ ha),?_⟩
  have h' : d ≡ f a [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp
    (by unfold f;rw [ZMod.natCast_zmod_val];exact hr')
  rw [sq]
  exact h'.mul_left' p

end

end Polygonal456.Sieve
end
end

section
/-! Local majorants at the small primes. In the unramified case, two
residues are excluded modulo p and two are restored modulo p². In
the ramified case, the single excluded residue splits into subclasses
of which (p+1)/2 are restored with multiplicity two. -/

noncomputable section
namespace Polygonal456.Sieve
open Polygonal456.Frame Finset
open scoped Classical

variable {p N C h d : ℕ}

def NoSplit (N p : ℕ) := picked N p → p ∣ N

def Limited (N T : ℕ) := ∀ p : ℕ, p.Prime → 3 < p → p ≤ T → NoSplit N p

structure Pattern (N p : ℕ) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ f d
  inert : ¬p ∣ N → (∀ d, f d ≤ 1) ∧ ∃ r : ℕ, ∀ d,
    f d = 1 - hit p 0 d - hit p r d + hit (p^2) 0 d + hit (p^2) r d
  common : p ∣ N → (∀ d, f d ≤ 1 + hit p 0 d) ∧
    ∃ S : Finset ℕ, S.card = p/2+1 ∧ ∀ d,
      f d = 1 - hit p 0 d + 2*(∑ r ∈ S, hit (p^2) (p*r) d)

lemma residue_exists (N : ℕ) (hp : 0 < p) (hc : p.Coprime C) :
    ∃ r : ℕ, C*r ≡ N [MOD p] := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨((C:ZMod p)⁻¹*N).val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _
    ((ZMod.isUnit_iff_coprime ..).mpr hc.symm),one_mul]

lemma div_residue {r : ℕ} (hc : p.Coprime C) (hr : C*r ≡ N [MOD p])
    (he : h+C*d=N) : d ≡ r [MOD p] ↔ p ∣ h := by
  have hx : C*d ≡ N [MOD p] ↔ p ∣ h := by
    rw [← he,Nat.modEq_iff_dvd' (by omega : C*d ≤ h+C*d),Nat.add_sub_cancel]
  exact ⟨fun h => hx.mp ((h.mul_left C).trans hr),
    fun h => Nat.ModEq.cancel_left_of_coprime hc ((hx.mpr h).trans hr.symm)⟩

lemma inert_pattern (hp : p.Prime) (hc : p.Coprime C) (hn : ¬p ∣ N)
    (hn' : ¬picked N p) :
    ∃ f : ℕ → ℝ, Pattern N p f ∧ ∀ d h, h+C*d=N → (toll h (C*d) p:ℝ) ≤ f d := by
  have hc2 := hc.pow_left 2
  obtain ⟨r,hr⟩ := residue_exists N (pow_pos hp.pos 2) hc2
  have hr' := hr.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  let f d := 1 - hit p 0 d - hit p r d + hit (p^2) 0 d + hit (p^2) r d
  have bounds (d : ℕ) : 0 ≤ f d ∧ f d ≤ 1 := by
    have hf : d ≡ 0 [MOD p] → d ≡ r [MOD p] → False := by
      intro hd he
      have ht := ((he.symm.trans hd).mul_left C).symm.trans hr'
      exact hn (by simpa using (ht.dvd_iff dvd_rfl).mp (dvd_zero p))
    have h₂ (a : ℕ) (he : d ≡ a [MOD p^2]) := he.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
    unfold f hit
    split_ifs <;> norm_num
    all_goals grind
  refine ⟨f,⟨fun d => (bounds d).1,fun _ => ⟨fun d => (bounds d).2,r,fun _ => rfl⟩,
    fun ht => (hn ht).elim⟩,?_⟩
  intro d h he
  unfold toll
  rw [he,ite_eq_right hn,ite_eq_right hn']
  split
  · rename_i ht
    have h1 : p ∣ d → p^2 ∣ d := fun h =>
      hc2.dvd_of_dvd_mul_left (ht.2 (dvd_mul_of_dvd_right h _))
    unfold f hit
    simp only [Nat.modEq_zero_iff_dvd,div_residue hc hr' he,div_residue hc2 hr he]
    have h2 : p^2 ∣ h → p ∣ h := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    have h3 : p^2 ∣ d → p ∣ d := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    split_ifs <;> norm_num
    all_goals grind
  · rw [Nat.cast_zero]
    exact (bounds d).1

lemma ram_pattern (hp : p.Prime) (hc : p.Coprime C) (hn : p ∣ N) (hs : Squarefree N) :
    ∃ f : ℕ → ℝ, Pattern N p f ∧ ∀ d h, h+C*d=N → (toll h (C*d) p:ℝ) ≤ f d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := hn
  have hn : p ∣ N := ⟨m,hm⟩
  have hm' : ¬p ∣ m := fun t => hp.not_isUnit (hs p (by rw [hm];exact mul_dvd_mul_left p t))
  obtain ⟨R,hR,hs',hr⟩ := project m C hm' (hp.coprime_iff_not_dvd.mp hc) hp.pos
  let f d := 1-hit p 0 d+2*(∑ i ∈ R, hit (p^2) (p*i) d)
  have equal (d : ℕ) (he : ∃ i ∈ R, d ≡ p*i [MOD p^2]) : f d = 2 ∧ hit p 0 d = 1 := by
    obtain ⟨i,hi,hdi⟩ := he
    have h1 : hit p 0 d = 1 := ite_eq_left
      (Nat.modEq_zero_iff_dvd.mpr ((hdi.dvd_iff
        (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr (dvd_mul_right _ _)))
    refine ⟨?_,h1⟩
    rw [show f d=1-hit p 0 d+2*(∑ i ∈ R, hit (p^2) (p*i) d) from rfl,
      sum_eq_single_of_mem i hi,h1,show hit (p^2) (p*i) d = 1 from ite_eq_left hdi]
    · norm_num
    · intro j hj hji
      apply ite_eq_right
      intro he
      have ht := he.symm.trans hdi
      rw [sq] at ht
      exact hji ((Nat.ModEq.mul_left_cancel' hp.ne_zero ht).eq_of_lt_of_lt (hs' j hj) (hs' i hi))
  have hb (d : ℕ) : 0 ≤ f d ∧ f d ≤ 1+hit p 0 d := by
    by_cases hd : ∃ i ∈ R, d ≡ p*i [MOD p^2]
    · rw [(equal d hd).1,(equal d hd).2]
      norm_num
    · push Not at hd
      have hz : ∑ i ∈ R, hit (p^2) (p*i) d=0 := sum_eq_zero fun i hi => ite_eq_right (hd i hi)
      unfold f
      rw [hz]
      unfold hit
      split <;> norm_num
  refine ⟨f,⟨fun d => (hb d).1,fun ht => (ht hn).elim,fun _ => ⟨fun d => (hb d).2,R,hR,fun _ => rfl⟩⟩,?_⟩
  intro d h he
  unfold toll
  rw [he,ite_eq_left hn]
  by_cases hd : p ∣ C*d
  · rw [ite_eq_left hd]
    split
    · rename_i ha
      rw [(equal d (hr d h (he.trans hm) (hc.dvd_of_dvd_mul_left hd) ha)).1]
      norm_num
    · rw [Nat.cast_zero]
      exact (hb d).1
  rw [ite_eq_right hd,Nat.cast_one]
  have hh : hit p 0 d = 0 := ite_eq_right
    (fun ht => hd (dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp ht) _))
  unfold f
  rw [hh,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => by unfold hit; split <;> norm_num))

lemma pattern_exists (hp : p.Prime) (hc : p.Coprime C) (hn : NoSplit N p) (hs : Squarefree N) :
    ∃ f : ℕ → ℝ, Pattern N p f ∧ ∀ d h, h+C*d=N → (toll h (C*d) p:ℝ) ≤ f d := by
  by_cases h : p ∣ N
  · exact ram_pattern hp hc h hs
  · exact inert_pattern hp hc h (mt hn h)

end Polygonal456.Sieve
end
end

section
/-! Denominator-three itineraries. The sign of the final coordinate is
retained. The four possible states modulo four determine which open
sectors must be avoided if there is no representation. -/

namespace Polygonal456.Route
open Polygonal345 Plane

inductive Move where
  | Z | U | W
  deriving DecidableEq

open Move

def mat : Move → M
  | Z => ⟨⟨3,0,0⟩,⟨0,1,4⟩,⟨0,-2,1⟩⟩
  | U => ⟨⟨0,-3,6⟩,⟨1,-2,-2⟩,⟨1,1,1⟩⟩
  | W => ⟨⟨0,3,-6⟩,⟨1,2,2⟩,⟨1,-1,-1⟩⟩

def Trail (n : ℕ) (v : V) : List Move → Prop
  | [] => Point n v
  | m :: l => Point n v ∧ ∃ w, (mat m).act v = V.scale 3 w ∧ Trail n w l

variable {v w : V} {n : ℕ} {l : List Move}

lemma step (h : Point n v) : ∃ m w, (mat m).act v = V.scale 3 w ∧ Point n w := by
  obtain ⟨x,b,y⟩ := v
  change Sol n x b y at h
  have hx := h.2
  rcases show (b+y) % 3 = 0 ∨ (x+b+y) % 3 = 0 ∨ (x + -b + -y) % 3 = 0 by omega with r|r|r
  · refine ⟨Z,⟨_,_,_⟩,?_,h.byThree r⟩
    simp only [mat,M.act,V.dot,V.scale,V.mk.injEq]
    omega
  · refine ⟨U,⟨_,_,_⟩,?_,h.rot r⟩
    simp only [mat,M.act,V.dot,V.scale,V.mk.injEq]
    omega
  · refine ⟨W,⟨_,_,_⟩,?_,h.negB.negY.rot r⟩
    simp only [mat,M.act,V.dot,V.scale,V.mk.injEq]
    omega

lemma trail_exists (k : ℕ) (hv : Point n v) : ∃ l : List Move, l.length = k ∧ Trail n v l := by
  induction k generalizing v with
  | zero => exact ⟨[],rfl,hv⟩
  | succ k ih =>
    obtain ⟨m,w,he,hw⟩ := step hv
    obtain ⟨l,hl,ht⟩ := ih hw
    exact ⟨m::l,congrArg Nat.succ hl,hv,w,he,ht⟩

lemma Trail.start (h : Trail n v l) : Point n v := by
  cases l with
  | nil => exact h
  | cons m l => exact h.1

def last : List Move → V
  | [] => ⟨0,0,1⟩
  | m :: l => (last l).row (mat m)

lemma dual_step (r : V) (m : Move) : dual (r.row (mat m)) = 9 * dual r := by
  cases m <;> simp only [mat,dual,V.row,V.dot] <;> ring

lemma dual_last (l : List Move) : dual (last l) = ((3:ℤ)^l.length)^2 := by
  induction l with
  | nil => decide
  | cons m l ih =>
    rw [last,dual_step,ih,List.length_cons,pow_succ]
    ring

lemma unit_last (l : List Move) :
    (last l).y % 3 ≠ 0 ∧ ((last l).b + (last l).y) % 3 ≠ 0 := by
  induction l with
  | nil => decide
  | cons m l ih =>
    rw [last]
    cases m <;> simp only [mat,V.row,V.dot] <;> omega

lemma Trail.dvd (h : Trail n v l) : (3:ℤ)^l.length ∣ (last l).dot v := by
  induction l generalizing v with
  | nil => simp
  | cons m l ih =>
    obtain ⟨_,w,he,hw⟩ := h
    rw [List.length_cons,pow_succ',last,V.dot_row,he,V.dot_scale]
    exact mul_dvd_mul_left _ (ih hw)

lemma Trail.close (hv : Trail n v l) (hw : Trail n w l) :
    (3:ℤ)^(l.length+1) ∣ 6*(n:ℤ)+1 - innerQ v w := by
  have h := cross_dvd hv.dvd hw.dvd (unit_last l).1 (dual_last l)
  have h₁ := mul_dvd_mul_left (3:ℤ) h
  rw [← pow_succ',← gram_cross,hv.start.1,hw.start.1,← sq,sq_sub_sq] at h₁
  have h₂ : (6 * (n:ℤ)+1 + innerQ v w) % 3 ≠ 0 := by have := inner_mod hv.start hw.start; omega
  exact (primeToThree h₂).pow_left.dvd_of_dvd_mul_left h₁

inductive State where
  | A | C | B | D

open State

def residue (v : V) : State → Prop
  | A => v.x % 2 = 1 ∧ (v.x+v.b) % 4 = 1
  | C => v.x % 2 = 1 ∧ (v.x+v.b) % 4 = 3
  | B => v.x % 2 = 0 ∧ (v.x+v.b) % 4 = 1
  | D => v.x % 2 = 0 ∧ (v.x+v.b) % 4 = 3

def after : State → Move → State
  | A, Z => A
  | A, _ => D
  | C, Z => C
  | C, _ => B
  | B, Z => D
  | B, U => A
  | B, W => C
  | D, Z => B
  | D, U => C
  | D, W => A

def sector (v : V) : State → Prop
  | A => 0 < v.x+v.b ∨ 0 < v.x-v.b
  | C => (0 < v.x+3*v.b ∧ 0 < v.x-3*v.b) ∨ (v.x+v.b < 0 ∧ v.x-v.b < 0)
  | B => (0 < v.x+3*v.b ∧ 0 < v.x+v.b) ∨ (0 < v.x-3*v.b ∧ v.x-v.b < 0)
  | D => (0 < v.x-3*v.b ∧ 0 < v.x-v.b) ∨ (0 < v.x+3*v.b ∧ v.x+v.b < 0)

lemma initial (hv : Point n v) : ∃ s, residue v s := by
  have hh := (parity hv.1).1
  suffices residue v A ∨ residue v C ∨ residue v B ∨ residue v D by
    rcases this with h|h|h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  simp only [residue]
  omega

lemma transmit {m : Move} {s : State} (hv : residue v s) (he : (mat m).act v = V.scale 3 w) :
    residue w (after s m) := by
  cases m <;> cases s <;> simp only [residue,after,mat,M.act,V.dot,V.scale,V.mk.injEq] at * <;> omega

lemma confined (hn : ¬ Has n) (hv : Point n v) {s : State} (hr : residue v s) : sector v s := by
  have hp : ¬ Good v.x v.b := fun h => hn (has_of_good hv h)
  have hm : ¬ Good v.x (-v.b) := fun h => hn (has_of_good (Sol.negB hv) h)
  unfold Good at hp hm
  have nap := abs_nonneg (v.x + v.b)
  have nam := abs_nonneg (v.x + -v.b)
  have ap : |v.x+v.b| = v.x+v.b ∨ |v.x+v.b| = -(v.x+v.b) := abs_choice _
  have am : |v.x + -v.b| = v.x + -v.b ∨ |v.x + -v.b| = -(v.x + -v.b) := abs_choice _
  have h := (parity hv.1).1
  cases s <;> simp only [residue,sector] at hr ⊢ <;> omega


def missing := [Z,U,Z,W,W,Z,U]


lemma scale_sector (s : State) (h : sector v s) {d : ℤ} (hd : 0 < d) : sector (V.scale d v) s := by
  have e : 3*(d*v.b) = d*(3*v.b) := by ring
  have f (t : ℤ) : d*t < 0 ↔ t < 0 := by
    constructor
    · intro h
      by_contra! hh
      exact (mul_nonneg hd.le hh).not_gt h
    · exact mul_neg_of_pos_of_neg hd
  cases s <;> simp only [sector,V.scale,e, ← mul_add, ← mul_sub,
    mul_pos_iff_of_pos_left hd,f] at * <;> assumption

def m1 (v : V) : V := ⟨(3)*v.x,(1)*v.b+(4)*v.y,(-2)*v.b+(1)*v.y⟩
def m2 (v : V) : V := ⟨(-15)*v.b+(-6)*v.y,(3)*v.x+(2)*v.b+(-10)*v.y,(3)*v.x+(-1)*v.b+(5)*v.y⟩
def m3 (v : V) : V := ⟨(-45)*v.b+(-18)*v.y,(15)*v.x+(-2)*v.b+(10)*v.y,(-3)*v.x+(-5)*v.b+(25)*v.y⟩
def m4 (v : V) : V := ⟨(63)*v.x+(24)*v.b+(-120)*v.y,(24)*v.x+(-59)*v.b+(52)*v.y,(-12)*v.x+(-38)*v.b+(-53)*v.y⟩
def m5 (v : V) : V := ⟨(144)*v.x+(51)*v.b+(474)*v.y,(87)*v.x+(-170)*v.b+(-122)*v.y,(51)*v.x+(121)*v.b+(-119)*v.y⟩
def m6 (v : V) : V := ⟨(432)*v.x+(153)*v.b+(1422)*v.y,(291)*v.x+(314)*v.b+(-598)*v.y,(-123)*v.x+(461)*v.b+(125)*v.y⟩
def m7 (v : V) : V := ⟨(-1611)*v.x+(1824)*v.b+(2544)*v.y,(96)*v.x+(-1397)*v.b+(2368)*v.y,(600)*v.x+(928)*v.b+(949)*v.y⟩

lemma shift1 (h : (mat Z).act v = V.scale 3 w) :
    V.scale 3 w = m1 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m1] at *
  omega

lemma shift2 {u : V} (e : V.scale 3 u = m1 v) (h : (mat U).act u = V.scale 3 w) :
    V.scale 9 w = m2 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m2,m1] at *
  omega

lemma shift3 {u : V} (e : V.scale 9 u = m2 v) (h : (mat Z).act u = V.scale 3 w) :
    V.scale 27 w = m3 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m3,m2] at *
  omega

lemma shift4 {u : V} (e : V.scale 27 u = m3 v) (h : (mat W).act u = V.scale 3 w) :
    V.scale 81 w = m4 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m4,m3] at *
  omega

lemma shift5 {u : V} (e : V.scale 81 u = m4 v) (h : (mat W).act u = V.scale 3 w) :
    V.scale 243 w = m5 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m5,m4] at *
  omega

lemma shift6 {u : V} (e : V.scale 243 u = m5 v) (h : (mat Z).act u = V.scale 3 w) :
    V.scale 729 w = m6 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m6,m5] at *
  omega

lemma shift7 {u : V} (e : V.scale 729 u = m6 v) (h : (mat U).act u = V.scale 3 w) :
    V.scale 2187 w = m7 v := by
  simp only [mat,M.act,V.dot,V.scale,V.mk.injEq,m7,m6] at *
  omega

lemma stop0 (v : V)
    (c₀ : sector v A) (a₂ : sector (m2 v) D) (a₄ : sector (m4 v) C) (a₆ : sector (m6 v) D) (a₇ : sector (m7 v) C) : False := by
  simp only [sector,m2,m4,m6,m7] at *
  omega

lemma stop1 (v : V)
    (c₀ : sector v C) (a₁ : sector (m1 v) C) (a₂ : sector (m2 v) B) (a₃ : sector (m3 v) D) (a₄ : sector (m4 v) A) (a₅ : sector (m5 v) D) : False := by
  simp only [sector,m1,m2,m3,m4,m5] at *
  omega

lemma stop2 (v : V)
    (c₀ : sector v B) (a₁ : sector (m1 v) D) (a₂ : sector (m2 v) C) (a₃ : sector (m3 v) C) (a₄ : sector (m4 v) B) (a₆ : sector (m6 v) C) : False := by
  simp only [sector,m1,m2,m3,m4,m6] at *
  omega

lemma stop3 (v : V)
    (a₃ : sector (m3 v) A) (a₄ : sector (m4 v) D) (a₅ : sector (m5 v) A) (a₇ : sector (m7 v) D) : False := by
  simp only [sector,m3,m4,m5,m7] at *
  omega

theorem impossible (hn : ¬ Has n) (h : Trail n v missing) : False := by
  obtain ⟨p₀,v₁,e₁,p₁,v₂,e₂,p₂,v₃,e₃,p₃,v₄,e₄,p₄,v₅,e₅,p₅,v₆,e₆,p₆,v₇,e₇,p₇⟩ := h
  obtain ⟨s,h₀⟩ := initial p₀
  have h₁ := transmit h₀ e₁
  have h₂ := transmit h₁ e₂
  have h₃ := transmit h₂ e₃
  have h₄ := transmit h₃ e₄
  have h₅ := transmit h₄ e₅
  have h₆ := transmit h₅ e₆
  have h₇ := transmit h₆ e₇
  have c₀ := confined hn p₀ h₀
  have c₁ := confined hn p₁ h₁
  have c₂ := confined hn p₂ h₂
  have c₃ := confined hn p₃ h₃
  have c₄ := confined hn p₄ h₄
  have c₅ := confined hn p₅ h₅
  have c₆ := confined hn p₆ h₆
  have c₇ := confined hn p₇ h₇
  have d₁ := shift1 e₁
  have a₁ := scale_sector _ c₁ (by decide : (0:ℤ) < 3)
  rw [d₁] at a₁
  have d₂ := shift2 d₁ e₂
  have a₂ := scale_sector _ c₂ (by decide : (0:ℤ) < 9)
  rw [d₂] at a₂
  have d₃ := shift3 d₂ e₃
  have a₃ := scale_sector _ c₃ (by decide : (0:ℤ) < 27)
  rw [d₃] at a₃
  have d₄ := shift4 d₃ e₄
  have a₄ := scale_sector _ c₄ (by decide : (0:ℤ) < 81)
  rw [d₄] at a₄
  have d₅ := shift5 d₄ e₅
  have a₅ := scale_sector _ c₅ (by decide : (0:ℤ) < 243)
  rw [d₅] at a₅
  have d₆ := shift6 d₅ e₆
  have a₆ := scale_sector _ c₆ (by decide : (0:ℤ) < 729)
  rw [d₆] at a₆
  have d₇ := shift7 d₆ e₇
  have a₇ := scale_sector _ c₇ (by decide : (0:ℤ) < 2187)
  rw [d₇] at a₇
  cases s
  · exact stop0 v c₀ a₂ a₄ a₆ a₇
  · exact stop1 v c₀ a₁ a₂ a₃ a₄ a₅
  · exact stop2 v c₀ a₁ a₂ a₃ a₄ a₆
  · exact stop3 v a₃ a₄ a₅ a₇

open Finset

def full : ℕ → Finset (List Move)
  | 0 => {[]}
  | k+1 => image₂ List.cons {Z,U,W} (full k)

lemma full_mem (l : List Move) : l ∈ full l.length := by
  induction l with
  | nil => simp [full]
  | cons a l ih =>
    rw [List.length_cons,full]
    exact mem_image₂.mpr ⟨a,by cases a <;> decide,l,ih,rfl⟩

lemma card_full (k : ℕ) : (full k).card ≤ 3^k := by
  induction k with
  | zero => simp [full]
  | succ k ih =>
    rw [full,pow_succ']
    exact (card_image₂_le _ _ _).trans (Nat.mul_le_mul (by decide) ih)

def block := (full 7).erase missing

lemma card_block : block.card ≤ 2186 := by
  have h : missing ∈ full 7 := full_mem missing
  rw [block,card_erase_of_mem h]
  have hh : (full 7).card ≤ 2187 := card_full 7
  omega

def routes (B : Finset (List Move)) : ℕ → Finset (List Move)
  | 0 => {[]}
  | k+1 => image₂ List.append B (routes B k)

lemma card_routes (k : ℕ) : (routes block k).card ≤ 2186^k := by
  induction k with
  | zero => simp [routes]
  | succ k ih =>
    rw [routes,pow_succ']
    exact (card_image₂_le _ _ _).trans (Nat.mul_le_mul card_block ih)

lemma Trail.split {a b : List Move} (h : Trail n v (a++b)) :
    Trail n v a ∧ ∃ t, Trail n t b := by
  induction a generalizing v with
  | nil => exact ⟨h.start,v,h⟩
  | cons m l ih =>
    obtain ⟨hv,w,he,hw⟩ := h
    obtain ⟨h₁,h₂⟩ := ih hw
    exact ⟨⟨hv,w,he,h₁⟩,h₂⟩

lemma member_block {a : List Move} (hne : a ≠ missing) (hl : a.length = 7) :
    a ∈ block := by
  have he := full_mem a
  rw [hl] at he
  exact mem_erase.mpr ⟨hne,he⟩

lemma mem_routes_aux (B : Finset (List Move))
    (hB : ∀ a : List Move, a ≠ missing → a.length = 7 → a ∈ B)
    (hn : ¬ Has n) (k : ℕ) (h : Trail n v l) (hl : l.length = 7*k) :
    l ∈ routes B k := by
  induction k generalizing v l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,routes]
  | succ k ih =>
    have hh : Trail n v (l.take 7 ++ l.drop 7) := by rw [List.take_append_drop]; exact h
    have ha := Trail.split (a := l.take 7) (b := l.drop 7) hh
    have h₁ := ha.1
    have h₂ := ha.2.choose_spec
    have hne : l.take 7 ≠ missing := fun e => impossible hn (e ▸ h₁)
    have he := hB (l.take 7) hne (List.length_take_of_le (by omega))
    have ht := ih h₂ (by rw [List.length_drop]; omega)
    rw [routes]
    exact mem_image₂.mpr ⟨l.take 7,he,l.drop 7,ht,List.take_append_drop ..⟩

lemma mem_routes (hn : ¬ Has n) (k : ℕ) (h : Trail n v l) (hl : l.length = 7*k) :
    l ∈ routes block k :=
  mem_routes_aux block (fun _ => member_block) hn k h hl

end Polygonal456.Route
end

section
/-! A reversible choice of signs in the denominator-three walk.
An infinite common itinerary forces proportionality by the Gram determinant,
even if the comparison vector is on another sphere. -/

namespace Polygonal456.Grid
open Polygonal345 Plane Route Route.Move Route.State

def J (v : V) : V := ⟨v.x, -v.b, -v.y⟩
def K (v : V) : V := ⟨v.x, -v.b, v.y⟩

def turn : Move → M
  | Z => mat Z
  | U => mat U
  | W => ⟨⟨0,3,-6⟩,⟨-1,-2,-2⟩,⟨-1,1,1⟩⟩

def advance (s : State) (m : Move) : State :=
  match s,m with
  | A,W => B
  | C,W => D
  | _,_ => after s m

variable {n : ℕ} {v w : V} {s : State} {m : Move}

lemma pointJ (hv : Point n v) : Point n (J v) := Sol.negY (Sol.negB hv)
lemma pointK (hv : Point n v) : Point n (K v) := Sol.negB hv

lemma step (hv : Point n v) : ∃ t w, (turn t).act v = V.scale 3 w ∧ Point n w := by
  obtain ⟨t,w,h,hw⟩ := Route.step hv
  cases t with
  | Z => exact ⟨Z,w,h,hw⟩
  | U => exact ⟨U,w,h,hw⟩
  | W =>
    refine ⟨W,J w,?_,pointJ hw⟩
    simp only [turn,mat,M.act,V.dot,V.scale,J,V.mk.injEq] at *
    omega

lemma reverse (h : (turn m).act v = V.scale 3 w) :
    (turn m).act (K w) = V.scale 3 (K v) := by
  cases m <;> simp only [turn,mat,M.act,V.dot,V.scale,K,V.mk.injEq] at * <;> omega

lemma prev (hv : Point n v) : ∃ t w, (turn t).act w = V.scale 3 v ∧ Point n w := by
  obtain ⟨t,w,h,hw⟩ := step (pointK hv)
  exact ⟨t,K w,by simpa only [K,neg_neg] using reverse h,pointK hw⟩

lemma advance_ok (hv : residue v s) (he : (turn m).act v = V.scale 3 w) :
    residue w (advance s m) := by
  cases m <;> cases s <;>
    simp only [residue,advance,after,turn,mat,M.act,V.dot,V.scale,V.mk.injEq] at * <;> omega

lemma coeff (i : Move) (r : V) :
    dual (r.row (turn i)) = 9*dual r := by
  cases i <;> simp only [turn,mat,V.row,V.dot,dual] <;> ring

lemma unit (i : Move) (r : V) (hr : r.y % 3 ≠ 0 ∧ (r.b+r.y) % 3 ≠ 0) :
    (r.row (turn i)).y % 3 ≠ 0 ∧ ((r.row (turn i)).b+(r.row (turn i)).y) % 3 ≠ 0 := by
  cases i <;> simp only [turn,mat,V.row,V.dot] <;> omega

def ParallelWalk (R : V → V → Prop) :=
  ∀ v w, R v w → ∃ i : Move, ∃ x y : V, (turn i).act v = V.scale 3 x ∧
    (turn i).act w = V.scale 3 y ∧ R x y

variable {R : V → V → Prop}

lemma walk_row (hr : ParallelWalk R) (h : R v w) (k : ℕ) :
    ∃ r : V, (3:ℤ)^k ∣ r.dot v ∧ (3:ℤ)^k ∣ r.dot w ∧
      (r.y % 3 ≠ 0 ∧ (r.b+r.y) % 3 ≠ 0) ∧ dual r = ((3:ℤ)^k)^2 := by
  induction k generalizing v w with
  | zero => exact ⟨⟨0,0,1⟩,by simp,by simp,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨i,x,y,hx,hy,h'⟩ := hr v w h
    obtain ⟨r,rx,ry,hu,hd⟩ := ih h'
    refine ⟨r.row (turn i),?_,?_,unit i r hu,?_⟩
    · rw [pow_succ',V.dot_row,hx,V.dot_scale]
      exact mul_dvd_mul_left _ rx
    · rw [pow_succ',V.dot_row,hy,V.dot_scale]
      exact mul_dvd_mul_left _ ry
    · rw [coeff,hd,pow_succ]; ring

lemma determinant (hr : ParallelWalk R) (h : R v w) :
    Q v.x v.b v.y * Q w.x w.b w.y = innerQ v w ^ 2 := by
  rw [← sub_eq_zero,gram_cross]
  let d := dual (cross v w)
  obtain ⟨r,rx,ry,hu,hd⟩ := walk_row hr h d.natAbs
  have he : (3:ℤ)^d.natAbs ∣ d := cross_dvd rx ry hu.1 hd
  have h₃ : d.natAbs < ((3:ℤ)^d.natAbs).natAbs := by
    rw [Int.natAbs_pow]
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  exact mul_eq_zero_of_right 3 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he h₃)

lemma no_short (hr : ParallelWalk R) (h : R v w) (hv : Point n v) (hs : Squarefree (6*n+1))
    (h₁ : 0 < Q w.x w.b w.y) (h₂ : Q w.x w.b w.y < 6*(n:ℤ)+1) : False := by
  have he := determinant hr h
  rw [hv.1] at he
  have hf : Squarefree (6*(n:ℤ)+1) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
      Int.squarefree_natCast.mpr hs
  have hd : 6*(n:ℤ)+1 ∣ innerQ v w := hf.isRadical _ _ ⟨_,he.symm⟩
  obtain ⟨c,hc⟩ := hd
  have hh : 6*(n:ℤ)+1 ∣ Q w.x w.b w.y := by
    refine ⟨c^2,mul_left_cancel₀ (show 6*(n:ℤ)+1 ≠ 0 by omega) ?_⟩
    rw [he,hc]; ring
  exact h₂.not_ge (Int.le_of_dvd h₁ hh)


lemma prod_act (r t : M) (v : V) : (r.prod t).act v = r.act (t.act v) := by
  simp only [M.prod,M.act,V.dot_row]

lemma act_scale (m : M) (v : V) (d : ℤ) : m.act (V.scale d v) = V.scale d (m.act v) := by
  exact (V.mk.injEq ..).mpr ⟨V.dot_scale ..,V.dot_scale ..,V.dot_scale ..⟩

lemma scale_cancel {d : ℤ} (hd : d ≠ 0) (h : V.scale d v = V.scale d w) : v = w := by
  cases v
  cases w
  simp only [V.scale,V.mk.injEq,mul_right_inj' hd] at h
  exact (V.mk.injEq ..).mpr h

lemma scale_comm (d p : ℤ) (v : V) :
    V.scale d (V.scale p v) = V.scale p (V.scale d v) := by
  simp only [V.scale,V.mk.injEq]
  constructor
  · ring
  constructor <;> ring

def scalar (d : ℤ) : M := ⟨⟨d,0,0⟩,⟨0,d,0⟩,⟨0,0,d⟩⟩

lemma scalar_act (d : ℤ) (v : V) : (scalar d).act v = V.scale d v := by
  simp [scalar,M.act,V.dot,V.scale]

def divisible (p : ℤ) (v : V) := p ∣ v.x ∧ p ∣ v.b ∧ p ∣ v.y

lemma scale_iff {p : ℤ} {u : V} : divisible p u ↔ ∃ y, u = V.scale p y := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    cases u
    exact ⟨⟨a,b,c⟩,(V.mk.injEq ..).mpr ⟨ha,hb,hc⟩⟩
  · rintro ⟨y,rfl⟩
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

lemma cancel_three {p : ℤ} {u : V} (hp : p % 3 ≠ 0) (h : divisible p (V.scale 3 u)) :
    divisible p u := by
  have hc := (primeToThree hp).symm
  exact ⟨hc.dvd_of_dvd_mul_left h.1,hc.dvd_of_dvd_mul_left h.2.1,
    hc.dvd_of_dvd_mul_left h.2.2⟩

lemma image_point {p : ℤ} {T : M} (hp : 0 < p) (hc : p % 3 ≠ 0) (ht : Gram p T)
    (hv : Point n v) (he : T.act v = V.scale p w) : Point n w := by
  have hh := ht.norm v
  simp only [M.act,V.scale,V.mk.injEq] at he
  rw [he.1,he.2.1,he.2.2,hv.1] at hh
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hp.ne') ?_,?_⟩
  · unfold Q at hh ⊢
    linear_combination hh
  · obtain ⟨_,_,_,_,_,_,hx,hb,hy⟩ := ht
    have hu : (3:ℤ) ∣ p * (v.x-w.x) := by
      rw [show p * (v.x-w.x) = -((T.a.x-p)*v.x + T.a.b*v.b + T.a.y*v.y) by
        unfold V.dot at he; linear_combination he.1]
      exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_of_dvd_left (by omega) _)
        (dvd_mul_of_dvd_left (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
    have := (primeToThree hc).dvd_of_dvd_mul_left hu
    have := hv.2
    omega

def Walk (n : ℕ) (v : V) : List Move → Prop
  | [] => Point n v
  | m :: l => Point n v ∧ ∃ w, (turn m).act v = V.scale 3 w ∧ Walk n w l

variable {l : List Move}

lemma Walk.source (h : Walk n v l) : Point n v := by
  cases l with
  | nil => exact h
  | cons m l => exact h.1

lemma Walk.take (h : Walk n v l) (d : ℕ) : Walk n v (l.take d) := by
  induction l generalizing v d with
  | nil => rw [List.take_nil]; exact h
  | cons m l ih =>
    cases d with
    | zero => exact h.source
    | succ d =>
      obtain ⟨hv,w,he,hw⟩ := h
      exact ⟨hv,w,he,ih hw d⟩

lemma Walk.extend (h : Walk n v l) : ∃ t, Walk n v (l ++ [t]) := by
  induction l generalizing v with
  | nil =>
    obtain ⟨t,w,he,hw⟩ := step h.source
    exact ⟨t,h.source,w,he,hw⟩
  | cons m l ih =>
    obtain ⟨hv,w,he,hw⟩ := h
    obtain ⟨t,ht⟩ := ih hw
    exact ⟨t,hv,w,he,ht⟩

lemma Walk.exists (hv : Point n v) (d : ℕ) : ∃ l : List Move, l.length = d ∧ Walk n v l := by
  induction d generalizing v with
  | zero => exact ⟨[],rfl,hv⟩
  | succ d ih =>
    obtain ⟨t,w,he,hw⟩ := step hv
    obtain ⟨l,hl,ht⟩ := ih hw
    exact ⟨t::l,congrArg Nat.succ hl,hv,w,he,ht⟩

lemma stated {a b : State} (ha : residue v a) (hb : residue v b) :
    a = b := by
  cases a <;> cases b <;> simp only [residue] at ha hb <;> first | rfl | omega

end Polygonal456.Grid
end

section
/-! Following a denominator-three trajectory from an adjacent point. -/

namespace Polygonal456.Grid
open Polygonal345 Plane Route Route.Move Route.State

/-- Both signs of the last two coordinates can be reversed at once.
Indices from κ to 2κ−1 give those additional choices of signs. -/
structure Scheme where
  p : ℤ
  κ : ℕ
  M : ℕ → Plane.M
  side : ℕ → State → State
  push : ℕ → Move → ℕ
  move : ℕ → Move → Move
  inv : ℕ → ℕ

namespace Scheme

variable {n : ℕ} {g : Scheme} {v w : V} {l : List Move} {i j : ℕ}

def Touch (g : Scheme) (v : V) (i : ℕ) : Prop := divisible g.p ((g.M i).act v)

def HasPair (g : Scheme) (v : V) (i j : ℕ) : Prop :=
  i < j ∧ j < g.κ ∧ g.Touch v i ∧ g.Touch v j

def succ (g : Scheme) (i : ℕ) (a : Move) : ℕ := g.push i a % g.κ

structure Laws (g : Scheme) : Prop where
  pos : 0 < g.p
  cop : g.p % 3 ≠ 0
  gram : ∀ i, i < 2*g.κ → Gram g.p (g.M i)
  sign : ∀ i, i < 2*g.κ → ∀ v, g.Touch v i → g.Touch v (i % g.κ)
  sides : ∀ i, i < g.κ → ∀ (s : State) (v w : V),
    residue v s → (g.M i).act v = V.scale g.p w → residue w (g.side i s)
  inv_lt : ∀ i, i < g.κ → g.inv i < 2*g.κ
  inv_ok : ∀ i, i < g.κ → (g.M (g.inv i)).prod (g.M i) = scalar (g.p*g.p)
  push_lt : ∀ i, i < 2*g.κ → ∀ a, g.push i a < 2*g.κ
  push_ok : ∀ i, i < 2*g.κ → ∀ a,
    (turn (g.move i a)).prod (g.M i) = (g.M (g.push i a)).prod (turn a)
  diff : ∀ i j, i < j → j < g.κ → ∀ a, g.succ i a ≠ g.succ j a

def Regular (g : Scheme) (n : ℕ) :=
  ∀ v, Point n v → ∃ i j, g.HasPair v i j ∧ ∀ t, t < g.κ → g.Touch v t → t = i ∨ t = j

lemma order (h : g.HasPair v i j) : i < g.κ := h.1.trans h.2.1

lemma Regular.agree (hr : g.Regular n) (hv : Point n v) {a b : ℕ}
    (h : g.HasPair v i j) (h' : g.HasPair v a b) : i = a ∧ j = b := by
  obtain ⟨_,_,hp,hh⟩ := hr v hv
  have hi := hh i (order h) h.2.2.1
  have hj := hh j h.2.1 h.2.2.2
  have ha := hh a (order h') h'.2.2.1
  have hb := hh b h'.2.1 h'.2.2.2
  have := hp.1
  have := h.1
  have := h'.1
  omega

lemma Regular.partner (hr : g.Regular n) (hv : Point n v) (hi : i < g.κ)
    (ht : g.Touch v i) :
    ∃ a b, g.HasPair v a b ∧ (a = i ∨ b = i) := by
  obtain ⟨a,b,hp,h⟩ := hr v hv
  exact ⟨a,b,hp,(h i hi ht).imp Eq.symm Eq.symm⟩

def converted (g : Scheme) (i : ℕ) : List Move → List Move
  | [] => []
  | a::l => g.move i a :: g.converted (g.push i a) l

lemma converted_length (g : Scheme) (i : ℕ) (l : List Move) :
    (g.converted i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => rw [converted,List.length_cons,List.length_cons,ih]

variable {a : Move}

lemma Laws.commute (hg : g.Laws) (hi : i < 2*g.κ)
    {v' : V} (he : (g.M i).act v = V.scale g.p w) (ha : (turn a).act v = V.scale 3 v') :
    g.Touch v' (g.push i a) ∧ ∀ w', (g.M (g.push i a)).act v' = V.scale g.p w' →
      (turn (g.move i a)).act w = V.scale 3 w' := by
  have h := congrArg (fun r : Plane.M => r.act v) (hg.push_ok i hi a)
  simp only [prod_act,he,ha,act_scale] at h
  constructor
  · exact cancel_three hg.cop (scale_iff.mpr ⟨_,h.symm⟩)
  · intro w' hw'
    rw [hw',scale_comm] at h
    exact scale_cancel hg.pos.ne' h

lemma Laws.at_succ (hg : g.Laws) (hi : i < g.κ) (ht : g.Touch v i)
    (ha : (turn a).act v = V.scale 3 w) : g.Touch w (g.succ i a) := by
  obtain ⟨z,hz⟩ := scale_iff.mp ht
  exact hg.sign _ (hg.push_lt i (by omega) a) _ (hg.commute (by omega) hz ha).1

lemma Laws.pair (hg : g.Laws) (ht : g.HasPair v i j) (ha : (turn a).act v = V.scale 3 w) :
    g.HasPair w (min (g.succ i a) (g.succ j a)) (max (g.succ i a) (g.succ j a)) := by
  obtain ⟨ih,jh,hi,hj⟩ := ht
  have hd := hg.diff _ _ ih jh a
  have hp : 0 < g.κ := by omega
  have h₁ : g.succ i a < g.κ := Nat.mod_lt _ hp
  have h₂ : g.succ j a < g.κ := Nat.mod_lt _ hp
  have h₃ := hg.at_succ (ih.trans jh) hi ha
  have h₄ := hg.at_succ jh hj ha
  rcases lt_or_gt_of_ne hd with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨h,h₂,h₃,h₄⟩
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact ⟨h,h₁,h₄,h₃⟩

lemma Laws.convert (hg : g.Laws) (hi : i < 2*g.κ)
    (hv : Walk n v l) (he : (g.M i).act v = V.scale g.p w) :
    Walk n w (g.converted i l) := by
  induction l generalizing v w i with
  | nil => exact image_point hg.pos hg.cop (hg.gram _ hi) hv.source he
  | cons m l ih =>
    obtain ⟨h,v',ha,hv'⟩ := hv
    obtain ⟨ht,hc⟩ := hg.commute hi he ha
    obtain ⟨w',hw'⟩ := scale_iff.mp ht
    exact ⟨image_point hg.pos hg.cop (hg.gram _ hi) h he,w',hc _ hw',
      ih (hg.push_lt _ hi _) hv' hw'⟩

lemma Laws.back (hg : g.Laws) (hi : i < g.κ) (he : (g.M i).act v = V.scale g.p w) :
    g.Touch w (g.inv i % g.κ) := by
  have h := congrArg (fun r : Plane.M => r.act v) (hg.inv_ok i hi)
  simp only [prod_act,he,act_scale,scalar_act] at h
  apply hg.sign _ (hg.inv_lt i hi)
  refine scale_iff.mpr ⟨v,scale_cancel hg.pos.ne' ?_⟩
  rw [h]
  simp only [V.scale,mul_assoc]

end Scheme

structure Site where
  s : State
  i : ℕ
  j : ℕ
  w : List Move

namespace Site
variable {n : ℕ} {g : Scheme} {z : Site} {v : V}

def TrueAt (g : Scheme) (n : ℕ) (v : V) (z : Site) :=
  Walk n v z.w ∧ residue v z.s ∧ g.HasPair v z.i z.j

def Realized (g : Scheme) (n : ℕ) (z : Site) := ∃ v, TrueAt g n v z

def forward (g : Scheme) (z : Site) (t : Move) : Site :=
  let m := z.w.headD Z
  let i := g.succ z.i m
  let j := g.succ z.j m
  ⟨advance z.s m,min i j,max i j,z.w.tail ++ [t]⟩

def neighbor (g : Scheme) (z : Site) (i j : ℕ) : Site :=
  let r := g.inv i % g.κ
  ⟨g.side i z.s,min r j,max r j,g.converted i z.w⟩

def prior (s : State) (m : Move) : State :=
  match m with
  | Z => advance s Z
  | U => match s with
    | A => B
    | C => D
    | B => C
    | D => A
  | W => match s with
    | A => D
    | C => B
    | B => A
    | D => C

lemma prior_advance (s : State) (m : Move) : prior (advance s m) m = s := by
  cases s <;> cases m <;> rfl

def previous (pull : ℕ → Move → ℕ) (z : Site) (t : Move) : Site :=
  let i := pull z.i t
  let j := pull z.j t
  ⟨prior z.s t,min i j,max i j,t :: z.w.dropLast⟩

lemma TrueAt.forward (h : TrueAt g n v z) (hg : g.Laws) (hw : z.w ≠ []) :
    ∃ v' a, (turn (z.w.headD Z)).act v = V.scale 3 v' ∧ TrueAt g n v' (z.forward g a) := by
  obtain ⟨s,i,j,w⟩ := z
  cases w with
  | nil => exact (hw rfl).elim
  | cons m l =>
    obtain ⟨⟨_,u,he,ht⟩,hs,hp⟩ := h
    obtain ⟨t,h'⟩ := ht.extend
    exact ⟨u,t,he,h',advance_ok hs he,hg.pair hp he⟩

lemma TrueAt.neighbor (h : TrueAt g n v z) (hg : g.Laws) (hr : g.Regular n)
    (i : ℕ) (hi : i = z.i ∨ i = z.j) :
    ∃ j < g.κ, j ≠ g.inv i % g.κ ∧ Realized g n (z.neighbor g i j) := by
  have h₁ : i < g.κ := hi.elim (fun e => e.symm ▸ Scheme.order h.2.2)
    (fun e => e.symm ▸ h.2.2.2.1)
  have h₂ : g.Touch v i := hi.elim (fun e => e.symm ▸ h.2.2.2.2.1)
    (fun e => e.symm ▸ h.2.2.2.2.2)
  obtain ⟨u,he⟩ := scale_iff.mp h₂
  have hu := hg.convert (show i < 2*g.κ by omega) h.1 he
  have hs := hg.sides i h₁ _ _ _ h.2.1 he
  have ht := hg.back h₁ he
  obtain ⟨a,b,hp,r|r⟩ := hr.partner hu.source (Nat.mod_lt _ (by omega)) ht
  · subst a
    refine ⟨b,hp.2.1,hp.1.ne',u,hu,hs,?_⟩
    simpa only [Site.neighbor,min_eq_left hp.1.le,max_eq_right hp.1.le] using hp
  · subst b
    refine ⟨a,Scheme.order hp,hp.1.ne,u,hu,hs,?_⟩
    simpa only [Site.neighbor,min_eq_right hp.1.le,max_eq_left hp.1.le] using hp

lemma TrueAt.previous (h : TrueAt g n v z) (hg : g.Laws) (hr : g.Regular n)
    {pull : ℕ → Move → ℕ} (hi : ∀ i, i < g.κ → ∀ t, pull (g.succ i t) t = i) :
    ∃ a, Realized g n (z.previous pull a) := by
  obtain ⟨a,x,he,hx⟩ := prev h.1.source
  obtain ⟨s,hs⟩ := initial hx
  obtain ⟨i,j,hp,_⟩ := hr x hx
  have hs' := stated h.2.1 (advance_ok hs he)
  have hq := hg.pair hp he
  have hh := hr.agree h.1.source h.2.2 hq
  have hw : Walk n v z.w.dropLast := by
    rw [List.dropLast_eq_take]
    exact h.1.take _
  refine ⟨a,x,⟨hx,v,he,hw⟩,?_,?_⟩
  · simp only [Site.previous,hs',prior_advance]
    exact hs
  · have hu := hi _ (Scheme.order hp) a
    have hv := hi _ hp.2.1 a
    simp only [Site.previous,hh.1,hh.2]
    rcases le_total (g.succ i a) (g.succ j a) with h|h
    · rwa [min_eq_left h,max_eq_right h,hu,hv,min_eq_left hp.1.le,max_eq_right hp.1.le]
    · rwa [min_eq_right h,max_eq_left h,hu,hv,min_eq_right hp.1.le,max_eq_left hp.1.le]

end Site
end Polygonal456.Grid
end

section
/-! Bit sets with repeated blocks. A bit in a repeated block is a copy
of the corresponding bit in the original block. -/

namespace Polygonal456.Wire

def hit (x i : ℕ) := x.testBit i = true
def low (m : ℕ) := (1 <<< m) - 1
def slice (x d i : ℕ) := (x >>> (d*i)) &&& low d

variable {a b c d e x y i j m n k : ℕ}

lemma hit.lt (h : hit x i) (hu : x < 2^d) : i < d := by
  by_contra! hh
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
    (hu.trans_le (Nat.pow_le_pow_right (by decide) hh))).symm.trans h)

lemma hit.and (h : hit x i) (h' : hit y i) : hit (x &&& y) i := by
  unfold hit at *;rw [Nat.testBit_and,h,h'];rfl

lemma hit.left (h : hit x i) (y : ℕ) : hit (x ||| y) i := by
  simp only [hit,Nat.testBit_or,Bool.or_eq_true]
  exact Or.inl h

lemma hit.right (h : hit x i) (y : ℕ) : hit (y ||| x) i := by
  simp only [hit,Nat.testBit_or,Bool.or_eq_true]
  exact Or.inr h

lemma and_iff : hit (x &&& y) i ↔ hit x i ∧ hit y i := by simp [hit]
lemma or_iff : hit (x ||| y) i ↔ hit x i ∨ hit y i := by simp [hit]

lemma left_iff : hit (x <<< d) i ↔ d ≤ i ∧ hit x (i-d) := by
  simp [hit,Nat.testBit_shiftLeft]

lemma right_iff : hit (x >>> d) i ↔ hit x (d+i) := by
  simp [hit,Nat.testBit_shiftRight]

lemma hit.shift (h : hit x i) (d : ℕ) : hit (x <<< d) (d+i) := by
  rw [left_iff,Nat.add_sub_cancel_left]
  exact ⟨by omega,h⟩

lemma hit.lshift (h : hit x i) (eq : d+i = j) : hit (x <<< d) j := eq ▸ h.shift d
lemma hit.rshift (h : hit x i) (eq : d+j = i) : hit (x >>> d) j := right_iff.mpr (eq.symm ▸ h)

lemma low_iff : hit (low d) i ↔ i < d := by
  rw [hit,low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

lemma slice_iff : hit (slice x d j) i ↔ hit x (d*j+i) ∧ i < d := by
  rw [slice,and_iff,right_iff,low_iff]

lemma low_lt (d : ℕ) : low d < 2^d := by
  rw [low,Nat.one_shiftLeft];have := Nat.two_pow_pos d;omega

lemma slice_lt (x d i : ℕ) : slice x d i < 2^d := by
  rw [slice,low,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

def copies (d x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => x
  | k+1,n =>
    let t := n/2
    let y := copies d x k (n-t)
    y ||| (y <<< (d*t))

def rep (d n x : ℕ) := copies d x (n.log2+1) n

lemma copies_get (h : hit x i) (hn : n ≤ 2^k) (hj : j < n) :
    hit (copies d x k n) (d*j+i) := by
  induction k generalizing n j with
  | zero =>
    rw [pow_zero] at hn
    simpa only [copies,show j = 0 by omega,mul_zero,zero_add] using h
  | succ k ih =>
    rw [pow_succ] at hn
    rw [copies]
    rcases lt_or_ge j (n/2) with ht|ht
    · exact (ih (n:=n-n/2) (by omega) (by omega)).left _
    · apply hit.right
      apply (ih (n:=n-n/2) (j:=j-n/2) (by omega) (by omega)).lshift
      rw [← add_assoc,← mul_add,Nat.add_sub_of_le ht]

lemma copies_from (h : hit (copies d x k n) i) (hn : 0 < n) :
    ∃ j < n, ∃ a, hit x a ∧ i = d*j+a := by
  induction k generalizing n i with
  | zero => exact ⟨0,hn,i,h,by simp⟩
  | succ k ih =>
    rw [copies] at h
    rcases or_iff.mp h with hh|hh
    · obtain ⟨j,hj,a,ha,he⟩ := ih hh (by omega)
      exact ⟨j,by omega,a,ha,he⟩
    · obtain ⟨hd,hh⟩ := left_iff.mp hh
      obtain ⟨j,hj,a,ha,he⟩ := ih hh (by omega)
      exact ⟨n/2+j,by omega,a,ha,by rw [mul_add];omega⟩

lemma hit.rep (h : hit x i) (d : ℕ) (hj : j < n) : hit (Wire.rep d n x) (d*j+i) :=
  copies_get h (Nat.lt_log2_self.le) hj

lemma rep_iff (hi : i < d) (hj : j < n) (hx : x < 2^d) :
    hit (rep d n x) (d*j+i) ↔ hit x i := by
  refine ⟨?_,fun h => h.rep d hj⟩
  intro h
  obtain ⟨k,_,a,hx',he⟩ := copies_from h (by omega)
  have ht := hx'.lt hx
  have hh := congrArg (· % d) he
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ht] at hh
  exact hh.symm ▸ hx'

lemma rep_lt (hx : x < 2^d) (hn : 0 < n) : rep d n x < 2^(d*n) := by
  by_cases he : rep d n x = 0
  · rw [he];positivity
  obtain ⟨k,hk,a,ha,h⟩ := copies_from (show hit (rep d n x) _ from Nat.testBit_log2 he) hn
  have : (rep d n x).log2 < d*n := by
    rw [h]
    exact (Nat.add_lt_add_left (ha.lt hx) _).trans_le (by
      rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ hk)
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) this)

end Polygonal456.Wire
end

