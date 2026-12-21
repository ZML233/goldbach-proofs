import Mathlib

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Model.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation

abbrev P := MvPolynomial (Fin 5) ℂ

def p : P := MvPolynomial.X 0
def s : P := MvPolynomial.X 1
def u : P := MvPolynomial.X 2
def F : P := MvPolynomial.X 3
def J : P := MvPolynomial.X 4
def x : P := s ^ 2 + u ^ 3 + p ^ 2 * F
def H : P := x ^ 2 * F - (1 + 2 * s * x) * J - p ^ 2 * J ^ 2 - p * u
abbrev A := P ⧸ Ideal.span {H}

def MainStatement : Prop :=
  Algebra.FiniteType ℂ A ∧ IsDomain A ∧ ringKrullDim A = 4 ∧
  Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) ∧
  ¬ Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ)

end ComplexCancellation

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/BezoutFrame.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.BezoutFrame

/-- Principalization of an SL₂/diagonal-torus point over a Euclidean domain.
This supplies the invariant-localization frame over the slice polynomial ring. -/
theorem exists_frame {R : Type*} [EuclideanDomain R] (x y z : R)
    (h : x*y = z*(z+1)) :
    ∃ a d b c : R, a*b = x ∧ d*c = y ∧ d*b = z ∧ a*c-d*b = 1 := by
  classical
  let g := EuclideanDomain.gcd x z
  by_cases hg : g = 0
  · have hxz : x = 0 ∧ z = 0 := EuclideanDomain.gcd_eq_zero_iff.mp hg
    exact ⟨1, y, 0, 1, by simp [hxz.1], by simp, by simp [hxz.2], by simp⟩
  · obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left x z
    obtain ⟨d, hd⟩ := EuclideanDomain.gcd_dvd_right x z
    change x = g*a at ha
    change z = g*d at hd
    let r := EuclideanDomain.gcdA x z
    let s := EuclideanDomain.gcdB x z
    have hbez : a*r+d*s=1 := by
      apply mul_left_cancel₀ hg
      calc g * (a*r+d*s) = x*r+z*s := by rw [ha, hd]; ring
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab x z).symm
        _ = g*1 := (mul_one g).symm
    have hrel : a*y=d*(z+1) := by
      apply mul_left_cancel₀ hg
      calc g*(a*y) = x*y := by rw [ha]; ring
        _ = z*(z+1) := h
        _ = g*(d*(z+1)) := by rw [hd]; ring
    refine ⟨a,d,g,r*(z+1)+s*y, ?_, ?_, ?_, ?_⟩
    · rw [mul_comm, ← ha]
    · calc d*(r*(z+1)+s*y) = r*(d*(z+1))+d*s*y := by ring
        _ = r*(a*y)+d*s*y := by rw [hrel]
        _ = (a*r+d*s)*y := by ring
        _ = y := by rw [hbez, one_mul]
    · rw [mul_comm, ← hd]
    · calc a*(r*(z+1)+s*y)-d*g = a*r*(z+1)+s*(a*y)-z := by rw [hd]; ring
        _ = (a*r+d*s)*(z+1)-z := by rw [hrel]; ring
        _ = 1 := by rw [hbez]; ring

end ComplexCancellation.BezoutFrame

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Clearing.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Clearing
variable {k S R : Type*} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]

/-- Elements whose denominators can be cleared with a power of a fixed base element. -/
def subalgebra (f : S →ₐ[k] R) (p : S) : Subalgebra k R :=
  { add_mem' := by
      rintro r s ⟨n,a,ha⟩ ⟨m,b,hb⟩
      refine ⟨n+m,p^m*a+p^n*b,?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb,pow_add]
      ring
    carrier := {r | ∃ n : ℕ, ∃ s : S, f p ^ n * r = f s}
    zero_mem' := ⟨0,0,by simp⟩
    one_mem' := ⟨0,1,by simp⟩
    mul_mem' := by
      rintro r s ⟨n,a,ha⟩ ⟨m,b,hb⟩
      refine ⟨n+m,a*b,?_⟩
      rw [map_mul,← ha,← hb,pow_add]
      ring
    algebraMap_mem' c := ⟨0,algebraMap k S c,by simp⟩ }

lemma mem_base (f : S →ₐ[k] R) (p s : S) : f s ∈ subalgebra f p := ⟨0,s,by simp⟩

lemma injective_of_clearing {K : Type*} [CommRing K] [Algebra k K]
    (e : R →ₐ[k] K) (f : S →ₐ[k] R) (p : S)
    (hef : Function.Injective (e.comp f)) (hp : IsLeftRegular (f p))
    (h : subalgebra f p = ⊤) : Function.Injective e := by
  apply (injective_iff_map_eq_zero e).mpr
  intro r hr
  have hm : r ∈ subalgebra f p := by rw [h]; trivial
  obtain ⟨n,s,hs⟩ := hm
  have hz : s = 0 := by
    apply hef
    change e (f s) = e (f 0)
    rw [← hs,map_mul,hr,mul_zero,map_zero,map_zero]
  rw [hz,map_zero] at hs
  exact isLeftRegular_iff_right_eq_zero_of_mul.mp (hp.pow n) r hs

lemma top_of_generators {ι : Type*} (q : MvPolynomial ι k →ₐ[k] R)
    (hq : Function.Surjective q) (f : S →ₐ[k] R) (p : S)
    (hX : ∀ i, q (MvPolynomial.X i) ∈ subalgebra f p) : subalgebra f p = ⊤ := by
  apply top_unique
  intro r hrTop
  clear hrTop
  obtain ⟨r,rfl⟩ := hq r
  induction r using MvPolynomial.induction_on with
  | C c => exact (q.commutes c) ▸ (subalgebra f p).algebraMap_mem c
  | add r s hr hs => rw [map_add]; exact add_mem hr hs
  | mul_X r i hr => rw [map_mul]; exact mul_mem hr (hX i)

end ComplexCancellation.Clearing

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/CylinderShift.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

/-! Polynomial stabilization without division by the distinguished coordinate. -/
namespace ComplexCancellation.Cylinder

variable {R : Type*} [CommRing R]

structure Point (R : Type*) where
  p : R
  s : R
  u : R
  f : R
  j : R

lemma Point.ext {S : Type*} {x y : Point S} (hp : x.p = y.p) (hs : x.s = y.s) (hu : x.u = y.u) (hf : x.f = y.f) (hj : x.j = y.j) : x = y := by
  cases x; cases y; congr

namespace Point

def x (q : Point R) : R := q.s ^ 2 + q.u ^ 3 + q.p ^ 2 * q.f
def equation (q : Point R) : R :=
  q.x ^ 2 * q.f - (1 + 2 * q.s * q.x) * q.j - q.p ^ 2 * q.j ^ 2 - q.p * q.u

def cubicDiff (p u w : R) : R := -3 * u ^ 2 * w + 3 * u * p ^ 2 * w ^ 2 - p ^ 4 * w ^ 3

lemma cubicDiff_spec (p u w : R) :
    (u - p ^ 2 * w) ^ 3 = u ^ 3 + p ^ 2 * cubicDiff p u w := by
  unfold cubicDiff
  ring

lemma cubicDiff_add (p u w z : R) :
    cubicDiff p u w + cubicDiff p (u - p ^ 2 * w) z = cubicDiff p u (w + z) := by
  unfold cubicDiff
  ring

/-- A finite exponential shift fixing `p`, `x`, `y`, `z` and translating `u` by `-p²w`. -/
def shift (q : Point R) (w : R) : Point R :=
  let k := cubicDiff q.p q.u w
  ⟨q.p, q.s + q.p ^ 2 * q.x * k, q.u - q.p ^ 2 * w,
    q.f - (2 * q.s * q.x + 1) * k - q.p ^ 2 * q.x ^ 2 * k ^ 2,
    q.j - q.x ^ 2 * k⟩

@[simp] lemma shift_p (q : Point R) (w : R) : (q.shift w).p = q.p := rfl
@[simp] lemma shift_u (q : Point R) (w : R) : (q.shift w).u = q.u - q.p ^ 2 * w := rfl

@[simp] lemma shift_x (q : Point R) (w : R) : (q.shift w).x = q.x := by
  change (q.s + q.p ^ 2 * q.x * cubicDiff q.p q.u w) ^ 2 +
    (q.u - q.p ^ 2 * w) ^ 3 + q.p ^ 2 *
    (q.f - (2 * q.s * q.x + 1) * cubicDiff q.p q.u w -
      q.p ^ 2 * q.x ^ 2 * cubicDiff q.p q.u w ^ 2) = q.x
  rw [cubicDiff_spec]
  calc
    _ = q.s ^ 2 + q.u ^ 3 + q.p ^ 2 * q.f := by ring
    _ = q.x := rfl

@[simp] lemma shift_zero (q : Point R) : q.shift 0 = q := by
  cases q
  simp [shift, cubicDiff]

lemma shift_add (q : Point R) (w z : R) : (q.shift w).shift z = q.shift (w + z) := by
  have hk := cubicDiff_add q.p q.u w z
  have hx := shift_x q w
  apply Point.ext
  · rfl
  · change (q.s + q.p ^ 2 * q.x * cubicDiff q.p q.u w) +
      q.p ^ 2 * (q.shift w).x * cubicDiff q.p (q.u - q.p ^ 2 * w) z = _
    rw [hx]
    change _ = q.s + q.p ^ 2 * q.x * cubicDiff q.p q.u (w + z)
    rw [← hk]
    ring
  · change q.u - q.p ^ 2 * w - q.p ^ 2 * z = q.u - q.p ^ 2 * (w + z)
    ring
  · change q.f - (2 * q.s * q.x + 1) * cubicDiff q.p q.u w -
      q.p ^ 2 * q.x ^ 2 * cubicDiff q.p q.u w ^ 2 -
      (2 * (q.s + q.p ^ 2 * q.x * cubicDiff q.p q.u w) * (q.shift w).x + 1) *
        cubicDiff q.p (q.u - q.p ^ 2 * w) z -
      q.p ^ 2 * (q.shift w).x ^ 2 * cubicDiff q.p (q.u - q.p ^ 2 * w) z ^ 2 = _
    rw [hx]
    change _ = q.f - (2 * q.s * q.x + 1) * cubicDiff q.p q.u (w + z) -
      q.p ^ 2 * q.x ^ 2 * cubicDiff q.p q.u (w + z) ^ 2
    rw [← hk]
    ring
  · change q.j - q.x ^ 2 * cubicDiff q.p q.u w -
      (q.shift w).x ^ 2 * cubicDiff q.p (q.u - q.p ^ 2 * w) z = _
    rw [hx]
    change _ = q.j - q.x ^ 2 * cubicDiff q.p q.u (w + z)
    rw [← hk]
    ring

lemma shift_equation (q : Point R) (w : R) :
    (q.shift w).equation = q.equation + q.p ^ 3 * w := by
  unfold equation
  rw [shift_x]
  change q.x ^ 2 * (q.f - (2 * q.s * q.x + 1) * cubicDiff q.p q.u w -
      q.p ^ 2 * q.x ^ 2 * cubicDiff q.p q.u w ^ 2) -
    (1 + 2 * (q.s + q.p ^ 2 * q.x * cubicDiff q.p q.u w) * q.x) *
      (q.j - q.x ^ 2 * cubicDiff q.p q.u w) -
    q.p ^ 2 * (q.j - q.x ^ 2 * cubicDiff q.p q.u w) ^ 2 -
    q.p * (q.u - q.p ^ 2 * w) = _
  ring

@[simp] lemma shift_neg_shift (q : Point R) (w : R) : (q.shift w).shift (-w) = q := by
  rw [shift_add, add_neg_cancel, shift_zero]

end Point
end ComplexCancellation.Cylinder

namespace ComplexCancellation.Cylinder
variable {R : Type*} [CommRing R]

structure Frame (R : Type*) where
  p : R
  s : R
  u : R
  m : R

lemma Frame.ext {S : Type*} {x y : Frame S} (hp : x.p = y.p) (hs : x.s = y.s) (hu : x.u = y.u) (hm : x.m = y.m) : x = y := by
  cases x; cases y; congr

namespace Frame

def x₀ (t : Frame R) : R := t.s ^ 2 + t.u ^ 3
def f₁ (t : Frame R) : R := 4 * t.s ^ 2
def f₀ (t : Frame R) : R := (1 + 2 * t.s * t.x₀) * t.m
def j₁ (t : Frame R) : R := 2 * t.s * t.x₀ - 1
def j₀ (t : Frame R) : R := t.x₀ ^ 2 * t.m
def f (t : Frame R) (l : R) : R := t.f₁ * l + t.f₀
def j (t : Frame R) (l : R) : R := t.j₁ * l + t.j₀
def point (t : Frame R) (l : R) : Point R := ⟨t.p, t.s, t.u, t.f l, t.j l⟩
def Q (t : Frame R) (l : R) : R :=
  2 * t.x₀ * t.f l ^ 2 - 2 * t.s * t.f l * t.j l - t.j l ^ 2
def c (t : Frame R) : R := t.Q 0
def q₁ (t : Frame R) : R :=
  4 * t.x₀ * t.f₁ * t.f₀ - 2 * t.s * (t.f₁ * t.j₀ + t.f₀ * t.j₁) - 2 * t.j₁ * t.j₀
def q₂ (t : Frame R) : R :=
  2 * t.x₀ * t.f₁ ^ 2 - 2 * t.s * t.f₁ * t.j₁ - t.j₁ ^ 2
def Q₁ (t : Frame R) (l : R) : R := t.q₁ + t.q₂ * l

lemma Q_expand (t : Frame R) (l : R) : t.Q l = t.c + l * t.Q₁ l := by
  simp only [Q, c, Q₁, q₁, q₂, f, j]
  ring

lemma equation_point (t : Frame R) (l : R) :
    (t.point l).equation = l - t.p * t.u + t.p ^ 2 * t.Q l + t.p ^ 4 * t.f l ^ 3 := by
  have hl : t.x₀ ^ 2 * t.f l - (1 + 2 * t.s * t.x₀) * t.j l = l := by
    unfold f j f₁ f₀ j₁ j₀
    ring
  change (t.s ^ 2 + t.u ^ 3 + t.p ^ 2 * t.f l) ^ 2 * t.f l -
    (1 + 2 * t.s * (t.s ^ 2 + t.u ^ 3 + t.p ^ 2 * t.f l)) * t.j l -
    t.p ^ 2 * t.j l ^ 2 - t.p * t.u = _
  change (t.x₀ + t.p ^ 2 * t.f l) ^ 2 * t.f l -
    (1 + 2 * t.s * (t.x₀ + t.p ^ 2 * t.f l)) * t.j l -
    t.p ^ 2 * t.j l ^ 2 - t.p * t.u = _
  unfold Q
  linear_combination hl

def root (t : Frame R) : R := t.p * t.u - t.p ^ 2 * t.c
def h (t : Frame R) (l w : R) : R :=
  t.u - t.p * t.Q l - t.p ^ 3 * t.f l ^ 3 - t.p ^ 2 * w
def e (t : Frame R) (l w : R) : R := -w - t.p * t.f l ^ 3 - t.Q₁ l * t.h l w

def L (t : Frame R) (z : R) : R := t.root + t.p ^ 3 * z
def W (t : Frame R) (z : R) : R :=
  -z - (t.u - t.p * t.c + t.p ^ 2 * z) * t.Q₁ (t.L z) - t.p * t.f (t.L z) ^ 3

lemma e_certificate (t : Frame R) (l w : R) :
    t.p ^ 3 * t.e l w - (l - t.root) =
    (t.p ^ 2 * t.Q₁ l - 1) * ((t.point l).equation + t.p ^ 3 * w) := by
  rw [equation_point]
  unfold e h root
  rw [Q_expand]
  ring

lemma coordinate_equation (t : Frame R) (z : R) :
    (t.point (t.L z)).equation + t.p ^ 3 * t.W z = 0 := by
  rw [equation_point, Q_expand]
  unfold W L root
  ring

lemma h_coordinates (t : Frame R) (z : R) :
    t.h (t.L z) (t.W z) = t.u - t.p * t.c + t.p ^ 2 * z := by
  unfold h W
  rw [Q_expand]
  unfold L root
  ring

lemma e_coordinates (t : Frame R) (z : R) : t.e (t.L z) (t.W z) = z := by
  unfold e
  rw [h_coordinates]
  unfold W
  ring

end Frame

namespace Point

def frame (q : Point R) : Frame R :=
  ⟨q.p, q.s, q.u, (1 - 2 * q.s * (q.s ^ 2 + q.u ^ 3)) * q.f + 4 * q.s ^ 2 * q.j⟩
def linear (q : Point R) : R :=
  (q.s ^ 2 + q.u ^ 3) ^ 2 * q.f - (1 + 2 * q.s * (q.s ^ 2 + q.u ^ 3)) * q.j

lemma point_frame (q : Point R) : q.frame.point q.linear = q := by
  apply Point.ext
  · rfl
  · rfl
  · rfl
  · change 4 * q.s ^ 2 * q.linear +
      (1 + 2 * q.s * (q.s ^ 2 + q.u ^ 3)) * q.frame.m = q.f
    unfold linear frame
    ring
  · change (2 * q.s * (q.s ^ 2 + q.u ^ 3) - 1) * q.linear +
      (q.s ^ 2 + q.u ^ 3) ^ 2 * q.frame.m = q.j
    unfold linear frame
    ring

end Point
namespace Frame

@[simp] lemma frame_point (t : Frame R) (l : R) : (t.point l).frame = t := by
  apply Frame.ext
  · rfl
  · rfl
  · rfl
  · change (1 - 2 * t.s * t.x₀) * t.f l + 4 * t.s ^ 2 * t.j l = t.m
    unfold f j f₁ f₀ j₁ j₀
    ring

@[simp] lemma linear_point (t : Frame R) (l : R) : (t.point l).linear = l := by
  change t.x₀ ^ 2 * t.f l - (1 + 2 * t.s * t.x₀) * t.j l = l
  unfold f j f₁ f₀ j₁ j₀
  ring

end Frame
end ComplexCancellation.Cylinder

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Determinant.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Determinant
open MvPolynomial

lemma regular_quotient_of_prime {R : Type*} [CommRing R] [IsDomain R]
    {p h : R} (hp : Prime p) (hph : ¬p ∣ h) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {h}) p) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
  obtain ⟨c, hc⟩ := hq
  have hpc : p ∣ c := (hp.dvd_or_dvd (show p ∣ h * c by rw [← hc]; exact dvd_mul_right _ _)).resolve_left hph
  obtain ⟨d, rfl⟩ := hpc
  have hr : r = h * d := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination hc
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hr]
  exact dvd_mul_right _ _

abbrev Poly := MvPolynomial (Fin 5) ℂ
abbrev Base := MvPolynomial (Fin 4) ℂ
abbrev Coeff := MvPolynomial (Fin 3) ℂ
abbrev K₀ := FractionRing Coeff
abbrev K := RatFunc K₀

def relation : Poly := X 0 * X 3 - X 2 * X 1 - 1
abbrev T := Poly ⧸ Ideal.span {relation}
def π : Poly →ₐ[ℂ] T := Ideal.Quotient.mkₐ ℂ _
def a : T := π (X 0)
def d : T := π (X 1)
def b : T := π (X 2)
def c : T := π (X 3)
def u : T := π (X 4)
def v : T := a ^ 3 * b - a ^ 2 * u ^ 3 - d ^ 2

def baseEmbedding : Base →ₐ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ (Polynomial K₀) K).comp
    ((Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ Coeff K₀)).comp
      (finSuccEquiv ℂ 3).toAlgHom)

lemma baseEmbedding_injective : Function.Injective baseEmbedding :=
  (RatFunc.algebraMap_injective K₀).comp
    ((Polynomial.map_injective _ (IsFractionRing.injective Coeff K₀)).comp
      (finSuccEquiv ℂ 3).injective)

lemma baseEmbedding_X_zero : baseEmbedding (X 0) = RatFunc.X := by
  change algebraMap (Polynomial K₀) K
    (Polynomial.map (algebraMap Coeff K₀) ((finSuccEquiv ℂ 3) (X 0))) = _
  rw [finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]

lemma baseEmbedding_X_succ (i : Fin 3) :
    baseEmbedding (X i.succ) = RatFunc.C (algebraMap Coeff K₀ (X i)) := by
  change algebraMap (Polynomial K₀) K
    (Polynomial.map (algebraMap Coeff K₀) ((finSuccEquiv ℂ 3) (X i.succ))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C, RatFunc.algebraMap_C]

def targetValues : Fin 5 → K := ![baseEmbedding (X 1), baseEmbedding (X 2),
  baseEmbedding (X 3), (1 + baseEmbedding (X 3) * baseEmbedding (X 2)) /
    baseEmbedding (X 1), baseEmbedding (X 0)]

def eval : Poly →ₐ[ℂ] K := aeval targetValues

lemma a_field_nonzero : baseEmbedding (X 1) ≠ 0 := by
  intro h
  have hz := baseEmbedding_injective (h.trans (map_zero _).symm)
  exact X_ne_zero (1 : Fin 4) hz

lemma eval_relation : eval relation = 0 := by
  simp only [eval, relation, map_sub, map_mul, map_one, aeval_X]
  simp only [targetValues, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [a_field_nonzero]
  ring

def embedding : T →ₐ[ℂ] K := Ideal.Quotient.liftₐ _ eval (by
  intro r hr
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul, eval_relation, zero_mul])

@[simp] lemma embedding_π (r : Poly) : embedding (π r) = eval r :=
  Ideal.Quotient.lift_mk _ _ _

lemma determinant : a*c - b*d = 1 := by
  have h : π relation = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [relation, map_sub, map_mul, map_one, a, b, c, d, sub_eq_zero] using h

lemma a_regular : IsLeftRegular a := by
  apply regular_quotient_of_prime (MvPolynomial.X_prime (i := 0))
  intro h
  have he := map_dvd (MvPolynomial.eval (fun _ : Fin 5 => (0 : ℂ))) h
  simp [relation] at he

def baseValues : Fin 4 → T := ![u,a,d,b]
def baseMap : Base →ₐ[ℂ] T := aeval baseValues

lemma embedding_baseMap (r : Base) : embedding (baseMap r) = baseEmbedding r := by
  have he : embedding.comp baseMap = baseEmbedding := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [baseMap, baseValues, u, a, d, b, embedding_π, eval, targetValues]
  exact DFunLike.congr_fun he r

lemma baseMap_injective : Function.Injective baseMap := by
  intro r s hrs
  apply baseEmbedding_injective
  rw [← embedding_baseMap, ← embedding_baseMap, hrs]

lemma clears_generator (i : Fin 5) :
    ∃ n : ℕ, ∃ f : Base, a^n * π (X i) = baseMap f := by
  fin_cases i
  · exact ⟨0, X 1, by simp [baseMap, baseValues, a]⟩
  · exact ⟨0, X 2, by simp [baseMap, baseValues, d]⟩
  · exact ⟨0, X 3, by simp [baseMap, baseValues, b]⟩
  · refine ⟨1, 1 + X 3 * X 2, ?_⟩
    simp only [pow_one, map_add, map_one, map_mul, baseMap, aeval_X]
    change a*c = 1+b*d
    linear_combination determinant
  · exact ⟨0, X 0, by simp [baseMap, baseValues, u]⟩

lemma clears (r : T) : ∃ n : ℕ, ∃ f : Base, a^n * r = baseMap f := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {relation}) r
  change ∃ n : ℕ, ∃ f : Base, a^n * π r = baseMap f
  induction r using MvPolynomial.induction_on with
  | C z => refine ⟨0, C z, ?_⟩; simp [baseMap, π]
  | add r s hr hs =>
    obtain ⟨n, f, hf⟩ := hr
    obtain ⟨m, g, hg⟩ := hs
    refine ⟨n+m, X 1 ^ m * f + X 1 ^ n * g, ?_⟩
    simp only [map_add, map_mul, map_pow]
    have hb : baseMap (X 1) = a := by simp [baseMap, baseValues]
    rw [hb, ← hf, ← hg, pow_add]
    ring
  | mul_X r i hr =>
    obtain ⟨n, f, hf⟩ := hr
    obtain ⟨m, g, hg⟩ := clears_generator i
    refine ⟨n+m, f*g, ?_⟩
    rw [map_mul, map_mul, ← hf, ← hg, pow_add]
    ring

lemma embedding_injective : Function.Injective embedding := by
  apply (injective_iff_map_eq_zero embedding).mpr
  intro r hr
  obtain ⟨n, f, hf⟩ := clears r
  have h : baseEmbedding f = 0 := by
    rw [← embedding_baseMap, ← hf, map_mul, hr, mul_zero]
  have hfzero : f = 0 := baseEmbedding_injective (h.trans (map_zero _).symm)
  rw [hfzero, map_zero] at hf
  exact isLeftRegular_iff_right_eq_zero_of_mul.mp (a_regular.pow n) r hf

instance : IsDomain T := Function.Injective.isDomain embedding embedding_injective

end ComplexCancellation.Determinant

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/DifferentialSlice.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.DifferentialSlice
open Polynomial
variable {k K : Type*} [CommRing k] [Field K] [CharZero K] [Algebra k K]

/-- The field of constants of a derivation on a field. -/
def constants (D : Derivation k K K) : Subfield K :=
  { add_mem' := by
      intro r s hr hs
      change D r = 0 at hr
      change D s = 0 at hs
      change D (r+s) = 0
      rw [map_add, hr, hs, add_zero]
    carrier := {r | D r = 0}
    zero_mem' := map_zero D
    one_mem' := D.map_one_eq_zero
    mul_mem' := by
      intro r s hr hs
      change D r = 0 at hr
      change D s = 0 at hs
      change D (r*s) = 0
      rw [Derivation.leibniz, hr, hs, smul_zero, smul_zero, add_zero]
    neg_mem' := by
      intro r hr
      change D r = 0 at hr
      change D (-r) = 0
      rw [map_neg, hr, neg_zero]
    inv_mem' := by
      intro r hr
      change D r = 0 at hr
      change D r⁻¹ = 0
      rw [Derivation.leibniz_inv, hr, smul_zero] }

omit [CharZero K] in
lemma derivative_eval (D : Derivation k K K) {t : K} (ht : D t = 1)
    (p : Polynomial (constants D)) :
    D (aeval t p) = aeval t p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, map_mul, map_natCast,
      aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, ht, smul_eq_mul, nsmul_eq_mul]
    have hc : D (c : K) = 0 := c.property
    change (c:K) * ((n:K) * (t^(n-1) * 1)) + t^n * D (c:K) =
      (c:K) * (n:K) * t^(n-1)
    rw [hc]
    ring

lemma eval_injective (D : Derivation k K K) {t : K} (ht : D t = 1) :
    Function.Injective (aeval t : Polynomial (constants D) →ₐ[constants D] K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hp
    by_cases hdeg : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hdeg] at hp ⊢
      simp only [aeval_C, map_eq_zero] at hp ⊢
      exact hp
    · have hder : p.derivative = 0 := ih p.derivative.natDegree (by rw [← hn]; exact natDegree_derivative_lt hdeg) p.derivative rfl (by
        rw [← derivative_eval D ht, hp, map_zero])
      have hc := eq_C_of_derivative_eq_zero hder
      rw [hc] at hp ⊢
      simp only [aeval_C, map_eq_zero] at hp ⊢
      exact hp

lemma exists_antiderivative {F : Type*} [Field F] [CharZero F] (p : Polynomial F) :
    ∃ q : Polynomial F, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p'+q', by rw [derivative_add, hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial (n+1) (c / (n+1)), ?_⟩
    rw [derivative_monomial]
    have hn : (n:F)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [hn]

lemma nilpotent_is_polynomial (D : Derivation k K K) {t r : K} (ht : D t = 1)
    (hr : ∃ n : ℕ, (D : K → K)^[n] r = 0) :
    ∃ p : Polynomial (constants D), aeval t p = r := by
  obtain ⟨n, hr⟩ := hr
  induction n generalizing r with
  | zero => exact ⟨0, by simpa using hr.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hr
    obtain ⟨p, hp⟩ := ih hr
    obtain ⟨q, hqp⟩ := exists_antiderivative p
    have hq : D (aeval t q) = D r := by
      rw [derivative_eval D ht]
      rw [hqp, hp]
    let c : constants D := ⟨r - aeval t q, by change D (r-aeval t q) = 0; rw [map_sub, hq, sub_self]⟩
    refine ⟨q + C c, ?_⟩
    simp only [map_add, aeval_C]
    change aeval t q + (r - aeval t q) = r
    ring

end ComplexCancellation.DifferentialSlice

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/FactorDerivation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.FactorDerivation
variable {k S R : Type*} [CommRing k] [CommRing S] [CommRing R] [IsDomain R]
  [Algebra k S] [Algebra k R]
variable (f : S →ₐ[k] R) (hf : Function.Injective f)
  (D : Derivation k R R) (c : R) (hc : c ≠ 0)
  (h : ∀ s : S, ∃ t : S, D (f s)=c*f t)
def value (s : S) : S := Classical.choose (h s)
omit [IsDomain R] in
lemma specification (s : S) : D (f s)=c*f (value f D c h s) := Classical.choose_spec (h s)
include hf hc in
lemma value_add (s t : S) : value f D c h (s+t)=value f D c h s+value f D c h t := by
  apply hf
  apply mul_left_cancel₀ hc
  rw [← specification,map_add,map_add,map_add,mul_add,← specification,← specification]
include hf hc in
lemma value_smul (a : k) (s : S) : value f D c h (a • s)=a • value f D c h s := by
  apply hf
  apply mul_left_cancel₀ hc
  rw [← specification,map_smul,Derivation.map_smul,map_smul,mul_smul_comm,← specification]
include hf hc in
lemma value_mul (s t : S) :
    value f D c h (s*t)=s*value f D c h t+t*value f D c h s := by
  apply hf
  apply mul_left_cancel₀ hc
  rw [← specification,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    specification f D c h s,specification f D c h t,map_add,map_mul,map_mul]
  ring
def derivation : Derivation k S S where
  toLinearMap := {
    toFun := value f D c h
    map_add' := value_add f hf D c hc h
    map_smul' := value_smul f hf D c hc h }
  map_one_eq_zero' := by
    apply hf
    apply mul_left_cancel₀ hc
    change c*f (value f D c h 1)=c*f 0
    rw [← specification,map_one,Derivation.map_one_eq_zero,map_zero,mul_zero]
  leibniz' s t := by
    exact value_mul f hf D c hc h s t
lemma apply_spec (s : S) : D (f s)=c*f (derivation f hf D c hc h s) := specification f D c h s
end ComplexCancellation.FactorDerivation

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/FractionDerivation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.FractionDerivation
variable {k R K : Type*} [CommRing k] [CommRing R] [Field K]
  [Algebra k R] [Algebra R K] [IsFractionRing R K] [Algebra k K] [IsScalarTower k R K]

open TrivSqZeroExt

def dualMap (D : Derivation k R R) : R →ₐ[k] TrivSqZeroExt K K where
  toFun r := inl (algebraMap R K r) + inr (algebraMap R K (D r))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' := by
    intro r s
    apply TrivSqZeroExt.ext <;>
      simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr,
        map_add, add_zero, zero_add]
  map_mul' := by
    intro r s
    apply TrivSqZeroExt.ext <;>
      simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr,
        fst_mul, snd_mul, add_zero, zero_add, Derivation.leibniz,
        smul_eq_mul, map_add, map_mul, op_smul_eq_mul, mul_comm]
  commutes' r := by
    apply TrivSqZeroExt.ext <;>
      simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr,
        algebraMap_eq_inl', Derivation.map_algebraMap, map_zero, add_zero,
        ← IsScalarTower.algebraMap_apply k R K]

omit [IsFractionRing R K] in
@[simp] lemma dualMap_fst (D : Derivation k R R) (r : R) :
    fst (dualMap D r : TrivSqZeroExt K K) = algebraMap R K r := by
  simp only [dualMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, fst_add, fst_inl, fst_inr, add_zero]

omit [IsFractionRing R K] in
@[simp] lemma dualMap_snd (D : Derivation k R R) (r : R) :
    snd (dualMap D r : TrivSqZeroExt K K) = algebraMap R K (D r) := by
  simp only [dualMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, snd_add, snd_inl, snd_inr, zero_add]

def dualLift (D : Derivation k R R) : K →ₐ[k] TrivSqZeroExt K K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors R) (S := K) (f := dualMap D) (by
    intro y
    apply isUnit_iff_isUnit_fst.mpr
    rw [dualMap_fst]
    exact IsLocalization.map_units K y)

lemma dualLift_algebraMap (D : Derivation k R R) (r : R) :
    dualLift D (algebraMap R K r) = dualMap D r :=
  IsLocalization.lift_eq _ r

lemma dualLift_fst (D : Derivation k R R) (z : K) : fst (dualLift D z) = z := by
  have h : (fstHom k K K).comp (dualLift D) = AlgHom.id k K := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, dualLift_algebraMap, AlgHom.id_apply]
    exact dualMap_fst D r
  exact DFunLike.congr_fun h z

def extend (D : Derivation k R R) : Derivation k K K :=
  Derivation.mk' (((sndHom K K).restrictScalars k).comp (dualLift D).toLinearMap) (by
    intro x y
    change snd (dualLift D (x*y)) = x * snd (dualLift D y) + y * snd (dualLift D x)
    rw [map_mul, snd_mul, dualLift_fst, dualLift_fst]
    simp only [smul_eq_mul, op_smul_eq_mul, mul_comm])

@[simp] lemma extend_algebraMap (D : Derivation k R R) (r : R) :
    extend D (algebraMap R K r) = algebraMap R K (D r) := by
  change snd (dualLift D (algebraMap R K r)) = _
  rw [dualLift_algebraMap]
  exact dualMap_snd D r

lemma iterate_algebraMap (D : Derivation k R R) (r : R) (n : ℕ) :
    (extend D : K → K)^[n] (algebraMap R K r) = algebraMap R K ((D : R → R)^[n] r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, extend_algebraMap,
      Function.iterate_succ_apply']

end ComplexCancellation.FractionDerivation

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/GradedLND.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.GradedLND
open DirectSum
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (G : ℤ → Submodule k R) [GradedAlgebra G]

abbrev proj (i : ℤ) : R →ₗ[k] R := GradedAlgebra.proj G i

lemma proj_mem (i : ℤ) (r : R) : proj G i r ∈ G i :=
  (decompose G r i).property

lemma proj_of_mem {r : R} {i : ℤ} (hr : r ∈ G i) : proj G i r = r :=
  decompose_of_mem_same G hr

lemma proj_of_mem_ne {r : R} {i j : ℤ} (hr : r ∈ G i) (hne : i ≠ j) :
    proj G j r = 0 := decompose_of_mem_ne G hr hne

lemma proj_mul_left {r : R} {i : ℤ} (hr : r ∈ G i) (s : R) (j : ℤ) :
    proj G (i+j) (r*s) = r * proj G j s :=
  coe_decompose_mul_add_of_left_mem G hr

lemma proj_mul_right (r : R) {s : R} {j : ℤ} (hs : s ∈ G j) (i : ℤ) :
    proj G (i+j) (r*s) = proj G i r * s :=
  coe_decompose_mul_add_of_right_mem G hs

/-- The shift-j component of a linear map, on an arbitrary ℤ-graded algebra. -/
def componentLinear (D : R →ₗ[k] R) (j : ℤ) : R →ₗ[k] R :=
  (DirectSum.toModule k ℤ R (fun i =>
    ((proj G (i+j)).comp D).comp (G i).subtype)).comp
    (DirectSum.decomposeAlgEquiv G).toLinearMap

lemma componentLinear_of_mem (D : R →ₗ[k] R) (j : ℤ) {r : R} {i : ℤ}
    (hr : r ∈ G i) : componentLinear G D j r = proj G (i+j) (D r) := by
  change DirectSum.toModule k ℤ R _ (decompose G r) = _
  rw [decompose_of_mem G hr]
  change DirectSum.toModule k ℤ R (fun t =>
    ((proj G (t+j)).comp D).comp (G t).subtype)
      (DirectSum.lof k ℤ (fun t => G t) i ⟨r, hr⟩) = _
  rw [DirectSum.toModule_lof]
  rfl

lemma componentLinear_leibniz (D : Derivation k R R) (j : ℤ) (r s : R) :
    componentLinear G D.toLinearMap j (r*s) =
      r * componentLinear G D.toLinearMap j s + s * componentLinear G D.toLinearMap j r := by
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | @homogeneous i r =>
    induction s using DirectSum.Decomposition.inductionOn G with
    | zero => simp
    | @homogeneous h s =>
      rw [componentLinear_of_mem G D.toLinearMap j (SetLike.GradedMul.mul_mem r.2 s.2),
        componentLinear_of_mem G D.toLinearMap j s.2,
        componentLinear_of_mem G D.toLinearMap j r.2]
      simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add]
      rw [show i+h+j = i+(h+j) by omega, proj_mul_left G r.2]
      rw [show i+(h+j) = h+(i+j) by omega, proj_mul_left G s.2]
    | add s t hs ht => simp only [mul_add, map_add, hs, ht, add_mul]; abel
  | add r t hr ht => simp only [add_mul, map_add, hr, ht, mul_add]; abel

def component (D : Derivation k R R) (j : ℤ) : Derivation k R R :=
  Derivation.mk' (componentLinear G D.toLinearMap j) (by
    intro r s
    simpa only [smul_eq_mul] using componentLinear_leibniz G D j r s)

lemma component_of_mem (D : Derivation k R R) (j : ℤ) {r : R} {i : ℤ}
    (hr : r ∈ G i) : component G D j r = proj G (i+j) (D r) :=
  componentLinear_of_mem G D.toLinearMap j hr

lemma component_homogeneous (D : Derivation k R R) (j : ℤ) {r : R} {i : ℤ}
    (hr : r ∈ G i) : component G D j r ∈ G (i+j) := by
  rw [component_of_mem G D j hr]
  exact proj_mem G _ _

/-- The increasing filtration associated to an integer grading. -/
def filtration (d : ℤ) : Submodule k R := ⨆ i : {i : ℤ // i ≤ d}, G i

omit [GradedAlgebra G] in
lemma mem_filtration {r : R} {i d : ℤ} (hr : r ∈ G i) (hid : i ≤ d) :
    r ∈ filtration G d := Submodule.mem_iSup_of_mem ⟨i, hid⟩ hr

omit [GradedAlgebra G] in
lemma filtration_mono {d e : ℤ} (h : d ≤ e) : filtration G d ≤ filtration G e := by
  apply iSup_le
  intro i
  exact fun r hr => mem_filtration G hr (i.2.trans h)

lemma proj_filtration {r : R} {d i : ℤ} (hr : r ∈ filtration G d) (hdi : d < i) :
    proj G i r = 0 := by
  refine Submodule.iSup_induction (fun t : {i : ℤ // i ≤ d} => G t)
    (motive := fun r => proj G i r = 0) hr ?_ ?_ ?_
  · intro t r hr
    exact proj_of_mem_ne G hr (by have ht := t.2; omega)
  · exact map_zero _
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

lemma exists_filtration (r : R) : ∃ d, r ∈ filtration G d := by
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | @homogeneous i r => exact ⟨i, mem_filtration G r.2 le_rfl⟩
  | add r s hr hs =>
    obtain ⟨d, hd⟩ := hr
    obtain ⟨e, he⟩ := hs
    exact ⟨max d e, Submodule.add_mem _
      (filtration_mono G (le_max_left d e) hd) (filtration_mono G (le_max_right d e) he)⟩

def ShiftBound (D : Derivation k R R) (j : ℤ) : Prop :=
  ∀ i r, r ∈ G i → D r ∈ filtration G (i+j)

omit [GradedAlgebra G] in
lemma map_filtration {D : Derivation k R R} {j : ℤ} (hD : ShiftBound G D j)
    {r : R} {d : ℤ} (hr : r ∈ filtration G d) : D r ∈ filtration G (d+j) := by
  refine Submodule.iSup_induction (fun t : {i : ℤ // i ≤ d} => G t)
    (motive := fun r => D r ∈ filtration G (d+j)) hr ?_ ?_ ?_
  · intro i r hr
    exact filtration_mono G (by have ht := i.2; omega) (hD i r hr)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb

lemma top_map {D : Derivation k R R} {j : ℤ} (hD : ShiftBound G D j)
    {r : R} {d : ℤ} (hr : r ∈ filtration G d) :
    proj G (d+j) (D r) = component G D j (proj G d r) := by
  refine Submodule.iSup_induction (fun t : {i : ℤ // i ≤ d} => G t)
    (motive := fun r => proj G (d+j) (D r) = component G D j (proj G d r))
    hr ?_ ?_ ?_
  · intro i r hr
    by_cases hi : (i : ℤ) = d
    · have hr' : r ∈ G d := hi ▸ hr
      rw [proj_of_mem G hr', component_of_mem G D j hr']
    · have hid : (i : ℤ) < d := lt_of_le_of_ne i.2 hi
      rw [proj_of_mem_ne G hr hi, map_zero]
      exact proj_filtration G (hD i r hr) (by omega)
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb]

lemma iterate_top {D : Derivation k R R} {j : ℤ} (hD : ShiftBound G D j)
    {r : R} {i : ℤ} (hr : r ∈ G i) (n : ℕ) :
    (D : R → R)^[n] r ∈ filtration G (i+n*j) ∧
    proj G (i+n*j) ((D : R → R)^[n] r) = ((component G D j : R → R)^[n] r) := by
  induction n with
  | zero => simpa using And.intro (mem_filtration G hr le_rfl) (proj_of_mem G hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hn : i+(↑(n+1) : ℤ)*j = (i+n*j)+j := by push_cast; ring
    rw [hn]
    exact ⟨map_filtration G hD ih.1, (top_map G hD ih.1).trans (congrArg _ ih.2)⟩

/-- Local nilpotence survives passage to the highest homogeneous component,
including for gradings with negative degrees. -/
lemma component_locallyNilpotent {D : Derivation k R R} {j : ℤ}
    (hD : ShiftBound G D j) (hln : ∀ r : R, ∃ n : ℕ, (D : R → R)^[n] r = 0) :
    ∀ r : R, ∃ n : ℕ, (component G D j : R → R)^[n] r = 0 := by
  intro r
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => exact ⟨0, rfl⟩
  | @homogeneous i r =>
    obtain ⟨n, hn⟩ := hln r
    refine ⟨n, ?_⟩
    have h := (iterate_top G hD r.2 n).2
    rw [hn, map_zero] at h
    exact h.symm
  | add r s hr hs =>
    obtain ⟨n, hn⟩ := hr
    obtain ⟨m, hm⟩ := hs
    let E := (component G D j).toLinearMap
    change (E : R → R)^[n] r = 0 at hn
    change (E : R → R)^[m] s = 0 at hm
    refine ⟨n+m, ?_⟩
    change (E : R → R)^[n+m] (r+s) = 0
    rw [← Module.End.pow_apply, map_add]
    have hnr : (E ^ (n+m)) r = 0 := by
      rw [Module.End.pow_apply, Nat.add_comm, Function.iterate_add_apply, hn]
      simpa only [Module.End.pow_apply] using (E ^ m).map_zero
    have hms : (E ^ (n+m)) s = 0 := by
      rw [Module.End.pow_apply, Function.iterate_add_apply, hm]
      simpa only [Module.End.pow_apply] using (E ^ n).map_zero
    rw [hnr, hms, add_zero]

lemma eq_zero_of_projections {r : R} (h : ∀ i, proj G i r = 0) : r = 0 := by
  apply (DirectSum.decompose G).injective
  ext i
  simpa [proj] using h i

lemma mem_filtration_iff {r : R} {d : ℤ} :
    r ∈ filtration G d ↔ ∀ i, d < i → proj G i r = 0 := by
  constructor
  · exact fun hr i hi => proj_filtration G hr hi
  · intro h
    classical
    rw [← DirectSum.sum_support_decompose G r]
    apply Submodule.sum_mem
    intro i hi
    by_cases hid : i ≤ d
    · exact mem_filtration G (proj_mem G i r) hid
    · have hz := h i (lt_of_not_ge hid)
      change proj G i r ∈ filtration G d
      rw [hz]
      exact Submodule.zero_mem _

lemma shiftBound_of_components {D : Derivation k R R} {j : ℤ}
    (hD : ∀ e, j < e → component G D e = 0) : ShiftBound G D j := by
  intro i r hr
  apply (mem_filtration_iff G).mpr
  intro b hb
  have h := DFunLike.congr_fun (hD (b-i) (by omega)) r
  rw [component_of_mem G D (b-i) hr] at h
  simpa only [add_sub_cancel, Derivation.zero_apply] using h

lemma component_exists {D : Derivation k R R} (hD : D ≠ 0) :
    ∃ j, component G D j ≠ 0 := by
  by_contra h
  push Not at h
  apply hD
  apply Derivation.ext
  intro r
  change D r = 0
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => exact map_zero D
  | @homogeneous i r =>
    apply eq_zero_of_projections G
    intro j
    have he := DFunLike.congr_fun (h (j-i)) (r : R)
    rw [component_of_mem G D (j-i) r.2] at he
    simpa only [add_sub_cancel, Derivation.zero_apply] using he
  | add r s hr hs => rw [map_add, hr, hs, add_zero]

lemma homogeneous_generators [Algebra.FiniteType k R] :
    ∃ s : Finset R, Algebra.adjoin k (s : Set R) = ⊤ ∧
      ∀ r ∈ s, ∃ i, r ∈ G i := by
  classical
  obtain ⟨F, hF⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let ι₀ := Σ (r : F), (DirectSum.decompose G r.1).support
  let v (i : ι₀) : R := (DirectSum.decompose G i.1 i.2).1
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · rw [← top_le_iff, ← hF, Algebra.adjoin_le_iff]
    intro r hr
    rw [← DirectSum.sum_support_decompose G r]
    apply sum_mem
    intro i hi
    exact Algebra.subset_adjoin (by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨⟨⟨r, hr⟩, i, hi⟩, rfl⟩)
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i.2, (DirectSum.decompose G i.1 i.2).property⟩

lemma component_bounded [Algebra.FiniteType k R] (D : Derivation k R R) :
    ∃ J : ℤ, ∀ j, component G D j ≠ 0 → j ≤ J := by
  classical
  obtain ⟨s, hs, hg⟩ := homogeneous_generators G
  choose deg hdeg using fun r : s => hg r r.2
  choose bound hbound using fun r : s => exists_filtration G (D r)
  have hfinite : (Set.range (fun r : s => bound r - deg r)).Finite := Set.finite_range _
  obtain ⟨J, hJ⟩ := hfinite.bddAbove
  refine ⟨J, ?_⟩
  intro j hj
  by_contra h
  apply hj
  apply Derivation.ext_of_adjoin_eq_top (s : Set R) hs
  intro r hr
  have hbound' := hJ (Set.mem_range_self (⟨r, hr⟩ : s))
  rw [component_of_mem G D j (hdeg ⟨r, hr⟩)]
  exact proj_filtration G (hbound ⟨r, hr⟩) (by omega)

/-- Every nonzero locally nilpotent derivation of a finite type graded algebra
has a nonzero highest component, itself locally nilpotent. -/
theorem highest [Algebra.FiniteType k R] (D : Derivation k R R) (hD : D ≠ 0)
    (hln : ∀ r : R, ∃ n : ℕ, (D : R → R)^[n] r = 0) :
    ∃ j, component G D j ≠ 0 ∧ ShiftBound G D j ∧
      ∀ r : R, ∃ n : ℕ, (component G D j : R → R)^[n] r = 0 := by
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd
    (component_bounded G D) (component_exists G hD)
  have hb : ShiftBound G D j := shiftBound_of_components G (by
    intro e he
    by_contra h
    exact (not_le_of_gt he) (hmax e h))
  exact ⟨j, hj, hb, component_locallyNilpotent G hb hln⟩

end ComplexCancellation.GradedLND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/GradedMap.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.GradedMap
open MvPolynomial
variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
lemma mvpolynomial {ι : Type*} (G : ℤ → Submodule k R) [GradedAlgebra G]
    (w : ι → ℤ) (f : MvPolynomial ι k →ₐ[k] R)
    (hX : ∀ i, f (X i) ∈ G (w i)) {p : MvPolynomial ι k} {e : ℤ}
    (hp : IsWeightedHomogeneous w p e) : f p ∈ G e := by
  classical
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact (G e).zero_mem
  | add p q hp hq ihp ihq => rw [map_add]; exact add_mem ihp ihq
  | monomial d a hd =>
    rw [monomial_eq,map_mul,MvPolynomial.C_eq_algebraMap,AlgHom.commutes,← Algebra.smul_def]
    apply (G e).smul_mem
    rw [Finsupp.prod,map_prod]
    simp only [map_pow]
    have ht := SetLike.prod_pow_mem_graded G w (fun i => f (X i)) (F := d.support) (fun i => d i) (fun i _ => hX i)
    convert ht using 1
    rw [← hd,Finsupp.weight_apply,Finsupp.sum]

lemma projection (G : ℤ → Submodule k R) (H : ℤ → Submodule k S)
    [GradedAlgebra G] [GradedAlgebra H] (f : R →ₐ[k] S)
    (hf : ∀ e r, r ∈ G e → f r ∈ H e) (e : ℤ) (r : R) :
    f (GradedAlgebra.proj G e r)=GradedAlgebra.proj H e (f r) := by
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => simp only [map_zero]
  | @homogeneous i r =>
    by_cases hi : i=e
    · subst i
      rw [show GradedAlgebra.proj G e (r : R)=r from DirectSum.decompose_of_mem_same G r.2,
        show GradedAlgebra.proj H e (f r)=f r from DirectSum.decompose_of_mem_same H (hf e r r.2)]
    · rw [show GradedAlgebra.proj G e (r : R)=0 from DirectSum.decompose_of_mem_ne G r.2 hi,
        show GradedAlgebra.proj H e (f r)=0 from DirectSum.decompose_of_mem_ne H (hf i r r.2) hi,map_zero]
  | add r s hr hs => simp only [map_add,hr,hs]
lemma reflect (G : ℤ → Submodule k R) (H : ℤ → Submodule k S)
    [GradedAlgebra G] [GradedAlgebra H] (f : R →ₐ[k] S)
    (hf : Function.Injective f) (hm : ∀ e r, r ∈ G e → f r ∈ H e)
    {e : ℤ} {r : R} (hr : f r ∈ H e) : r ∈ G e := by
  have he : GradedAlgebra.proj G e r=r := by
    apply hf
    rw [projection G H f hm,show GradedAlgebra.proj H e (f r)=f r from DirectSum.decompose_of_mem_same H hr]
  rw [← he]
  exact (DirectSum.decompose G r e).property
end ComplexCancellation.GradedMap

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/HighestWeight.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.SL2
variable {R : Type*} [AddCommGroup R] [Module ℂ R]

/-- A highest weight vector in a locally finite sl₂ representation has nonnegative
weight. Only local nilpotence of the lowering operator on this vector is needed. -/
lemma no_negative_highest (δ η H : R →ₗ[ℂ] R)
    (hcomm : ∀ r, δ (η r) - η (δ r) = H r)
    (hlower : ∀ r, H (η r) = η (H r) - (2 : ℂ) • η r)
    (r : R) (w : ℤ) (hw : w < 0) (hδ : δ r = 0)
    (hH : H r = (w : ℂ) • r) (hη : ∃ n : ℕ, (η : R → R)^[n] r = 0) : r = 0 := by
  have hweight : ∀ n : ℕ, H ((η : R → R)^[n] r) =
      ((w : ℂ) - 2 * n) • ((η : R → R)^[n] r) := by
    intro n
    induction n with
    | zero => simpa using hH
    | succ n ih =>
      rw [Function.iterate_succ_apply', hlower, ih, map_smul]
      rw [← sub_smul]
      congr 1
      push_cast
      ring
  have hraise : ∀ n : ℕ, δ ((η : R → R)^[n+1] r) =
      (((n+1 : ℕ) : ℂ) * ((w : ℂ) - n)) • ((η : R → R)^[n] r) := by
    intro n
    induction n with
    | zero =>
      have hh := hcomm r
      simpa [hδ, hH] using (sub_eq_iff_eq_add.mp hh)
    | succ n ih =>
      rw [Function.iterate_succ_apply', sub_eq_iff_eq_add.mp (hcomm _)]
      rw [hweight, ih, map_smul]
      rw [← Function.iterate_succ_apply' η n r, ← add_smul]
      congr 1
      push_cast
      ring
  by_contra hr
  obtain ⟨n, hn⟩ := hη
  have nz : ∀ n : ℕ, (η : R → R)^[n] r ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hr
    | succ n ih =>
      intro hh
      have he := hraise n
      rw [hh, map_zero] at he
      have hc : ((↑(n+1) : ℂ) * ((w : ℂ) - n)) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero n
        · intro hh
          have hw' : (w : ℂ) = (n : ℂ) := sub_eq_zero.mp hh
          have heq : w = (n : ℤ) := by exact_mod_cast hw'
          omega
      exact ih ((smul_eq_zero.mp he.symm).resolve_left hc)
  exact nz n hn

end ComplexCancellation.SL2

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Intertwining.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.DerivationIntertwining
variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
def subalgebra (f : R →ₐ[k] S) (D : Derivation k R R) (E : Derivation k S S) : Subalgebra k R :=
  { add_mem' := by
      intro r s hr hs
      change E (f r)=f (D r) at hr
      change E (f s)=f (D s) at hs
      change E (f (r+s))=f (D (r+s))
      rw [map_add,map_add,hr,hs,map_add,map_add]
    carrier := {r | E (f r)=f (D r)}
    algebraMap_mem' a := by
      change E (f (algebraMap k R a))=f (D (algebraMap k R a))
      rw [f.commutes,E.map_algebraMap,D.map_algebraMap,map_zero]
    mul_mem' := by
      intro r s hr hs
      change E (f r)=f (D r) at hr
      change E (f s)=f (D s) at hs
      change E (f (r*s))=f (D (r*s))
      rw [map_mul,Derivation.leibniz,Derivation.leibniz,hr,hs,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul] }
lemma mvPolynomial (f : R →ₐ[k] S) (D : Derivation k R R) (E : Derivation k S S)
    {ι : Type*} (q : MvPolynomial ι k →ₐ[k] R) (p : MvPolynomial ι k)
    (hX : ∀ i, E (f (q (MvPolynomial.X i)))=f (D (q (MvPolynomial.X i)))) : E (f (q p))=f (D (q p)) := by
  change q p ∈ subalgebra f D E
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap,q.commutes]; exact (subalgebra f D E).algebraMap_mem c
  | add r s hr hs => rw [map_add]; exact add_mem hr hs
  | mul_X r i hr => rw [map_mul]; exact mul_mem hr (hX i)
end ComplexCancellation.DerivationIntertwining

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/LaurentDerivation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LaurentDerivation
open LaurentPolynomial
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
def linear (D : Derivation k R R) : LaurentPolynomial R →ₗ[k] LaurentPolynomial R :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap D.toLinearMap ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
@[simp] lemma linear_single (D : Derivation k R R) (n : ℤ) (r : R) :
    linear D (C r*T n)=C (D r)*T n := by
  rw [← single_eq_C_mul_T,← single_eq_C_mul_T]
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapRange D (map_zero D) (Finsupp.single n r)=Finsupp.single n (D r)
  exact Finsupp.mapRange_single
lemma linear_mul (D : Derivation k R R) (r s : LaurentPolynomial R) :
    linear D (r*s)=r*linear D s+s*linear D r := by
  induction r using LaurentPolynomial.induction_on' with
  | add r s hr hs => simp only [add_mul,map_add,hr,hs]; ring
  | C_mul_T n a =>
    induction s using LaurentPolynomial.induction_on' with
    | add r s hr hs => simp only [mul_add,map_add,hr,hs]; ring
    | C_mul_T m b =>
      have he : C a*T n*(C b*T m)=C (a*b)*T (n+m) := by rw [map_mul,T_add]; ring
      rw [he,linear_single,linear_single,linear_single,Derivation.leibniz,
        map_add,smul_eq_mul,smul_eq_mul,map_mul,map_mul,T_add]
      ring

def extension (D : Derivation k R R) : Derivation k (LaurentPolynomial R) (LaurentPolynomial R) :=
  Derivation.mk' (linear D) (by intro r s; exact linear_mul D r s)
@[simp] lemma extension_monomial (D : Derivation k R R) (n : ℤ) (r : R) :
    extension D (C r*T n)=C (D r)*T n := linear_single D n r
@[simp] lemma extension_C (D : Derivation k R R) (r : R) : extension D (C r)=C (D r) := by
  simpa using extension_monomial D 0 r
@[simp] lemma extension_T (D : Derivation k R R) (n : ℤ) : extension D (T n)=0 := by
  simpa using extension_monomial D n 1
lemma iterate_monomial (D : Derivation k R R) (n : ℤ) (r : R) (i : ℕ) :
    (extension D : LaurentPolynomial R → LaurentPolynomial R)^[i] (C r*T n)=
      C ((D : R → R)^[i] r)*T n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,extension_monomial,Function.iterate_succ_apply']
lemma locallyNilpotent (D : Derivation k R R)
    (hD : ∀ r : R, ∃ n, (D : R → R)^[n] r=0) :
    ∀ p : LaurentPolynomial R, ∃ n,
      (extension D : LaurentPolynomial R → LaurentPolynomial R)^[n] p=0 := by
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨m,hm⟩ := hq
    refine ⟨n+m,?_⟩
    have hp' : (extension D : LaurentPolynomial R → LaurentPolynomial R)^[n+m] p=0 := by
      rw [Nat.add_comm,Function.iterate_add_apply,hn]
      simpa only [Module.End.pow_apply, Derivation.coeFn_coe] using ((extension D).toLinearMap ^ m).map_zero
    have hq' : (extension D : LaurentPolynomial R → LaurentPolynomial R)^[n+m] q=0 := by
      rw [Function.iterate_add_apply,hm]
      simpa only [Module.End.pow_apply, Derivation.coeFn_coe] using ((extension D).toLinearMap ^ n).map_zero
    have he := ((extension D).toLinearMap ^ (n+m)).map_add p q
    simpa only [Module.End.pow_apply, Derivation.coeFn_coe,hp',hq',add_zero] using he
  | C_mul_T n r =>
    obtain ⟨m,hm⟩ := hD r
    exact ⟨m,by rw [iterate_monomial,hm,map_zero,zero_mul]⟩
end ComplexCancellation.LaurentDerivation

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Orbit.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

/-! Orbit polynomials and exponentiation of locally nilpotent derivations. -/
namespace ComplexCancellation.LND
open Polynomial

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Local nilpotence, allowing the bound zero for the zero element. -/
def LocallyNilpotent (D : Derivation k R R) : Prop :=
  ∀ r : R, ∃ n : ℕ, (D : R → R)^[n] r = 0

lemma iterate_zero (D : Derivation k R R) (n : ℕ) : (D : R → R)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma iterate_eq_zero_of_le (D : Derivation k R R) {r : R} {n m : ℕ}
    (h : (D : R → R)^[n] r = 0) (hnm : n ≤ m) : (D : R → R)^[m] r = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm, Function.iterate_add_apply, h, iterate_zero]

lemma iterate_add (D : Derivation k R R) (n : ℕ) (r s : R) :
    (D : R → R)^[n] (r + s) = (D : R → R)^[n] r + (D : R → R)^[n] s := by
  simpa only [Module.End.pow_apply, Derivation.coeFn_coe] using
    (D.toLinearMap ^ n).map_add r s

lemma iterate_smul (D : Derivation k R R) (n : ℕ) (c : k) (r : R) :
    (D : R → R)^[n] (c • r) = c • (D : R → R)^[n] r := by
  simpa only [Module.End.pow_apply, Derivation.coeFn_coe] using
    (D.toLinearMap ^ n).map_smul c r

lemma iterate_leibniz (D : Derivation k R R) (n : ℕ) (r s : R) :
    (D : R → R)^[n] (r * s) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        n.choose ij.1 • ((D : R → R)^[ij.1] r * (D : R → R)^[ij.2] s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_antidiagonal_choose_succ_nsmul
        (fun i j => (D : R → R)^[i] r * (D : R → R)^[j] s) n]
    simp only [map_nsmul, Derivation.leibniz, smul_eq_mul, nsmul_add,
      Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro ij hij
      rw [Function.iterate_succ_apply']
    · apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hij
      have hij' : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hchoose : n.choose i = n.choose j := by
        exact Nat.choose_symm_of_eq_add hij'.symm
      rw [Function.iterate_succ_apply', hchoose, mul_comm]

lemma orbit_support_finite (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) :
    (Function.support (fun n : ℕ => ((n.factorial : k)⁻¹) • (D : R → R)^[n] r)).Finite := by
  obtain ⟨m, hm⟩ := hD r
  apply (Set.finite_Iio m).subset
  intro n hn
  change n < m
  by_contra h
  have he := iterate_eq_zero_of_le D hm (by omega : m ≤ n)
  exact hn (by simp [he])

noncomputable def orbit (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) : R[X] :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun n : ℕ => ((n.factorial : k)⁻¹) • (D : R → R)^[n] r)
      (orbit_support_finite D hD r)))

@[simp] lemma orbit_coeff (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) (n : ℕ) :
    (orbit D hD r).coeff n = ((n.factorial : k)⁻¹) • (D : R → R)^[n] r := by
  rfl

@[simp] lemma orbit_coeff_zero (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) :
    (orbit D hD r).coeff 0 = r := by simp

@[simp] lemma orbit_coeff_one (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) :
    (orbit D hD r).coeff 1 = D r := by simp

lemma inv_factorial_choose [CharZero k] {n i j : ℕ} (h : i + j = n) :
    ((n.factorial : k)⁻¹) * (n.choose i : k) =
      ((i.factorial : k)⁻¹) * ((j.factorial : k)⁻¹) := by
  have hi : i ≤ n := by omega
  rw [Nat.cast_choose k hi, show n - i = j by omega]
  have hn : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

lemma orbit_mul [CharZero k] (D : Derivation k R R) (hD : LocallyNilpotent D) (r s : R) :
    orbit D hD (r * s) = orbit D hD r * orbit D hD s := by
  ext n
  rw [orbit_coeff, Polynomial.coeff_mul, iterate_leibniz, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  rw [orbit_coeff, orbit_coeff]
  have hij' : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_factorial_choose hij',
    smul_mul_smul_comm]

lemma orbit_add (D : Derivation k R R) (hD : LocallyNilpotent D) (r s : R) :
    orbit D hD (r + s) = orbit D hD r + orbit D hD s := by
  ext n
  simp [smul_add]

lemma orbit_algebraMap (D : Derivation k R R) (hD : LocallyNilpotent D) (c : k) :
    orbit D hD (algebraMap k R c) = C (algebraMap k R c) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [Function.iterate_succ_apply, D.map_algebraMap]

noncomputable def orbitHom [CharZero k] (D : Derivation k R R) (hD : LocallyNilpotent D) : R →ₐ[k] R[X] where
  toFun := orbit D hD
  map_zero' := by ext; simp
  map_one' := by simpa using orbit_algebraMap D hD 1
  map_add' := orbit_add D hD
  map_mul' := orbit_mul D hD
  commutes' := orbit_algebraMap D hD

lemma orbit_injective (D : Derivation k R R) (hD : LocallyNilpotent D) :
    Function.Injective (orbit D hD) := by
  intro r s hes
  simpa using congrArg (fun p : R[X] => p.coeff 0) hes

lemma orbit_degree_le_one (D : Derivation k R R) (hD : LocallyNilpotent D) {r : R}
    (hr : D (D r) = 0) : (orbit D hD r).natDegree ≤ 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [orbit_coeff, iterate_eq_zero_of_le D (n := 2) hr (by omega), smul_zero]

lemma orbit_constant_iff (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) :
    orbit D hD r = C r ↔ D r = 0 := by
  constructor
  · intro h
    simpa using congrArg (fun p : R[X] => p.coeff 1) h
  · intro h
    ext n
    cases n with
    | zero => simp
    | succ n => simp [Function.iterate_succ_apply, h]

end ComplexCancellation.LND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/PolynomialDerivation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.PolynomialDerivation
open TrivSqZeroExt
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
def dual (D : Derivation k R R) : R →ₐ[k] TrivSqZeroExt R R where
  toFun r := inl r + inr (D r)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' r s := by apply TrivSqZeroExt.ext <;> simp
  map_mul' r s := by
    apply TrivSqZeroExt.ext <;>
      simp [Derivation.leibniz,smul_eq_mul,mul_comm]
  commutes' r := by apply TrivSqZeroExt.ext <;> simp [algebraMap_eq_inl']
@[simp] lemma dual_fst (D : Derivation k R R) (r : R) : fst (dual D r)=r := by simp [dual]
@[simp] lemma dual_snd (D : Derivation k R R) (r : R) : snd (dual D r)=D r := by simp [dual]
def fromDual (g : R →ₐ[k] TrivSqZeroExt R R)
    (hg : ∀ r, fst (g r)=r) : Derivation k R R :=
  Derivation.mk' (((sndHom R R).restrictScalars k).comp g.toLinearMap) (by
    intro r s
    change snd (g (r*s)) = r * snd (g s)+s * snd (g r)
    rw [map_mul,snd_mul,hg,hg]
    simp only [smul_eq_mul,op_smul_eq_mul,mul_comm])
variable {S : Type*} [CommRing S] [Algebra k S]
def along (f : R →ₐ[k] S) (D : Derivation k R R) : R →ₐ[k] TrivSqZeroExt S S where
  toFun r := inl (f r)+inr (f (D r))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' r s := by apply TrivSqZeroExt.ext <;> simp
  map_mul' r s := by
    apply TrivSqZeroExt.ext <;>
      simp [Derivation.leibniz,smul_eq_mul,mul_comm]
  commutes' r := by
    apply TrivSqZeroExt.ext <;> simp [algebraMap_eq_inl']
@[simp] lemma along_fst (f : R →ₐ[k] S) (D : Derivation k R R) (r : R) :
    fst (along f D r)=f r := by simp [along]
@[simp] lemma along_snd (f : R →ₐ[k] S) (D : Derivation k R R) (r : R) :
    snd (along f D r)=f (D r) := by simp [along]

variable {ι : Type*}
def mvDual (D : Derivation k R R) (d : ι → MvPolynomial ι R) :
    MvPolynomial ι R →ₐ[k] TrivSqZeroExt (MvPolynomial ι R) (MvPolynomial ι R) where
  __ := MvPolynomial.eval₂Hom (along (IsScalarTower.toAlgHom k R (MvPolynomial ι R)) D).toRingHom
    (fun i => inl (MvPolynomial.X i)+inr (d i))
  commutes' a := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap k R a)) = _
    rw [MvPolynomial.eval₂_C]
    exact (along (IsScalarTower.toAlgHom k R (MvPolynomial ι R)) D).commutes a
lemma mvDual_C (D : Derivation k R R) (d : ι → MvPolynomial ι R) (r : R) :
    mvDual D d (MvPolynomial.C r)=inl (MvPolynomial.C r)+inr (MvPolynomial.C (D r)) :=
  MvPolynomial.eval₂_C _ _ _
lemma mvDual_X (D : Derivation k R R) (d : ι → MvPolynomial ι R) (i : ι) :
    mvDual D d (MvPolynomial.X i)=inl (MvPolynomial.X i)+inr (d i) :=
  MvPolynomial.eval₂_X _ _ _
lemma mvDual_fst (D : Derivation k R R) (d : ι → MvPolynomial ι R) (p : MvPolynomial ι R) :
    fst (mvDual D d p)=p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [mvDual_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [mvDual_X,hp]
def mv (D : Derivation k R R) (d : ι → MvPolynomial ι R) :
    Derivation k (MvPolynomial ι R) (MvPolynomial ι R) := fromDual (mvDual D d) (mvDual_fst D d)
@[simp] lemma mv_C (D : Derivation k R R) (d : ι → MvPolynomial ι R) (r : R) :
    mv D d (MvPolynomial.C r)=MvPolynomial.C (D r) := by
  change snd (mvDual D d (MvPolynomial.C r))=_
  simp [mvDual_C]
@[simp] lemma mv_X (D : Derivation k R R) (d : ι → MvPolynomial ι R) (i : ι) :
    mv D d (MvPolynomial.X i)=d i := by
  change snd (mvDual D d (MvPolynomial.X i))=_
  simp [mvDual_X]
end ComplexCancellation.PolynomialDerivation

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/QuotientDerivation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.QuotientDerivation
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (I : Ideal R) (D : Derivation k R R)
  (hD : ∀ r ∈ I, D r ∈ I)

def linear : (R ⧸ I) →ₗ[k] (R ⧸ I) :=
  (I.restrictScalars k).liftQ ((Ideal.Quotient.mkₐ k I).toLinearMap.comp D.toLinearMap)
    (by intro r hr; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hD r hr))

@[simp] lemma linear_mk (r : R) : linear I D hD (Ideal.Quotient.mk I r) =
    Ideal.Quotient.mk I (D r) := rfl

def derivation : Derivation k (R ⧸ I) (R ⧸ I) := Derivation.mk' (linear I D hD) (by
  intro r s
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  change linear I D hD ((Ideal.Quotient.mk I) r * (Ideal.Quotient.mk I) s) = _
  rw [← map_mul, linear_mk]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, linear_mk])

@[simp] lemma derivation_mk (r : R) : derivation I D hD (Ideal.Quotient.mk I r) =
    Ideal.Quotient.mk I (D r) := rfl

lemma iterate_mk (r : R) (n : ℕ) :
    (derivation I D hD : (R ⧸ I) → (R ⧸ I))^[n] (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk I ((D : R → R)^[n] r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, derivation_mk,
      Function.iterate_succ_apply']

lemma locallyNilpotent (hn : ∀ r, ∃ n, (D : R → R)^[n] r = 0) :
    ∀ r, ∃ n, (derivation I D hD : (R ⧸ I) → (R ⧸ I))^[n] r = 0 := by
  intro r
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨n, hn⟩ := hn r
  exact ⟨n, by rw [iterate_mk, hn, map_zero]⟩

lemma span_singleton_stable {h : R} (hh : D h ∈ Ideal.span {h}) :
    ∀ r ∈ Ideal.span {h}, D r ∈ Ideal.span {h} := by
  intro r hr
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ hh)

end ComplexCancellation.QuotientDerivation

end

end OAI
