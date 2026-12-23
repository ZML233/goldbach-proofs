import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat
import Conjectures.Bsd.ClosureRadcomCubeLaw.AgCore
import Conjectures.Bsd.ClosureRadcomCubeLaw.AtlasDivide
import Conjectures.Bsd.ClosureRadcomCubeLaw.EllGeometry

/-!
Ported and adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0 License), OAI/NumberTheory/BSD/RADCOM/EC/*, adapted to
Conjectures.Bsd.SeedEcTower and toolchain v4.36.0.
-/

noncomputable section

section

/-!
# Square isomorphism for twice theta

The biquadratic matrix factors as the outer product of the coordinate
pairs for the sum and difference, times a unit. This gives an explicit
square isomorphism. The unit is 1 if either argument is zero.
-/

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve}

namespace Proj

variable {R : Type} [CommRing R]

private theorem outer {x y : Bool → R} {M : Bool → Bool → R}
    (hx : ∃ i, IsUnit (x i))
    (hcol : ∀ j, ∃ c, ∀ i, M i j = x i * c)
    (hrow : ∀ i, ∃ d, ∀ j, M i j = y j * d)
    (hprim : ∃ j i, IsUnit (M i j)) :
    ∃ u : Rˣ, ∀ i j, M i j = ↑u * (x i * y j) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨d,hd⟩ := hrow k
  let a := ↑hk.unit⁻¹ * d
  have he (i j) : M i j = a * (x i * y j) := by
    obtain ⟨c,hc⟩ := hcol j
    have e : c = a * y j := by
      apply hk.mul_left_cancel
      rw [← hc, hd, ← mul_assoc]
      unfold a
      rw [← mul_assoc, hk.mul_val_inv, one_mul, mul_comm]
    rw [hc, e, mul_left_comm]
  obtain ⟨j,i,hij⟩ := hprim
  rw [he] at hij
  exact ⟨(isUnit_of_mul_isUnit_left hij).unit, he⟩

variable [IsLocalRing R] [E.Smooth R] (P Q : E.Proj R)

theorem sqFactor_exists :
    ∃ u : Rˣ, ∀ i j, (P.col Q j).pair i =
      ↑u * ((P+Q).kum.pair i * (P-Q).kum.pair j) := by
  apply outer (M := fun i j => (P.col Q j).pair i) (P+Q).kum_prim
    (y := (P-Q).kum.pair) _ _ (exists_col_prim P Q)
  · intro j
    obtain ⟨c,hc⟩ := addRel P Q j
    exact ⟨c, fun i => by rw [hc, Kum.scale_pair]⟩
  · intro i
    obtain ⟨d,hd⟩ := addRel P (-Q) i
    refine ⟨d, fun j => ?_⟩
    rw [← col_neg_pair, hd, Kum.scale_pair, sub_eq_add_neg]

/-- Unit multiplier in the biquadratic matrix law. -/
def sqFactor : Rˣ := (sqFactor_exists P Q).choose

theorem col_pair (i j) :
    (P.col Q j).pair i =
      (P.sqFactor Q : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j) :=
  (sqFactor_exists P Q).choose_spec i j

theorem sqFactor_eq {u : Rˣ}
    (h : ∀ i j, (P.col Q j).pair i =
      (u : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j)) :
    P.sqFactor Q = u := by
  obtain ⟨i,hi⟩ := (P+Q).kum_prim
  obtain ⟨j,hj⟩ := (P-Q).kum_prim
  apply Units.ext
  apply (hi.mul hj).mul_right_cancel
  rw [← col_pair, h]

@[simp] theorem sqFactor_zero : P.sqFactor 0 = 1 :=
  sqFactor_eq _ _ fun i j => by simp [col_zero]

theorem sqFactor_comm : P.sqFactor Q = Q.sqFactor P :=
  sqFactor_eq _ _ fun i j => by
    rw [col_comm, col_pair, add_comm P, ← neg_sub Q P, pair_neg]

@[simp] theorem zero_sqFactor : (0 : E.Proj R).sqFactor P = 1 := by
  rw [sqFactor_comm, sqFactor_zero]

@[simp] theorem sqFactor_neg : P.sqFactor (-Q) = P.sqFactor Q :=
  sqFactor_eq _ _ fun i j => by
    rw [col_neg_pair, col_pair, sub_neg_eq_add, ← sub_eq_add_neg,
      mul_comm ((P+Q).kum.pair j)]

theorem square_xx :
    (P.sqFactor Q : R) * ((P+Q).x * (P-Q).x) =
      Kum.g (E.a : R) E.b P.kum Q.kum :=
  (P.col_pair Q false false).symm

theorem square_xu :
    (P.sqFactor Q : R) * ((P+Q).x * (P-Q).z ^ 2) =
      Kum.h (E.a : R) E.b P.kum Q.kum - 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair Q false true).symm

theorem square_ux :
    (P.sqFactor Q : R) * ((P+Q).z ^ 2 * (P-Q).x) =
      Kum.h (E.a : R) E.b P.kum Q.kum + 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair Q true false).symm

theorem square_uu :
    (P.sqFactor Q : R) * ((P+Q).z ^ 2 * (P-Q).z ^ 2) =
      (P.x * Q.z ^ 2 - Q.x * P.z ^ 2)^2 :=
  (P.col_pair Q true true).symm

theorem dup_x :
    (P.sqFactor P : R) * (P+P).x =
      P.x^4 - 2 * E.a * P.x^2 * P.z^4 -
        8 * E.b * P.x * P.z^6 + (E.a : R)^2 * P.z^8 := by
  have h := P.square_xx P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.g, kum_x, kum_u]
  ring

theorem dup_u :
    (P.sqFactor P : R) * (P+P).z ^ 2 = 4 * (P.y * P.z)^2 := by
  have h := P.square_ux P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.h, kum_x, kum_u]
  linear_combination -2 * P.z^2 * P.eqn

end Proj

open CategoryTheory AG AG.Space

variable {A : Type} [CommRing A] {Y : Space A}

def sk (E : Curve) (A : Type) [CommRing A] (i : Bool) : (E.X A).Fn :=
  fun _ P => P.kum.pair i

@[simp] theorem sk_apply (i) {R : LR A} (P : E.X A R) :
    E.sk A i P = P.kum.pair i := rfl

theorem sk_mem (E : Curve) (A : Type) [CommRing A] (i) :
    E.sk A i ∈ (2 • E.theta A).sects := by
  cases i
  · exact E.sx_mem A
  · exact Line.pow_mem (E.sz_mem A) 2

def kumMatrix (p q : Y ⟶ E.X A) (i j : Bool) : Y.Fn :=
  fun _ y => ((p y).col (q y) j).pair i

@[simp] theorem kumMatrix_apply (p q : Y ⟶ E.X A) (i j) {R : LR A} (y : Y R) :
    kumMatrix p q i j y = ((p y).col (q y) j).pair i := rfl

theorem kumMatrix_mem (p q : Y ⟶ E.X A) (i j) :
    kumMatrix p q i j ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q).sects := by
  rw [Line.mem_sects_grid]
  intro ι R S g y
  let P := fun k => p (y k)
  let Q := fun k => q (y k)
  rw [kumMatrix_apply, p.natural, q.natural, Line.add_act, Line.nsmul_act, Line.nsmul_act]
  have e := congrArg (fun K => K.pair i) (Proj.grid_col g P Q j)
  rw [Kum.map_pair, Kum.scale_pair] at e
  have he : (Kum.pi fun k => (P k).col (Q k) j).pair i =
      fun k => kumMatrix p q i j (y k) :=
    funext fun _ => Kum.pi_pair ..
  rw [← he, e]
  change ((Proj.grid g P).col (Proj.grid g Q) j).pair i =
    (((Proj.gridFactor g P)⁻¹ ^ 4 * (Proj.gridFactor g Q)⁻¹ ^ 4 : Sˣ) : S) * _
  rw [mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, inv_pow, ← mul_inv, Units.inv_mul, mul_one]

private theorem factor_mem {L M : Line Y} {v : Y.Fn}
    (h : ∀ {R} (y : Y R), ∃ s ∈ L.sects, IsUnit (s y) ∧ v * s ∈ M.sects) :
    v ∈ (M-L).sects := by
  have e : M = (M-L)+L := (sub_add_cancel ..).symm
  intro R t
  obtain ⟨s,hs,hu,hv⟩ := h (Y.map t.grid t.x)
  rw [e] at hv
  change IsUnit (t.tgt s) at hu
  apply hu.mul_right_cancel
  rw [← map_mul, hv t, Line.add_act, map_mul, hs t, Units.val_mul, mul_mul_mul_comm]

variable [E.Smooth A]

def sqFactor (p q : Y ⟶ E.X A) : Y.Fn :=
  fun _ y => (p y).sqFactor (q y)

@[simp] theorem sqFactor_apply (p q : Y ⟶ E.X A) {R : LR A} (y : Y R) :
    sqFactor p q y = (p y).sqFactor (q y) := rfl

theorem sqFactor_isUnit (p q : Y ⟶ E.X A) : IsUnit (sqFactor p q) := by
  rw [Fn.isUnit_iff]
  exact fun y => Units.isUnit _

theorem sqFactor_mem (p q : Y ⟶ E.X A) :
    sqFactor p q ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
       (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).sects := by
  apply factor_mem
  intro R y
  obtain ⟨i,hi⟩ := ((p+q) y).kum_prim
  obtain ⟨j,hj⟩ := ((p-q) y).kum_prim
  rw [← Line.pull_nsmul, ← Line.pull_nsmul]
  refine ⟨_, Line.mul_mem
    (Line.comap_mem _ (p+q) (E.sk_mem A i))
    (Line.comap_mem _ (p-q) (E.sk_mem A j)), hi.mul hj, ?_⟩
  have e :
      sqFactor p q * ((p+q).comap (E.sk A i) * (p-q).comap (E.sk A j)) =
        kumMatrix p q i j :=
    Fn.ext _ _ fun x => ((p x).col_pair (q x) i j).symm
  rw [e]
  exact kumMatrix_mem ..

theorem dupFactor_mem (p : Y ⟶ E.X A) :
    sqFactor p p ∈
      (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).sects := by
  rw [show (8:ℕ) = 4+4 from rfl, add_nsmul]
  simpa using sqFactor_mem p p

end Conjectures.Bsd.SeedEcTower.Curve

end

section

/-!
# The cubic collinearity determinant
-/

namespace Conjectures.Bsd.SeedEcTower.Curve.Col

open CategoryTheory AG AG.Space

variable {R S F : Type} [CommRing R] [CommRing S] [Field F] {E : Curve}

def det (P Q T : Raw R) : R :=
  P.x * P.z * (Q.y * T.z ^ 3 - Q.z ^ 3 * T.y) +
  Q.x * Q.z * (T.y * P.z ^ 3 - T.z ^ 3 * P.y) +
  T.x * T.z * (P.y * Q.z ^ 3 - P.z ^ 3 * Q.y)

theorem det_scale (P Q T : Raw R) (a b c : R) :
    det (P.scale a) (Q.scale b) (T.scale c) = det P Q T * (a*b*c)^3 := by
  simp [det]
  ring

theorem det_map (f : R →+* S) (P Q T : Raw R) :
    f (det P Q T) = det (P.map f) (Q.map f) (T.map f) := by
  simp [det]

def coeff (P Q T : E.Proj R) : R := det P.toRaw Q.toRaw T.toRaw

theorem map_zero_iff [IsLocalRing S] (f : R →+* S) (P Q T : E.Proj R) :
    f (coeff P Q T) = 0 ↔ coeff (P.map f) (Q.map f) (T.map f) = 0 := by
  rw [coeff, coeff, det_map, P.map_spec, Q.map_spec, T.map_spec, det_scale]
  exact ((((P.factor f).isUnit.mul (Q.factor f).isUnit).mul (T.factor f).isUnit).pow 3)
    |>.mul_left_eq_zero

theorem cycle (P Q T : E.Proj R) : coeff P Q T = coeff Q T P := by
  unfold coeff det
  abel

theorem diag (P Q : E.Proj R) : coeff P P Q = 0 := by
  unfold coeff det
  ring

private theorem neg_aff [E.Smooth F] {x y : F} (h : E.On x y) :
    -Proj.affine x y h = Proj.affine x (-y) (by simpa [On] using h) := by
  simpa [Point.toProj_neg] using congrArg Point.toProj (neg_affine_eq x y h)

private theorem vertical [E.Smooth F] (P : E.Proj F) : coeff 0 P (-P) = 0 := by
  refine Proj.cases (motive := fun P => coeff 0 P (-P) = 0) ?_ ?_ P
  · apply diag
  · intro x y h
    rw [neg_aff]
    simp [coeff, det]

private theorem chord_field [E.Smooth F] (P Q : E.Proj F) :
    coeff P Q (-(P+Q)) = 0 := by
  refine Proj.cases (motive := fun P => coeff P Q (-(P + Q)) = 0) ?_ ?_ P
  · rw [zero_add, vertical]
  · intro x y hx
    refine Proj.cases (motive := fun Q => coeff (Proj.affine x y hx) Q (-(Proj.affine x y hx + Q)) = 0) ?_ ?_ Q
    · rw [cycle, add_zero]
      simpa using vertical (-Proj.affine x y hx)
    · intro u v hu
      by_cases he : x = u ∧ y = -v
      · rcases he with ⟨rfl,rfl⟩
        rw [← neg_aff hu, neg_add_cancel, neg_zero, cycle, cycle]
        simpa using vertical (-Proj.affine x v hu)
      obtain ⟨m,n,r,w,hr,hadd,_,rfl,rfl,rfl,_⟩ := chord_exists hx hu he
      have hh := congrArg Point.toProj hadd
      rw [Point.toProj_add, Point.toProj_affine, Point.toProj_affine, Point.toProj_affine] at hh
      rw [hh, neg_aff]
      simp [coeff, det]
      ring

theorem sum_zero [IsLocalRing R] [E.Smooth R] (P Q T : E.Proj R)
    (h : P + Q + T = 0) : coeff P Q T = 0 := by
  obtain rfl : T = -(P+Q) := eq_neg_of_add_eq_zero_right h
  obtain ⟨S,_,_,g,p,q,t,_,_,_,rfl,rfl,_⟩ := Proj.triple_lift P Q 0
  rw [← Proj.map_add, ← Proj.map_neg, ← map_zero_iff]
  obtain ⟨F,_,i,_,hi⟩ := smooth_embeds E S
  have hz : coeff p q (-(p+q)) = 0 := by
    apply hi
    rw [map_zero, map_zero_iff, Proj.map_neg, Proj.map_add, chord_field]
  rw [hz, map_zero]

variable {A : Type} [CommRing A] {Y : Space A} (p q r : Y ⟶ E.X A)

def sectionFn : Y.Fn := fun _ x => coeff (p x) (q x) (r x)

def line : Line Y :=
  3 • ((E.theta A).pull p + (E.theta A).pull q + (E.theta A).pull r)

theorem member : sectionFn p q r ∈ (line p q r).sects := by
  apply Line.mem_sects_grid.mpr
  intro ι R S g x
  change coeff (p _) (q _) (r _) = _ * _
  rw [p.natural, q.natural, r.natural, line, Line.nsmul_act, Line.add_act, Line.add_act]
  let P := fun i => p (x i)
  let Q := fun i => q (x i)
  let T := fun i => r (x i)
  change det _ _ _ =
    (↑(((Proj.gridFactor g P)⁻¹ * (Proj.gridFactor g Q)⁻¹ *
      (Proj.gridFactor g T)⁻¹) ^ 3) : S) *
      g.toRingHom (det (Proj.rawPi P) (Proj.rawPi Q) (Proj.rawPi T))
  rw [det_map, show (Proj.rawPi P).map g.toRingHom = _ from Proj.grid_spec g P,
    show (Proj.rawPi Q).map g.toRingHom = _ from Proj.grid_spec g Q,
    show (Proj.rawPi T).map g.toRingHom = _ from Proj.grid_spec g T,
    det_scale, ← mul_inv, ← mul_inv, inv_pow, mul_left_comm, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

theorem affine_test [IsLocalRing A] (y z : A) (h : E.On 0 y) (k : E.On 1 z) :
    coeff 0 (Proj.affine 0 y h) (Proj.affine 1 z k) = 1 := by
  simp [coeff, det]

end Conjectures.Bsd.SeedEcTower.Curve.Col

end

section

/-!
# Dividing out a list of elliptic walls

When the defining homomorphisms split and split in pairs, vanishing on each
wall separately implies divisibility by the product of their theta sections.
-/

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
  {Y : Space A} [Space.Group (X := Y)]

namespace Walls

/-- A section of p along which q vanishes. -/
def Split (p q : Y ⟶ E.X A) : Prop :=
  ∃ i : E.X A ⟶ Y, i ≫ p = 𝟙 _ ∧ i ≫ q = 0

variable {p q : Y ⟶ E.X A}

theorem lift (hp : p.Additive) (hq : q.Additive) (h : Split p q)
    {R} (x : Y R) (hx : q x = 0) :
    ∃ S, ∃ y : Y S, ∃ g : S →ₐ[A] R, IsLocalHom g ∧ Y.mapOne g y = x ∧
      IsRegular (p y).z ∧ q y = 0 := by
  obtain ⟨i,hip,hiq⟩ := h
  obtain ⟨S,f,g,P,hg,he,hP,hz⟩ := reg_lift (p x)
  let x' := x - i (p x)
  refine ⟨_, Y.mapOne f x' + i P, g, hg, ?_, ?_, ?_⟩
  · rw [mapOne_add, ← mapOne_comp, he, mapOne_id, ← i.natural_one, hP]
    exact sub_add_cancel ..
  · unfold x'
    rw [hp.map_add, p.natural_one, hp.map_sub, ← comp_apply i p, ← comp_apply i p,
      hip, Space.id_apply, Space.id_apply, sub_self, mapOne_zero, zero_add]
    exact isRegular_iff_mem_nonZeroDivisors.mpr hz
  · unfold x'
    rw [hq.map_add, q.natural_one, hq.map_sub, ← comp_apply i q, ← comp_apply i q, hiq, hx]
    simp

theorem cartier (hp : p.Additive) (h : Split p 0) : Y.Cartier (p.comap (E.sz A)) := by
  intro R x
  obtain ⟨S,y,g,hg,he,hz,_⟩ := lift hp Hom.Additive.zero h x rfl
  exact ⟨S,y,g,hg,he,hz⟩

theorem divide [Y.Admissible] (w : List (Y ⟶ E.X A))
    (h : ∀ p ∈ w, p.Additive ∧ Split p 0) (hp : w.Pairwise Split)
    {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects)
    (hz : ∀ p ∈ w, ∀ R (x : Y R), p x = 0 → s x = 0) :
    ∃ t ∈ (L - (w.map ((E.theta A).pull)).sum).sects,
      (w.map (fun p => p.comap (E.sz A))).prod * t = s := by
  induction w generalizing L s with
  | nil => exact ⟨s, by simpa, by simp⟩
  | cons p w ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at h hz hp
    obtain ⟨u,hu,he⟩ := (cartier h.1.1 h.1.2).divide_line
      (Line.comap_mem _ p (E.sz_mem A)) hs (fun x hx => hz.1 _ x ((Proj.z_eq_zero _).mp hx))
    obtain ⟨t,ht,e⟩ := ih h.2 hp.2 hu (by
      intro q hq R x hx
      obtain ⟨S,y,g,_,rfl,hr,hy⟩ := lift h.1.1 (h.2 q hq).1 (hp.1 q hq) x hx
      have hz' := hz.2 q hq S y hy
      rw [← he, Fn.mul_apply] at hz'
      have huy : u y = 0 := hr.1 (hz'.trans (mul_zero _).symm)
      rw [Line.map_sect_one _ hu, huy, map_zero, mul_zero])
    exact ⟨t, by simpa [sub_add_eq_sub_sub] using ht, by simp [mul_assoc, e, he]⟩

end Walls
end Conjectures.Bsd.SeedEcTower.Curve

end

section

/-!
# Four-wall Picard identity

Divides out the four walls of the collinearity determinant on E³, then shows
the quotient nowhere vanishing by a fourth-power argument.
-/

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

private theorem quad_aux {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G → H)
    (h : ∀ x y, 4 • f x + 4 • f y - (2 • f (x+y) + 2 • f (x-y)) = 0)
    (a b c : G) :
    4 • (3 • (f a + f b + f c) -
      (f (a+b+c) + (f (a-b) + (f (a-c) + f (b-c))))) = 0 := by
  have h₁ := h (a+c) b
  rw [show a+c+b = a+b+c by abel] at h₁
  have h₂ := h a (b-c)
  rw [show a+(b-c) = a+b-c by abel, show a-(b-c) = a+c-b by abel] at h₂
  linear_combination (norm := abel)
    h (a+b) c + h₁ - h₂ + h a b + h a b + h a c + h a c

variable {A : Type} [CommRing A] {Y : Space A}

private theorem unit_everywhere [Y.ProperConnected] {L : Line Y} {s : Y.Fn}
    (hs : s ∈ L.sects) (hpic : 4 • L.pic = 0)
    (test : ∀ R : LR A, ∃ (S : LR A) (f : R →ₐ[A] S) (y : Y S),
      IsLocalHom f ∧ IsUnit (s y)) :
    L.pic = 0 := by
  obtain ⟨t,ht,hu⟩ := Line.pic_eq_zero.mp (show (-(4 • L)).pic = 0 by
    rw [map_neg, map_nsmul, hpic, neg_zero])
  have hreg : t * s^4 ∈ Y.Reg :=
    Line.mem_zero.mp (by simpa using Line.mul_mem ht (Line.pow_mem hs 4))
  refine Line.pic_eq_zero.mpr ⟨s, hs, (Fn.isUnit_iff _).mpr ?_⟩
  intro R x
  obtain ⟨S,f,y,hf,hy⟩ := test R
  have h : IsUnit ((t * s^4) (Y.mapOne f x)) := by
    rw [reg_const hreg _ y]
    exact (((Fn.isUnit_iff _).mp hu) y).mul (hy.pow 4)
  rw [Fn.mul_apply, Fn.pow_apply, L.map_sect_one hs] at h
  have hh := (isUnit_pow_iff (by decide : 4 ≠ 0)).mp (isUnit_of_mul_isUnit_right h)
  exact (isUnit_map_iff f _).mp (isUnit_of_mul_isUnit_right hh)

variable {E : Curve} [E.Smooth A]

private def walls (p q r : Y ⟶ E.X A) := [p+q+r, p-q, p-r, q-r]

private theorem wall_zero (p q r : Y ⟶ E.X A) :
    ∀ w ∈ walls p q r, ∀ R (x : Y R), w x = 0 → Col.sectionFn p q r x = 0 := by
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Hom.add_apply, Hom.sub_apply, sub_eq_zero]
  refine ⟨fun R x h => Col.sum_zero (p x) (q x) (r x) h, ?_, ?_, ?_⟩ <;> intro R x h <;>
    change Col.coeff (p x) (q x) (r x) = 0
  · rw [h, Col.diag]
  · rw [h, Col.cycle, Col.cycle, Col.diag]
  · rw [h, Col.cycle, Col.diag]

namespace Triple

private abbrev ZSpace (E : Curve) (A : Type) [CommRing A] : Space A :=
  Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)

private abbrev pProj {E : Curve} {A : Type} [CommRing A] : ZSpace E A ⟶ E.X A :=
  fst _ _ ≫ fst _ _

private abbrev qProj {E : Curve} {A : Type} [CommRing A] : ZSpace E A ⟶ E.X A :=
  fst _ _ ≫ snd _ _

private abbrev rProj {E : Curve} {A : Type} [CommRing A] : ZSpace E A ⟶ E.X A :=
  snd _ _

private def ins (a b c : E.X A ⟶ E.X A) : E.X A ⟶ ZSpace E A := (a.pair b).pair c

private theorem ready :
    ∀ w ∈ walls (pProj (E := E) (A := A)) qProj rProj, w.Additive ∧ Walls.Split w 0 := by
  have hp : Hom.Additive (pProj (E := E) (A := A)) := .comp .fst .fst
  have hq : Hom.Additive (qProj (E := E) (A := A)) := .comp .fst .snd
  have hr : Hom.Additive (rProj (E := E) (A := A)) := .snd
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨(hp.add hq).add hr, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hp.sub hq, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hp.sub hr, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hq.sub hr, ins 0 (𝟙 _) 0, ?_, rfl⟩⟩
  · apply Hom.ext; intro R x; change (x + 0) + 0 = x; abel
  · apply Hom.ext; intro R x; change x - 0 = x; abel
  · apply Hom.ext; intro R x; change x - 0 = x; abel
  · apply Hom.ext; intro R x; change x - 0 = x; abel

private theorem pairs : (walls (pProj (E := E) (A := A)) qProj rProj).Pairwise Walls.Split := by
  simp only [walls, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  refine ⟨⟨⟨ins 0 0 (𝟙 _), ?_, ?_⟩, ⟨ins 0 (𝟙 _) 0, ?_, ?_⟩, ⟨ins (𝟙 _) 0 0, ?_, ?_⟩⟩,
    ⟨⟨ins 0 (-𝟙 _) 0, ?_, ?_⟩, ⟨ins (𝟙 _) 0 0, ?_, ?_⟩⟩, ins (𝟙 _) 0 0, ?_, ?_⟩
  · apply Hom.ext; intro R x; change (0 + 0) + x = x; abel
  · apply Hom.ext; intro R x; change (0 : E.X A R) - 0 = 0; abel
  · apply Hom.ext; intro R x; change (0 + x) + 0 = x; abel
  · apply Hom.ext; intro R x; change (0 : E.X A R) - 0 = 0; abel
  · apply Hom.ext; intro R x; change (x + 0) + 0 = x; abel
  · apply Hom.ext; intro R x; change (0 : E.X A R) - 0 = 0; abel
  · apply Hom.ext; intro R x; change 0 - (-x) = x; abel
  · apply Hom.ext; intro R x; change (0 : E.X A R) - 0 = 0; abel
  · apply Hom.ext; intro R x; change x - 0 = x; abel
  · apply Hom.ext; intro R x; change (0 : E.X A R) - 0 = 0; abel
  · apply Hom.ext; intro R x; change x - 0 = x; abel
  · apply Hom.ext; intro R x; change (0 : E.X A R) - 0 = 0; abel

omit [E.Smooth A] in
open IsLocalRing in
private theorem test (R : LR A) :
    ∃ (S : LR A) (f : R →ₐ[A] S) (y : ZSpace E A S),
      IsLocalHom f ∧ Col.sectionFn (pProj (E := E) (A := A)) qProj rProj y = 1 := by
  let F := AlgebraicClosure (ResidueField R)
  let φ := (algebraMap (ResidueField R) F).comp (residue R)
  let S : LR A := { carrier := F, alg := (φ.comp (algebraMap A R)).toAlgebra }
  have hex (x : F) : ∃ y, E.On x y :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide)
  obtain ⟨y, hy⟩ := hex 0
  obtain ⟨z, hz⟩ := hex 1
  letI : Algebra A F := S.alg
  refine ⟨S, ⟨φ, fun _ => rfl⟩, ((0, Proj.affine 0 y hy), Proj.affine 1 z hz),
    ?_, Col.affine_test y z hy hz⟩
  constructor
  intro a ha
  apply (isUnit_map_iff (residue R) a).mp
  exact (isUnit_map_iff (algebraMap (ResidueField R) F) _).mp ha

private def dline : Line (ZSpace E A) :=
  Col.line (pProj (E := E) (A := A)) qProj rProj -
    ((walls (pProj (E := E) (A := A)) qProj rProj).map (E.theta A).pull).sum

private theorem torsion : 4 • (dline (E := E) (A := A)).pic = 0 := by
  let f := fun x : ZSpace E A ⟶ E.X A => ((E.theta A).pull x).pic
  have h (x y) : 4 • f x + 4 • f y - (2 • f (x + y) + 2 • f (x - y)) = 0 := by
    have h := Line.pic_eq_zero.mpr ⟨_, sqFactor_mem x y, sqFactor_isUnit x y⟩
    simpa only [map_sub, map_add, map_nsmul] using h
  simpa only [dline, Col.line, walls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_sub, map_add, map_nsmul] using
    quad_aux f h (pProj (E := E) (A := A)) qProj rProj

private theorem trivial : (dline (E := E) (A := A)).pic = 0 := by
  obtain ⟨t, ht, e⟩ := Walls.divide _ (ready (E := E) (A := A)) (pairs (E := E) (A := A))
    (Col.member (pProj (E := E) (A := A)) qProj rProj)
    (wall_zero (pProj (E := E) (A := A)) qProj rProj)
  refine unit_everywhere ht torsion ?_
  intro R
  obtain ⟨S, f, y, hf, hy⟩ := test (E := E) R
  rw [← e, Fn.mul_apply] at hy
  exact ⟨S, f, y, hf, IsUnit.of_mul_eq_one_right _ hy⟩

/-- Four-wall theta identity for arbitrary families into E. -/
theorem four_walls (x y z : Y ⟶ E.X A) :
    let f := fun a : Y ⟶ E.X A => a.pic (E.theta A).pic
    3 • (f x + f y + f z) = f (x + y + z) + (f (x - y) + (f (x - z) + f (y - z))) := by
  let g : Y ⟶ ZSpace E A := (x.pair y).pair z
  have h := congrArg g.pic (trivial (E := E) (A := A))
  simp only [dline, Col.line, walls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_sub, map_add, map_nsmul, map_zero, sub_eq_zero,
    Line.pic_pull, ← comp_pic, Hom.comp_add, Hom.comp_sub] at h
  rw [show g ≫ pProj = x from rfl, show g ≫ qProj = y from rfl, show g ≫ rProj = z from rfl] at h
  exact h

end Triple

end Conjectures.Bsd.SeedEcTower.Curve

end
