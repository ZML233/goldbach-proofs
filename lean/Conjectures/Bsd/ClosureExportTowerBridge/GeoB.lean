import Mathlib
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Goldbach.BsdClosureExportTowerV2
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA

noncomputable section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve.Kum

variable {R S : Type} [CommRing R] [CommRing S]

section

variable (a b : R) (P Q : Kum R)

def g : R :=
  (P.x * Q.x - a * P.u * Q.u)^2 -
    4 * b * P.u * Q.u * (P.x * Q.u + Q.x * P.u)

def h : R :=
  (P.x * Q.u + Q.x * P.u) * (P.x * Q.x + a * P.u * Q.u) +
    2 * b * (P.u * Q.u)^2

def r : R := (P.x * Q.u - Q.x * P.u)^2

def w₁ : R :=
  (Q.x^4 + 3 * a * Q.x^2 * Q.u^2 + 4 * b * Q.x * Q.u^3) * P.x^2
    + 2 * (a * Q.x^2 + 6 * b * Q.x * Q.u - a^2 * Q.u^2) * Q.x * Q.u * P.x * P.u
    + (4 * b * Q.x^3 * Q.u - 3 * a^2 * Q.x^2 * Q.u^2 -
      4 * a * b * Q.x * Q.u^3 - (a^3 + 8 * b^2) * Q.u^4) * P.u^2

def w₂ : R :=
  (Q.x * P.u - Q.u * P.x) *
    ((3 * Q.x^2 * Q.u + a * Q.u^3) * P.x +
     (Q.x^3 + 3 * a * Q.x * Q.u^2 + 4 * b * Q.u^3) * P.u)

def col : Bool → Kum R
  | false => ⟨g a b P Q, h a b P Q + 2 * (P.v * Q.v),
      P.v * w₁ a b P Q + Q.v * w₁ a b Q P⟩
  | true => ⟨h a b P Q - 2 * (P.v * Q.v), r P Q,
      P.v * w₂ a b P Q + Q.v * w₂ a b Q P⟩

end

variable (a b : R) (P Q : Kum R)

theorem g_comm : g a b P Q = g a b Q P := by
  unfold g
  ring

theorem h_comm : h a b P Q = h a b Q P := by
  unfold h
  ring

theorem r_comm : r P Q = r Q P := by
  unfold r
  ring

theorem col_comm (i) : col a b P Q i = col a b Q P i := by
  cases i
  · rw [col, col, g_comm a b P Q, h_comm a b P Q, mul_comm P.v Q.v]
    rw [add_comm (P.v * w₁ ..)]
  · rw [col, col, h_comm a b P Q, r_comm P Q, mul_comm P.v Q.v]
    rw [add_comm (P.v * w₂ ..)]

variable (s t : R)

theorem g_scale :
    g a b (P.scale s) (Q.scale t) = g a b P Q * (s^2 * t^2) := by
  simp only [g, scale_x, scale_u]
  grind only

theorem map_g (f : R →+* S) :
    f (g a b P Q) = g (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, g]

theorem h_scale :
    h a b (P.scale s) (Q.scale t) = h a b P Q * (s^2 * t^2) := by
  simp only [h, scale_x, scale_u]
  grind only

theorem map_h (f : R →+* S) :
    f (h a b P Q) = h (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, h]

theorem r_scale :
    r (P.scale s) (Q.scale t) = r P Q * (s^2 * t^2) := by
  simp only [r, scale_x, scale_u]
  grind only

theorem map_r (f : R →+* S) :
    f (r P Q) = r (P.map f) (Q.map f) := by
  simp [r]

theorem w₁_scale :
    w₁ a b (P.scale s) (Q.scale t) = w₁ a b P Q * (s^2 * t^4) := by
  simp only [w₁, scale_x, scale_u]
  grind only

theorem map_w₁ (f : R →+* S) :
    f (w₁ a b P Q) = w₁ (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, w₁]

theorem w₂_scale :
    w₂ a b (P.scale s) (Q.scale t) = w₂ a b P Q * (s^2 * t^4) := by
  simp only [w₂, scale_x, scale_u]
  grind only

theorem map_w₂ (f : R →+* S) :
    f (w₂ a b P Q) = w₂ (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, w₂]

theorem col_scale (i) :
    col a b (P.scale s) (Q.scale t) i = (col a b P Q i).scale (s^2 * t^2) := by
  cases i <;> simp only [col, g_scale, h_scale, r_scale, w₁_scale, w₂_scale, scale_v] <;>
    simp [scale] <;> grind only

theorem map_col (f : R →+* S) (i) :
    (col a b P Q i).map f = col (f a) (f b) (P.map f) (Q.map f) i := by
  cases i <;> apply Kum.ext <;>
    simp [col, map_ofNat, map_g, map_h, map_r, map_w₁, map_w₂]

theorem col_origin (i) :
    col a b P ⟨1,0,0⟩ i = P.scale (P.pair i) := by
  cases i <;> simp [col, g, h, r, w₁, w₂, scale, pair] <;> grind only

end Conjectures.Bsd.SeedEcTower.Curve.Kum

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {R S : Type} [CommRing R] [CommRing S]

def colK (E : Curve) (K L : Kum R) : Bool → Kum R :=
  Kum.col E.a E.b K L

variable (E : Curve) (K L : Kum R)

theorem map_colK (f : R →+* S) (i) :
    (E.colK K L i).map f = E.colK (K.map f) (L.map f) i := by
  rw [colK, Kum.map_col, map_intCast, map_intCast]
  rfl

theorem map_colK_of_scale (f : R →+* S) {K' L' : Kum S} {s t : S}
    (hK : K.map f = K'.scale s) (hL : L.map f = L'.scale t) (i) :
    (E.colK K L i).map f = (E.colK K' L' i).scale (s^2 * t^2) := by
  rw [map_colK, hK, hL]
  exact Kum.col_scale ..

theorem pi_colK {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)]
    (K L : ∀ i, Kum (A i)) (j) :
    (Kum.pi fun i => E.colK (K i) (L i) j) =
      E.colK (Kum.pi K) (Kum.pi L) j := by
  have e := fun i => E.map_colK (Kum.pi K) (Kum.pi L) (Pi.evalRingHom A i) j
  refine Kum.ext (funext fun i => (congrArg Kum.x (e i)).symm)
    (funext fun i => (congrArg Kum.u (e i)).symm)
    (funext fun i => (congrArg Kum.v (e i)).symm)

variable {E}

namespace Proj

def col (P Q : E.Proj R) : Bool → Kum R := E.colK P.kum Q.kum

variable (P Q : E.Proj R)

theorem col_comm (i) : P.col Q i = Q.col P i := Kum.col_comm ..

theorem kum_zero [IsLocalRing R] : (0 : E.Proj R).kum = ⟨1,0,0⟩ := by
  simp [kum]

theorem col_zero [IsLocalRing R] (i) :
    P.col 0 i = P.kum.scale (P.kum.pair i) := by
  rw [col, kum_zero]
  exact Kum.col_origin ..

theorem kum_affine (x y : R) (h : E.On x y) : (affine x y h).kum = ⟨x,1,y⟩ := by
  simp [kum]

theorem map_col [IsLocalRing S] (f : R →+* S) (i) :
    (P.col Q i).map f = ((P.map f).col (Q.map f) i).scale
      ((P.factor f : S)^4 * (Q.factor f : S)^4) := by
  rw [show 4 = 2*2 from rfl, pow_mul, pow_mul]
  exact E.map_colK_of_scale _ _ f (P.map_kum f) (Q.map_kum f) i

theorem col_prim_zero [IsLocalRing R] : ∃ i, (P.col 0 i).Prim := by
  obtain ⟨i, hi⟩ := P.kum_prim
  exact ⟨i, by rw [col_zero, Kum.prim_scale_iff]; exact ⟨P.kum_prim, hi⟩⟩

 

def AddRel (P Q T : E.Proj R) : Prop :=
  ∀ i, (P.col Q i).Rep T.kum

theorem addRel_zero [IsLocalRing R] : P.AddRel 0 P :=
  fun i => ⟨_, col_zero P i⟩

variable {P Q} {T : E.Proj R}

theorem AddRel.comm (h : P.AddRel Q T) : Q.AddRel P T := by
  intro i
  rw [col_comm]
  exact h i

theorem AddRel.map [IsLocalRing S] (h : P.AddRel Q T) (f : R →+* S) :
    (P.map f).AddRel (Q.map f) (T.map f) := by
  intro i
  have hh := rep_map (h i) f
  rw [map_col] at hh
  exact Kum.Rep.of_scale (((Units.isUnit _).pow 4).mul ((Units.isUnit _).pow 4)) hh

end Proj

end Conjectures.Bsd.SeedEcTower.Curve

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve} {F : Type} [Field F]

section Chord

open WeierstrassCurve

private theorem negY_short (x y : F) : (E.weier F).toAffine.negY x y = -y := by
  simp [Affine.negY, weier, Conjectures.Bsd.SeedEC.Curve.weier, integral,
    Conjectures.Bsd.SeedEC.Curve.integral, toAffine]

private theorem slope_rel [DecidableEq F] {p y q z : F}
    (hp : E.On p y) (hq : E.On q z)
    (hne : ¬(p = q ∧ y = (E.weier F).toAffine.negY q z)) :
    let m := (E.weier F).toAffine.slope p q y z
    m * (p-q) = y-z ∧
    m * (y+z) = p^2 + p*q + q^2 + E.a := by
  unfold On at hp hq
  by_cases h : p = q
  · subst q
    have hy : y ≠ (E.weier F).toAffine.negY p z := fun he => hne ⟨rfl,he⟩
    rw [Affine.slope_of_Y_ne rfl hy, negY_short]
    rw [negY_short] at hy
    have he : y = z := (sq_eq_sq_iff_eq_or_eq_neg.mp (hp.trans hq.symm)).resolve_right hy
    subst z
    have hn : y + y ≠ 0 := by simpa using sub_ne_zero.mpr hy
    simp [weier, Conjectures.Bsd.SeedEC.Curve.weier, integral,
      Conjectures.Bsd.SeedEC.Curve.integral, toAffine, hn]
    ring
  · intro m
    have he : m * (p-q) = y-z := by
      rw [show m = _ from Affine.slope_of_X_ne h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    refine ⟨he, mul_left_cancel₀ (sub_ne_zero.mpr h) ?_⟩
    linear_combination (y+z) * he + hp - hq

private theorem chord_poly {p q r y z m n a b : F}
    (hp : y^2 = p^3 + a*p + b)
    (hd : m * (p-q) = y-z)
    (hs : m * (y+z) = p^2 + p*q + q^2 + a)
    (hm : m^2 = p + q + r) (hy : y = m*p+n) :
    z = m*q+n ∧ a = p*q + (p+q)*r + 2*m*n ∧ b = n^2 - p*q*r := by
  subst y
  have hz : z = m*q+n := by linear_combination hd
  subst z
  have ha : a = p*q + (p+q)*r + 2*m*n := by
    linear_combination (p+q)*hm - hs
  subst a
  refine ⟨rfl, rfl, ?_⟩
  linear_combination p^2 * hm - hp

 

theorem chord_exists [E.Smooth F] {p y q z : F}
    (hp : E.On p y) (hq : E.On q z) (hne : ¬(p = q ∧ y = -z)) :
    ∃ (m n r w : F) (hr : E.On r w),
      E.affine p y hp + E.affine q z hq = E.affine r w hr ∧
      m^2 = p + q + r ∧ y = m*p+n ∧ w = -(m*r+n) ∧
      z = m*q+n ∧ (E.a : F) = p*q + (p+q)*r + 2*m*n ∧
      (E.b : F) = n^2 - p*q*r := by
  classical
  let W := (E.weier F).toAffine
  have hne' : ¬(p = q ∧ y = W.negY q z) := by rwa [negY_short]
  let m := W.slope p q y z
  let n := y - m*p
  let r := W.addX p q m
  let w := W.addY p q y m
  have hr : E.On r w := (E.equation_iff ..).mp
    (Affine.equation_add ((E.equation_iff ..).mpr hp) ((E.equation_iff ..).mpr hq) hne')
  obtain ⟨hd,hs⟩ := slope_rel hp hq hne'
  have hm : m^2 = p + q + r := by
    simp [r, W, Affine.addX, weier, Conjectures.Bsd.SeedEC.Curve.weier, integral,
      Conjectures.Bsd.SeedEC.Curve.integral]
  have hy : y = m*p+n := by unfold n; ring
  refine ⟨m,n,r,w,hr,?_,hm,hy,?_, chord_poly hp hd hs hm hy⟩
  · exact Affine.Point.add_some hne'
  · unfold w
    rw [Affine.addY, negY_short, Affine.negAddY]
    change -(m * (r - p) + y) = _
    unfold n; ring

end Chord

namespace Kum

variable {R : Type} [CommRing R]

private theorem chord_v₁ (p q m n t : R) (hm : m^2 = p+q+t) :
    let a := p*q + (p+q)*t + 2*m*n
    let b := n^2 - p*q*t
    let T := col a b ⟨p,1,m*p+n⟩ ⟨q,1,m*q+n⟩ false
    T.v = -(m*t+n) * T.u ^ 2 := by
  dsimp [col, h, w₁]
  grind only

private theorem chord_rep (p q m n t : R) (hm : m^2 = p+q+t) (i) :
    let a := p*q + (p+q)*t + 2*m*n
    let b := n^2 - p*q*t
    let T := col a b ⟨p,1,m*p+n⟩ ⟨q,1,m*q+n⟩ i
    T.Rep ⟨t,1,-(m*t+n)⟩ := by
  dsimp only
  refine ⟨(col _ _ _ _ i).u, Kum.ext ?_ (one_mul _).symm ?_⟩
  · cases i
    · dsimp [col, g, h, scale]
      grind only
    · dsimp [col, h, r, scale]
      grind only
  · cases i
    · exact chord_v₁ p q m n t hm
    · dsimp [col, w₂, r, scale]
      grind only

private theorem vertical_rep {p y a b : R} (hp : y^2 = p^3+a*p+b) (i) :
    (col a b ⟨p,1,-y⟩ ⟨p,1,y⟩ i).Rep ⟨1,0,0⟩ := by
  refine ⟨(col _ _ _ _ i).x, Kum.ext (one_mul _).symm ?_ ?_⟩
  · cases i
    · dsimp [col, h, scale]; grind only
    · simp [col, r]
  · cases i
    · simp [col, w₁]
    · simp [col, w₂]

end Kum

theorem Point.addRel_toProj [E.Smooth F] (P Q : E.Point F) :
    P.toProj.AddRel Q.toProj (P+Q).toProj := by
  induction P using E.cases (F := F) with
  | zero =>
    rw [zero_add, toProj_zero]
    exact Q.toProj.addRel_zero.comm
  | affine p y hp =>
    induction Q using E.cases (F := F) with
    | zero =>
      rw [add_zero, toProj_zero]
      apply Proj.addRel_zero
    | affine q z hq =>
      by_cases he : p = q ∧ y = -z
      · obtain ⟨rfl,rfl⟩ := he
        have hs : E.affine p (-z) hp + E.affine p z hq = 0 := by
          rw [← neg_affine_eq p z hq, neg_add_cancel]
        intro i
        rw [hs, toProj_zero, toProj_affine, toProj_affine,
          Proj.col, Proj.kum_affine, Proj.kum_affine, Proj.kum_zero]
        exact Kum.vertical_rep hq i
      · obtain ⟨m,n,r,w,hr,hs,hm,hy,hw,hz,ha,hb⟩ := chord_exists hp hq he
        intro i
        rw [hs, toProj_affine, toProj_affine, toProj_affine,
          Proj.col, Proj.kum_affine, Proj.kum_affine, Proj.kum_affine, colK,
          hy, hz, hw, ha, hb]
        exact Kum.chord_rep p q m n r hm i

namespace Kum

private theorem prim_affine (p q y z a b : F) (htwo : (2 : F) ≠ 0)
    (hdisc : 4*a^3 + 27*b^2 ≠ 0) :
    ∃ i, (col a b ⟨p,1,y⟩ ⟨q,1,z⟩ i).Prim := by
  by_contra hn
  simp only [prim_iff, isUnit_iff_ne_zero, not_exists, not_or, not_ne_iff] at hn
  obtain ⟨hg,hplus⟩ := hn false
  obtain ⟨hminus,hr⟩ := hn true
  simp [col, r, sub_eq_zero] at hr
  subst q
  have hf : p^3 + a*p + b = 0 := by
    apply (mul_eq_zero.mp (show (2:F)^2 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ htwo)
    dsimp [col, h] at hplus hminus
    linear_combination hplus + hminus
  have hd : (3*p^2+a)^2 = 0 := by
    dsimp [col, g] at hg
    linear_combination hg + 8*p*hf
  have ha : a = -(3*p^2) := by
    have := sq_eq_zero_iff.mp hd
    linear_combination this
  subst a
  have hb : b = 2*p^3 := by linear_combination hf
  subst b
  exact hdisc (by ring)

end Kum

theorem Proj.col_prim_field [hs : E.Smooth F] (P Q : E.Proj F) :
    ∃ i, (P.col Q i).Prim := by
  induction P using Proj.cases with
  | zero =>
    obtain ⟨i, hi⟩ := Q.col_prim_zero
    exact ⟨i, by rw [col_comm]; exact hi⟩
  | affine p y hp =>
    induction Q using Proj.cases with
    | zero => apply col_prim_zero
    | affine q z hq =>
      simp only [col, kum_affine, colK]
      apply Kum.prim_affine _ _ _ _ _ _ hs.two.ne_zero
      simpa using hs.discr.ne_zero

end Conjectures.Bsd.SeedEcTower.Curve

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve} {D R : Type} [CommRing D] [CommRing R]

open scoped nonZeroDivisors

private def Raw.Eqn (p : Raw D) (E : Curve) : Prop :=
  p.y ^ 2 = p.x ^ 3 + E.a * p.x * p.z ^ 4 + E.b * p.z ^ 6

private theorem Raw.Eqn.map {p : Raw D} (h : p.Eqn E) (f : D →+* R) :
    (p.map f).Eqn E := by
  simpa [Eqn] using congrArg f (show p.y ^ 2 = _ from h)

open Polynomial in
private theorem raw_lift (f : D →+* R) (P : E.Proj R) :
    ∃ (B : Type) (_ : CommRing B) (i : D →+* B) (g : B →+* R) (p : Raw B),
      g.comp i = f ∧ p.map g = P.toRaw ∧ p.Eqn E ∧ p.z ∈ B⁰ ∧
      (IsDomain D → IsDomain B) := by
  let z : D[X][X] := C X
  let m : D[X][X] := X ^ 3 + (E.a : D[X][X]) * X * z ^ 4 + (E.b : D[X][X]) * z ^ 6
  let e := eval₂RingHom (eval₂RingHom f P.z) P.x
  have ez : e z = P.z := by simp [e, z]
  have ex : e X = P.x := by simp [e]
  have ey : P.y ^ 2 = e m := by simpa [m, ex, ez] using P.eqn
  let p : Raw (Double m) := ⟨Double.incl m X, Double.gen m, Double.incl m z⟩
  refine ⟨Double m, inferInstance, (Double.incl m).comp (C.comp C),
    Double.lift e P.y ey, p, ?_, ?_, ?_, ?_, ?_⟩
  · ext d
    simp [e]
  · apply Raw.ext <;> simp [p, ex, ez]
  · simpa [p, m, Raw.Eqn] using Double.gen_sq m
  · apply Double.incl_regular
    apply mem_nonzeroDivisors_of_coeff_mem 0
    simpa [z] using (X_mem_nonzeroDivisors (R := D))
  · intro h
    apply Double.domain_poly
    have deg : m.natDegree = 3 := by
      unfold m z
      compute_degree!
    rw [deg]
    decide

variable [IsLocalRing R]

open IsLocalRing in
private theorem localize_lift (f : D →+* R) :
    ∃ (S : Type) (_ : CommRing S) (i : D →+* S) (g : S →+* R),
      IsLocalRing S ∧ IsLocalHom g ∧ g.comp i = f ∧
      (∀ x : D, x ∈ D⁰ → i x ∈ S⁰) ∧ (IsDomain D → IsDomain S) := by
  let p := Ideal.comap f (maximalIdeal R)
  let S := Localization.AtPrime p
  have hunit (x : D) : x ∈ p.primeCompl ↔ IsUnit (f x) :=
    not_not
  have hu (x : p.primeCompl) : IsUnit (f x) := (hunit x).mp x.property
  let g : S →+* R := IsLocalization.lift hu
  have he (x) : g (algebraMap D S x) = f x := IsLocalization.lift_eq hu x
  refine ⟨S, inferInstance, algebraMap D S, g, inferInstance, ?_, RingHom.ext he,
    fun _ hx => IsLocalization.nonZeroDivisors_le_comap p.primeCompl S hx,
    fun _ => IsLocalization.isDomain_of_atPrime S p⟩
  constructor
  intro x hx
  obtain ⟨⟨y,d⟩,hd⟩ := IsLocalization.surj p.primeCompl x
  change x * algebraMap D S d = algebraMap D S y at hd
  have hh : IsUnit (f y) := by
    rw [← he, ← hd, map_mul, he]
    exact hx.mul (hu d)
  have hy := (IsLocalization.AtPrime.isUnit_to_map_iff S p y).mpr ((hunit y).mpr hh)
  rw [← hd] at hy
  exact isUnit_of_mul_isUnit_left hy

private theorem normalize_lift [IsLocalRing D] (g : D →+* R) [IsLocalHom g]
    {p : Raw D} (h : p.Eqn E) {P : E.Proj R} (he : p.map g = P.toRaw)
    (hz : p.z ∈ D⁰) :
    ∃ Q : E.Proj D, Q.map g = P ∧ Q.z ∈ D⁰ := by
  have hp : p.Good E := by
    refine ⟨h, ?_⟩
    have ex : g p.x = P.x := congrArg Raw.x he
    have ez : g p.z = P.z := congrArg Raw.z he
    rcases P.x_or_z with hx|hz
    · exact coprime_left ((isUnit_map_iff g _).mp (ex.symm ▸ hx))
    · exact (coprime_left ((isUnit_map_iff g _).mp (ez.symm ▸ hz))).symm
  obtain ⟨⟨Q,a⟩,ha⟩ := hp.exists_scale
  change p = Q.scale a at ha
  rw [ha, Raw.scale_z, mul_mem_nonZeroDivisors] at hz
  rw [ha, Raw.map_scale, ← Q.toRaw_map_of_local g] at he
  exact ⟨Q, (Proj.scale_unique (a.isUnit.map g) isUnit_one
    (he.trans (Raw.scale_one _).symm)).1, hz.1⟩

private theorem lift_step (f : D →+* R) (P : E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (i : D →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = f ∧ Q.map g = P ∧ Q.z ∈ S⁰ ∧
      (IsDomain D → IsDomain S) := by
  obtain ⟨B,_,j,f',p,rfl,hp,he,hz,hd⟩ := raw_lift f P
  obtain ⟨S,_,i,g,_,hg,rfl,hz',hd'⟩ := localize_lift f'
  obtain ⟨Q,hq,hzq⟩ := normalize_lift g (he.map i) hp (hz' p.z hz)
  exact ⟨S, _, inferInstance, i.comp j, g, Q, hg, rfl, hq, hzq, fun h => hd' (hd h)⟩

namespace Proj

 

theorem tuple_lift [IsDomain D] (f : D →+* R)
    {ι : Type} [Finite ι] (P : ι → E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (i : D →+* S) (g : S →+* R) (Q : ι → E.Proj S),
      IsDomain S ∧ IsLocalHom g ∧ g.comp i = f ∧ ∀ j, (Q j).map g = P j := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨S,_,_,i,g,Q,hd,hg,hf,hq⟩ := ih (fun j => P (e j))
    refine ⟨S, _, inferInstance, i, g, fun j => Q (e.symm j), hd, hg, hf, fun j => ?_⟩
    rw [hq, e.apply_symm_apply]
  | h_empty =>
    obtain ⟨S,_,i,g,_,hg,hf,_,hd⟩ := localize_lift f
    exact ⟨S, _, inferInstance, i, g, PEmpty.elim, hd inferInstance, hg, hf, fun j => j.elim⟩
  | h_option ih =>
    obtain ⟨B,_,_,i,g,Q,hd,_,rfl,hq⟩ := ih (fun j => P (some j))
    obtain ⟨S,_,_,i',g',q,hg',rfl,hq',_,hd'⟩ := lift_step g (P none)
    refine ⟨S, _, inferInstance, i'.comp i, g',
      fun t => t.elim q (fun j => (Q j).map i'), hd' hd, hg', rfl, ?_⟩
    rintro (_ | j)
    · exact hq'
    · exact (map_map ..).trans (hq j)

end Proj

omit [IsLocalRing R] in
theorem smooth_of_local (f : D →+* R) [IsLocalHom f] [h : E.Smooth R] :
    E.Smooth D where
  two := (isUnit_map_iff f _).mp (by rw [map_ofNat]; exact h.two)
  three := (isUnit_map_iff f _).mp (by rw [map_ofNat]; exact h.three)
  discr := (isUnit_map_iff f _).mp (by rw [map_intCast]; exact h.discr)

theorem Proj.triple_lift [E.Smooth R] (P Q T : E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (g : S →+* R) (p q t : E.Proj S),
      IsDomain S ∧ E.Smooth S ∧ IsLocalHom g ∧
      p.map g = P ∧ q.map g = Q ∧ t.map g = T := by
  let x : Option Bool → E.Proj R
    | none => P
    | some false => Q
    | some true => T
  obtain ⟨S,_,_,_,g,y,hd,hg,_,hy⟩ := tuple_lift (Int.castRingHom R) x
  exact ⟨S, _, inferInstance, g, y none, y (some false), y (some true), hd,
    smooth_of_local g, hg, hy none, hy (some false), hy (some true)⟩

theorem smooth_embeds (E : Curve) (D : Type) [CommRing D] [IsDomain D] [E.Smooth D] :
    ∃ (F : Type) (_ : Field F) (i : D →+* F), E.Smooth F ∧ Function.Injective i :=
  ⟨FractionRing D, inferInstance, algebraMap D _, E.smooth_map (algebraMap D _),
    IsFractionRing.injective ..⟩

end Conjectures.Bsd.SeedEcTower.Curve

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve}
  {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {F : Type} [Field F]

namespace Proj

variable [E.Smooth R]

open IsLocalRing in
theorem exists_col_prim (P Q : E.Proj R) : ∃ i, (P.col Q i).Prim := by
  have := E.smooth_map (residue R)
  obtain ⟨i, hi⟩ := col_prim_field (P.map (residue R)) (Q.map (residue R))
  refine ⟨i, (Kum.prim_map_iff _ (residue R)).mp ?_⟩
  rw [map_col, Kum.prim_scale_iff]
  exact ⟨hi, ((Units.isUnit _).pow _).mul ((Units.isUnit _).pow _)⟩

theorem AddRel.unique {P Q T U : E.Proj R}
    (ht : P.AddRel Q T) (hu : P.AddRel Q U) : T = U := by
  obtain ⟨i, hi⟩ := exists_col_prim P Q
  exact unique_of_rep hi (ht i) (hu i)

private theorem exists_addRel_domain [IsDomain R] (P Q : E.Proj R) :
    ∃ T, P.AddRel Q T := by
  obtain ⟨F,_,f,_,hf⟩ := smooth_embeds E R
  obtain ⟨p,hp⟩ := Point.toProj_bijective.surjective (P.map f)
  obtain ⟨q,hq⟩ := Point.toProj_bijective.surjective (Q.map f)
  have hpq := p.addRel_toProj q
  rw [hp,hq] at hpq
  have hm (i) : ((P.col Q i).map f).Rep (p+q).toProj.kum :=
    Kum.Rep.trans ⟨_, map_col ..⟩ (hpq i)
  obtain ⟨i, hi⟩ := exists_col_prim P Q
  have he : (P.col Q i).Eqn E :=
    Kum.eqn_of_map hf ((hm i).eqn (p+q).toProj.kum_eqn)
  obtain ⟨T,ht⟩ := Kum.exists_rep hi he
  have ht' : T.map f = (p+q).toProj :=
    unique_of_rep (hi.map f) (rep_map ht f) (hm i)
  refine ⟨T, fun j => rep_of_map hf ?_⟩
  rw [ht']
  exact hm j

theorem exists_addRel (P Q : E.Proj R) : ∃ T, P.AddRel Q T := by
  obtain ⟨D,_,_,f,p,q,_,_,_,_,hp,hq,_⟩ := triple_lift P Q 0
  obtain ⟨T,hT⟩ := exists_addRel_domain p q
  rw [← hp, ← hq]
  exact ⟨_,hT.map f⟩

def add (P Q : E.Proj R) : E.Proj R := (exists_addRel P Q).choose

instance : Add (E.Proj R) := ⟨add⟩

theorem addRel (P Q : E.Proj R) : P.AddRel Q (P+Q) :=
  (exists_addRel P Q).choose_spec

theorem AddRel.eq_add {P Q T : E.Proj R} (h : P.AddRel Q T) : T = P+Q :=
  h.unique (addRel P Q)

@[simp] theorem map_add [E.Smooth S] (f : R →+* S) (P Q : E.Proj R) :
    (P+Q).map f = P.map f + Q.map f :=
  ((addRel P Q).map f).eq_add

end Proj

@[simp] theorem Point.toProj_add [E.Smooth F] (P Q : E.Point F) :
    (P+Q).toProj = P.toProj + Q.toProj :=
  (P.addRel_toProj Q).eq_add

namespace Proj

private def Laws [E.Smooth R] (P Q T : E.Proj R) : Prop :=
  (P+Q)+T = P+(Q+T) ∧ -P + P = 0

private theorem field_laws [E.Smooth F] (P Q T : E.Proj F) : Laws P Q T := by
  obtain ⟨p,rfl⟩ := Point.toProj_bijective.surjective P
  obtain ⟨q,rfl⟩ := Point.toProj_bijective.surjective Q
  obtain ⟨t,rfl⟩ := Point.toProj_bijective.surjective T
  exact ⟨by simp only [← Point.toProj_add, add_assoc],
    by rw [← Point.toProj_neg, ← Point.toProj_add, neg_add_cancel, Point.toProj_zero]⟩

variable [E.Smooth R]

private theorem laws (P Q T : E.Proj R) : Laws P Q T := by
  obtain ⟨D,_,_,g,p,q,t,_,_,_,rfl,rfl,rfl⟩ := triple_lift P Q T
  obtain ⟨F,_,f,_,hf⟩ := smooth_embeds E D
  obtain ⟨ha,hn⟩ := field_laws (p.map f) (q.map f) (t.map f)
  simp only [← map_add] at ha
  rw [← map_neg, ← map_add, ← map_zero (E := E) f] at hn
  constructor
  · simpa only [map_add] using congrArg (map g) (map_injective hf ha)
  · simpa only [map_add, map_neg, map_zero] using congrArg (map g) (map_injective hf hn)

theorem add_laws (P Q T : E.Proj R) : (P+Q)+T = P+(Q+T) ∧ -P + P = 0 :=
  laws P Q T

instance : AddCommGroup (E.Proj R) :=
  { add_assoc := fun P Q T => (add_laws P Q T).1, add_zero := fun P => P.addRel_zero.eq_add.symm, zero_add := fun P => P.addRel_zero.comm.eq_add.symm, neg_add_cancel := fun P => (add_laws P 0 0).2, add_comm := fun P Q => (addRel P Q).comm.eq_add
    nsmul := nsmulRec
    zsmul := zsmulRec }

variable [E.Smooth S]

def mapAddHom (f : R →+* S) : E.Proj R →+ E.Proj S :=
  .mk' (map f) (map_add f)

@[simp] theorem map_sub (f : R →+* S) (P Q : E.Proj R) :
    (P-Q).map f = P.map f - Q.map f :=
  root_map_sub (mapAddHom f) P Q

@[simp] theorem map_nsmul (f : R →+* S) (n : ℕ) (P : E.Proj R) :
    (n • P).map f = n • P.map f :=
  root_map_nsmul (mapAddHom f) n P

@[simp] theorem map_zsmul (f : R →+* S) (n : ℤ) (P : E.Proj R) :
    (n • P).map f = n • P.map f :=
  root_map_zsmul (mapAddHom f) n P

end Proj

 

def project (E : Curve) (F : Type) [Field F] [E.Smooth F] : E.Point F ≃+ E.Proj F where
  toEquiv := .ofBijective Point.toProj Point.toProj_bijective
  map_add' := Point.toProj_add

namespace Point

variable [E.Smooth F]

end Point

end Conjectures.Bsd.SeedEcTower.Curve

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

section Grid

namespace Proj

variable {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}

def rawPi (P : ∀ i, E.Proj (R i)) : Raw (∀ i, R i) :=
  Raw.pi fun i => (P i).toRaw

def gridRaw (g : Grid R T) (P : ∀ i, E.Proj (R i)) : Raw T :=
  (rawPi P).map g

theorem gridRaw_good (g : Grid R T) (P : ∀ i, E.Proj (R i)) :
    (gridRaw g P).Good E :=
  (Raw.pi_good _ (fun i => (P i).good)).map g.toRingHom

def grid (g : Grid R T) (P : ∀ i, E.Proj (R i)) : E.Proj T :=
  (gridRaw g P).normalize (gridRaw_good g P)

def gridFactor (g : Grid R T) (P : ∀ i, E.Proj (R i)) : Tˣ :=
  (gridRaw g P).factor (gridRaw_good g P)

theorem grid_spec (g : Grid R T) (P : ∀ i, E.Proj (R i)) :
    (rawPi P).map g = (grid g P).scale (gridFactor g P) :=
  Raw.normalize_spec _

theorem grid_eq (g : Grid R T) (P : ∀ i, E.Proj (R i)) {Q : E.Proj T} {a : T} (ha : IsUnit a)
    (h : (rawPi P).map g = Q.scale a) :
    grid g P = Q ∧ (gridFactor g P : T) = a :=
  Raw.normalize_eq _ ha h

theorem grid_eq' (g : Grid R T) (P : ∀ i, E.Proj (R i)) {Q : E.Proj T}
    (h : (rawPi P).map g = Q.toRaw) :
    grid g P = Q ∧ (gridFactor g P : T) = 1 :=
  Raw.normalize_eq' _ h

theorem grid_proj (P : ∀ i, E.Proj (R i)) (i : ι) :
    grid (.proj R i) P = P i ∧ (gridFactor (.proj R i) P : R i) = 1 :=
  grid_eq' _ _ rfl

theorem grid_thenMap (P : ∀ i, E.Proj (R i)) (f : ∀ j, Grid R (S j)) (g : Grid S T) :
    let Q := fun j => grid (f j) P
    grid (.thenMap f g) P = grid g Q ∧
    (gridFactor (.thenMap f g) P : T) =
      (gridFactor g Q : T) * g (fun j => (gridFactor (f j) P : S j)) := by
  intro Q
  let u : ∀ j, S j := fun j => gridFactor (f j) P
  have hu : IsUnit u :=
    IsUnit.of_mul_eq_one (fun j => ↑((gridFactor (f j) P)⁻¹))
      (funext fun j => Units.mul_inv (gridFactor (f j) P))
  have e : (rawPi P).map (AlgHom.pi f) = (rawPi Q).scale u := by
    refine Raw.ext (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Raw.x (grid_spec (f j) P)
    · exact congrArg Raw.y (grid_spec (f j) P)
    · exact congrArg Raw.z (grid_spec (f j) P)
  apply grid_eq _ _ ((gridFactor g Q).isUnit.mul (hu.map g))
  change ((rawPi P).map (AlgHom.pi f)).map g.toRingHom = _
  rw [e, Raw.map_scale, show (rawPi Q).map g.toRingHom = _ from grid_spec g Q,
    Raw.scale_scale]
  rfl

end Proj

end Grid

variable (E A)

 

abbrev X : Space A where
  pts R := E.Proj R
  map := Proj.grid
  map_proj _ i P := (Proj.grid_proj P i).1
  map_thenMap f g P := (Proj.grid_thenMap P f g).1

 

def theta : Line (E.X A) :=
  -{ act := fun t => Proj.gridFactor t.grid t.x
     proj := fun _ i P => (Proj.grid_proj P i).2
     comp := fun f g P => (Proj.grid_thenMap P f g).2 }

def sx : (E.X A).Fn := fun _ P => P.x

def sy : (E.X A).Fn := fun _ P => P.y

def sz : (E.X A).Fn := fun _ P => P.z

variable {A}

variable {R S : LR A}

variable (A)

theorem grid_zero {ι : Type} {R : ι → LR A} {S : LR A}
    (g : Grid R S) :
    Proj.grid g (fun _ => 0) = (0 : E.Proj S) ∧
      (Proj.gridFactor (E := E) g (fun _ => 0) : S) = 1 :=
  Proj.grid_eq' _ _ (Raw.ext (map_one g) (map_one g) (map_zero g))

 

def origin : pt A ⟶ E.X A where
  app {R} _ := (0 : E.Proj R)
  natural g _ := (grid_zero E A g).1.symm

variable {E A} {Y : Space A}

 

end Conjectures.Bsd.SeedEcTower.Curve

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

instance (R : LR A) [E.Smooth A] : E.Smooth R := E.smooth_map (algebraMap A R)

namespace Proj

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

theorem grid_kum (P : ∀ i, E.Proj (R i)) :
    (Kum.pi fun i => (P i).kum).map g =
      (grid g P).kum.scale ((gridFactor g P : S)^2) := by
  change (⟨g _, g ((rawPi P).z ^ 2), g ((rawPi P).y * (rawPi P).z)⟩ : Kum S) = _
  rw [map_pow, map_mul]
  exact kum_of_raw (grid_spec g P)

theorem grid_col (P Q : ∀ i, E.Proj (R i)) (j) :
    (Kum.pi fun i => (P i).col (Q i) j).map g =
      ((grid g P).col (grid g Q) j).scale
        ((gridFactor g P : S)^4 * (gridFactor g Q : S)^4) := by
  simp only [col, pi_colK]
  rw [show 4 = 2*2 from rfl, pow_mul, pow_mul]
  exact E.map_colK_of_scale _ _ g.toRingHom (grid_kum g P) (grid_kum g Q) j

theorem addRel_grid {P Q T : ∀ i, E.Proj (R i)} (h : ∀ i, (P i).AddRel (Q i) (T i)) :
    (grid g P).AddRel (grid g Q) (grid g T) := by
  intro j
  apply Kum.Rep.of_scale (((gridFactor g P).isUnit.pow 4).mul ((gridFactor g Q).isUnit.pow 4))
  rw [← grid_col]
  exact ((Kum.pi_rep (fun i => h i j)).map g.toRingHom).trans ⟨_, grid_kum g T⟩

theorem grid_add [E.Smooth A] (P Q : ∀ i, E.Proj (R i)) :
    grid g (P + Q) = grid g P + grid g Q :=
  (addRel_grid g (T := P + Q) (fun i => addRel (P i) (Q i))).eq_add

end Proj

instance [E.Smooth A] : Space.Group (X := E.X A) where
  pts R := inferInstanceAs (AddCommGroup (E.Proj R))
  map_add g P Q := Proj.grid_add g P Q

def points (E : Curve) (F : Type) [Field F] [E.Smooth F] :
    E.Point F ≃+ (pt F ⟶ E.X F) :=
  (E.project F).trans (E.X F).valueEquiv.symm

variable {F L : Type} [Field F] [Field L] [E.Smooth F]

end Conjectures.Bsd.SeedEcTower.Curve

section

namespace Conjectures.Bsd.SeedEcTower

structure RootI (A : Type*) [CommRing A] where
  val : A
  sq : val ^ 2 = -1

theorem RootI.ext {A : Type*} [CommRing A] {x y : RootI A} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem RootI.ext_iff {A : Type*} [CommRing A] {x y : RootI A} : x = y ↔ x.val = y.val :=
  ⟨fun h => by rw [h], RootI.ext⟩

structure OptI (A : Type*) [CommRing A] where
  isSome : Prop
  get : isSome → RootI A

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

namespace RootI

instance : Neg (RootI A) := ⟨fun i => ⟨-i.val, (neg_sq _).trans i.sq⟩⟩

@[simp] theorem val_neg (i : RootI A) : (-i).val = -i.val := rfl

instance : InvolutiveNeg (RootI A) where
  neg_neg i := by apply RootI.ext; simp

variable (i : RootI A)

theorem mul_self : i.val * i.val = -1 := (pow_two i.val).symm.trans i.sq

theorem pow_four : i.val ^ 4 = 1 :=
  calc
    _ = (i.val ^ 2)^2 := pow_mul _ 2 2
    _ = 1 := by rw [i.sq, neg_sq, one_pow]

theorem mul_neg_eq : i.val * (-i.val) = 1 := by rw [mul_neg, i.mul_self, neg_neg]

theorem isUnit : IsUnit i.val := IsUnit.of_mul_eq_one _ i.mul_neg_eq

theorem eq_or_eq_neg [NoZeroDivisors A] (j : RootI A) : i = j ∨ i = -j := by
  rw [RootI.ext_iff, RootI.ext_iff (y := -j), val_neg, ← sq_eq_sq_iff_eq_or_eq_neg, i.sq, j.sq]

def map (f : A →+* B) : RootI B :=
  ⟨f i.val, by rw [← map_pow, i.sq, map_neg, map_one]⟩

@[simp] theorem neg_map (f : A →+* B) : (-i).map f = -(i.map f) :=
  RootI.ext (map_neg _ _)

theorem map_map (f : A →+* B) (g : B →+* C) : (i.map f).map g = i.map (g.comp f) := rfl

theorem map_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (fun i : RootI A => i.map f) :=
  fun _ _ h => RootI.ext (hf (congrArg val h))

end RootI

namespace OptI

def none : OptI A := ⟨False, False.elim⟩

def some (i : RootI A) : OptI A := ⟨True, fun _ => i⟩

instance : Inhabited (OptI A) := ⟨none⟩

variable {I J : OptI A}

theorem ext (h : I.isSome ↔ J.isSome)
    (hget : ∀ hI hJ, I.get hI = J.get hJ) : I = J := by
  cases I with
  | mk u i =>
    cases J with
    | mk v j =>
      obtain rfl : u = v := propext h
      congr
      exact funext fun hu => hget hu hu

theorem eq_some_get (h : I.isSome) : I = some (I.get h) :=
  ext (iff_of_true h trivial) fun _ _ => rfl

theorem eq_none (h : ¬ I.isSome) : I = none :=
  ext (iff_of_false h id) fun _ hj => False.elim hj

@[simp] theorem some_inj {i j : RootI A} : some i = some j ↔ i = j :=
  ⟨fun h => by simpa only [some, OptI.mk.injEq, heq_eq_eq, true_and, funext_iff, forall_true_left] using h,
   congrArg some⟩

noncomputable def cases {motive : OptI A → Sort*} (none : motive none) (some : ∀ i, motive (some i))
    (I : OptI A) : motive I := by
  by_cases h : I.isSome
  · rw [eq_some_get h]; apply some
  · rw [eq_none h]; exact none

instance : Neg (OptI A) := ⟨fun I => ⟨I.isSome, fun h => -(I.get h)⟩⟩

variable (I)

instance : InvolutiveNeg (OptI A) where
  neg_neg _ := ext Iff.rfl (fun _ _ => neg_neg _)

def map (f : A →+* B) : OptI B := ⟨I.isSome, fun h => (I.get h).map f⟩

@[simp] theorem neg_map (f : A →+* B) : (-I).map f = -(I.map f) :=
  ext Iff.rfl (fun _ _ => RootI.neg_map _ _)

theorem map_map (f : A →+* B) (g : B →+* C) : (I.map f).map g = I.map (g.comp f) := rfl

end OptI

end Conjectures.Bsd.SeedEcTower

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y Z : Space A} {ι : Type*}

namespace Space

@[simp] theorem id_comap (s : X.Fn) : Hom.comap (𝟙 X) s = s := rfl

theorem comp_comap (g : Z ⟶ Y) (f : Y ⟶ X) (s : X.Fn) :
    (g ≫ f).comap s = g.comap (f.comap s) := rfl

theorem extend_comap (φ : A →+* B) (f : Y ⟶ X) (s : X.Fn) :
    Y.extend φ (f.comap s) = (f.base φ).comap (X.extend φ s) := rfl

end Space

namespace Line

structure Ready (L : Line X) (o : pt A ⟶ X) : Prop where
  pull_eq : L.pull o = 0
  pic_eq : L.pic = 0

structure Rigid (L : Line X) (o : pt A ⟶ X) (s : X.Fn) : Prop where
  mem : s ∈ L.sects
  isUnit : IsUnit s
  comap_eq : o.comap s = 1

variable {L M N : Line X} {o : pt A ⟶ X} {f : Y ⟶ X} {P Q : Line Y} {y : pt A ⟶ Y} {s t : X.Fn}

theorem one_mem_iff : 1 ∈ L.sects ↔ L = 0 := by
  refine ⟨fun h => ext fun t => Units.ext ?_, fun h => h.symm ▸ one_mem⟩
  simpa using (h t).symm

theorem ready_sub : (M-L).Ready o ↔ L.pull o = M.pull o ∧ L.pic = M.pic := by
  constructor
  · rintro ⟨h,k⟩
    rw [pull_sub, sub_eq_zero] at h
    rw [map_sub, sub_eq_zero] at k
    exact ⟨h.symm,k.symm⟩
  · rintro ⟨h,k⟩
    exact ⟨by rw [pull_sub,h,sub_self], by rw [map_sub,k,sub_self]⟩

namespace Rigid

theorem ready (h : L.Rigid o s) : L.Ready o := by
  refine ⟨one_mem_iff.mp ?_, pic_eq_zero.mpr ⟨_,h.mem,h.isUnit⟩⟩
  rw [← h.comap_eq]
  exact L.comap_mem o h.mem

theorem one : (0 : Line X).Rigid o 1 := ⟨one_mem,isUnit_one,map_one _⟩

theorem mul (hs : L.Rigid o s) (ht : M.Rigid o t) : (L+M).Rigid o (s*t) :=
  ⟨mul_mem hs.mem ht.mem, hs.isUnit.mul ht.isUnit,
   by rw [map_mul, hs.comap_eq, ht.comap_eq, one_mul]⟩

theorem trans (hs : (M-L).Rigid o s) (ht : (N-M).Rigid o t) :
    (N-L).Rigid o (t*s) := by
  simpa only [sub_add_sub_cancel] using ht.mul hs

theorem inv_of_mul (hs : L.Rigid o s) (e : s*t = 1) : (-L).Rigid o t := by
  refine ⟨inv_mem_of_mul hs.mem e, IsUnit.of_mul_eq_one_right s e, ?_⟩
  simpa only [map_mul, hs.comap_eq, map_one, one_mul] using congrArg o.comap e

theorem inv {u : X.Fnˣ} (h : L.Rigid o u) : (-L).Rigid o ↑(u⁻¹) :=
  h.inv_of_mul (Units.mul_inv _)

theorem pow (h : L.Rigid o s) (n : ℕ) : (n • L).Rigid o (s ^ n) :=
  ⟨pow_mem h.mem n, h.isUnit.pow n, by rw [map_pow, h.comap_eq, one_pow]⟩

theorem zpow {u : X.Fnˣ} (h : L.Rigid o u) (n : ℤ) : (n • L).Rigid o ↑(u ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, zpow_neg]
    apply inv
    simpa only [natCast_zsmul, zpow_natCast, Units.val_pow_eq_pow_val] using h.pow (n+1)

theorem prod {S : Finset ι} {L : ι → Line X} {s : ι → X.Fn}
    (h : ∀ i ∈ S, (L i).Rigid o (s i)) :
    (∑ i ∈ S, L i).Rigid o (∏ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using (one (o := o))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

theorem comap (h : L.Rigid o s) (f : Y ⟶ X) (hf : y ≫ f = o) :
    (L.pull f).Rigid y (f.comap s) :=
  ⟨L.comap_mem f h.mem, h.isUnit.map _, by rw [← comp_comap, hf, h.comap_eq]⟩

theorem extend (h : L.Rigid o s) (φ : A →+* B) :
    (L.base φ).Rigid (o.base φ) (X.extend φ s) :=
  ⟨L.extend_mem φ h.mem, h.isUnit.map _,
   (extend_comap φ o s).symm.trans (by rw [h.comap_eq, map_one]; rfl)⟩

variable [X.ProperConnected]

 

theorem unique_of_mem (hs : L.Rigid o s) (ht : t ∈ L.sects) (e : o.comap t = 1) :
    s = t := by
  let u := hs.isUnit.unit
  have hu : L.Rigid o u := hs
  let v : X.Fn := ↑(u⁻¹)
  have hv : (-L).Rigid o v := hu.inv
  have hreg : v * t ∈ X.Reg := by
    simpa only [neg_add_cancel, mem_zero] using Line.mul_mem hv.mem ht
  apply hv.isUnit.mul_left_cancel
  change v * s = v * t
  rw [show v * s = 1 from Units.inv_mul u]
  have hc := reg_comap_const hreg (X.toPt ≫ o) (𝟙 X)
  rwa [id_comap, comp_comap, map_mul, hv.comap_eq, e, one_mul, map_one] at hc

theorem unique (hs : L.Rigid o s) (ht : L.Rigid o t) : s = t :=
  hs.unique_of_mem ht.mem ht.comap_eq

end Rigid

private theorem exists_rigid (h : L.Ready o) : ∃ s, L.Rigid o s := by
  obtain ⟨s,hs,u⟩ := pic_eq_zero.mp h.pic_eq
  let v : X.Fn := ↑(u.unit⁻¹)
  have hv : v ∈ (-L).sects := inv_mem (u := u.unit) hs
  have hou := (-L).comap_mem o hv
  rw [pull_neg, h.pull_eq, neg_zero, mem_zero] at hou
  have ht : X.toPt.comap (o.comap v) ∈ (0 : Line X).sects :=
    mem_zero.mpr (X.toPt.comap_reg hou)
  refine ⟨s * X.toPt.comap (o.comap v), ?_, u.mul ((Units.isUnit (u.unit⁻¹)).map _ |>.map _), ?_⟩
  · simpa only [add_zero] using mul_mem hs ht
  · rw [map_mul, ← comp_comap, show o ≫ X.toPt = 𝟙 (pt A) from rfl, id_comap,
        ← map_mul, show s*v=1 from Units.mul_inv u.unit, map_one]

open scoped Classical in
def canon (L : Line X) (o : pt A ⟶ X) : X.Fn :=
  if L = 0 then 1 else if h : L.Ready o then (exists_rigid h).choose else 1

@[simp] theorem canon_zero : (0 : Line X).canon o = 1 := by rw [canon, ite_eq_left rfl]

theorem canon_of_not_ready (h : ¬L.Ready o) : L.canon o = 1 := by simp [canon,h]

theorem Ready.rigid (h : L.Ready o) : L.Rigid o (L.canon o) := by
  by_cases e : L = 0
  · rw [e,canon_zero]; exact Rigid.one
  rw [canon, ite_eq_right e, dite_eq_left h]
  exact (exists_rigid h).choose_spec

@[simp] theorem canon_isUnit (L : Line X) (o : pt A ⟶ X) : IsUnit (L.canon o) := by
  by_cases h : L.Ready o
  · exact h.rigid.isUnit
  simp [canon_of_not_ready h]

def canonUnit (L : Line X) (o : pt A ⟶ X) : X.Fnˣ := (L.canon_isUnit o).unit

namespace Ready

theorem zero : (0 : Line X).Ready o := Rigid.one.ready

theorem rigid_unit (h : L.Ready o) : L.Rigid o (L.canonUnit o) := h.rigid

theorem add (h : L.Ready o) (k : M.Ready o) : (L+M).Ready o :=
  (h.rigid.mul k.rigid).ready

theorem neg (h : L.Ready o) : (-L).Ready o := h.rigid_unit.inv.ready

theorem nsmul (h : L.Ready o) (n : ℕ) : (n • L).Ready o := (h.rigid.pow n).ready

theorem zsmul (h : L.Ready o) (n : ℤ) : (n • L).Ready o := (h.rigid_unit.zpow n).ready

theorem symm (h : (M-L).Ready o) : (L-M).Ready o := neg_sub M L ▸ h.neg

theorem trans (h : (M-L).Ready o) (k : (N-M).Ready o) : (N-L).Ready o :=
  (h.rigid.trans k.rigid).ready

theorem pull (h : L.Ready o) (f : Y ⟶ X) (hf : y ≫ f = o) :
    (L.pull f).Ready y := (h.rigid.comap f hf).ready

theorem base (h : L.Ready o) (φ : A →+* B) :
    (L.base φ).Ready (o.base φ) := (h.rigid.extend φ).ready

variable [X.ProperConnected]

end Ready

section

variable [X.ProperConnected] (L M) (o)

end

 

 

def cpull (L : Line X) (f : Y ⟶ X) (P : Line Y) (y : pt A ⟶ Y) : X.Fn →ₗ[A] Y.Fn where
  toFun s := (P - L.pull f).canon y * f.comap s
  map_add' _ _ := by rw [map_add, mul_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm]; rfl

variable {z : pt A ⟶ Z}

section

variable (L f P y s)

end

namespace Ready

variable {g : Z ⟶ Y} {U : Line Z}

theorem comp (h : (P - L.pull f).Ready y) (k : (U - P.pull g).Ready z)
    (hg : z ≫ g = y) :
    (U - L.pull (g ≫ f)).Ready z := by
  have e := h.pull g hg
  rw [pull_sub] at e
  rw [pull_comp]
  exact e.trans k

variable [Y.ProperConnected]

end Ready

end Line

end Conjectures.Bsd.SeedEcTower.AG

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

 

structure Rot (E : Curve) (A : Type) [CommRing A] where
  val : A
  pow_four : val ^ 4 = 1
  sq_b : (E.b : A) * val ^ 2 = E.b

theorem Rot.ext {E : Curve} {A : Type} [CommRing A] {u v : Rot E A} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp_all

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

namespace Rot

instance : One (Rot E A) := ⟨⟨1, one_pow _, by simp⟩⟩

instance : Neg (Rot E A) :=
  ⟨fun u => ⟨-u.val, by rw [show (-u.val)^4 = u.val^4 by ring, u.pow_four], by simpa using u.sq_b⟩⟩

instance : Mul (Rot E A) where
  mul u v := ⟨u.val * v.val,
    by rw [mul_pow, u.pow_four, v.pow_four, one_mul],
    by rw [mul_pow, ← mul_assoc, u.sq_b, v.sq_b]⟩

def gauss (i : RootI A) : Rot aux A := ⟨i.val, i.pow_four, by simp [aux, Conjectures.Bsd.SeedEC.Curve.aux]⟩

variable (u v : Rot E A)

@[simp] theorem val_one : (1 : Rot E A).val = 1 := rfl

@[simp] theorem val_neg : (-u).val = -u.val := rfl

@[simp] theorem val_mul : (u * v).val = u.val * v.val := rfl

@[simp] theorem val_gauss (i : RootI A) : (gauss i).val = i.val := rfl

theorem isUnit : IsUnit u.val :=
  IsUnit.of_mul_eq_one (u.val ^ 3) (by rw [← pow_succ', u.pow_four])

theorem pow_six : u.val ^ 6 = u.val ^ 2 := by
  rw [show 6 = 4 + 2 from rfl, pow_add, u.pow_four, one_mul]

def map (f : A →+* B) : Rot E B :=
  ⟨f u.val, by rw [← map_pow, u.pow_four, map_one],
    by simpa using congrArg f u.sq_b⟩

@[simp] theorem val_map (f : A →+* B) : (u.map f).val = f u.val := rfl

@[simp] theorem neg_map (f : A →+* B) : (-u).map f = -(u.map f) := by apply Rot.ext; simp

theorem on {x y : A} (h : E.On x y) :
    E.On (x * u.val ^ 2) (y * u.val) := by
  unfold On at *
  rw [mul_pow, mul_pow, ← pow_mul, show 2 * 3 = 6 from rfl, u.pow_six, h, add_mul, add_mul, u.sq_b, mul_assoc]

def raw (p : Raw A) : Raw A := ⟨p.x, p.y, p.z * u.val⟩

@[simp] theorem raw_x (u : Rot E A) (p : Raw A) : (raw u p).x = p.x := rfl
@[simp] theorem raw_y (u : Rot E A) (p : Raw A) : (raw u p).y = p.y := rfl
@[simp] theorem raw_z (u : Rot E A) (p : Raw A) : (raw u p).z = p.z * u.val := rfl

theorem raw_eqn (P : E.Proj A) :
    P.y ^ 2 = P.x ^ 3 + E.a * P.x * (P.z * u.val)^4 + E.b * (P.z * u.val)^6 := by
  rw [mul_pow, mul_pow, u.pow_four, mul_one, u.pow_six, mul_comm (P.z ^ 6),
      ← mul_assoc, u.sq_b]
  exact P.eqn

theorem raw_scale (p : Raw A) (a : A) : u.raw (p.scale a) = (u.raw p).scale a :=
  Raw.ext rfl rfl (mul_right_comm _ _ _)

theorem raw_map (p : Raw A) (f : A →+* B) :
    (u.map f).raw (p.map f) = (u.raw p).map f :=
  Raw.ext rfl rfl (root_map_mul f p.z u.val).symm

variable (P : E.Proj A)

open scoped Classical in
def proj : E.Proj A :=
  if h : IsUnit P.z then
    Proj.affine _ _ (u.on (P.on h))
  else
    ⟨u.raw P.toRaw, u.raw_eqn P,
      .inr ⟨fun hu => h (isUnit_of_mul_isUnit_left hu), P.near h⟩⟩

open scoped Classical in
def factor : A := if IsUnit P.z then u.val else 1

theorem factor_isUnit : IsUnit (u.factor P) := by
  unfold factor
  split
  · exact u.isUnit
  · exact isUnit_one

theorem spec : u.raw P.toRaw = (u.proj P).scale (u.factor P) := by
  unfold proj factor
  by_cases h : IsUnit P.z
  · rw [dite_eq_left h, ite_eq_left h]
    simp only [Raw.ext_iff, raw_x, raw_y, raw_z, Raw.scale_x, Raw.scale_y, Raw.scale_z,
      Proj.x_affine, Proj.y_affine, Proj.z_affine, P.z_eq_one h]
    exact ⟨by rw [mul_assoc, ← pow_add, u.pow_four, mul_one],
      by rw [mul_assoc, ← pow_succ', u.pow_four, mul_one], trivial⟩
  · rw [dite_eq_right h, ite_eq_right h, Raw.scale_one]

theorem proj_near (h : ¬ IsUnit P.z) : (u.proj P).toRaw = u.raw P.toRaw := by
  rw [proj, dite_eq_right h]

@[simp] theorem proj_zero [IsLocalRing A] : u.proj 0 = 0 := by
  rw [← Proj.z_eq_zero, proj_near _ _ (by simp)]
  simp

theorem proj_map [IsLocalRing B] (f : A →+* B) :
    (u.map f).proj (P.map f) = (u.proj P).map f := by
  refine (Proj.scale_unique (((u.map f).factor_isUnit (P.map f)).mul (P.factor f).isUnit)
    (((u.proj P).factor f).isUnit.mul ((u.factor_isUnit P).map f)) ?_).1
  rw [← Raw.scale_scale, ← spec, ← raw_scale, ← P.map_spec, raw_map,
      spec, Raw.map_scale, (u.proj P).map_spec, Raw.scale_scale]

abbrev overR (R : LR A) : Rot E R := u.map (algebraMap A R)

theorem grid {ι : Type} {R : ι → LR A} {S : LR A}
    (g : Grid R S) (x : ∀ i, E.Proj (R i)) :
    let y := fun i => (u.overR (R i)).proj (x i)
    (u.overR S).proj (Proj.grid g x) = Proj.grid g y ∧
    (u.overR S).factor (Proj.grid g x) * (Proj.gridFactor g x : S) =
      (Proj.gridFactor g y : S) * g (fun i => (u.overR (R i)).factor (x i)) := by
  intro y
  let b := fun i => (u.overR (R i)).factor (x i)
  have hb : IsUnit b :=
    IsUnit.of_mul_eq_one (fun i => ↑((u.overR (R i)).factor_isUnit (x i)).unit⁻¹)
      (funext fun i => ((u.overR (R i)).factor_isUnit (x i)).mul_val_inv)
  let w := u.map (algebraMap A (∀ i, R i))
  have hw : u.overR S = w.map g.toRingHom := Rot.ext (g.commutes u.val).symm
  have hx : w.raw (Proj.rawPi x) = (Proj.rawPi y).scale b :=
    Raw.ext (funext fun i => congrArg Raw.x ((u.overR (R i)).spec (x i)))
      (funext fun i => congrArg Raw.y ((u.overR (R i)).spec (x i)))
      (funext fun i => congrArg Raw.z ((u.overR (R i)).spec (x i)))
  refine Proj.scale_unique ((factor_isUnit ..).mul (Units.isUnit _))
    ((Units.isUnit _).mul (hb.map g)) ?_
  have ex : (Proj.rawPi x).map g.toRingHom = _ := Proj.grid_spec g x
  have ey : (Proj.rawPi y).map g.toRingHom = _ := Proj.grid_spec g y
  rw [← Raw.scale_scale, ← spec, ← raw_scale, ← ex, hw, raw_map, hx,
      Raw.map_scale, ey, Raw.scale_scale]
  rfl

 

def hom : E.X A ⟶ E.X A where
  app {R} := (u.overR R).proj
  natural g x := (u.grid g x).1

def mult : (E.X A).Fn := fun R x => (u.overR R).factor x

end Rot

end Conjectures.Bsd.SeedEcTower.Curve

namespace Conjectures.Bsd.SeedEcTower.RootI

open Curve AG AG.Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] (i : RootI A)

 

def proj : aux.Proj A → aux.Proj A := (Rot.gauss i).proj

theorem on {x y : A} (h : aux.On x y) : aux.On (-x) (i.val * y) := by
  rw [mul_comm]
  simpa [i.sq, Rot.gauss, mul_neg_one] using (Rot.gauss i).on h

@[simp] theorem proj_zero [IsLocalRing A] : i.proj 0 = 0 := Rot.proj_zero _

variable (P : aux.Proj A)

theorem proj_near (h : ¬ IsUnit P.z) :
    (i.proj P).toRaw = ⟨P.x, P.y, P.z * i.val⟩ :=
  Rot.proj_near (Rot.gauss i) P h

theorem map_proj [IsLocalRing B] (f : A →+* B) :
    (i.proj P).map f = (i.map f).proj (P.map f) :=
  (Rot.proj_map (Rot.gauss i) P f).symm

 

def hom : aux.X A ⟶ aux.X A := (Rot.gauss i).hom

end Conjectures.Bsd.SeedEcTower.RootI

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.RootI

open AG AG.Space CategoryTheory Curve

variable {A : Type} [CommRing A] (i : RootI A)

private def turn (P : Kum A) : Kum A := ⟨P.x, -P.u, P.v * i.val⟩

private theorem turn_scale (P : Kum A) (a : A) :
    turn i (P.scale a) = (turn i P).scale a :=
  Kum.ext rfl (neg_mul _ _).symm (mul_right_comm _ _ _)

private theorem turn_proj (P : aux.Proj A) :
    turn i P.kum = (i.proj P).kum.scale ((Rot.gauss i).factor P ^ 2) := by
  have h : (⟨P.x, P.y, P.z * i.val⟩ : Raw A) = (i.proj P).scale ((Rot.gauss i).factor P) :=
    (Rot.gauss i).spec P
  rw [← Proj.kum_of_raw h, mul_pow, i.sq, mul_neg_one, ← mul_assoc]
  rfl

private theorem col_turn (P Q : Kum A) (j : Bool) :
    aux.colK (i.turn P) (i.turn Q) j =
      (i.turn (aux.colK P Q j)).scale (if j then -1 else 1) := by
  have hg : Kum.g (-1) 0 (i.turn P) (i.turn Q) = Kum.g (-1) 0 P Q := by
    simp [Kum.g, turn]
  have hh : Kum.h (-1) 0 (i.turn P) (i.turn Q) = -Kum.h (-1) 0 P Q := by
    simp [Kum.h, turn]; ring
  have hr : Kum.r (i.turn P) (i.turn Q) = Kum.r P Q := by
    unfold Kum.r turn; dsimp; ring
  have hw₁ (P Q : Kum A) :
      Kum.w₁ (-1) 0 (i.turn P) (i.turn Q) = Kum.w₁ (-1) 0 P Q := by
    simp [Kum.w₁, turn]
    ring
  have hw₂ (P Q : Kum A) :
      Kum.w₂ (-1) 0 (i.turn P) (i.turn Q) = Kum.w₂ (-1) 0 P Q := by
    simp [Kum.w₂, turn]
    ring
  have hv : (i.turn P).v * (i.turn Q).v = -(P.v * Q.v) := by
    unfold turn
    rw [mul_mul_mul_comm, i.mul_self, mul_neg_one]
  cases j <;> apply Kum.ext <;>
    (simp [aux, Conjectures.Bsd.SeedEC.Curve.aux, colK, Kum.col, Kum.g, Kum.h, Kum.r,
      Kum.w₁, Kum.w₂, hg, hh, hr, hw₁, hw₂, hv, turn] <;>
     ring_nf <;> (try rw [i.sq]) <;> ring)

private theorem addRel_turn {P Q T : aux.Proj A} (h : P.AddRel Q T) :
    (i.proj P).AddRel (i.proj Q) (i.proj T) := by
  intro j
  obtain ⟨a,ha⟩ := h j
  change aux.colK P.kum Q.kum j = T.kum.scale a at ha
  have e := col_turn i P.kum Q.kum j
  rw [turn_proj, turn_proj, ha, turn_scale, turn_proj, Kum.scale_scale, Kum.scale_scale] at e
  rw [colK, Kum.col_scale] at e
  exact Kum.Rep.of_scale
    ((((Rot.gauss i).factor_isUnit P).pow 2 |>.pow 2).mul
      (((Rot.gauss i).factor_isUnit Q).pow 2 |>.pow 2))
    ⟨_,e⟩

section

section

variable [aux.Smooth A]

@[simp] theorem proj_add [IsLocalRing A] (P Q : aux.Proj A) :
    i.proj (P + Q) = i.proj P + i.proj Q :=
  (addRel_turn i (P.addRel Q)).eq_add

end

section

variable {F K : Type} [Field F] [aux.Smooth F] [Field K] [aux.Smooth K]

variable (j : RootI F)

 

def point : aux.Point F →+ aux.Point F where
  toFun P := (aux.project F).symm (j.proj P.toProj)
  map_zero' := by simp
  map_add' _ _ := by simp

variable (P : aux.Point F)

end

end

end Conjectures.Bsd.SeedEcTower.RootI

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [E.Smooth A]

variable {Y Z : Space A}

namespace Curve

variable (x y : Y ⟶ E.X A)

 

def poincare : Line Y :=
  (E.theta A).pull (x + y) - ((E.theta A).pull x + (E.theta A).pull y)

theorem poincare_comm : E.poincare x y = E.poincare y x := by
  rw [poincare,poincare, add_comm x, add_comm ((E.theta A).pull x)]

end Curve

 

class CubeLaw : Prop where
  pic_add_right (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    {Y : Space A} (x y z : Y ⟶ E.X A) :
    (E.poincare x (y + z)).pic = (E.poincare x y).pic + (E.poincare x z).pic

namespace Curve

variable [CubeLaw]

variable (x y z : Y ⟶ E.X A)

theorem pic_poincare_add_right :
    (E.poincare x (y + z)).pic = (E.poincare x y).pic + (E.poincare x z).pic :=
  CubeLaw.pic_add_right ..

theorem pic_poincare_add_left :
    (E.poincare (x + y) z).pic = (E.poincare x z).pic + (E.poincare y z).pic := by
  rw [poincare_comm, pic_poincare_add_right, poincare_comm, E.poincare_comm z y]

private def poincareRight : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun y => (E.poincare x y).pic) (E.pic_poincare_add_right x)

private def poincareLeft : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun x => (E.poincare x y).pic) (fun x x' => E.pic_poincare_add_left x x' y)

variable (A)

end Curve

namespace RootI

open Curve

variable [aux.Smooth A] (i : RootI A) (x y : Y ⟶ aux.X A)

end RootI

end Conjectures.Bsd.SeedEcTower

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable (E : Curve) (A : Type) [CommRing A] {B : Type} [CommRing B]

variable {ι κ : Type} (c : ι → Color)

 

abbrev powX : Space A := pi fun i => ((c i).curve E).X A

 

def axis (i : ι) : E.powX A c ⟶ ((c i).curve E).X A := proj _ i

 

def axisLine (i : ι) : Line (E.powX A c) :=
  (((c i).curve E).theta A).pull (E.axis A c i)

 

def axes (f : κ → ι) : E.powX A c ⟶ E.powX A (c ∘ f) :=
  Hom.pi fun j => E.axis A c (f j)

variable {A}

variable {E c}

end Conjectures.Bsd.SeedEcTower.Curve

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

open scoped Quaternion

 

def gaussRe (q : ℍ) : ℤ := ⌊q.re⌋

def gaussIm (q : ℍ) : ℤ := ⌊q.imI⌋

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]

variable {ι κ : Type}

 

 

def colorId (A : Type) [CommRing A] [E.Smooth A] (a b : Color) :
    (b.curve E).X A ⟶ (a.curve E).X A :=
  if h : b = a then h ▸ 𝟙 _ else 0

 

def axisAt (A : Type) [CommRing A] [E.Smooth A] (a : Color) (c : ι → Color) (i : ι) :
    E.powX A c ⟶ (a.curve E).X A :=
  E.axis A c i ≫ E.colorId A a (c i)

variable (I : OptI A)

open scoped Classical in
def colorI (I : OptI A) (a : Color) : (a.curve E).X A ⟶ (a.curve E).X A :=
  match a with
  | .E => 0
  | .M => if h : I.isSome then (I.get h).hom else 0

 

def scalar (I : OptI A) (a b : Color) (q : ℍ) : (b.curve E).X A ⟶ (a.curve E).X A :=
  gaussRe q • E.colorId A a b + gaussIm q • (E.colorId A a b ≫ E.colorI I a)

section

variable (c : ι → Color) (d : κ → Color) (B : QMat ι κ)

 

def lin (I : OptI A) (c : ι → Color) (d : κ → Color) (B : QMat ι κ) : E.powX A d ⟶ E.powX A c :=
  Hom.pi fun i => ∑ᶠ j, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j)

end

section

variable (a : Color) (c : ι → Color) (v : QRow ι)

 

def row (I : OptI A) (a : Color) (c : ι → Color) (v : QRow ι) : E.powX A c ⟶ (a.curve E).X A :=
  E.lin I (fun _ => a) c v ≫ E.axis A (fun _ => a) ()

end

 

 

def cross (I : OptI A) (a b : Color) {Y : Space A}
    (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A) (q : ℍ) : Line Y :=
  gaussRe q • (a.curve E).poincare x (y ≫ E.colorId A a b) +
  gaussIm q • (a.curve E).poincare x ((y ≫ E.colorId A a b) ≫ E.colorI I a)

variable (c : ι → Color)

open scoped Classical in
def widthTerm (I : OptI A) (c : ι → Color) (W : HMat ι) (i j : ι) : Line (E.powX A c) :=
  if i = j then gaussRe (W i j) • E.axisLine A c i
  else E.cross I (c i) (c j) (E.axis A c i) (E.axis A c j) ((2 : ℝ)⁻¹ • W i j)

 

def width (I : OptI A) (c : ι → Color) (W : HMat ι) : Line (E.powX A c) :=
  ∑ᶠ i, ∑ᶠ j, E.widthTerm I c W i j

structure StrictWidth (I : OptI A) (c : ι → Color) (L : Line (E.powX A c)) (W : HMat ι) : Prop where
  integral : W.Integral I.isSome c
  rigidified : L.pull (0 : pt A ⟶ E.powX A c) = 0
  double : (L.pull ((2:ℕ) • 𝟙 _)).pic = (E.width I c ((4:ℕ) • W)).pic

 

 

def widthPullN (I : OptI A) (c : ι → Color) (W : HMat ι) (n : ℕ) :
    (E.powX A c).Fn →ₗ[A] (E.powX A c).Fn :=
  (E.width I c W).cpull (n • 𝟙 _) (E.width I c ((n ^ 2) • W)) 0

 

def widthPull (I : OptI A) (c : ι → Color) (d : κ → Color) (W : HMat ι) (B : QMat ι κ) :
    (E.powX A c).Fn →ₗ[A] (E.powX A d).Fn :=
  (E.width I c W).cpull (E.lin I c d B) (E.width I d (W.pull B)) 0

end Curve

end Conjectures.Bsd.SeedEcTower

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

def complexRootI : RootI ℂ := ⟨Complex.I, Complex.I_sq⟩

namespace RootI

variable {A B : Type*} [CommRing A] [CommRing B]

variable {K : Type*} [Field K]

instance [IsAlgClosed K] : Nonempty (RootI K) := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  exact ⟨⟨x,h⟩⟩

theorem map_surjective (f : A →+* B) [Nonempty (RootI A)] [NoZeroDivisors B] :
    Function.Surjective (fun i : RootI A => i.map f) := by
  intro j
  obtain ⟨i⟩ := ‹Nonempty (RootI A)›
  rcases j.eq_or_eq_neg (i.map f) with rfl | rfl
  · exact ⟨i,rfl⟩
  · exact ⟨-i,i.neg_map f⟩

end RootI

 

noncomputable def kbEmbed : KB →+* ℂ := (IsAlgClosed.lift : KB →ₐ[ℚ] ℂ).toRingHom

def kbRootI : RootI KB :=
  Classical.choose (RootI.map_surjective kbEmbed complexRootI)

abbrev kbI : OptI KB := .some kbRootI

variable {K : Type*} [Field K]

namespace RootI

variable (i : RootI K) (R : ValuationSubring K)

theorem inv_val : i.val⁻¹ = -i.val := inv_eq_of_mul_eq_one_right i.mul_neg_eq

@[simp] theorem val_mem : i.val ∈ R := by
  rcases R.mem_or_inv_mem i.val with h | h
  · exact h
  · rw [i.inv_val] at h
    exact neg_mem_iff.mp h

def valRestrict : RootI R :=
  ⟨⟨i.val,i.val_mem R⟩, Subtype.ext i.sq⟩

end RootI

namespace OptI

variable (I : OptI K) (R : ValuationSubring K)

 

abbrev valRestrict : OptI R := ⟨I.isSome, fun h => (I.get h).valRestrict R⟩

end OptI

end Conjectures.Bsd.SeedEcTower

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y : Space A} {s t : X.Fn}

 

def Bpf (s t : X.Fn) : Prop :=
  ∀ ⦃R : LR A⦄ (x : X R), IsUnit (s x) ∨ IsUnit (t x)

theorem Bpf.symm (h : Bpf s t) : Bpf t s :=
  fun _ x => (h x).symm

theorem Bpf.comap (h : Bpf s t) (f : Y ⟶ X) : Bpf (f.comap s) (f.comap t) :=
  fun _ x => h (f x)

theorem Bpf.extend (h : Bpf s t) (f : A →+* B) : Bpf (X.extend f s) (X.extend f t) :=
  fun R x => @h (R.restrict f) x

theorem Bpf.pow (h : Bpf s t) (m n : ℕ) : Bpf (s^m) (t^n) := by
  intro R x
  rw [Fn.pow_apply, Fn.pow_apply]
  exact (h x).imp (·.pow _) (·.pow _)

variable {L M : Line X}

variable {N : Line X}

end Conjectures.Bsd.SeedEcTower.AG

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

section Linear

def toMatrixLinearEquiv [Finite ι] [Finite κ] :
    QMat ι κ ≃ₗ[ℝ] Matrix ι κ ℍ where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Finite ι] [Finite κ] : FiniteDimensional ℝ (QMat ι κ) :=
  toMatrixLinearEquiv.symm.finiteDimensional

def mulLinear : QMat ι κ →ₗ[ℝ] QMat κ γ →ₗ[ℝ] QMat ι γ :=
  LinearMap.mk₂ ℝ (fun A B => A * B) add_mul smul_mul mul_add (fun r A => mul_smul A r)

def adjLinearEquiv : QMat ι κ ≃ₗ[ℝ] QMat κ ι where
  toFun := adj
  invFun := adj
  left_inv := adj_adj
  right_inv := adj_adj
  map_add' := adj_add
  map_smul' := adj_smul

def entry (i : ι) (j : κ) : QMat ι κ →ₗ[ℝ] ℍ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trLinear : QMat ι ι →ₗ[ℝ] ℝ where
  toFun := tr
  map_add' := tr_add
  map_smul' := tr_smul

variable {α : Type*}

end Linear

section LocalId

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

end LocalId

section Support

variable {A B : QMat ι κ} {C D : QMat ι ι}

variable {s : Finset ι} {t : Finset κ}

@[simp] theorem rows_adj : A.adj.Rows t ↔ A.Cols t :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, Cols.adj⟩

@[simp] theorem cols_adj : A.adj.Cols s ↔ A.Rows s :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, Rows.adj⟩

theorem Cols.add (hA : A.Cols t) (hB : B.Cols t) : (A+B).Cols t := by
  rw [← rows_adj, adj_add]
  exact hA.adj.add hB.adj

theorem Cols.smul (hA : A.Cols t) (r : ℝ) : (r • A).Cols t := by
  rw [← rows_adj, adj_smul]
  exact hA.adj.smul r

theorem On.mono (hC : C.On s) {s'} (hs : s ⊆ s') : C.On s' :=
  ⟨hC.1.mono hs, hC.2.mono hs⟩

@[simp] theorem on_adj : C.adj.On s ↔ C.On s := by simp [On, and_comm]

theorem On.adj (hC : C.On s) : C.adj.On s := on_adj.mpr hC

theorem On.add (hC : C.On s) (hD : D.On s) : (C+D).On s :=
  ⟨hC.1.add hD.1, hC.2.add hD.2⟩

theorem On.smul (hC : C.On s) (r : ℝ) : (r • C).On s :=
  ⟨hC.1.smul r, hC.2.smul r⟩

theorem On.mul (hC : C.On s) (hD : D.On s) : (C * D).On s :=
  ⟨hC.1.mul D, hD.2.mul C⟩

open Filter

theorem eventually_cols (A : QMat ι κ) : ∀ᶠ t in atTop, A.Cols t := by
  obtain ⟨t, h⟩ := A.exists_cols
  exact (eventually_ge_atTop t).mono fun _ ht => h.mono ht

end Support

section Select

@[simp] theorem select_mul_apply [Finite ι] (f : ι → κ)
    (A : QMat κ γ) (i j) :
    (select f * A) i j = A (f i) j := by
  classical
  rw [mul_apply, finsum_eq_single _ (f i)]
  · simp [select_apply]
  · intro k hk
    simp [select_apply, hk.symm]

@[simp] theorem mul_adj_select_apply [Finite κ] (A : QMat ι γ)
    (f : κ → γ) (i j) :
    (A * (select f).adj) i j = A i (f j) := by
  rw [← adj_adj (A * _), adj_mul, adj_adj, adj_apply,
    select_mul_apply, adj_apply, star_star]

theorem select_mul_adj [Finite ι] {f : ι → κ} (hf : Function.Injective f) :
    select f * (select f).adj = 1 := by
  classical
  exact ext fun _ _ => by
    rw [mul_adj_select_apply, select_apply, one_apply, hf.eq_iff]

theorem cols_select [Finite ι] {f : ι → κ} {t} (h : ∀ i, f i ∈ t) :
    (select f).Cols t := by
  classical
  intro i j p
  have H : f i = j := by
    by_contra hij
    exact p (by simp [select_apply, hij])
  exact H ▸ h i

def pick (s : Finset ι) : QMat (↑s) ι := select Subtype.val

@[simp] theorem pick_mul_apply (s : Finset ι) (A : QMat ι κ) (i j) :
    (pick s * A) i j = A i j :=
  select_mul_apply _ _ _ _

@[simp] theorem cols_pick (s : Finset ι) : (pick s).Cols s :=
  cols_select fun i => i.prop

@[simp] theorem pick_mul_adj (s : Finset ι) :
    pick s * (pick s).adj = 1 :=
  select_mul_adj Subtype.val_injective

end Select

section Scalar

end Scalar

section Units

theorem unitRow_apply [DecidableEq ι] (j : ι) (k l) :
    unitRow j k l = if l = j then 1 else 0 := by
  cases k; simp [unitRow, single_apply]

@[simp] theorem unitRow_mul_apply (i : ι) (A : QMat ι κ) (k j) :
    (unitRow i * A) k j = A i j := by
  classical
  rw [mul_apply, finsum_eq_single _ i]
  · simp [unitRow_apply]
  · intro l hl; simp [unitRow_apply, hl]

end Units

end Conjectures.Bsd.SeedEcTower.QMat

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

section SelectOn

 

def selectOn (s : Finset ι) (f : ι → κ) : QMat ι κ :=
  (pick s).adj * select (fun i : s => f i)

variable {s : Finset ι}

@[simp] theorem rows_selectOn (s : Finset ι) (f : ι → κ) :
    (selectOn s f).Rows s :=
  (cols_pick s).adj.mul _

theorem cols_selectOn {f : ι → κ} {t : Finset κ} (h : Set.MapsTo f s t) :
    (selectOn s f).Cols t :=
  (cols_select (f := fun i : s => f i) (fun i => h i.prop)).mul _

@[simp] theorem unitRow_mul_selectOn {i} (hi : i ∈ s) (f : ι → κ) :
    unitRow i * selectOn s f = unitRow (f i) := by
  classical
  apply ext
  intro k j
  rw [unitRow_mul_apply, unitRow_apply]
  show selectOn s f (⟨i, hi⟩ : s) j = _
  rw [← pick_mul_apply, selectOn, ← mul_assoc, pick_mul_adj, one_mul, select_apply]
  simp [eq_comm]

theorem selectOn_apply [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (i j) :
    selectOn s f i j = if i ∈ s ∧ f i = j then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [← unitRow_mul_apply _ _ () j, unitRow_mul_selectOn hi, unitRow_apply]
    simp [hi, eq_comm]
  · simp [hi, (rows_selectOn s f).eq_zero hi]

private theorem mul_selectOn_eq {A : QMat γ ι} {t : Finset ι}
    (h : A.Cols s) (h' : A.Cols t) (f : ι → κ) :
    A * selectOn s f = A * selectOn t f := by
  classical
  refine ext fun i j => ?_
  rw [mul_apply, mul_apply]
  refine congrArg (fun z : ι → ℍ => ∑ᶠ k, z k) (funext fun k => ?_)
  by_cases hik : A i k = 0
  · simp [hik]
  · simp [selectOn_apply, h hik, h' hik]

end SelectOn

section OneSide

 

def renR (A : QMat ι κ) (g : κ → γ) : QMat ι γ :=
  A * selectOn A.exists_cols.choose g

 

def renL (A : QMat ι κ) (f : ι → γ) : QMat γ κ :=
  (A.adj.renR f).adj

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem Cols.renR_eq (h : A.Cols t) (g : κ → γ) :
    A.renR g = A * selectOn t g :=
  mul_selectOn_eq A.exists_cols.choose_spec h g

theorem Rows.renR (h : A.Rows s) (g : κ → γ) : (A.renR g).Rows s :=
  h.mul _

theorem Cols.renR_of_mapsTo (h : A.Cols t) {g : κ → γ} {t' : Finset γ}
    (hg : Set.MapsTo g t t') : (A.renR g).Cols t' := by
  rw [h.renR_eq]; exact (cols_selectOn hg).mul _

theorem Cols.renR [DecidableEq γ] (h : A.Cols t) (g : κ → γ) :
    (A.renR g).Cols (t.image g) :=
  h.renR_of_mapsTo fun _ => Finset.mem_image_of_mem _

theorem Cols.renL (h : A.Cols t) (f : ι → γ) : (A.renL f).Cols t :=
  (h.adj.renR f).adj

theorem Rows.renL [DecidableEq γ] (h : A.Rows s) (f : ι → γ) :
    (A.renL f).Rows (s.image f) :=
  (h.adj.renR f).adj

@[simp] theorem adj_renR (A : QMat ι κ) (g : κ → γ) :
    (A.renR g).adj = A.adj.renL g := by rw [renL, adj_adj]

@[simp] theorem adj_renL (A : QMat ι κ) (f : ι → γ) :
    (A.renL f).adj = A.adj.renR f := adj_adj _

theorem renR_mul (A : QMat ι κ) (B : QMat κ γ) (g : γ → δ) :
    (A * B).renR g = A * B.renR g := by
  obtain ⟨t, h⟩ := B.exists_cols
  rw [(h.mul A).renR_eq, h.renR_eq, mul_assoc]

theorem renL_mul (A : QMat ι κ) (B : QMat κ γ) (f : ι → δ) :
    (A * B).renL f = A.renL f * B := by
  simp only [renL, adj_mul, renR_mul, adj_adj]

theorem renR_renL_comm (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renL f).renR g = (A.renR g).renL f := by
  obtain ⟨t, h⟩ := A.exists_cols
  rw [(h.renL f).renR_eq, h.renR_eq, renL_mul]

open Filter in
@[simp] theorem renR_add (A B : QMat ι κ) (g : κ → γ) :
    (A+B).renR g = A.renR g + B.renR g := by
  obtain ⟨t, hA, hB⟩ := (A.eventually_cols.and B.eventually_cols).exists
  rw [(hA.add hB).renR_eq, hA.renR_eq, hB.renR_eq, add_mul]

@[simp] theorem renL_add (A B : QMat ι κ) (f : ι → γ) :
    (A+B).renL f = A.renL f + B.renL f := by
  simp only [renL, adj_add, renR_add]

@[simp] theorem renR_smul (r : ℝ) (A : QMat ι κ) (g : κ → γ) :
    (r • A).renR g = r • A.renR g := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [(h.smul r).renR_eq, h.renR_eq, smul_mul]

@[simp] theorem renL_smul (r : ℝ) (A : QMat ι κ) (f : ι → γ) :
    (r • A).renL f = r • A.renL f := by
  simp only [renL, adj_smul, renR_smul]

end OneSide

section Both

 

def ren (A : QMat ι κ) (f : ι → γ) (g : κ → δ) : QMat γ δ :=
  (A.renL f).renR g

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem renL_renR (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renR g).renL f = A.ren f g :=
  (A.renR_renL_comm f g).symm

theorem Rows.ren [DecidableEq γ] (h : A.Rows s) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).Rows (s.image f) :=
  (h.renL f).renR g

theorem Cols.ren [DecidableEq δ] (h : A.Cols t) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).Cols (t.image g) :=
  (h.renL f).renR g

theorem On.ren {A : QMat ι ι} [DecidableEq γ] (h : A.On s) (f : ι → γ) :
    (A.ren f f).On (s.image f) :=
  ⟨h.1.ren f f, h.2.ren f f⟩

@[simp] theorem adj_ren (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).adj = A.adj.ren g f := by
  rw [ren, adj_renR, adj_renL, renL_renR]

@[simp] theorem ren_add (A B : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A+B).ren f g = A.ren f g + B.ren f g := by simp [ren]

@[simp] theorem ren_smul (r : ℝ) (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (r • A).ren f g = r • A.ren f g := by simp [ren]

end Both

def renRLinear (g : κ → δ) : QMat ι κ →ₗ[ℝ] QMat ι δ where
  toFun A := A.renR g
  map_add' _ _ := renR_add ..
  map_smul' _ _ := renR_smul ..

def renLLinear (f : ι → γ) : QMat ι κ →ₗ[ℝ] QMat γ κ where
  toFun A := A.renL f
  map_add' _ _ := renL_add ..
  map_smul' _ _ := renL_smul ..

def renLinear (f : ι → γ) (g : κ → δ) : QMat ι κ →ₗ[ℝ] QMat γ δ where
  toFun A := A.ren f g
  map_add' _ _ := ren_add ..
  map_smul' _ _ := ren_smul ..

end Conjectures.Bsd.SeedEcTower.QMat

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ γ : Type}

namespace HMat

 

def ren (A : HMat ι) (f : ι → κ) : HMat κ :=
  ⟨A.mat.ren f f, by simp⟩

variable {A : HMat ι} {s : Finset ι}

theorem On.ren [DecidableEq κ] (h : A.On s) (f : ι → κ) :
    (A.ren f).On (s.image f) :=
  QMat.On.ren h f

@[simp] theorem ren_add (A B : HMat ι) (f : ι → κ) :
    (A+B).ren f = A.ren f + B.ren f :=
  ext (QMat.ren_add ..)

@[simp] theorem ren_smul (r : ℝ) (A : HMat ι) (f : ι → κ) :
    (r • A).ren f = r • A.ren f :=
  ext (QMat.ren_smul ..)

def renLinear (f : ι → κ) : HMat ι →ₗ[ℝ] HMat κ where
  toFun A := A.ren f
  map_add' _ _ := ren_add ..
  map_smul' _ _ := ren_smul ..

end HMat

namespace QMat

open HMat

end QMat

end Conjectures.Bsd.SeedEcTower

namespace Conjectures.Bsd.SeedEC.Curve

open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG Conjectures.Bsd.SeedEcTower.AG.Space

abbrev X (E : Curve) (A : Type) [CommRing A] := SeedEcTower.Curve.X (E := E) (A := A)
abbrev sx (E : Curve) (A : Type) [CommRing A] := SeedEcTower.Curve.sx (E := E) (A := A)
abbrev sy (E : Curve) (A : Type) [CommRing A] := SeedEcTower.Curve.sy (E := E) (A := A)
abbrev sz (E : Curve) (A : Type) [CommRing A] := SeedEcTower.Curve.sz (E := E) (A := A)
abbrev theta (E : Curve) (A : Type) [CommRing A] := SeedEcTower.Curve.theta (E := E) (A := A)
abbrev powX (E : Curve) (A : Type) [CommRing A] {ι : Type} (c : ι → Color) := SeedEcTower.Curve.powX (E := E) (A := A) (c := c)
abbrev axis (E : Curve) (A : Type) [CommRing A] {ι : Type} (c : ι → Color) (i : ι) := SeedEcTower.Curve.axis (E := E) (A := A) (c := c) (i := i)
abbrev axisAt (E : Curve) (A : Type) [CommRing A] [E.Smooth A] (a : Color) {ι : Type} (c : ι → Color) (i : ι) := SeedEcTower.Curve.axisAt (E := E) (A := A) (a := a) (c := c) (i := i)
abbrev lin (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A) {ι κ : Type} (c : ι → Color) (d : κ → Color) (B : QMat ι κ) := SeedEcTower.Curve.lin (E := E) (A := A) (I := I) (c := c) (d := d) (B := B)
abbrev width (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A) {ι : Type} (c : ι → Color) (W : HMat ι) := SeedEcTower.Curve.width (E := E) (A := A) (I := I) (c := c) (W := W)
abbrev StrictWidth (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A) {ι : Type} (c : ι → Color) (L : Line (E.powX A c)) (W : HMat ι) : Prop := SeedEcTower.Curve.StrictWidth (E := E) (A := A) (I := I) (c := c) (L := L) (W := W)
abbrev widthPullN (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A) {ι : Type} (c : ι → Color) (W : HMat ι) (n : ℕ) := SeedEcTower.Curve.widthPullN (E := E) (A := A) (I := I) (c := c) (W := W) (n := n)
abbrev widthPull (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A) {ι κ : Type} (c : ι → Color) (d : κ → Color) (W : HMat ι) (B : QMat ι κ) := SeedEcTower.Curve.widthPull (E := E) (A := A) (I := I) (c := c) (d := d) (W := W) (B := B)

end Conjectures.Bsd.SeedEC.Curve
