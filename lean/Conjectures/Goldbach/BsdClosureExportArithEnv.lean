import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/-!
# Arithmetic environment export repair (EC geo / model / full)

Definitions are transcribed from the source snapshot
OAI/NumberTheory/RankCircuits/ (openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2):
EC/Torus, EC/Bichar, EC/Phase, EC/Theta, EC/Atlas, MixedTate/Elliptic.

Unified namespace: Conjectures.Bsd.SeedEc (source namespace EC, prefixed).
Stage contracts map onto Conjectures.Bsd.SeedEc.* as recorded in REPORT.md.
-/

noncomputable section

open Conjectures.Bsd.SeedPlace
open UpperHalfPlane

namespace Conjectures.Bsd.SeedEc

/-! ## Stage 1: EC geometry -/

/-- Universal cover. -/
def Z := ℝ × ℝ

namespace Z

instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
instance : NormedSpace ℝ Z := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : NormedSpace ℚ Z := inferInstanceAs (NormedSpace ℚ (ℝ × ℝ))
instance : IsAddTorsionFree Z := inferInstanceAs (IsAddTorsionFree (ℝ × ℝ))
instance : Infinite Z := inferInstanceAs (Infinite (ℝ × ℝ))
instance : ProperSpace Z := inferInstanceAs (ProperSpace (ℝ × ℝ))

def coord : Z ≃ₗᵢ[ℝ] ℝ × ℝ :=
  LinearIsometryEquiv.refl _ _

def mk (u v : ℝ) : Z := (u, v)

def u : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap

def v : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap

lemma u_mk (a b : ℝ) : u (mk a b) = a := rfl
lemma v_mk (a b : ℝ) : v (mk a b) = b := rfl
lemma mk_eta (z : Z) : mk (u z) (v z) = z := rfl
lemma mk_zero : mk 0 0 = 0 := rfl

lemma ext {x y : Z} (hu : u x = u y) (hv : v x = v y) : x = y :=
  Prod.ext hu hv

end Z

/-- Complex points. -/
def Pt := UnitAddCircle × UnitAddCircle

instance : NormedAddCommGroup Pt :=
  inferInstanceAs (NormedAddCommGroup (UnitAddCircle × UnitAddCircle))

namespace Pt

def coord : Pt ≃+ UnitAddCircle × UnitAddCircle := AddEquiv.refl _

instance : CompactSpace Pt := inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
instance : ConnectedSpace Pt := inferInstanceAs (ConnectedSpace (UnitAddCircle × UnitAddCircle))
instance : DivisibleBy Pt ℤ := inferInstanceAs (DivisibleBy (UnitAddCircle × UnitAddCircle) ℤ)

end Pt

/-- Cover projection. -/
def pr : Z →+ Pt :=
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  Pt.coord.symm.toAddMonoidHom.comp (q.prodMap q)

lemma coord_pr (z : Z) : Pt.coord (pr z) = (↑(Z.u z), ↑(Z.v z)) := rfl

lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  rw [← Pt.coord.injective.eq_iff, coord_pr, map_zero, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨i, h⟩, ⟨j, e⟩⟩
    exact ⟨i, j, Z.ext h.symm e.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

/-- Lifting to a shortest vector. -/
def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (-(1 / 2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)

/-- n-torsion grid. -/
def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker

/-- n-torsion grid. -/
abbrev Grid (n : ℕ) := ↥(grid n)

lemma exists_order (n : ℕ) (hn : 0 < n) : ∃ x : Pt, addOrderOf x = n := by
  refine ⟨Pt.coord.symm (↑((1 : ℝ) / n), 0), ?_⟩
  rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf_mk, AddCircle.addOrderOf_period_div hn,
    addOrderOf_zero, Nat.lcm_one_right]

/-! ## Bicharacters -/

/-- Biadditive map into the multiplicative group. -/
structure Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] where
  toFun : A → A → M
  nz : ∀ x y, toFun x y ≠ 0
  left : ∀ x y z, toFun (x+y) z = toFun x z * toFun y z
  right : ∀ x y z, toFun x (y+z) = toFun x y * toFun x z

namespace Bichar

variable {A M : Type*} [AddCommGroup A] [CommGroupWithZero M] (B : Bichar A M)

instance : FunLike (Bichar A M) A (A → M) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

lemma ne_zero (x y) : B x y ≠ 0 := B.nz x y

lemma add_left (x y z) : B (x+y) z = B x z * B y z := B.left ..

lemma add_right (x y z) : B x (y+z) = B x y * B x z := B.right ..

lemma zero_left (x) : B 0 x = 1 := by
  apply mul_right_cancel₀ (B.ne_zero 0 x)
  rw [← add_left, add_zero, one_mul]

lemma zero_right (x) : B x 0 = 1 := by
  apply mul_right_cancel₀ (B.ne_zero x 0)
  rw [← add_right, add_zero, one_mul]

end Bichar

/-! ## Phases -/

/-- A Hamel projection onto rational vectors. -/
structure Hamel where
  proj : Z →+ Z
  period : ∀ z, pr z = 0 → proj z = z
  tors : ∀ z, ∃ n : ℕ, 0 < n ∧ pr (n • proj z) = 0

lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun z := Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := by simp [Z.mk_zero]
    map_add' := by intros; apply Z.ext <;> simp [Z.u_mk, Z.v_mk]
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : f a = a := by
      simpa [hf] using map_zsmul f a (1 : ℝ)
    simp [g, hh, Z.u_mk, Z.v_mk]
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ ↦ (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ ↦ (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    apply Z.ext <;> simp [Z.u_mk, Z.v_mk, ← ha, ← hb] <;> ring

def bar : Z →+ Z := hamel_exists.some.proj

/-- exp(π i x) -/
def turn : AddChar ℝ ℂ where
  toFun x := Complex.exp ((x : ℂ) * (Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [add_mul, Complex.exp_add]

lemma turn_ne (x) : turn x ≠ 0 := Complex.exp_ne_zero _

def Z.area (x y : Z) : ℝ := Z.u x * Z.v y - Z.v x * Z.u y

/-- Alternating phase. -/
def phase : Bichar Z ℂ where
  toFun x y := turn (Z.area (bar x) (bar y))
  nz _ _ := turn_ne _
  left x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring
  right x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring

/-! ## Theta function infrastructure -/

/-- The Tate period. -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The q-Pochhammer product. -/
def P (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q^n)

/-- Tate exponential. -/
def ex (z : ℂ) : ℂ := Complex.exp (tatePeriod * z)

/-- Odd theta function, derivative one. -/
def theta (t z : ℂ) :=
  ex (-(z/2)) * P (ex t) (ex z) * P (ex t) (ex (t-z)) / (-tatePeriod * P (ex t) (ex t)^2)

/-- Log derivative L in variable z. -/
def L (t z : ℂ) := deriv (theta t) z / theta t z

lemma indep_real (τ : ℍ) {a b c d : ℝ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e

/-- Standard period pair. -/
def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)

/-- The Weierstrass p function on a period pair. -/
def weierstrassP (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.weierstrassP L z

/-- Derivative of the Weierstrass p function on a period pair. -/
def derivWeierstrassP (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z

/-! ## Elliptic theta data -/

/-- Elliptic theta data: lattice and choice of gauge only. -/
structure Theta where
  tau : ℍ
  s : ℂ
  sne : s ≠ 0
  gauge : Bichar Pt ℂ

namespace Theta

variable (T : Theta)

/-- Complex coordinate with normalized periods 1, τ. -/
def coord : Z →ₗ[ℝ] ℂ where
  toFun z := Z.v z * (T.tau : ℂ) + Z.u z
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring

/-- Theta kernel. -/
def q : Bichar Z ℂ where
  toFun x y := Complex.exp (((Z.v x : ℂ) * T.coord y - Z.area (bar x) y) * (Real.pi * Complex.I)) *
    T.gauge (pr x) (pr y)
  nz x y := mul_ne_zero (Complex.exp_ne_zero _) (T.gauge.nz (pr x) (pr y))
  left x y z := by
    rw [map_add pr, T.gauge.add_left, mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]; ring
  right x y z := by
    rw [map_add pr, T.gauge.add_right, mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]; ring

/-- The holomorphic periodic correction. -/
def lin : Bichar Z ℂ where
  toFun x y := Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y)
  nz _ _ := Complex.exp_ne_zero _
  left := by intros; rw [← Complex.exp_add]; congr 1; simp; ring
  right := by intros; rw [← Complex.exp_add]; congr 1; simp; ring

/-- Frame factor. -/
def frame : Bichar Z ℂ where
  toFun x y := T.q x y * T.q y x / T.lin x y
  nz x y := div_ne_zero (mul_ne_zero (T.q.ne_zero x y) (T.q.ne_zero y x)) (T.lin.ne_zero x y)
  left x y z := by
    rw [T.q.add_left x y z, T.q.add_right z x y, T.lin.add_left x y z]
    rw [div_mul_div_comm]
    refine congrArg (fun t : ℂ => t / (T.lin x z * T.lin y z)) ?_
    ring
  right x y z := by
    rw [T.q.add_right x y z, T.q.add_left y z x, T.lin.add_right x y z]
    rw [div_mul_div_comm]
    refine congrArg (fun t : ℂ => t / (T.lin x y * T.lin x z)) ?_
    ring

/-- Sigma section. -/
def sigma (x : Z) : ℂ :=
  T.s * theta T.tau (T.coord x) * T.q x x

/-- Psi section. -/
def psi (z x : Z) : ℂ :=
  T.sigma (x + z) * phase z x

/-- x-coordinate (junk at origin). -/
def x (p : Pt) : ℂ :=
  weierstrassP (stdPair T.tau) (T.coord p.up) / T.s ^ 2

/-- y-coordinate (junk at origin). -/
def y (p : Pt) : ℂ :=
  derivWeierstrassP (stdPair T.tau) (T.coord p.up) / (2 * T.s ^ 3)

/-- Unitary and gauge-corrected logarithmic derivative (junk at origin). -/
def zeta (p : Pt) : ℂ :=
  (L T.tau (T.coord p.up) + 2 * Real.pi * Complex.I * Z.v p.up) / T.s

end Theta

/-! ## Places on the complex field -/

/-- Place on the complex field. -/
inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin g => (NormedField.toAbsoluteValue _).comp g.toRingHom.injective

/-! ## Stage 2: curve model and geometry -/

/-- Short integral curve. -/
def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩

/-- Trace of Frobenius of a curve at a prime. -/
def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)

/-- Theta for a short integral nonsingular curve, with automorphism
action on geometric points. -/
structure Model where
  T : Theta
  a : ℤ
  b : ℤ
  g2 : (stdPair T.tau).g₂ = -4 * (a : ℂ) * T.s ^ 4
  g3 : (stdPair T.tau).g₃ = -4 * (b : ℂ) * T.s ^ 6
  disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  auto : (ℂ ≃+* ℂ) → Pt ≃+ Pt
  auto_x : ∀ g P, T.x (auto g P) = g (T.x P)
  auto_y : ∀ g P, T.y (auto g P) = g (T.y P)

def Model.Good (E : Model) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2

def Model.tr (E : Model) : Nat.Primes → ℤ :=
  curveTrace (shortCurve E.a E.b)

/-- Geometric data: the metric and a crude bound. -/
structure Geo extends Model where
  delta : World → Pt → ℝ
  logN : World → Pt → ℝ
  metric : ∀ w z, w.v (T.sigma z) = delta w (pr z) * Real.exp (logN w (pr z))
  quadratic : ∀ w P Q, logN w (P + Q) + logN w (P - Q) = 2 * (logN w P + logN w Q)
  Cgeo : ℕ
  Cgeo_pos : 0 < Cgeo
  coeff : a.natAbs + b.natAbs ≤ Cgeo
  x_metric : ∀ w P, P ≠ 0 →
    delta w P ^ 2 * max 1 (w.v (T.x P)) ∈ Set.Icc ((1 : ℝ) / Cgeo) Cgeo
  arch_upper : ∀ g P, delta (.inf g) P ≤ Cgeo * ‖auto g P‖
  arch_lower : ∀ g P, ‖auto g P‖ ≤ Cgeo * delta (.inf g) P
  x_exact : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    toModel.Good p ∨ 1 < ‖g (T.x P)‖ →
    delta (.fin g) P ^ 2 * max 1 ‖g (T.x P)‖ = 1

/-- Environment before adjoining fields. The MW seeds have been
normalized, rank-positive, and the auxiliary prime has been chosen. -/
structure Base extends Geo where
  r : ℕ
  r_pos : 0 < r
  seed : AddSubgroup Pt
  seed_torsion : ∀ P ∈ seed, IsOfFinAddOrder P → P = 0
  seed_fixed : ∀ g P, P ∈ seed → auto g P = P
  vec : Pt →+ EuclideanSpace ℝ (Fin r)
  arch_seed : ∀ g P, P ∈ seed → logN (.inf g) P = ‖vec P‖ ^ 2
  fin_seed : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ∈ seed → logN (.fin g) P = 0
  ell : Nat.Primes
  ell_large : 11 ≤ ell.val
  ell_good : toModel.Good ell
  ell_seed : ∀ (g : ℂ ≃+* Cp ell) P, P ∈ seed → delta (.fin g) P < 1
  rad : ℤ
  rad_ne : rad ≠ 0
  ell_rad : ¬ (ell.val : ℤ) ∣ rad
  root : ℂ
  root_sq : root ^ 2 = (rad : ℂ)
  bad : Finset Nat.Primes
  ell_bad : ell ∈ bad
  clean_good : ∀ p, p ∉ bad → toModel.Good p
  clean_large : ∀ p, p ∉ bad → 11 ≤ p.val
  clean_rad : ∀ p, p ∉ bad → ¬ (p.val : ℤ) ∣ rad
  C : ℕ
  C_large : 100 ≤ C
  C_dom : r + Cgeo + bad.card + rad.natAbs ≤ C
  bad_le : ∀ p ∈ bad, p.val ≤ C
  dense : ∀ v, ∃ P ∈ seed, dist (vec P) v ≤ C
  sep : ∀ p ∈ bad, ∀ (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    IsOfFinAddOrder P → 1 / (C : ℝ) ≤ delta (.fin g) P

namespace Base

variable (E : Base)

abbrev ℓ : ℕ := E.ell.val

def level (n : ℕ) : AddSubgroup Pt :=
  E.seed.comap (nsmulAddMonoidHom n)

def height (P : Pt) : ℝ := ‖E.vec P‖ ^ 2

end Base

/-- Job level. -/
def fullLevel (E : Base) (k : ℕ) : ℕ :=
  32 * (E.ℓ ^ k) ^ 32

/-- Inertia criterion, for the finite Galois K. -/
def UnramifiedAt (K : Type*) [Field K] [CharZero K] (p : Nat.Primes) : Prop :=
  ∀ (e : FinEmb K p) (σ : K ≃ₐ[ℚ] K),
    (∀ x, ‖e x‖ ≤ 1 → ‖e (σ x) - e x‖ < 1) → σ = 1

/-- Adequacy certificate for K. -/
structure Adequate (E : Base) (k : ℕ) (S : Subfield ℂ) : Prop where
  nf : NumberField S
  gal : IsGalois ℚ S
  unr : ∀ p, p ∉ E.bad → UnramifiedAt S p
  degree : Module.finrank ℚ S ∣ E.C * E.ℓ ^ (k * E.C)
  roots : ∀ z : ℂ, z ^ ((E.ℓ ^ k) ^ (256 + E.ℓ)) = 1 → z ∈ S
  root : E.root ∈ S
  x : ∀ P ∈ E.level (fullLevel E k), E.T.x P ∈ S
  y : ∀ P ∈ E.level (fullLevel E k), E.T.y P ∈ S
  sigma : ∀ z, pr z ∈ E.level (fullLevel E k) → E.T.sigma z ∈ S
  phase : ∀ z w, pr z ∈ E.level (fullLevel E k) → pr w ∈ E.level (fullLevel E k) → phase z w ∈ S

/-- Arithmetic environment. -/
structure Env extends Base where
  sub : ℕ → Subfield ℂ
  adequate : ∀ k, C ≤ k → Adequate toBase k (sub k)

/-- Field-level parameter. -/
structure Job (E : Env) where
  k : ℕ
  large : E.C ≤ k

namespace Job

variable {E : Env} (J : Job E)

def d : ℕ := E.ℓ ^ J.k

def mainN : ℕ := 32 * J.d ^ 4

def fullN : ℕ := 32 * J.d ^ 32

def main : AddSubgroup Pt := E.level J.mainN

def full : AddSubgroup Pt := E.level J.fullN

def Test (p : Nat.Primes) : Prop := p ∉ E.bad ∧ p.val ≤ J.d

instance : NeZero J.k :=
  ⟨(lt_of_lt_of_le (by decide : 0 < 100) (E.C_large.trans J.large)).ne'⟩

theorem d_pos : 0 < J.d := pow_pos E.ell.prop.pos _

instance : NeZero J.d := ⟨J.d_pos.ne'⟩

instance : NeZero J.mainN := by unfold mainN; infer_instance

instance : NeZero J.fullN := by unfold fullN; infer_instance

/-- Auxiliary torsion point. -/
def b : Pt :=
  (exists_order (J.d ^ 8) (pow_pos J.d_pos _)).choose

theorem b_order : addOrderOf J.b = J.d ^ 8 :=
  (exists_order (J.d ^ 8) (pow_pos J.d_pos _)).choose_spec

/-- Field of scalars for the job. -/
def K := ↥(E.sub J.k)

instance : Field J.K := inferInstanceAs (Field ↥(E.sub J.k))

instance : NumberField J.K := (E.adequate _ J.large).nf

instance : IsGalois ℚ J.K := (E.adequate _ J.large).gal

def incl : J.K →+* ℂ := (E.sub J.k).subtype

open Classical in
/-- Reinterpret a scalar in the job field (zero if missing). -/
def read (x : ℂ) : J.K :=
  if h : x ∈ E.sub J.k then
    show ↥(E.sub J.k) from ⟨x, h⟩
  else 0

abbrev Gal := J.K ≃ₐ[ℚ] J.K

end Job

/-! ## Stage 3: Frobenius angles and matchings -/

/-- Frobenius angle for calibration (meaningful at good primes). -/
def Model.θ (E : Model) (p : Nat.Primes) : ℝ :=
  Real.arccos (E.tr p / (2 * Real.sqrt p.val))

namespace Base

variable (E : Base)

open Classical in
def flip (p : Nat.Primes) : Bool :=
  decide (¬IsSquare (E.rad : ZMod p.val))

/-- Frobenius angle for analytic argument. -/
def angle (p : Nat.Primes) : ℝ :=
  if E.flip p then E.θ p + Real.pi else E.θ p

def Untwisted : Prop := E.rad = 1

/-- Match a short integral curve with r independent points; match
only at a cofinite set of primes. -/
structure Matches (W : WeierstrassCurve ℤ) (r : ℕ) : Prop where
  rank_or : r = 0 ∨ (r = E.r ∧ E.Untwisted)
  cos : ∀ p, p ∉ E.bad →
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace W p : ℝ)

end Base

def Admissible (W : WeierstrassCurve ℤ) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0

/-- Existence theorem (statement). -/
def Existence : Prop :=
  ∀ W : WeierstrassCurve ℤ, Admissible W → ∀ r : ℕ,
    ∀ P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point, LinearIndependent ℤ P →
    ∃ E : Env, E.Matches W r

end Conjectures.Bsd.SeedEc

namespace Conjectures.Goldbach

/-- Carrier: source EC/Curve.lean:37-39 Smooth.disc, with Smooth and discriminant inlined. -/
theorem BsdClosureExportArithEnv {F : Type*} [Field F] {a b : ℤ}
    (h : ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0) :
    4 * (a : F) ^ 3 + 27 * (b : F) ^ 2 ≠ 0 := by
  rw [show ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) =
    -16 * (4 * (a : F) ^ 3 + 27 * (b : F) ^ 2) by push_cast; ring] at h
  exact right_ne_zero_of_mul h

end Conjectures.Goldbach

/-! ## Contract-namespace aliases -/

namespace Conjectures.Bsd.SeedEcGeo

open Conjectures.Bsd.SeedEc

abbrev World := SeedEc.World

def World.v : World → AbsoluteValue ℂ ℝ := SeedEc.World.v

abbrev Z := SeedEc.Z

abbrev Pt := SeedEc.Pt

def pr : Z →+ Pt := SeedEc.pr

abbrev Grid (n : ℕ) := SeedEc.Grid n

def Pt.up : Pt → Z := SeedEc.Pt.up

abbrev Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] := SeedEc.Bichar A M

abbrev phase := SeedEc.phase

abbrev bar := SeedEc.bar

abbrev turn := SeedEc.turn

abbrev Theta := SeedEc.Theta

abbrev stdPair := SeedEc.stdPair

abbrev theta := SeedEc.theta

abbrev L := SeedEc.L

abbrev weierstrassP := SeedEc.weierstrassP

abbrev derivWeierstrassP := SeedEc.derivWeierstrassP

end Conjectures.Bsd.SeedEcGeo

namespace Conjectures.Bsd.SeedEcModel

abbrev shortCurve := SeedEc.shortCurve

abbrev curveTrace := SeedEc.curveTrace

abbrev Model := SeedEc.Model

abbrev Model.Good := SeedEc.Model.Good

abbrev Model.tr := SeedEc.Model.tr

abbrev Geo := SeedEc.Geo

abbrev Base := SeedEc.Base

abbrev Base.ℓ := SeedEc.Base.ℓ

abbrev Base.level := SeedEc.Base.level

abbrev Base.height := SeedEc.Base.height

abbrev fullLevel := SeedEc.fullLevel

abbrev UnramifiedAt := SeedEc.UnramifiedAt

end Conjectures.Bsd.SeedEcModel

namespace Conjectures.Bsd.SeedEcEnvFull

open Conjectures.Bsd.SeedEc

abbrev Adequate := SeedEc.Adequate

abbrev Env := SeedEc.Env

abbrev Job (E : Env) := SeedEc.Job E

abbrev Job.d {E : Env} (J : Job E) : ℕ := SeedEc.Job.d J

abbrev Job.mainN {E : Env} (J : Job E) : ℕ := SeedEc.Job.mainN J

abbrev Job.fullN {E : Env} (J : Job E) : ℕ := SeedEc.Job.fullN J

abbrev Job.main {E : Env} (J : Job E) : AddSubgroup Pt := SeedEc.Job.main J

abbrev Job.full {E : Env} (J : Job E) : AddSubgroup Pt := SeedEc.Job.full J

abbrev Job.Test {E : Env} (J : Job E) (p : Nat.Primes) : Prop := SeedEc.Job.Test J p

abbrev Job.b {E : Env} (J : Job E) : Pt := SeedEc.Job.b J

abbrev Job.b_order {E : Env} (J : Job E) :
    addOrderOf (SeedEc.Job.b J) = SeedEc.Job.d J ^ 8 := SeedEc.Job.b_order J

abbrev Job.K {E : Env} (J : Job E) := SeedEc.Job.K J

abbrev Job.incl {E : Env} (J : Job E) : J.K →+* ℂ := SeedEc.Job.incl J

abbrev Job.read {E : Env} (J : Job E) (x : ℂ) : J.K := SeedEc.Job.read J x

abbrev Job.Gal {E : Env} (J : Job E) := SeedEc.Job.Gal J

abbrev Model.θ := SeedEc.Model.θ

abbrev Base.flip := SeedEc.Base.flip

abbrev Base.angle := SeedEc.Base.angle

abbrev Base.Untwisted := SeedEc.Base.Untwisted

abbrev Base.Matches := SeedEc.Base.Matches

abbrev Admissible := SeedEc.Admissible

abbrev Existence := SeedEc.Existence

end Conjectures.Bsd.SeedEcEnvFull
