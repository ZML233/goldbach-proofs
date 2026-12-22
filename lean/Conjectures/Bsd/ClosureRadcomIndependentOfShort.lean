import Mathlib
import Conjectures.Bsd.ClosureRcAHwExistsShort

/- A change of variables transports rational points in the direction from
the new equation to the original one. It suffices to transport independence
through the resulting injective homomorphism. -/
namespace ChangePoints
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

def X (x : F) := (c.u:F)^2*x+c.r
def Y (x y : F) := (c.u:F)^3*y+c.s*(c.u:F)^2*x+c.t

lemma Xinj : Function.Injective (X c) :=
  fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ c.u.ne_zero) (add_right_cancel h)

lemma Yinj (x : F) : Function.Injective (Y c x) :=
  fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ c.u.ne_zero)
    (add_right_cancel (add_right_cancel h))

lemma onCurve [E.IsElliptic] {x y : F} (h : (c • E).toAffine.Nonsingular x y) :
    E.toAffine.Nonsingular (X c x) (Y c x y) := by
  have eq : (c • E).toAffine.Equation x y := h.1
  have key : VariableChange.mk 1 x 0 y * c =
      VariableChange.mk c.u 0 c.s 0 * VariableChange.mk 1 (X c x) 0 (Y c x y) := by
    ext <;> simp [VariableChange.mul_def,X,Y] <;> ring
  rw [equation_iff_variableChange,← mul_smul,key,mul_smul,equation_zero] at eq
  rw [← equation_iff_nonsingular,equation_iff_variableChange,equation_zero]
  rw [variableChange_a₆] at eq
  simpa only [zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0), add_zero,sub_zero] using
      (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (Units.ne_zero _))

lemma v1 : (c.u:F)*(c • E).a₁ = E.a₁ + 2*c.s := by
  rw [variableChange_a₁, ← mul_assoc, c.u.mul_inv, one_mul]
lemma v2 : (c.u:F)^2*(c • E).a₂ = E.a₂ - c.s*E.a₁ + 3*c.r - c.s^2 := by
  rw [variableChange_a₂, ← mul_assoc, ← mul_pow, c.u.mul_inv,one_pow,one_mul]
lemma v3 : (c.u:F)^3*(c • E).a₃ = E.a₃+c.r*E.a₁+2*c.t := by
  rw [variableChange_a₃, ← mul_assoc, ← mul_pow, c.u.mul_inv,one_pow,one_mul]
lemma v4 : (c.u:F)^4*(c • E).a₄ =
    E.a₄ - c.s*E.a₃ + 2*c.r*E.a₂ - (c.t+c.r*c.s)*E.a₁ + 3*c.r^2 - 2*c.s*c.t := by
  rw [variableChange_a₄, ← mul_assoc, ← mul_pow, c.u.mul_inv,one_pow,one_mul]

lemma neg (x y : F) : E.toAffine.negY (X c x) (Y c x y) =
    Y c x ((c • E).toAffine.negY x y) := by
  unfold negY X Y
  linear_combination (c.u:F)^2*x * v1 E c + v3 E c

end ChangePoints

namespace ChangePoints
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

lemma slp [DecidableEq F] {x z y w : F} (h : (c • E).toAffine.Nonsingular x y)
    (k : (c • E).toAffine.Nonsingular z w)
    (ne : ¬(x = z ∧ y = (c • E).toAffine.negY z w)) :
    E.toAffine.slope (X c x) (X c z) (Y c x y) (Y c z w) =
    (c.u:F)*(c • E).toAffine.slope x z y w + c.s := by
  by_cases hx : x = z
  · have hy : y ≠ (c • E).toAffine.negY z w := fun hh => ne ⟨hx,hh⟩
    have hw := Y_eq_of_Y_ne h.1 k.1 hx hy
    subst z w
    have hn : Y c x y ≠ E.toAffine.negY (X c x) (Y c x y) := by
      rw [neg]
      exact (Yinj c x).ne hy
    rw [slope_of_Y_ne rfl hn, slope_of_Y_ne rfl hy,
      div_eq_iff (sub_ne_zero.mpr hn), neg]
    let b := (c • E).toAffine.negY x y
    have diff : Y c x y - Y c x b = (c.u:F)^3 * (y-b) := by unfold Y; ring
    have hn' : y-b ≠ 0 := sub_ne_zero.mpr hy
    rw [diff, add_mul, mul_assoc (c.u:F) (_ / _) _, mul_left_comm (_ / _),
      div_mul_cancel₀ _ hn']
    unfold X Y b negY
    linear_combination -2*(c.u:F)^2*x * v2 E c - v4 E c +
      ((c.u:F)^3*y-c.s*(c.u:F)^2*x) * v1 E c - c.s * v3 E c
  · have hX := (Xinj c).ne hx
    rw [slope_of_X_ne hX,slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hX)]
    have eq : X c x - X c z = (c.u:F)^2 * (x-z) := by unfold X; ring
    rw [eq, add_mul, mul_assoc (c.u:F) (_ / _) _, mul_left_comm (_ / _),
      div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    unfold Y
    ring

lemma coordX (x z m : F) :
    E.toAffine.addX (X c x) (X c z) ((c.u:F)*m+c.s) =
      X c ((c • E).toAffine.addX x z m) := by
  unfold addX X
  linear_combination -(c.u:F)*m * v1 E c + v2 E c

lemma coordY (x z y m : F) :
    E.toAffine.addY (X c x) (X c z) (Y c x y) ((c.u:F)*m+c.s) =
      Y c ((c • E).toAffine.addX x z m) ((c • E).toAffine.addY x z y m) := by
  unfold addY negAddY
  rw [coordX, ← neg]
  congr 1
  unfold X Y
  ring

end ChangePoints

namespace ChangePoints
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

open Affine.Point
variable [E.IsElliptic] [DecidableEq F]

def move : (c • E).toAffine.Point → E.toAffine.Point
  | .zero => 0
  | .some x y h => .some (X c x) (Y c x y) (onCurve E c h)

lemma inj : Function.Injective (move E c) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨z,w,k⟩) a
  · rfl
  · cases a
  · cases a
  · rw [move,move,Point.some.injEq] at a
    have e := Xinj c a.1
    subst z
    have f := Yinj c x a.2
    subst w
    rfl

def hom : (c • E).toAffine.Point →+ E.toAffine.Point where
  toFun := move E c
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨z,w,k⟩)
    any_goals rfl
    by_cases a : x = z ∧ y = (c • E).toAffine.negY z w
    · rw [add_of_Y_eq a.1 a.2,move,move,add_of_Y_eq (congrArg (X c) a.1)
        (by rw [neg, a.1, a.2])]
      rfl
    · have b : ¬(X c x = X c z ∧ Y c x y = E.toAffine.negY (X c z) (Y c z w)) := by
        rintro ⟨e,f⟩
        obtain rfl := Xinj c e
        rw [neg] at f
        exact a ⟨rfl,Yinj c x f⟩
      rw [add_some a,move,move,move,add_some b,Point.some.injEq]
      rw [slp E c h k a,coordX,coordY]
      exact ⟨rfl,rfl⟩

end ChangePoints

open WeierstrassCurve ChangePoints in
theorem Conjectures.Bsd.ClosureRadcomIndependentOfShort : (by classical exact
  let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    let Upper : Prop := ∀ E : WeierstrassCurve ℚ, E.IsElliptic → (∃! L : ℂ → ℂ, IsLFunction E L) ∧ ∀ L : ℂ → ℂ, IsLFunction E L → (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧ ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ Module.rank ℤ E.toAffine.Point ≤ (a : Cardinal)
    let LowerShort : Prop := ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) → ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point, ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0
    ∀ (upper : Upper) (short : LowerShort) (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) (L : ℂ → ℂ), IsLFunction E L → ∀ (m : ℕ), (m : ℕ∞) ≤ analyticOrderAt L 1 → ∃ P : Fin m → E.toAffine.Point, ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) := by
  intro IsL Upper Lower upper short E hE L hL m hm
  by_cases m0 : m = 0
  · subst m
    exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨a,ha,_⟩ := ((upper E hE).2 L hL).2
  rw [ha, ENat.natCast_le_natCast] at hm
  obtain ⟨⟨a₁,a₂,a₃,A,B⟩,h₁,h₂,h₃,D,c,eq⟩ :=
    Conjectures.Bsd.ClosureRcAHwExistsShort E
  change a₁ = 0 at h₁
  change a₂ = 0 at h₂
  change a₃ = 0 at h₃
  subst a₁ a₂ a₃
  have nz : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro q
    apply D
    simp only [Δ,b₂,b₄,b₆,b₈]
    linear_combination -16 * q
  have points := short A B nz a (lt_of_lt_of_le (Nat.pos_of_ne_zero m0) hm)
    ⟨E,hE,c,eq,L,hL,ha⟩
  rw [← eq] at points
  obtain ⟨P,ind⟩ := points
  have hp : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr
    fun g hg i => congrFun (ind g hg) i
  have hq := (hp.comp _ (Fin.castLE_injective hm)).map' (hom E c).toIntLinearMap
    (LinearMap.ker_eq_bot.mpr (inj E c))
  refine ⟨(hom E c).toIntLinearMap ∘ (P ∘ Fin.castLE hm), fun v hv => ?_⟩
  obtain ⟨n,hn,hz⟩ := hv.exists_nsmul_eq_zero
  have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  funext i
  apply (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hq
    (fun j => (n:ℤ)*v j) ?_ i)).resolve_left hn'
  rw [← Nat.cast_smul_eq_nsmul ℤ, Finset.smul_sum] at hz
  simpa only [mul_smul] using hz
