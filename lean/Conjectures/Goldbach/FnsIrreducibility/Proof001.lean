import Conjectures.Goldbach.FnsTwistsAtTwo.PointChange
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionReduction
import Mathlib

/- Integral -/
section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

namespace FNS29

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem primeUnit {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) (h3 : v 3 < 1) :
    IsUnit (p : v.integer) := by
  have hc : IsCoprime (p : v.integer) 3 := by
    have hg := (Nat.coprime_primes hp Nat.prime_three).mpr hne
    simpa using hg.isCoprime.map (Int.castRingHom v.integer)
  obtain ⟨a, b, hab⟩ := hc
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with ha | hb
  · exact isUnit_of_mul_isUnit_right ha
  · have h := (Valuation.integer.integers v).one_of_isUnit (isUnit_of_mul_isUnit_right hb)
    exact (h3.ne h).elim

theorem integralX [CharZero K] {W : Affine K} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h3 : v 3 < 1) (ha₁ : W.a₁ = 0) (ha₂ : v W.a₂ ≤ 1) (ha₃ : W.a₃ = 0)
    (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) {x y : K} (h : W.Nonsingular x y)
    (hP : p • (Point.some x y h) = 0) : v x ≤ 1 := by
  let V : WeierstrassCurve v.integer := ⟨0, ⟨_, ha₂⟩, 0, ⟨_, ha₄⟩, ⟨_, ha₆⟩⟩
  have he : V.map (algebraMap v.integer K) = W :=
    WeierstrassCurve.ext ha₁.symm rfl ha₃.symm rfl rfl
  have hu : IsUnit (V.ΨSq p).leadingCoeff := by
    rw [V.leadingCoeff_ΨSq (by exact_mod_cast hp.ne_zero), Int.cast_natCast]
    exact (primeUnit v hp (by omega) h3).pow 2
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
  apply (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp
  refine ⟨V.ΨSq p * C u, monic_mul_C_of_leadingCoeff_mul_eq_one hu, ?_⟩
  have hq : aeval x (V.ΨSq p) = 0 := by
    rw [aeval_def, ← eval_map, ← V.map_ΨSq, he]
    exact (Conjectures.Goldbach.FnsTwistsAtTwoAux.TorsionCount.smul_eq_zero_iff_ΨSq
      ha₁ ha₃ h p).mp hP
  rw [← aeval_def, map_mul, hq, zero_mul]

end FNS29
end

/- UnitY -/
section
namespace FNS29

open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

theorem unitY {K Γ₀ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {W : Affine K} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h3 : v 3 < 1) (ha₁ : W.a₁ = 0) (ha₂ : v W.a₂ < 1) (ha₃ : W.a₃ = 0)
    (ha₄ : v W.a₄ = 1) (ha₆ : W.a₆ = 0)
    (hxall : ∀ {X Y : K} (hh : W.Nonsingular X Y), p • (Point.some X Y hh) = 0 → v X ≤ 1)
    {x y : K} (h : W.Nonsingular x y) (hP : p • (Point.some x y h) = 0) : v y = 1 := by
  have hx := hxall h hP
  have hy := integral_y_of_integral_x v h.1 hx (by simp [ha₁]) ha₂.le
    (by simp [ha₃]) ha₄.le (by simp [ha₆])
  refine hy.eq_or_lt.resolve_right fun hylt => ?_
  have hne : y ≠ W.negY x y := by
    intro he
    have htwo : 2 • (Point.some x y h) = 0 := by
      rw [two_nsmul, Point.add_self_of_Y_eq he]
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have he' : p • (Point.some x y h) = Point.some x y h := by
      rw [hk, add_nsmul, mul_nsmul, htwo, nsmul_zero, one_nsmul, zero_add]
    exact Point.some_ne_zero h (he'.symm.trans hP)
  have h2 : v (2 : K) ≤ 1 := by
    rw [show (2 : K) = 1 + 1 by norm_num]
    exact v.map_add_le v.map_one.le v.map_one.le
  have hnum : v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) = 1 := by
    have hsmall : v (3 * x ^ 2 + 2 * W.a₂ * x) < 1 := by
      apply v.map_add_lt
      · rw [map_mul, map_pow]
        calc
          v 3 * v x ^ 2 ≤ v 3 * 1 ^ 2 := by gcongr ; exact zero_le
          _ < 1 := by simpa using h3
      · rw [map_mul, map_mul]
        calc
          v 2 * v W.a₂ * v x ≤ 1 * v W.a₂ * 1 := by gcongr
          _ < 1 := by simpa using ha₂
    rw [ha₁, zero_mul, sub_zero, v.map_add_eq_of_lt_right (ha₄.symm ▸ hsmall), ha₄]
  have hden : v (y - W.negY x y) < 1 := by
    simp only [negY, ha₁, ha₃, zero_mul, sub_zero]
    exact v.map_sub_lt hylt (by rwa [v.map_neg])
  let m := W.slope x x y y
  have hm : 1 < v m := by
    dsimp only [m]
    rw [slope_of_Y_ne rfl hne, v.map_div, hnum]
    exact (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (sub_ne_zero.mpr hne)))).mpr
      (by simpa only [one_mul] using hden)
  have hdouble : p • (Point.some x y h + Point.some x y h) = 0 := by
    rw [nsmul_add, hP, zero_add]
  rw [Point.add_self_of_Y_ne hne] at hdouble
  have hxd := hxall _ hdouble
  change v (W.addX x x m) ≤ 1 at hxd
  have hem : m ^ 2 = W.addX x x m + W.a₂ + x + x := by
    simp only [addX, ha₁]
    ring
  have he : v (m ^ 2) ≤ 1 := by
    rw [hem]
    exact v.map_add_le (v.map_add_le (v.map_add_le hxd ha₂.le) hx) hx
  rw [map_pow] at he
  exact hm.not_ge ((sq_le_sq₀ zero_le zero_le).mp (by simpa using he))

end FNS29
end

/- Model -/
section
namespace FNS29
open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

def frey (a b : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩

theorem model_ordinate {K Γ₀ : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (h3 : v 3 < 1)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℤ} {r u : K}
    (hr : r^3 + 3 * (b : K) * r = 2 * (a : K)) (hvr : v r ≤ 1)
    (hunit : v (r^2 + (b : K)) = 1) (hu : u^4 = 3)
    {x y : K} (h : ((frey a b).toAffine.baseChange K).Nonsingular x y)
    (hP : p • Point.some x y h = 0) : v (y / u^3) = 1 := by
  have hu0 : u ≠ 0 := by intro e; rw [e] at hu; norm_num at hu
  have hvu : v u < 1 := by
    by_contra! hge
    have hh : 1 ≤ v (u ^ 4) := by rw [map_pow]; exact one_le_pow₀ hge
    exact h3.not_ge (hu ▸ hh)
  let W := (frey a b).baseChange K
  let C : VariableChange K := ⟨Units.mk0 u hu0, r, 0, 0⟩
  let D := (C • W).toAffine
  have hw₁ : W.a₁ = 0 := by simp [W, frey, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hw₂ : W.a₂ = 0 := by simp [W, frey, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hw₃ : W.a₃ = 0 := by simp [W, frey, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hw₄ : W.a₄ = 3 * (b : K) := by
    simp [W, frey, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hw₆ : W.a₆ = -2 * (a : K) := by
    simp [W, frey, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have ha₁ : D.a₁ = 0 := by
    change (C • W).a₁ = 0
    simp [variableChange_a₁, C, hw₁]
  have ha₂ : v D.a₂ < 1 := by
    have eh : (C • W).a₂ = u ^ 2 * r := by
      simp [variableChange_a₂, C, hw₂, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination -r * hu
    change v (C • W).a₂ < 1
    rw [eh, map_mul, map_pow]
    calc
      _ ≤ v u ^ 2 * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact pow_lt_one₀ zero_le hvu (by decide)
  have ha₃ : D.a₃ = 0 := by
    change (C • W).a₃ = 0
    simp [variableChange_a₃, C, hw₁, hw₃]
  have ha₄ : v D.a₄ = 1 := by
    have eh : (C • W).a₄ = r ^ 2 + (b : K) := by
      simp [variableChange_a₄, C, hw₂, hw₄, Units.val_inv_eq_inv_val, inv_pow, hu]
      ring
    change v (C • W).a₄ = 1
    rwa [eh]
  have ha₆ : D.a₆ = 0 := by
    change (C • W).a₆ = 0
    simp [variableChange_a₆, C, hw₂, hw₄, hw₆]
    right
    linear_combination hr
  have h' := (changePointNonsingular C W x y).mp h
  have ht : p • Point.some _ _ h' = 0 := by
    simpa only [map_nsmul, map_zero, changePointEquiv_some] using
      congrArg (changePointEquiv C W) hP
  have hxall : ∀ {X Y : K} (hh : D.Nonsingular X Y),
      p • Point.some X Y hh = 0 → v X ≤ 1 :=
    fun hh ht' => integralX v hp hp5 h3 ha₁ ha₂.le ha₃ ha₄.le (by rw [ha₆, map_zero]; exact zero_le) hh ht'
  simpa [changeY, C] using unitY v hp hp5 h3 ha₁ ha₂ ha₃ ha₄ ha₆ hxall h' ht

end FNS29
end

/- Pole -/
section
namespace FNS29
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def Stable (p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point, P ≠ 0 ∧ p • P = 0 ∧
    ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∃ m : ℤ,
      Point.map (W' := E.toAffine) g.toAlgHom P = m • P

variable {p : ℕ} {a b c : ℤ}

theorem frey_discriminant (he : a^2 + b^3 = c^p) :
    (frey a b).Δ = -1728 * (c:ℚ)^p := by
  have e : (a:ℚ)^2 + (b:ℚ)^3 = (c:ℚ)^p := by exact_mod_cast he
  simp only [frey, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [← e]
  ring

theorem frey_elliptic (hc : c ≠ 0) (he : a^2 + b^3 = c^p) : (frey a b).IsElliptic := by
  refine ⟨?_⟩
  rw [frey_discriminant he, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hc))

theorem frey_j [(frey a b).IsElliptic] (hc : c ≠ 0) (he : a^2 + b^3 = c^p) :
    (frey a b).j = 1728 * (b:ℚ)^3 / (c:ℚ)^p := by
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  rw [WeierstrassCurve.j_eq, frey_discriminant he]
  simp only [frey, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem pole_three {p : ℕ} (hp : 5 ≤ p) {a b c : ℤ} (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2 + b^3 = c^p) (h3 : (3:ℤ) ∣ c) :
    ∃ hE : (frey a b).IsElliptic, 3 ∣ (@WeierstrassCurve.j ℚ _ (frey a b) hE).den := by
  let hE := frey_elliptic hc he
  refine ⟨hE, ?_⟩
  let j := (frey a b).j
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have hpow : (3:ℤ)^4 ∣ c^p :=
    (pow_dvd_pow_of_dvd h3 4).trans (pow_dvd_pow _ (by omega))
  have hbn : ¬ (3:ℤ) ∣ b^3 := by
    intro hb
    have ha : (3:ℤ) ∣ a^2 := by
      rw [show a^2 = c^p - b^3 by rw [← he]; ring]
      exact dvd_sub ((dvd_pow_self (3:ℤ) (by decide : 4 ≠ 0)).trans hpow) hb
    have hd := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr (hp3.dvd_of_dvd_pow ha))
      (Int.natAbs_dvd_natAbs.mpr (hp3.dvd_of_dvd_pow hb))
    rw [cop.gcd_eq_one] at hd
    exact absurd hd (by decide)
  have hq : (j.num : ℚ) / j.den = 1728 * (b:ℚ)^3 / (c:ℚ)^p :=
    (Rat.num_div_den j).trans (frey_j hc he)
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hd' : (j.den:ℚ) ≠ 0 := by exact_mod_cast j.den_ne_zero
  have hi : j.num * c^p = 1728 * b^3 * (j.den:ℤ) := by
    exact_mod_cast (div_eq_div_iff hd' (pow_ne_zero _ hc')).mp hq
  have hd : (3:ℤ)^4 ∣ 1728 * b^3 * (j.den:ℤ) := by
    rw [← hi]
    exact dvd_mul_of_dvd_right hpow _
  rw [show (3:ℤ)^4 = 27 * 3 by decide,
      show (1728:ℤ) * b^3 * j.den = 27 * (b^3 * (64 * j.den)) by ring,
      mul_dvd_mul_iff_left (by decide : (27:ℤ) ≠ 0)] at hd
  have hh := (hp3.dvd_mul.mp ((hp3.dvd_mul.mp hd).resolve_left hbn)).resolve_left
    (by decide : ¬ (3:ℤ) ∣ 64)
  exact Int.natCast_dvd_natCast.mp hh

end FNS29
end

/- BaseChange -/
section
namespace Mazur3

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {p : ℕ} {E : WeierstrassCurve ℚ}

theorem stable_along {K : Type*} [Field K] [Algebra ℚ K]
    (f : AlgebraicClosure ℚ →ₐ[ℚ] K) (hs : FNS29.Stable p E) :
    ∃ P : (E.toAffine.baseChange K).Point, P ≠ 0 ∧ p • P = 0 ∧
      ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P := by
  let : Algebra (AlgebraicClosure ℚ) K := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) K :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨P, hn, ht, hP⟩ := hs
  refine ⟨Point.map (W' := E.toAffine) f P, ?_, ?_, ?_⟩
  · intro h
    exact hn (Point.map_injective f (h.trans (Point.map_zero f).symm))
  · rw [← map_nsmul, ht, map_zero]
  · intro g
    let σ := g.restrictNormal (AlgebraicClosure ℚ)
    have hσ : g.toAlgHom.comp f = f.comp σ.toAlgHom :=
      AlgHom.ext fun x => (g.restrictNormal_commutes (AlgebraicClosure ℚ) x).symm
    obtain ⟨m, hm⟩ := hP σ
    exact ⟨m, by rw [Point.map_map, hσ, ← Point.map_map, hm, map_zsmul]⟩

theorem stable_local (hs : FNS29.Stable p E) :
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure ℚ_[3])).Point, P ≠ 0 ∧ p • P = 0 ∧
      ∀ g : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3], ∃ m : ℤ,
        Point.map (W' := E.toAffine) (g.restrictScalars ℚ).toAlgHom P = m • P := by
  let f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[3] := IsAlgClosed.lift
  obtain ⟨P, hn, ht, hP⟩ := stable_along f hs
  exact ⟨P, hn, ht, fun g => hP (g.restrictScalars ℚ)⟩

private noncomputable def transport {K : Type*} [Field K] {W V : WeierstrassCurve K}
    (h : W = V) : W.toAffine.Point ≃+ V.toAffine.Point := by
  subst V
  exact AddEquiv.refl _

private theorem transport_some {K : Type*} [Field K] {W V : WeierstrassCurve K}
    (h : W = V) {x y : K} (hP : W.toAffine.Nonsingular x y) :
    transport h (Point.some x y hP) = Point.some x y (h ▸ hP : V.toAffine.Nonsingular x y) := by
  cases h
  rfl

theorem stable_baseChange (hs : FNS29.Stable p E) :
    ∃ P : ((E.baseChange ℚ_[3]).toAffine.baseChange (AlgebraicClosure ℚ_[3])).Point,
      P ≠ 0 ∧ p • P = 0 ∧
      ∀ g : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3], ∃ m : ℤ,
        Point.map (W' := (E.baseChange ℚ_[3]).toAffine) g.toAlgHom P = m • P := by
  let K := AlgebraicClosure ℚ_[3]
  have he : E.baseChange K = (E.baseChange ℚ_[3]).baseChange K := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq]
  have hc (g : K ≃ₐ[ℚ_[3]] K) (P : (E.toAffine.baseChange K).Point) :
      transport he (Point.map (W' := E.toAffine) (g.restrictScalars ℚ).toAlgHom P) =
        Point.map (W' := (E.baseChange ℚ_[3]).toAffine) g.toAlgHom (transport he P) := by
    cases P with
    | zero => simp only [← Point.zero_def, map_zero]
    | some x y h =>
      rw [Point.map_some, transport_some, transport_some, Point.map_some]
      rfl
  obtain ⟨P, hn, ht, hP⟩ := stable_local hs
  refine ⟨transport he P, fun h => hn ((transport he).injective
      (h.trans (transport he).map_zero.symm)), ?_, fun g => ?_⟩
  · rw [← map_nsmul, ht, map_zero]
  · obtain ⟨m, hm⟩ := hP g
    exact ⟨m, by rw [← hc, hm, map_zsmul]⟩

end Mazur3
end

/- InertiaGeneration -/
section
namespace Mazur8
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

theorem inertia_generate (H : Subgroup (K ≃ₐ[ℚ] K))
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.inertia (K ≃ₐ[ℚ] K) ≤ H) : H = ⊤ := by
  let M := IntermediateField.fixedField H
  have hM : IsGaloisGroup H M K := IsGaloisGroup.of_fixedPoints_eq _ _ _ _ _ rfl
  have hO : IsGaloisGroup H (𝓞 M) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 M) (𝓞 K) M K
  suffices M = ⊥ by
    rw [← IntermediateField.fixingSubgroup_fixedField H, show IntermediateField.fixedField H = ⊥
      from this, IntermediateField.fixingSubgroup_bot]
  apply IntermediateField.finrank_eq_one_iff.mp
  have hpos : 0 < Module.finrank ℚ M := Module.finrank_pos
  by_contra hn
  have hd := NumberField.abs_discr_gt_two (show 1 < Module.finrank ℚ M by omega)
  rw [Int.abs_eq_natAbs] at hd
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd
    (show (NumberField.discr M).natAbs ≠ 1 by omega)
  have hp' := Nat.prime_iff_prime_int.mp hp
  refine (NumberField.not_dvd_discr_iff_forall_liesOver M (𝓞 M) hp').mpr ?_
    (Int.natAbs_dvd_natAbs.mp (by simpa using hdiv))
  intro q hq hqp
  obtain ⟨P,hP,hPq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) q
  let π := Ideal.span {(p : ℤ)}
  have hπ : π.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hPπ : P.LiesOver π := Ideal.LiesOver.trans P q π
  have heK : Nat.card (P.inertia (K ≃ₐ[ℚ] K)) = P.ramificationIdx ℤ :=
    (Ideal.card_inertia_eq_ramificationIdxIn π P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx π P (K ≃ₐ[ℚ] K))
  have heM : Nat.card (P.inertia H) = P.ramificationIdx (𝓞 M) :=
    (Ideal.card_inertia_eq_ramificationIdxIn q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P H)
  have he : P.ramificationIdx (𝓞 M) = P.ramificationIdx ℤ := by
    rw [← heM, ← heK]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (h P hP)).toEquiv
  have hepos : 0 < P.ramificationIdx ℤ :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := π) P
      (Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero)
  have ht := Ideal.ramificationIdx_tower (R := ℤ) q P
  rw [he] at ht
  exact Ideal.ramificationIdx_eq_one_iff.mp
    (Nat.eq_of_mul_eq_mul_right hepos (ht.symm.trans (one_mul _).symm))

theorem unramified_character {A : Type*} [Group A] (χ : (K ≃ₐ[ℚ] K) →* A)
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ g ∈ P.inertia (K ≃ₐ[ℚ] K), χ g = 1)
    (g : K ≃ₐ[ℚ] K) : χ g = 1 := by
  have hk : χ.ker = ⊤ := inertia_generate χ.ker (fun P hp g hg => h P hp g hg)
  rw [← MonoidHom.mem_ker, hk]
  exact Subgroup.mem_top g

theorem eq_of_inertia {A : Type*} [Monoid A] (χ ψ : (K ≃ₐ[ℚ] K) →* A)
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ g ∈ P.inertia (K ≃ₐ[ℚ] K), χ g = ψ g) :
    χ = ψ := by
  have he : χ.eqLocus ψ = ⊤ := inertia_generate _ (fun P hp g hg => h P hp g hg)
  ext g
  change g ∈ χ.eqLocus ψ
  rw [he]
  exact Subgroup.mem_top g

theorem signed_of_inertia {F : Type*} [Field F] (χ ψ : (K ≃ₐ[ℚ] K) →* Fˣ)
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ g ∈ P.inertia (K ≃ₐ[ℚ] K),
      χ g = ψ g ∨ χ g = -ψ g) (g : K ≃ₐ[ℚ] K) :
    χ g = ψ g ∨ χ g = -ψ g := by
  have he : χ ^ 2 = ψ ^ 2 := by
    apply eq_of_inertia
    intro P hp t ht
    change χ t ^ 2 = ψ t ^ 2
    rcases h P hp t ht with e|e <;> simp [e]
  have hs : (χ g : F) ^ 2 = (ψ g : F) ^ 2 := by
    exact congrArg Units.val (show χ g ^ 2 = ψ g ^ 2 from DFunLike.congr_fun he g)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).imp Units.ext Units.ext

end Mazur8
end

/- AbsoluteInertia -/
section
namespace Mazur8
open scoped NumberField
open IntermediateField

section Tower
variable {M N : Type*} [Field M] [Field N] [CharZero M] [CharZero N]
  [Algebra M N] [IsScalarTower ℚ M N] [Normal ℚ M]
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

private def relativeGalois :
    (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := N) M).ker ≃* (N ≃ₐ[M] N) where
  toFun g :=
    { g.val.toRingEquiv with
      commutes' := fun x => by
        have h := AlgEquiv.restrictNormal_commutes g.val M x
        change algebraMap M N ((AlgEquiv.restrictNormalHom M g.val) x) = _ at h
        rw [MonoidHom.mem_ker.mp g.property, AlgEquiv.one_apply] at h
        exact h.symm }
  invFun g := ⟨g.restrictScalars ℚ, MonoidHom.mem_ker.mpr (by
    ext x
    apply (algebraMap M N).injective
    exact (AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) M x).trans (g.commutes x))⟩
  left_inv g := Subtype.ext (AlgEquiv.ext fun _ => rfl)
  right_inv g := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

private theorem restrict_integers (g : N ≃ₐ[ℚ] N) (x : 𝓞 M) :
    algebraMap (𝓞 M) (𝓞 N) (AlgEquiv.restrictNormalHom M g • x) =
      g • algebraMap (𝓞 M) (𝓞 N) x := by
  apply NumberField.RingOfIntegers.coe_injective
  exact AlgEquiv.restrictNormal_commutes g M (x : M)
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

private theorem finite_inertia_map [NumberField M] [NumberField N] [IsGalois ℚ N]
    (p : Ideal (𝓞 M)) (q : Ideal (𝓞 N)) [q.IsPrime] [q.LiesOver p] :
    (q.inertia (N ≃ₐ[ℚ] N)).map (AlgEquiv.restrictNormalHom M) = p.inertia (M ≃ₐ[ℚ] M) := by
  let f := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := N) M
  have : IsGalois M N := IsGalois.tower_top_of_isGalois ℚ M N
  have : IsGaloisGroup f.ker M N :=
    IsGaloisGroup.of_mulEquiv_algEquiv relativeGalois (by intro g x; rfl)
  have hG : IsGaloisGroup f.ker (𝓞 M) (𝓞 N) :=
    IsGaloisGroup.of_isFractionRing f.ker (𝓞 M) (𝓞 N) M N
  have : Algebra.IsInvariant (𝓞 M) (𝓞 N) f.ker := hG.isInvariant
  exact Ideal.map_inertia_of_surjective f f.ker p q
    (AlgEquiv.restrictNormalHom_surjective N) le_rfl restrict_integers

end Tower

variable {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in
private theorem lift_integer (M : IntermediateField ℚ K) {x : 𝓞 K} (hx : (x : K) ∈ M) :
    ∃ y : 𝓞 M, algebraMap (𝓞 M) (𝓞 K) y = x := by
  let y : M := ⟨x,hx⟩
  have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := K)).mp x.property
  exact ⟨⟨y,hy⟩, NumberField.RingOfIntegers.coe_injective rfl⟩
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem lift_inertia (P : Ideal (𝓞 K)) [P.IsPrime] (M₀ : FiniteGaloisIntermediateField ℚ K)
    (g₀ : M₀ ≃ₐ[ℚ] M₀)
    (hg₀ : g₀ ∈ (P.under (𝓞 M₀)).inertia (M₀ ≃ₐ[ℚ] M₀)) :
    ∃ g ∈ P.inertia (K ≃ₐ[ℚ] K), AlgEquiv.restrictNormalHom M₀ g = g₀ := by
  classical
  let M := M₀.toIntermediateField
  have : NumberField M := NumberField.of_module_finite ℚ M
  let t (s : Finset (𝓞 K)) : Set (K ≃ₐ[ℚ] K) :=
    {g | AlgEquiv.restrictNormalHom M g = g₀} ∩ ⋂ x ∈ s, {g | g • x - x ∈ P}
  have hclosedx (x : 𝓞 K) : IsClosed {g : K ≃ₐ[ℚ] K | g • x - x ∈ P} := by
    let L₀ := FiniteGaloisIntermediateField.adjoin ℚ ({x.val} : Set K)
    let L := L₀.toIntermediateField
    obtain ⟨y,hy⟩ := lift_integer L (x := x)
      (FiniteGaloisIntermediateField.subset_adjoin ℚ {x.val} (by simp))
    let S : Set (L ≃ₐ[ℚ] L) := {f | algebraMap (𝓞 L) (𝓞 K) (f • y) - x ∈ P}
    have hS : IsClosed S := isClosed_discrete _
    convert hS.preimage (InfiniteGalois.restrictNormalHom_continuous L) using 1
    ext g
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, restrict_integers, hy]
  have hclosed (s : Finset (𝓞 K)) : IsClosed (t s) :=
    (IsClosed.preimage (InfiniteGalois.restrictNormalHom_continuous M)
      (isClosed_singleton (x := g₀))).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ => hclosedx x)
  have hne (s : Finset (𝓞 K)) : (t s).Nonempty := by
    let S := s.image (algebraMap (𝓞 K) K)
    let N₀ := M₀ ⊔ FiniteGaloisIntermediateField.adjoin ℚ (S : Set K)
    let N := N₀.toIntermediateField
    have hMN : M ≤ N := le_sup_left
    let : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    have : IsScalarTower ℚ M N := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq' rfl
    have : NumberField N := NumberField.of_module_finite ℚ N
    let Q := P.under (𝓞 N)
    have : Q.IsPrime := Ideal.IsPrime.comap _
    have : Q.LiesOver (P.under (𝓞 M)) := ⟨P.under_under.symm⟩
    obtain ⟨gN,hgN,he⟩ := ((finite_inertia_map (P.under (𝓞 M)) Q).symm ▸ hg₀ :
      g₀ ∈ (Q.inertia (N ≃ₐ[ℚ] N)).map (AlgEquiv.restrictNormalHom M))
    obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective K gN
    have hr : AlgEquiv.restrictNormalHom M g = g₀ := by
      rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply M N, hg, he]
    refine ⟨g, hr, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    have hxN : (x : K) ∈ N := (show
      (FiniteGaloisIntermediateField.adjoin ℚ (S : Set K)).toIntermediateField ≤ N
      from le_sup_right) (FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_image_of_mem _ hx))
    obtain ⟨y,hy⟩ := lift_integer N hxN
    have hn : algebraMap (𝓞 N) (𝓞 K) (gN • y - y) ∈ P := hgN y
    rwa [map_sub, ← hg, restrict_integers, hy] at hn
  have hd : Directed (· ⊇ ·) t := by
    intro s s'
    have hsub {a b : Finset (𝓞 K)} (hab : a ⊆ b) : t b ⊆ t a := by
      intro g hg
      exact ⟨hg.1, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx =>
        Set.mem_iInter.mp (Set.mem_iInter.mp hg.2 x) (hab hx)⟩
    exact ⟨s ∪ s', hsub Finset.subset_union_left, hsub Finset.subset_union_right⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd hne
    (fun s => (hclosed s).isCompact) hclosed
  refine ⟨g, Ideal.mem_inertia.mpr fun x => ?_, (Set.mem_iInter.mp hg ∅).1⟩
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hg {x}).2 x) (by simp)
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem absolute_inertia_generate (H : Subgroup (K ≃ₐ[ℚ] K)) (hc : IsClosed (H : Set (K ≃ₐ[ℚ] K)))
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.inertia (K ≃ₐ[ℚ] K) ≤ H) : H = ⊤ := by
  suffices fixedField H = ⊥ by
    have hh : (fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H,hc⟩
    rw [← hh, this, fixingSubgroup_bot]
  apply bot_unique
  intro x hx
  let M := FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set K)
  have : NumberField M := NumberField.of_module_finite ℚ M
  have he : H.map (AlgEquiv.restrictNormalHom M) = ⊤ := by
    apply inertia_generate
    intro p hp g hg
    obtain ⟨P,hP,hp'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
    rw [Ideal.over_def P p] at hg
    obtain ⟨u,hu,hu'⟩ := lift_inertia P M g hg
    exact ⟨u, h P hP hu, hu'⟩
  have hm : x ∈ M.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp)
  have hx' : x ∈ fixedField H ⊓ M.toIntermediateField := ⟨hx, hm⟩
  rw [InfiniteGalois.restrict_fixedField, he, IsGalois.fixedField_top, lift_bot] at hx'
  exact hx'
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem absolute_eq_of_inertia {A : Type*} [Monoid A] [TopologicalSpace A] [T2Space A]
    (χ ψ : (K ≃ₐ[ℚ] K) →* A) (hc : Continuous χ) (hd : Continuous ψ)
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ g ∈ P.inertia (K ≃ₐ[ℚ] K), χ g = ψ g) :
    χ = ψ := by
  have he : χ.eqLocus ψ = ⊤ :=
    absolute_inertia_generate _ (isClosed_eq hc hd) (fun P hp g hg => h P hp g hg)
  ext g
  change g ∈ χ.eqLocus ψ
  rw [he]
  exact Subgroup.mem_top g
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem absolute_pow_of_inertia {A : Type*} [CommMonoid A] [TopologicalSpace A] [T2Space A]
    [ContinuousMul A] (χ ψ : (K ≃ₐ[ℚ] K) →* A) (hc : Continuous χ) (hd : Continuous ψ) (k : ℕ)
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ g ∈ P.inertia (K ≃ₐ[ℚ] K), χ g ^ k = ψ g ^ k)
    (g : K ≃ₐ[ℚ] K) : χ g ^ k = ψ g ^ k := by
  have he : χ ^ k = ψ ^ k := absolute_eq_of_inertia _ _ (hc.pow k) (hd.pow k) h
  exact DFunLike.congr_fun he g

end Mazur8
end

/- Noncomm -/
section
namespace FNS29

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private theorem exists_moving_square (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h3 : v 3 < 1)
    (u : (AlgebraicClosure ℚ)) (hu : u ^ 4 = 3)
    (hi : ∀ {x : (AlgebraicClosure ℚ)}, x ≠ 0 → (∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ),
      (∀ z, v z ≤ 1 → v (g z - z) < 1) → g x = x) → ∃ j : ℤ, v x = v 3 ^ j) :
    ∃ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧ (g u) ^ 2 = -u ^ 2 := by
  have hs : (u ^ 2) ^ 2 = 3 := by rw [← pow_mul]; exact hu
  by_contra! hall
  have hne : u ^ 2 ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  obtain ⟨j, hj⟩ := hi hne fun g hg => by
    have he : (g (u ^ 2)) ^ 2 = (u ^ 2) ^ 2 := by rw [← map_pow, hs, map_ofNat]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by rw [map_pow]; exact hall g hg)
  have hpos : 0 < v 3 := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hpow : v 3 ^ (j * 2) = v 3 ^ (1 : ℤ) := by
    rw [zpow_mul, zpow_one, ← hj]
    change v (u ^ 2) ^ ((2 : ℕ) : ℤ) = _
    rw [zpow_natCast, ← map_pow, hs]
  have hbad := (zpow_right_strictAnti₀ hpos h3).injective hpow
  omega

theorem exists_noncommuting_of_quartic (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h3 : v 3 < 1)
    (u y : (AlgebraicClosure ℚ)) (hu : u ^ 4 = 3) (hy : v (y / u ^ 3) = 1)
    (hi : ∀ {x : (AlgebraicClosure ℚ)}, x ≠ 0 → (∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ),
      (∀ z, v z ≤ 1 → v (g z - z) < 1) → g x = x) → ∃ j : ℤ, v x = v 3 ^ j)
    (hf : ∀ s : Finset (AlgebraicClosure ℚ), ∃ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∀ x ∈ s, v x ≤ 1 → v (g x - x ^ 3) < 1) :
    ∃ g h : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), g (h y) ≠ h (g y) := by
  classical
  let Y := y / u ^ 3
  have hY : v Y = 1 := hy
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have unit_ratio (f : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) (hfY : v (f Y) = 1) : v (f y / y) = 1 := by
    have hfun : v (f u) = v u := by
      apply (pow_left_inj₀ zero_le zero_le (by decide : 4 ≠ 0)).mp
      rw [← map_pow, ← map_pow, hu, map_ofNat, ← map_pow, hu]
    have hmul : y = Y * u ^ 3 := (div_mul_cancel₀ y (pow_ne_zero 3 hu0)).symm
    rw [hmul, map_mul, map_pow, v.map_div, map_mul, map_mul, map_pow, map_pow,
      hfY, hY, hfun, one_mul, div_self (pow_ne_zero _ ((map_ne_zero v).mpr hu0))]
  obtain ⟨g, hg, hgsq⟩ := exists_moving_square v h3 u hu hi
  let w := g y / y
  have hw : v w = 1 :=
    unit_ratio g ((v.map_eq_of_sub_lt (by rw [hY]; exact hg Y hY.le)).trans hY)

  have hw2 : v (w ^ 2 + 1) < 1 := by
    have heq : w ^ 2 * Y ^ 2 = -g (Y ^ 2) := by
      rw [← mul_pow, map_pow]
      dsimp [w, Y]
      rw [map_div₀, map_pow, show g y / y * (y / u ^ 3) = g y / u ^ 3 by field_simp,
        div_pow, div_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 by rfl,
        pow_mul u 2 3, pow_mul (g u) 2 3, hgsq]
      rw [show (-(u ^ 2)) ^ 3 = -(u ^ 2) ^ 3 by ring, div_neg, neg_neg]
    have ht := hg (Y ^ 2) (by rw [map_pow, hY, one_pow])
    rw [← neg_eq_iff_eq_neg.mpr heq, show -(w ^ 2 * Y ^ 2) - Y ^ 2 =
      -((w ^ 2 + 1) * Y ^ 2) by ring, v.map_neg, map_mul, map_pow, hY, one_pow, mul_one] at ht
    exact ht
  obtain ⟨h, hh⟩ := hf {Y, w}
  have hhY : v (h Y) = 1 := by
    have hY3 : v (Y ^ 3) = 1 := by rw [map_pow, hY, one_pow]
    exact (v.map_eq_of_sub_lt (by rw [hY3]; exact hh Y (by simp) hY.le)).trans hY3
  let z := h y / y
  have hz : v z = 1 := unit_ratio h hhY
  refine ⟨g, h, fun hc => ?_⟩

  have hwfix : v (h w - w) < 1 := by
    have heq : (h w - w) * z = (g z - z) * w := by
      dsimp [w, z]
      rw [map_div₀, map_div₀, hc]
      have hg0 := (map_ne_zero g).mpr hy0
      have hh0 := (map_ne_zero h).mpr hy0
      field_simp
    rw [← mul_one (v _), ← hz, ← map_mul, heq, map_mul, hw, mul_one, hz]
    exact hg z hz.le
  have hw2' : v (w ^ 2 - 1) < 1 := by
    have ht := v.map_sub_lt hwfix (hh w (by simp) hw.le)
    rw [show h w - w - (h w - w ^ 3) = (w ^ 2 - 1) * w by ring,
      map_mul, hw, mul_one] at ht
    exact ht
  have ht := v.map_sub_lt h3 (v.map_sub_lt hw2 hw2')
  rw [show 3 - (w ^ 2 + 1 - (w ^ 2 - 1)) = 1 by ring, map_one] at ht
  exact (lt_irrefl _ ht)

end FNS29
end

/- Place -/
section
open Conjectures.Goldbach.FnsTwistsAtTwoAux (intCast_valuation_le_one)

namespace FNS29.Place

open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

theorem intCast_valuation_lt_one_iff (v : Valuation K Γ₀) (h3 : v 3 < 1) (m : ℤ) :
    v (m : K) < 1 ↔ (3 : ℤ) ∣ m := by
  have hmul (n : ℤ) : v (3 * (n : K)) < 1 := by
    rw [map_mul]
    calc
      v 3 * v (n : K) ≤ v 3 * 1 := by
        gcongr
        exact intCast_valuation_le_one v n
      _ < 1 := by rwa [mul_one]
  constructor
  · intro h
    by_contra hnd
    have aux (t : ℤ) (ht : v (t : K) < 1) (hr : t = 1 + 3 * (t / 3)) : False := by
      have ht' : (t : K) = 1 + 3 * ((t / 3 : ℤ) : K) := by
        simpa only [map_add, map_one, map_mul, map_ofNat, Int.coe_castRingHom] using
          congrArg (Int.castRingHom K) hr
      rw [ht', v.map_one_add_of_lt (hmul (t / 3))] at ht
      exact (lt_irrefl _) ht
    have hr : m = 1 + 3 * (m / 3) ∨ -m = 1 + 3 * ((-m) / 3) := by omega
    exact hr.elim (aux m h) (aux (-m) (by rwa [Int.cast_neg, v.map_neg]))
  · rintro ⟨n, rfl⟩
    simpa only [Int.cast_mul, Int.cast_ofNat] using hmul n

theorem valuation_le_one_of_algebraicInteger (v : Valuation K Γ₀) (n : 𝓞 K) :
    v (algebraMap (𝓞 K) K n) ≤ 1 :=
  (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
    (NumberField.RingOfIntegers.isIntegral_coe n).tower_top

theorem valuation_fraction [NumberField K] (v : Valuation K Γ₀)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP₀ : P ≠ ⊥)
    (hP : ∀ n : 𝓞 K, n ∈ P ↔ v (algebraMap (𝓞 K) K n) < 1)
    (hInt : ∀ n : 𝓞 K, v (algebraMap (𝓞 K) K n) ≤ 1)
    {x : K} (hx : v x ≤ 1) :
    ∃ n d : 𝓞 K, v (algebraMap (𝓞 K) K d) = 1 ∧
      x * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n := by
  let q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP₀⟩
  obtain ⟨n, d, he⟩ := q.exists_primeCompl_mul_eq_or_mul_eq x
  have hd : v (algebraMap (𝓞 K) K d.val) = 1 :=
    (hInt d.val).antisymm (not_lt.mp (fun h => d.property ((hP d.val).mpr h)))
  rcases he with he | he
  · exact ⟨n, d.val, hd, he⟩
  · refine ⟨d.val, n, (hInt n).antisymm (not_lt.mp ?_), he⟩
    intro hn
    have hlt : v x * v (algebraMap (𝓞 K) K n) < 1 :=
      (show v x * v (algebraMap (𝓞 K) K n) ≤ 1 * v (algebraMap (𝓞 K) K n) by gcongr)
        |>.trans_lt (by simpa only [one_mul] using hn)
    rw [← map_mul, he, hd] at hlt
    exact (lt_irrefl _) hlt

theorem exists_arithmetic_frobenius_at_three [NumberField K] [IsGalois ℚ K]
    (v : Valuation K Γ₀) (h3 : v 3 < 1) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : K, v x ≤ 1 → v (g x - x ^ 3) < 1 := by
  let j := algebraMap (𝓞 K) K
  have hInt (n : 𝓞 K) : v (j n) ≤ 1 := valuation_le_one_of_algebraicInteger v n
  let i : 𝓞 K →+* v.valuationSubring := j.codRestrict v.valuationSubring hInt
  let P := (IsLocalRing.maximalIdeal v.valuationSubring).comap i
  have hP (n : 𝓞 K) : n ∈ P ↔ v (j n) < 1 := v.mem_maximalIdeal_iff
  have : P.IsPrime := Ideal.IsPrime.comap i
  have hP₀ : P ≠ ⊥ := by
    intro h
    have hmem : (3 : 𝓞 K) ∈ P := (hP 3).mpr (by simpa only [j, map_ofNat] using h3)
    rw [h, Ideal.mem_bot] at hmem
    exact (by norm_num : (3 : 𝓞 K) ≠ 0) hmem
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP₀
  have hUnder : P.under ℤ = Ideal.span {3} := by
    ext m
    rw [Ideal.mem_span_singleton]
    change algebraMap ℤ (𝓞 K) m ∈ P ↔ _
    have hm : j (algebraMap ℤ (𝓞 K) m) = (m : K) := by
      dsimp only [j]
      rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, algebraMap_int_eq, Int.coe_castRingHom]
    rw [hP, hm]
    exact intCast_valuation_lt_one_iff v h3 m
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = 3 := by
    rw [hUnder, Nat.card_congr (Int.quotientSpanEquivZMod 3).toEquiv]
    exact Nat.card_zmod 3
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  have hf (a : 𝓞 K) : v (g (j a) - (j a) ^ 3) < 1 := by
    have ha := hg a
    change g • a - a ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P at ha
    rw [hcard] at ha
    have hh := (hP _).mp ha
    rw [map_sub, map_pow, algebraMap.smul'] at hh
    exact hh
  refine ⟨g, fun x hx ↦ ?_⟩
  obtain ⟨n, d, hd, he⟩ := valuation_fraction v P hP₀ hP hInt hx
  have hd3 : v ((j d) ^ 3) = 1 := by rw [map_pow, hd, one_pow]
  have hdg : v (g (j d)) = 1 :=
    (v.map_eq_of_sub_lt (by rw [hd3]; exact hf d)).trans hd3
  have hex : g x * g (j d) = g (j n) := by
    rw [← map_mul, he]
  have hex3 : x ^ 3 * (j d) ^ 3 = (j n) ^ 3 := by
    rw [← mul_pow, he]
  have hprod {u t : K} (hu : v u < 1) (ht : v t ≤ 1) : v (u * t) < 1 := by
    rw [map_mul]
    calc
      v u * v t ≤ v u * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  have hIntCube (a : 𝓞 K) : v ((j a) ^ 3) ≤ 1 := by
    rw [map_pow, ← one_pow (n := 3)]
    gcongr <;> first | exact zero_le | exact hInt a
  calc
    v (g x - x ^ 3) = v ((g x - x ^ 3) * (g (j d) * (j d) ^ 3)) := by
      rw [map_mul, map_mul, hdg, hd3, one_mul, mul_one]
    _ = v ((g (j n) - (j n) ^ 3) * (j d) ^ 3 - (g (j d) - (j d) ^ 3) * (j n) ^ 3) := by
      congr 1
      linear_combination (j d) ^ 3 * hex - g (j d) * hex3
    _ < 1 := v.map_sub_lt (hprod (hf n) (hIntCube d)) (hprod (hf d) (hIntCube n))

theorem exists_frobenius_powers_on_finset_at_three (v : Valuation (AlgebraicClosure ℚ) Γ₀)
    (h3 : v 3 < 1)
    (s : Finset (AlgebraicClosure ℚ)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∀ x ∈ s, v x ≤ 1 → ∀ n : ℕ, v ((g ^ n) x - x ^ (3 ^ n)) < 1 := by
  classical
  let L := FiniteGaloisIntermediateField.adjoin ℚ (s : Set (AlgebraicClosure ℚ))
  let L' := L.toIntermediateField
  have : NumberField L' := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : IsGalois ℚ L' := inferInstance
  let w := v.comap (algebraMap L' (AlgebraicClosure ℚ))
  obtain ⟨g₀, hg₀⟩ := exists_arithmetic_frobenius_at_three w (by simpa only [w, Valuation.comap_apply,
    map_ofNat] using h3)
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g₀
  refine ⟨g, fun x hx hInt n ↦ ?_⟩
  have hxL : x ∈ L' := FiniteGaloisIntermediateField.subset_adjoin ℚ _ hx
  let y : L' := ⟨x, hxL⟩
  have hy : w y ≤ 1 := hInt
  have hLift (n : ℕ) : w ((g₀ ^ n) y - y ^ (3 ^ n)) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let a := (g₀ ^ n) y
      let b := y ^ (3 ^ n)
      have hb : w b ≤ 1 := by
        dsimp only [b]
        rw [map_pow, ← one_pow (n := 3 ^ n)]
        gcongr ; exact zero_le
      have ha : w a ≤ 1 := by
        have h := w.map_add_le (show w (a - b) ≤ 1 from ih.le) hb
        rwa [sub_add_cancel] at h
      have hs : w (a ^ 3 - b ^ 3) < 1 := by
        have hp {x y : L'} (hx : w x ≤ 1) (hy : w y ≤ 1) : w (x * y) ≤ 1 := by
          rw [map_mul]
          calc
            _ ≤ 1 * (1 : Γ₀) := by gcongr
            _ = 1 := one_mul _
        have hsum := w.map_add_le (w.map_add_le (hp ha ha) (hp ha hb)) (hp hb hb)
        rw [show a ^ 3 - b ^ 3 = (a - b) * (a * a + a * b + b * b) by ring, map_mul]
        calc
          w (a - b) * w (a * a + a * b + b * b) ≤ w (a - b) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [pow_succ' g₀, AlgEquiv.mul_apply, pow_succ (3 : ℕ), pow_mul]
      change w (g₀ a - b ^ 3) < 1
      rw [show g₀ a - b ^ 3 = (g₀ a - a ^ 3) + (a ^ 3 - b ^ 3) by ring]
      exact w.map_add_lt (hg₀ a ha) hs
  have hmap : algebraMap L' (AlgebraicClosure ℚ) ((g₀ ^ n) y) =
      (g ^ n) (algebraMap L' (AlgebraicClosure ℚ) y) := by
    rw [← hg, ← map_pow]
    exact AlgEquiv.restrictNormal_commutes (g ^ n) L' y
  have hxy : algebraMap L' (AlgebraicClosure ℚ) y = x := rfl
  simpa only [w, Valuation.comap_apply, map_sub, map_pow, hmap, hxy] using hLift n

theorem exists_frobenius_on_finset_at_three (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h3 : v 3 < 1)
    (s : Finset (AlgebraicClosure ℚ)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∀ x ∈ s, v x ≤ 1 → v (g x - x ^ 3) < 1 := by
  obtain ⟨g, hg⟩ := exists_frobenius_powers_on_finset_at_three v h3 s
  refine ⟨g, fun x hx hInt ↦ ?_⟩
  simpa only [pow_one] using hg x hx hInt 1

end FNS29.Place

namespace FNS29.Place

open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

def valuationPrime (v : Valuation K Γ₀) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal v.valuationSubring).comap
    ((algebraMap (𝓞 K) K).codRestrict v.valuationSubring (valuation_le_one_of_algebraicInteger v))

theorem mem_valuationPrime (v : Valuation K Γ₀) (a : 𝓞 K) :
    a ∈ valuationPrime v ↔ v (algebraMap (𝓞 K) K a) < 1 :=
  v.mem_maximalIdeal_iff

instance valuationPrime_isPrime (v : Valuation K Γ₀) : (valuationPrime v).IsPrime :=
  Ideal.IsPrime.comap _

theorem valuationPrime_ne_bot [CharZero K] (v : Valuation K Γ₀) (h3 : v 3 < 1) :
    valuationPrime v ≠ ⊥ := by
  intro h
  have hmem : (3 : 𝓞 K) ∈ valuationPrime v :=
    (mem_valuationPrime v 3).mpr (by simpa only [map_ofNat] using h3)
  rw [h, Ideal.mem_bot] at hmem
  exact (by norm_num : (3 : 𝓞 K) ≠ 0) hmem

theorem valuationPrime_under_int (v : Valuation K Γ₀) (h3 : v 3 < 1) :
    (valuationPrime v).under ℤ = Ideal.span {(3 : ℤ)} := by
  ext x
  rw [Ideal.mem_under, mem_valuationPrime, Ideal.mem_span_singleton,
    ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, algebraMap_int_eq, Int.coe_castRingHom]
  exact intCast_valuation_lt_one_iff v h3 x

theorem valuationPrime_liesOver {M : Type*} [Field M] [Algebra M K] (v : Valuation K Γ₀) :
    (valuationPrime v).LiesOver (valuationPrime (v.comap (algebraMap M K))) := by
  constructor
  ext x
  rw [mem_valuationPrime, Valuation.comap_apply, Ideal.mem_under, mem_valuationPrime,
    ← IsScalarTower.algebraMap_apply (𝓞 M) M K,
    ← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 K) K]

section

variable {F : Type*} [Field F] [Algebra F K] [NumberField K]

theorem mem_valuationPrime_inertia_iff (v : Valuation K Γ₀) (h3 : v 3 < 1) (g : K ≃ₐ[F] K) :
    g ∈ (valuationPrime v).inertia (K ≃ₐ[F] K) ↔
    ∀ x : K, v x ≤ 1 → v (g x - x) < 1 := by
  let j := algebraMap (𝓞 K) K
  constructor
  · intro hg x hx
    have hz (a : 𝓞 K) : v (g (j a) - j a) < 1 := by
      have ha := (mem_valuationPrime v _).mp (hg a)
      rw [map_sub, algebraMap.smul'] at ha
      exact ha
    obtain ⟨n, d, hd, he⟩ := valuation_fraction v (valuationPrime v) (valuationPrime_ne_bot v h3)
      (mem_valuationPrime v) (valuation_le_one_of_algebraicInteger v) hx
    have hdg : v (g (j d)) = 1 :=
      (v.map_eq_of_sub_lt (by rw [hd]; exact hz d)).trans hd
    have hex : g x * g (j d) = g (j n) := by rw [← map_mul, he]
    have hprod {u t : K} (hu : v u < 1) (ht : v t ≤ 1) : v (u * t) < 1 := by
      rw [map_mul]
      calc
        v u * v t ≤ v u * 1 := by gcongr
        _ < 1 := by rwa [mul_one]
    calc
      v (g x - x) = v ((g x - x) * (g (j d) * j d)) := by
        rw [map_mul, map_mul, hdg, hd, one_mul, mul_one]
      _ = v ((g (j n) - j n) * j d - (g (j d) - j d) * j n) := by
        congr 1
        linear_combination j d * hex - g (j d) * he
      _ < 1 := v.map_sub_lt (hprod (hz n) (valuation_le_one_of_algebraicInteger v d))
        (hprod (hz d) (valuation_le_one_of_algebraicInteger v n))
  · intro hg a
    apply (mem_valuationPrime v _).mpr
    rw [map_sub, algebraMap.smul']
    exact hg _ (valuation_le_one_of_algebraicInteger v a)

end

end FNS29.Place

namespace FNS29.Place

open scoped NumberField

variable {F M K Γ₀ : Type*} [Field F] [Field M] [Field K] [Algebra F M] [Algebra M K]
  [Algebra F K] [IsScalarTower F M K] [NumberField K] [NumberField M]
  [LinearOrderedCommGroupWithZero Γ₀] [Normal F M]

private def restrictNormalKerEquiv :
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) M).ker ≃* (K ≃ₐ[M] K) where
  toFun g :=
    { g.val.toRingEquiv with
      commutes' := fun x => by
        have h := AlgEquiv.restrictNormal_commutes g.val M x
        change algebraMap M K ((AlgEquiv.restrictNormalHom M g.val) x) = _ at h
        rw [MonoidHom.mem_ker.mp g.property, AlgEquiv.one_apply] at h
        exact h.symm }
  invFun g := ⟨g.restrictScalars F, MonoidHom.mem_ker.mpr (by
    ext x
    apply (algebraMap M K).injective
    exact (AlgEquiv.restrictNormal_commutes (g.restrictScalars F) M x).trans (g.commutes x))⟩
  left_inv g := Subtype.ext (AlgEquiv.ext fun _ => rfl)
  right_inv g := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

theorem valuationPrime_inertia_restrict (v : Valuation K Γ₀) [FiniteDimensional F K]
    [IsGalois F K] :
    ((valuationPrime v).inertia (K ≃ₐ[F] K)).map (AlgEquiv.restrictNormalHom M) =
      (valuationPrime (v.comap (algebraMap M K))).inertia (M ≃ₐ[F] M) := by
  let w := v.comap (algebraMap M K)
  let p := valuationPrime w
  let q := valuationPrime v
  let f := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) M
  let H := f.ker
  have : q.LiesOver p := valuationPrime_liesOver v
  have : IsGalois M K := IsGalois.tower_top_of_isGalois F M K
  have : IsGaloisGroup H M K :=
    IsGaloisGroup.of_mulEquiv_algEquiv (restrictNormalKerEquiv (F := F)) (by intro g x; rfl)
  have hG : IsGaloisGroup H (𝓞 M) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 M) (𝓞 K) M K
  have : Algebra.IsInvariant (𝓞 M) (𝓞 K) H := hG.isInvariant
  have he (g : K ≃ₐ[F] K) (x : 𝓞 M) :
      algebraMap (𝓞 M) (𝓞 K) (f g • x) = g • algebraMap (𝓞 M) (𝓞 K) x := by
    apply NumberField.RingOfIntegers.coe_injective
    have hmap (z : 𝓞 M) : algebraMap (𝓞 K) K (algebraMap (𝓞 M) (𝓞 K) z) =
        algebraMap M K (algebraMap (𝓞 M) M z) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 M) M K]
    calc
      _ = algebraMap M K (algebraMap (𝓞 M) M (f g • x)) := hmap _
      _ = algebraMap M K ((f g) (algebraMap (𝓞 M) M x)) := by rw [algebraMap.smul']; rfl
      _ = g (algebraMap M K (algebraMap (𝓞 M) M x)) := AlgEquiv.restrictNormal_commutes g M _
      _ = _ := by rw [algebraMap.smul', hmap]; rfl
  exact Ideal.map_inertia_of_surjective f H p q (AlgEquiv.restrictNormalHom_surjective K) le_rfl he

theorem exists_valuationPrime_inertia_lift (v : Valuation K Γ₀) [FiniteDimensional F K]
    [IsGalois F K]
    (g : M ≃ₐ[F] M)
    (hg : g ∈ (valuationPrime (v.comap (algebraMap M K))).inertia (M ≃ₐ[F] M)) :
    ∃ h : K ≃ₐ[F] K, h ∈ (valuationPrime v).inertia (K ≃ₐ[F] K) ∧
      AlgEquiv.restrictNormalHom M h = g := by
  rw [← valuationPrime_inertia_restrict v] at hg
  exact hg

end FNS29.Place

namespace FNS29.Place

variable {F K Γ₀ : Type*} [Field F] [NumberField F] [Field K] [Algebra F K]
  [IsGalois F K] [LinearOrderedCommGroupWithZero Γ₀]

theorem exists_absolute_inertia_lift (v : Valuation K Γ₀) (h3 : v 3 < 1)
    (M₀ : FiniteGaloisIntermediateField F K) (g₀ : M₀ ≃ₐ[F] M₀)
    (hg₀ : g₀ ∈ (valuationPrime (v.comap (algebraMap M₀ K))).inertia (M₀ ≃ₐ[F] M₀)) :
    ∃ g : K ≃ₐ[F] K, AlgEquiv.restrictNormalHom M₀ g = g₀ ∧
      ∀ x : K, v x ≤ 1 → v (g x - x) < 1 := by
  classical
  let M := M₀.toIntermediateField
  have : NumberField M := NumberField.of_module_finite F M
  let t (s : Finset K) : Set (K ≃ₐ[F] K) :=
    {g | AlgEquiv.restrictNormalHom M g = g₀} ∩
      ⋂ x ∈ s, {g | v x ≤ 1 → v (g x - x) < 1}
  have hclosedx (x : K) : IsClosed {g : K ≃ₐ[F] K | v x ≤ 1 → v (g x - x) < 1} := by
    let L₀ := FiniteGaloisIntermediateField.adjoin F ({x} : Set K)
    let L := L₀.toIntermediateField
    let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin F {x} (by simp)⟩
    let S : Set (L ≃ₐ[F] L) := {f | v x ≤ 1 → v ((f y : L) - x) < 1}
    have hS : IsClosed S := isClosed_discrete _
    convert hS.preimage (InfiniteGalois.restrictNormalHom_continuous L) using 1
    ext g
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, AlgEquiv.restrictNormalHom_apply]
    rfl
  have hclosed (s : Finset K) : IsClosed (t s) := by
    apply IsClosed.inter
    · exact IsClosed.preimage (InfiniteGalois.restrictNormalHom_continuous M)
        (isClosed_singleton (x := g₀))
    · exact isClosed_iInter fun x => isClosed_iInter fun _ => hclosedx x
  have hne (s : Finset K) : (t s).Nonempty := by
    let N₀ := M₀ ⊔ FiniteGaloisIntermediateField.adjoin F (s : Set K)
    let N := N₀.toIntermediateField
    have hMN : M ≤ N := le_sup_left
    let : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq' rfl
    have : NumberField N := NumberField.of_module_finite F N
    let w := v.comap (algebraMap N K)
    have hw3 : w 3 < 1 := by simpa only [w, Valuation.comap_apply, map_ofNat] using h3
    obtain ⟨gN, hgN, he⟩ := exists_valuationPrime_inertia_lift w g₀ hg₀
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective K gN
    have hr : AlgEquiv.restrictNormalHom M g = g₀ := by
      rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply M N, hg, he]
    refine ⟨g, hr, ?_⟩
    apply Set.mem_iInter.mpr
    intro x
    apply Set.mem_iInter.mpr
    intro hx
    have hxN : x ∈ N := (show (FiniteGaloisIntermediateField.adjoin F (s : Set K)).toIntermediateField ≤ N
      from le_sup_right) (FiniteGaloisIntermediateField.subset_adjoin F (s : Set K) hx)
    let y : N := ⟨x, hxN⟩
    intro hv
    have hh := (mem_valuationPrime_inertia_iff w hw3 gN).mp hgN y (show w y ≤ 1 from hv)
    rw [← hg] at hh
    have hy : algebraMap N K ((AlgEquiv.restrictNormalHom N g) y) = g x :=
      AlgEquiv.restrictNormal_commutes g N y
    simpa only [w, Valuation.comap_apply, map_sub, hy, show algebraMap N K y = x from rfl] using hh
  have hd : Directed (· ⊇ ·) t := by
    intro s s'
    have hsub {a b : Finset K} (hab : a ⊆ b) : t b ⊆ t a := by
      intro g hg
      exact ⟨hg.1, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx =>
        Set.mem_iInter.mp (Set.mem_iInter.mp hg.2 x) (hab hx)⟩
    exact ⟨s ∪ s', hsub Finset.subset_union_left, hsub Finset.subset_union_right⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd hne
    (fun s => (hclosed s).isCompact) hclosed
  refine ⟨g, (Set.mem_iInter.mp hg ∅).1, fun x hx => ?_⟩
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hg {x}).2 x) (by simp) hx

end FNS29.Place

namespace FNS29.Place

open IsDedekindDomain
open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [NumberField K] [LinearOrderedCommGroupWithZero Γ₀]

private def primeThree : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {3}
  isPrime := (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr Int.prime_three
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr (by decide : (3 : ℤ) ≠ 0)

private theorem valuation_primeThree_three : primeThree.valuation ℚ 3 = WithZero.exp (-1 : ℤ) := by
  have he : primeThree.valuation ℚ 3 = primeThree.intValuation 3 := by
    simpa only [map_ofNat] using primeThree.valuation_of_algebraMap (K := ℚ) 3
  rw [he, primeThree.intValuation_eq_exp_neg_multiplicity (by decide : (3 : ℤ) ≠ 0)]
  change WithZero.exp (-multiplicity primeThree.asIdeal primeThree.asIdeal : ℤ) = _
  rw [multiplicity_self (FiniteMultiplicity.of_prime_left primeThree.prime primeThree.ne_bot)]
  rfl

theorem adicValuation_equiv_valuationPrime (v : Valuation K Γ₀) (h3 : v 3 < 1) :
    (HeightOneSpectrum.valuation K
      ⟨valuationPrime v, inferInstance, valuationPrime_ne_bot v h3⟩).IsEquiv v := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨valuationPrime v, inferInstance, valuationPrime_ne_bot v h3⟩
  apply Valuation.isEquiv_of_val_le_one
  intro x
  constructor
  · intro hx
    obtain ⟨n, d, he⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
    have hd : v (algebraMap (𝓞 K) K d.val) = 1 :=
      (valuation_le_one_of_algebraicInteger v _).antisymm
        (not_lt.mp fun h => d.property ((mem_valuationPrime v _).mpr h))
    have h := congrArg v he
    rw [map_mul, hd, mul_one] at h
    rw [h]
    exact valuation_le_one_of_algebraicInteger v _
  · intro hx
    obtain ⟨n, d, hd, he⟩ := valuation_fraction v (valuationPrime v) (valuationPrime_ne_bot v h3)
      (mem_valuationPrime v) (valuation_le_one_of_algebraicInteger v) hx
    have hdc : d ∈ q.asIdeal.primeCompl := by
      intro hd'
      exact (lt_irrefl _) (hd ▸ (mem_valuationPrime v d).mp hd')
    have hd' : q.valuation K (algebraMap (𝓞 K) K d) = 1 := by
      rw [q.valuation_of_algebraMap, q.intValuation_eq_one_iff_mem_primeCompl]
      exact hdc
    have hh := congrArg (q.valuation K) he
    rw [map_mul, hd', mul_one] at hh
    rw [hh]
    exact q.valuation_le_one (K := K) n

theorem exists_zpow_of_ramification_one (v : Valuation K Γ₀) (h3 : v 3 < 1)
    (he : (valuationPrime v).ramificationIdx ℤ = 1) {x : K} (hx : x ≠ 0) :
    ∃ j : ℤ, v x = v 3 ^ j := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨valuationPrime v, inferInstance, valuationPrime_ne_bot v h3⟩
  have : q.asIdeal.LiesOver primeThree.asIdeal := ⟨(valuationPrime_under_int v h3).symm⟩
  have hq : WithZero.exp (-1 : ℤ) = q.valuation K 3 := by
    simpa only [map_ofNat, show q.asIdeal.ramificationIdx ℤ = 1 from he, pow_one,
      valuation_primeThree_three] using primeThree.valuation_liesOver K q (3 : ℚ)
  let j := -(q.valuation K x).log
  have hqeq : q.valuation K x = q.valuation K ((3 : K) ^ j) := by
    rw [map_zpow₀, ← hq, ← WithZero.exp_zsmul]
    simpa [j, Int.zsmul_eq_mul] using
      (WithZero.exp_log ((map_ne_zero (q.valuation K)).mpr hx)).symm
  have hv : (q.valuation K).IsEquiv v := adicValuation_equiv_valuationPrime v h3
  exact ⟨j, by rw [← map_zpow₀]; exact le_antisymm ((hv x _).mp hqeq.le) ((hv _ x).mp hqeq.ge)⟩

end FNS29.Place

namespace FNS29.Place

open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
  [LinearOrderedCommGroupWithZero Γ₀]

theorem inertiaFixed_ramificationIdx (v : Valuation K Γ₀) (h3 : v 3 < 1) :
    let H := (valuationPrime v).inertia (K ≃ₐ[ℚ] K)
    let M := IntermediateField.fixedField H
    (valuationPrime (v.comap (algebraMap M K))).ramificationIdx ℤ = 1 := by
  let P := valuationPrime v
  let H := P.inertia (K ≃ₐ[ℚ] K)
  let M := IntermediateField.fixedField H
  let q := valuationPrime (v.comap (algebraMap M K))
  let p := P.under ℤ
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : P.LiesOver q := valuationPrime_liesOver v
  have : P.LiesOver p := ⟨rfl⟩
  have : IsGaloisGroup H M K := IsGaloisGroup.of_fixedPoints_eq _ _ _ _ _ rfl
  have : IsGaloisGroup H (𝓞 M) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 M) (𝓞 K) M K
  have hH : P.inertia H = ⊤ := by
    ext g
    exact ⟨fun _ => Subgroup.mem_top g, fun _ => g.property⟩
  have heK : Nat.card H = P.ramificationIdx ℤ :=
    (Ideal.card_inertia_eq_ramificationIdxIn p P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx p P (K ≃ₐ[ℚ] K))
  have heM : Nat.card H = P.ramificationIdx (𝓞 M) := by
    have hc := (Ideal.card_inertia_eq_ramificationIdxIn (G := H) q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P H)
    rwa [hH, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H).toEquiv] at hc
  have hpos : 0 < P.ramificationIdx ℤ := by
    apply Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := p) P
    change p ≠ ⊥
    rw [show p = Ideal.span {(3 : ℤ)} from valuationPrime_under_int v h3]
    exact (Ideal.span_singleton_eq_bot.not.mpr (by decide : (3 : ℤ) ≠ 0))
  have he := Ideal.ramificationIdx_tower (R := ℤ) q P
  change q.ramificationIdx ℤ = 1
  rw [← heK, ← heM] at he
  have hHpos : 0 < Nat.card H := by rw [heK]; exact hpos
  exact Nat.eq_of_mul_eq_mul_right hHpos (he.symm.trans (one_mul (Nat.card H)).symm)

theorem exists_zpow_of_inertia_fixed {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h3 : v 3 < 1) {x : AlgebraicClosure ℚ}
    (hx : x ≠ 0)
    (hfix : ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ z, v z ≤ 1 → v (g z - z) < 1) → g x = x) : ∃ j : ℤ, v x = v 3 ^ j := by
  let L := AlgebraicClosure ℚ
  let S := FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set L)
  let M := S.toIntermediateField
  have : NumberField M := NumberField.of_module_finite ℚ M
  let w := v.comap (algebraMap M L)
  have hw3 : w 3 < 1 := by simpa only [w, Valuation.comap_apply, map_ofNat] using h3
  let y : M := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp)⟩
  let H := (valuationPrime w).inertia (M ≃ₐ[ℚ] M)
  let N := IntermediateField.fixedField H
  have hy : y ∈ N := by
    apply (IntermediateField.mem_fixedField_iff H y).mpr
    intro g hg
    obtain ⟨g', hgg', hres⟩ := exists_absolute_inertia_lift v h3 S g hg
    apply (algebraMap M L).injective
    rw [← hgg']
    exact (AlgEquiv.restrictNormal_commutes g' M y).trans (hfix g' hres)
  let z : N := ⟨y, hy⟩
  let u := w.comap (algebraMap N M)
  have hu3 : u 3 < 1 := by simpa only [u, Valuation.comap_apply, map_ofNat] using hw3
  have hz : z ≠ 0 := fun he => hx (congrArg (fun a : N => algebraMap M L (algebraMap N M a)) he)
  obtain ⟨j, hj⟩ := exists_zpow_of_ramification_one u hu3 (inertiaFixed_ramificationIdx w hw3) hz
  have he : algebraMap M L (algebraMap N M z) = x := rfl
  exact ⟨j, by simpa only [u, w, Valuation.comap_apply, map_ofNat, he] using hj⟩

end FNS29.Place
end

/- Root -/
section
open Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux (intCast_valuation_le_one)

namespace FNS29

theorem exists_shift {K Γ₀ : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (h3 : v 3 < 1)
    (a b c : ℤ) (p : ℕ) (hc : ¬ (3 : ℤ) ∣ c) (he : a ^ 2 + b ^ 3 = c ^ p) :
    ∃ r : K, r ^ 3 + 3 * (b : K) * r = 2 * (a : K) ∧ v r ≤ 1 ∧
      v (r ^ 2 + (b : K)) = 1 := by
  let f : v.integer[X] := X ^ 3 + (C (3 * (b : v.integer)) * X - C (2 * (a : v.integer)))
  have hm : f.Monic := monic_X_pow_add (by compute_degree!)
  have hd : (f.map (algebraMap v.integer K)).degree ≠ 0 := by
    rw [hm.degree_map, show f.degree = ↑(3 : ℕ) by unfold f; compute_degree!]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hd
  have hvr : v r ≤ 1 := by
    apply (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp
    exact ⟨f, hm, by rw [← eval_map]; exact hr⟩
  have heq : r ^ 3 + 3 * (b : K) * r = 2 * (a : K) := by
    apply sub_eq_zero.mp
    simpa [IsRoot, f, map_ofNat, ← add_sub_assoc] using hr
  refine ⟨r, heq, hvr, ?_⟩
  have hfac : (r ^ 2 + (b : K)) ^ 2 * (r ^ 2 + 4 * (b : K)) = 4 * (c : K) ^ p := by
    calc
      _ = (r ^ 3 + 3 * (b : K) * r) ^ 2 + 4 * (b : K) ^ 3 := by ring
      _ = 4 * ((a : K) ^ 2 + (b : K) ^ 3) := by rw [heq]; ring
      _ = _ := by rw [show (a : K) ^ 2 + (b : K) ^ 3 = (c : K) ^ p by exact_mod_cast he]
  have unit (n : ℤ) (hn : ¬ (3 : ℤ) ∣ n) : v (n : K) = 1 :=
    le_antisymm (intCast_valuation_le_one v n)
      (not_lt.mp (mt (Place.intCast_valuation_lt_one_iff v h3 n).mp hn))
  have h4 : v 4 = 1 := by simpa using unit 4 (by decide)
  have hr2 : v (r ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hvr
  have hu := v.map_add_le hr2 (intCast_valuation_le_one v b)
  have hw : v (r ^ 2 + 4 * (b : K)) ≤ 1 := by
    apply v.map_add_le hr2
    rw [map_mul, h4, one_mul]
    exact intCast_valuation_le_one v b
  refine le_antisymm hu ?_
  calc
    1 = v ((r ^ 2 + (b : K)) ^ 2 * (r ^ 2 + 4 * (b : K))) := by
      rw [hfac, map_mul, map_pow, h4, unit c hc, one_pow, mul_one]
    _ ≤ v (r ^ 2 + (b : K)) := by
      rw [map_mul, map_pow, sq]
      calc
        _ ≤ v (r ^ 2 + (b : K)) * 1 * 1 := by gcongr
        _ = _ := by rw [mul_one, mul_one]

end FNS29
end

/- AtThree -/
section
namespace FNS29
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem exists_place_at_three :
    ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.valuation 3 < 1 := by
  let i := Int.castRingHom (AlgebraicClosure ℚ)
  let A := i.range
  let x : A := ⟨i 3, ⟨3, rfl⟩⟩
  have hx : ¬IsUnit x := by
    intro hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨m, hm⟩ : ∃ m, i m = (z : AlgebraicClosure ℚ) := z.property
    have hz' := congrArg (fun w : A => (w : AlgebraicClosure ℚ)) hz
    change i 3 * (z : AlgebraicClosure ℚ) = 1 at hz'
    have he : i (3 * m) = i 1 := by
      rwa [map_mul, hm, map_one]
    have he' : 3 * m = 1 := Int.cast_injective (α := AlgebraicClosure ℚ) he
    omega
  obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {x})
    (fun h => hx (Ideal.span_singleton_eq_top.mp h))
  exact ⟨V, V.mem_nonunits_iff.mp (hV ⟨x, Ideal.subset_span rfl, by simp [x, i]⟩)⟩

theorem commuteY {E : WeierstrassCurve ℚ} {x y : (AlgebraicClosure ℚ)}
    {h : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y}
    (hs : ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∃ m : ℤ,
      Point.map (W' := E.toAffine) g.toAlgHom (Point.some x y h) = m • Point.some x y h)
    (g f : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) : g (f y) = f (g y) := by
  let A (t : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) := Point.map (W' := E.toAffine) t.toAlgHom
  let P := Point.some x y h
  obtain ⟨m, hm⟩ := hs g
  obtain ⟨n, hn⟩ := hs f
  change A g P = m • P at hm
  change A f P = n • P at hn
  have he : A g (A f P) = A f (A g P) := by
    rw [hn, hm, map_zsmul, map_zsmul, hm, hn, smul_comm]
  simp only [A, P, Point.map_some] at he
  exact (Point.some.inj he).2

theorem no_line_at_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {a b c : ℤ}
    (hc : ¬ (3 : ℤ) ∣ c) (he : a^2 + b^3 = c^p)
    (P : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Point) (ht : p • P = 0) (hne : P ≠ 0) :
    ¬ ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∃ m : ℤ,
      Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P := by
  intro hs
  cases P with
  | zero => exact hne rfl
  | some x y h =>
    obtain ⟨V, h3⟩ := exists_place_at_three
    let v := V.valuation
    obtain ⟨r, hr, hvr, hunit⟩ := exists_shift v h3 a b c p hc he
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (3 : (AlgebraicClosure ℚ)) (by decide : 0 < (4 : ℕ))
    have hy := model_ordinate v h3 hp hp5 hr hvr hunit hu h ht
    obtain ⟨g, f, hgf⟩ := exists_noncommuting_of_quartic v h3 u y hu hy
      (fun hx hfix => Place.exists_zpow_of_inertia_fixed v h3 hx hfix)
      (Place.exists_frobenius_on_finset_at_three v h3)
    exact hgf (commuteY (h := h) hs g f)

theorem irreducible_of_three_not_dvd :
by
  classical
  exact
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a b c : ℤ,
    ¬ (3 : ℤ) ∣ c → a^2 + b^3 = c^p →
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    let E (d : ℤ) : WeierstrassCurve ℚ :=
      ⟨0,0,0,3*((d:ℚ)^2*(b:ℚ)),-2*((d:ℚ)^3*(a:ℚ))⟩
    (∀ P : T (E 1), P ≠ 0 → ¬ ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, act (E 1) g P = m • P) := by
  classical
  intro p hp hp5 a b c hc he K T act E P hne hs
  have hh := no_line_at_three hp hp5 hc he
  have hE : E 1 = frey a b := by simp [E, frey]
  rw [← hE] at hh
  apply hh P.val (by simpa only [natCast_zsmul] using (show (p:ℤ) • P.val = 0 from P.property))
    (fun e => hne (Subtype.ext e))
  intro g
  obtain ⟨m, hm⟩ := hs g
  exact ⟨m, congrArg Subtype.val hm⟩

end FNS29
end

/- Cyclic -/
section
namespace FNS29

theorem inertia_generator {G M : Type*} [Group G] [AddCommGroup M]
    (A : G → M →+ M) (hone : ∀ x, A 1 x = x)
    (hmul : ∀ g h x, A (g * h) x = A g (A h x)) {p : ℕ} (hp : p.Prime)
    (P : M) (ht : p • P = 0) (hne : P ≠ 0)
    (hst : ∀ g, ∃ m : ℤ, A g P = m • P) :
    ∃ g : G, ∀ h : G, ∃ n : ℕ, A h P = A (g ^ n) P := by
  let : Fact p.Prime := ⟨hp⟩
  have hord : addOrderOf P = p := addOrderOf_eq_prime ht hne
  have hscalar (a b : ℤ) : (a : ZMod p) = (b : ZMod p) ↔ a • P = b • P := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← hord, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,
      eq_comm]
  choose c hc using hst
  let χ : G →* ZMod p :=
    { toFun := fun g => c g
      map_one' := by
        rw [← Int.cast_one (R := ZMod p), hscalar, ← hc, hone, one_smul]
      map_mul' := by
        intro g h
        rw [← Int.cast_mul, hscalar, ← hc, hmul, hc h, map_zsmul, hc g,
          mul_comm (c g), mul_smul] }
  let f := χ.toHomUnits
  obtain ⟨⟨u, g, hg⟩, hu⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  refine ⟨g, fun h => ?_⟩
  obtain ⟨n, hn⟩ := hu ⟨f h, h, rfl⟩
  have hu' : u ^ n = f h := congrArg Subtype.val hn
  have he : f h = f (g ^ n) := by rw [map_pow, hg, hu']
  refine ⟨n, ?_⟩
  rw [hc, hc (g ^ n), ← hscalar]
  exact congrArg Units.val he

end FNS29
end
