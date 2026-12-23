import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

noncomputable section




namespace BsdClosureAttackHw.VC

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

def X (x : F) : F := c.u^2 * x + c.r
def Y (x y : F) : F := c.u^3 * y + c.s*c.u^2*x + c.t


lemma negY_Y (x y : F) : negY (toAffine E) (X c x) (Y c x y) = Y c x (negY (toAffine (c • E)) x y) := by
  simp only [negY, X, Y, toAffine, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring


lemma equation (x y : F) : Equation (toAffine E) (X c x) (Y c x y) ↔ Equation (toAffine (c • E)) x y := by
  rw [equation_iff', equation_iff']
  refine Iff.trans ?_ (mul_eq_zero_iff_left (pow_ne_zero 6 c.u.ne_zero))
  apply iff_of_eq
  congr 1
  simp only [X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma X_bij : Function.Bijective (X c) := by
  unfold X
  exact (Equiv.addRight _).bijective.comp (Equiv.mulLeft₀ _ (pow_ne_zero _ c.u.ne_zero)).bijective

lemma Y_bij (x : F) : Function.Bijective (Y c x) := by
  unfold Y
  exact (Equiv.addRight _).bijective.comp ((Equiv.addRight _).bijective.comp
    (Equiv.mulLeft₀ _ (pow_ne_zero _ c.u.ne_zero)).bijective)



def dy (e : Affine F) (x y : F) : F := y - e.negY x y

def dx (e : Affine F) (x y : F) : F := 3*x^2 + 2*e.a₂*x + e.a₄ - e.a₁*y

lemma dy_Y (x y : F) : dy (toAffine E) (X c x) (Y c x y) = c.u^3 * dy (toAffine (c • E)) x y := by
  rw [dy, dy, negY_Y]
  unfold Y
  ring

lemma dx_Y (x y : F) :
    dx (toAffine E) (X c x) (Y c x y) = c.u^3 * (c.u * dx (toAffine (c • E)) x y + c.s * dy (toAffine (c • E)) x y) := by
  simp only [dx, dy, negY, X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, Units.val_inv_eq_inv_val]
  field_simp
  ring


lemma slope_Y [DecidableEq F] {x y x' y' : F}
    (h : Equation (toAffine (c • E)) x y) (h' : Equation (toAffine (c • E)) x' y') (hne : ¬(x = x' ∧ y = negY (toAffine (c • E)) x' y')) :
    slope (toAffine E) (X c x) (X c x') (Y c x y) (Y c x' y') = c.u * slope (toAffine (c • E)) x x' y y' + c.s := by
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ negY (toAffine (c • E)) x y' := fun e => hne ⟨rfl, e⟩
    obtain rfl := Y_eq_of_Y_ne h h' rfl hy
    rw [slope_of_Y_ne rfl (by rw [negY_Y]; exact (Y_bij c _).1.ne hy), slope_of_Y_ne rfl hy]
    change dx (toAffine E) _ _ / dy (toAffine E) _ _ = _ * (dx (toAffine (c • E)) _ _ / dy (toAffine (c • E)) _ _) + _
    rw [dx_Y, dy_Y]
    have : dy (toAffine (c • E)) x y ≠ 0 := sub_ne_zero.mpr hy
    field_simp
  · rw [slope_of_X_ne ((X_bij c).1.ne hx), slope_of_X_ne hx,
      show X c x - X c x' = c.u^2 * (x-x') by unfold X; ring]
    have := sub_ne_zero.mpr hx
    unfold Y
    field_simp
    ring


lemma addX_X (x x' l : F) :
    addX (toAffine E) (X c x) (X c x') (c.u*l+c.s) = X c (addX (toAffine (c • E)) x x' l) := by
  simp only [addX, X, toAffine, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma addY_Y (x x' y l : F) :
    addY (toAffine E) (X c x) (X c x') (Y c x y) (c.u*l+c.s) =
      Y c (addX (toAffine (c • E)) x x' l) (addY (toAffine (c • E)) x x' y l) := by
  rw [addY, addY, negAddY, negAddY, addX_X, ← negY_Y]
  congr 1
  unfold X Y
  ring

variable [E.IsElliptic]

lemma ns (x y : F) : Nonsingular (toAffine E) (X c x) (Y c x y) ↔ Nonsingular (toAffine (c • E)) x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation]

def point : Point (toAffine (c • E)) → Point (toAffine E)
  | .zero => .zero
  | .some x y h => .some _ _ ((ns E c x y).mpr h)


lemma bij_point : Function.Bijective (point E c) := by
  constructor
  · rintro (_|⟨x,y,h⟩) (_|⟨x',y',h'⟩) he <;> simp only [point, Point.some.injEq] at he
    · rfl
    · cases he
    · cases he
    · obtain rfl := (X_bij c).1 he.1
      obtain rfl := (Y_bij c _).1 he.2
      rfl
  · rintro (_|⟨x,y,h⟩)
    · exact ⟨.zero, rfl⟩
    obtain ⟨x, rfl⟩ := (X_bij c).2 x
    obtain ⟨y, rfl⟩ := (Y_bij c x).2 y
    exact ⟨.some _ _ ((ns E c x y).mp h), rfl⟩

variable [DecidableEq F]

lemma point_add (p q : Point (toAffine (c • E))) : point E c (p + q) = point E c p + point E c q := by
  have hz : point E c 0 = 0 := rfl
  rcases p with _|⟨x,y,h⟩
  · rw [← Point.zero_def, hz, zero_add, zero_add]
  rcases q with _|⟨x',y',h'⟩
  · rw [← Point.zero_def, hz, add_zero, add_zero]
  by_cases he : x = x' ∧ y = negY (toAffine (c • E)) x' y'
  · obtain ⟨rfl, he⟩ := he
    rw [Point.add_of_Y_eq rfl he, hz, point, point,
      Point.add_of_Y_eq rfl (by rw [negY_Y, he])]
  rw [Point.add_some he, point, point, point, Point.add_some, Point.some.injEq,
    slope_Y E c h.1 h'.1 he, addX_X, addY_Y]
  · exact ⟨rfl, rfl⟩

  · rw [negY_Y]
    rintro ⟨hx,hy⟩
    obtain rfl := (X_bij c).1 hx
    exact he ⟨rfl, (Y_bij c _).1 hy⟩

/-- Points after variable change are (additively) equivalent
to the original points. -/
def equiv : Point (toAffine (c • E)) ≃+ Point (toAffine E) where
  toEquiv := Equiv.ofBijective _ (bij_point E c)
  map_add' := point_add E c

end BsdClosureAttackHw.VC




namespace BsdClosureAttackHw.VC

open WeierstrassCurve
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma good_of_iso (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K)
    [E.IsMinimal R] (c : VariableChange K) (h : c • E = W.map (algebraMap R K)) :
    HasGoodReduction R E := by
  have hint : WeierstrassCurve.IsIntegral R (c • E) := ⟨W, h⟩
  have eq : (valuation_Δ_aux R (c • E)).val = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, h, map_Δ, valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr W.isUnit_Δ
  constructor
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  apply le_antisymm (valuation_Δ_aux R E).property
  have le := IsMinimal.val_Δ_maximal.2 hint
  simp only [one_smul] at le
  change (valuation_Δ_aux R E).val ≤ _ → (valuation_Δ_aux R (c • E)).val ≤ _ at le
  rw [eq] at le
  exact le (valuation_Δ_aux R E).property



lemma iso_lift (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (V W : WeierstrassCurve R) [V.IsElliptic] [W.IsElliptic] (c : VariableChange K)
    (h : c • V.map (algebraMap R K) = W.map (algebraMap R K)) : ∃ C : VariableChange R, C • V = W := by
  have hval (v : IsDedekindDomain.HeightOneSpectrum R) : valuation K v c.u = 1 := by
    have hunit (U : WeierstrassCurve R) [U.IsElliptic] :
        valuation K v (U.map (algebraMap R K)).Δ = 1 := by
      rw [map_Δ, valuation_eq_one_iff_notMem]
      exact fun he => v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem he U.isUnit_Δ)
    have hw := hunit W
    rw [← h, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, hunit, mul_one,
      map_pow, map_inv₀, pow_eq_one_iff_of_nonneg zero_le (by decide), inv_eq_one] at hw
    exact hw
  obtain ⟨u₀, hu₀⟩ := mem_integers_of_valuation_le_one K _ (fun v => (hval v).le)
  have hu : IsUnit u₀ := IsLocalRing.notMem_maximalIdeal.mp
    ((valuation_eq_one_iff_notMem (maximalIdeal R)).mp (hu₀.symm ▸ hval _))
  let u := hu.unit
  have eu : (algebraMap R K) u = c.u := hu₀

  have dv {x : R} (hx : IsUnit x) (y : R) {z : K} (e : (algebraMap R K) x * z = (algebraMap R K) y) :
      ∃ t : R, (algebraMap R K) t = z := by
    refine ⟨↑hx.unit⁻¹ * y, ?_⟩
    rw [map_mul, ← e, ← mul_assoc, ← map_mul, hx.val_inv_mul, map_one, one_mul]
  obtain ⟨s, es⟩ := dv h₂ (u * W.a₁ - V.a₁) (z := c.s) (by
    simp only [map_ofNat, map_sub, map_mul, eu]
    rw [← map_a₁, ← h, variableChange_a₁, Units.val_inv_eq_inv_val, map_a₁]
    field_simp
    ring)
  obtain ⟨r, er⟩ := dv h₃ (u^2 * W.a₂ - V.a₂ + s * V.a₁ + s^2) (z := c.r) (by
    simp only [map_ofNat, map_sub, map_add, map_mul, map_pow, eu, es]
    rw [← map_a₂, ← h, variableChange_a₂, Units.val_inv_eq_inv_val, map_a₂, map_a₁]
    field_simp
    ring)
  obtain ⟨t, et⟩ := dv h₂ (u^3 * W.a₃ - V.a₃ - r * V.a₁) (z := c.t) (by
    simp only [map_ofNat, map_sub, map_mul, map_pow, eu, er]
    rw [← map_a₃, ← h, variableChange_a₃, Units.val_inv_eq_inv_val, map_a₃, map_a₁]
    field_simp
    ring)
  let C : VariableChange R := ⟨u,r,s,t⟩
  have e : C.map (algebraMap R K) = c := by ext <;> assumption

  refine ⟨C, map_injective (IsFractionRing.injective R K) ?_⟩
  simp only [← map_variableChange, e, h]

theorem reduction_card (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K) (c : VariableChange K)
    (h : c • E = W.map (algebraMap R K)) :
    HasGoodReduction R (E.minimal R) ∧
      Nat.card ((E.minimal R).reduction R).toAffine.Point =
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point := by
  let M := E.minimal R
  let c' := c * (E.exists_isMinimal R).choose⁻¹
  have h' : c' • M = W.map (algebraMap R K) := by
    unfold c' M minimal
    rw [mul_smul, inv_smul_smul, h]
  have hg := good_of_iso W _ c' h'
  let V := M.integralModel R
  have eV : V.map (algebraMap R K) = M := M.baseChange_integralModel_eq R
  have : V.IsElliptic := by
    rw [isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal]
    exact (valuation_eq_one_iff_notMem (K := K) (maximalIdeal R)).mp (by
      rw [← map_Δ, eV]; exact hg.goodReduction)
  obtain ⟨C,e⟩ := iso_lift h₂ h₃ V W c' (by rwa [eV])
  refine ⟨hg, ?_⟩
  rw [← e, ← map_variableChange]
  exact (Nat.card_congr (Equiv.ofBijective _ (bij_point (V.map _) _))).symm


open WeierstrassCurve.Affine

theorem point_card_congr {L : Type*} [Field L] (e : K ≃+* L) (W : WeierstrassCurve K) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  rw [Nat.card_congr (nonsingularPointEquiv _), Nat.card_congr (nonsingularPointEquiv _)]
  exact Nat.card_congr (Equiv.optionCongr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv
    (fun _ => (map_nonsingular _ (f := e.toRingHom) e.injective _ _).symm)))

theorem point_card_bound [Finite K] (W : WeierstrassCurve K) :
    0 < Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card K + 1 := by
  classical
  let pts := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change 0 < Nat.card (Option pts) ∧ Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.toAffine.Equation x)
  let f : pts → Bool × K := fun ⟨(x,y),_⟩ => (decide (y = y₀ x), x)
  have hy (x y : K) (h : W.toAffine.Equation x y) (hne : y ≠ y₀ x) :
      y = W.toAffine.negY x (y₀ x) := by
    by_contra! h'
    exact hne (Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y,h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he,rfl⟩ := he
    have : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst y'
    rfl
  let := Fintype.ofFinite K
  refine ⟨Nat.card_pos, ?_⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

end BsdClosureAttackHw.VC

namespace BsdClosureAttackHw

open WeierstrassCurve Filter Polynomial



lemma res_card (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

private lemma clear_denom (x y : ℚ) :
    ∃ (u : ℚˣ) (a b : ℤ), u^4 * x = a ∧ u^6 * y = b := by
  refine ⟨Units.mk0 (x.den * (y.den : ℚ)) (by positivity),
    x.den^3 * y.den^4 * x.num, x.den^6 * y.den^5 * y.num, ?_, ?_⟩
  all_goals
    rw [Units.val_mk0]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring


theorem exists_short (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : WeierstrassCurve ℤ), Conjectures.Bsd.SeedEc.Admissible W ∧
      ∃ c : VariableChange ℚ, c • E = W.map (Int.castRingHom ℚ) := by
  let : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3:ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c, hc⟩ := E.exists_variableChange_isShortNF
  obtain ⟨u, a, b, ha, hb⟩ := clear_denom (c • E).a₄ (c • E).a₆
  let s : VariableChange ℚ := ⟨u⁻¹,0,0,0⟩
  let W := Conjectures.Bsd.SeedEc.shortCurve a b
  have e : (s * c) • E = W.map (Int.castRingHom ℚ) := by
    rw [mul_smul]
    generalize h : c • E = F at *
    ext <;> simp [variableChange_def, W, Conjectures.Bsd.SeedEc.shortCurve, s,
      a₂_of_isShortNF, ha, hb]
  refine ⟨W, ⟨rfl, rfl, rfl, fun h => ?_⟩, _, e⟩
  exact ((s*c) • E).isUnit_Δ.ne_zero (by rw [e, map_Δ, h, map_zero])


lemma eventually_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage Subtype.val_injective.injOn |>.subset
    (fun p hp => show p.val ≤ n from not_lt.mp hp)

private lemma eventually_unit (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsUnit (n : PadicInt p.val) := by
  filter_upwards [eventually_large n.natAbs] with p hp
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  intro he
  have h := congrArg PadicInt.residueField he
  rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr h))


open Polynomial in
theorem eventually_lp {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ} (hW : W.Δ ≠ 0)
    (c : VariableChange ℚ) (e : c • E = W.map (Int.castRingHom ℚ)) :
    ∀ᶠ p in cofinite, lp E p =
      1 - C (Conjectures.Bsd.SeedEc.curveTrace W p) * X + C (p.val : ℤ) * X^2 := by
  filter_upwards [eventually_unit _ hW, eventually_unit 2 (by decide), eventually_unit 3 (by decide)]
    with p h h₂ h₃
  norm_num at h₂ h₃
  let V := W.map (Int.castRingHom (PadicInt p.val))
  have : V.IsElliptic := by simpa [V, isElliptic_iff] using h
  obtain ⟨hg,he⟩ := VC.reduction_card h₂ h₃ V (E.baseChange (Padic p.val))
    (c.map (algebraMap _ _)) (by
      rw [baseChange, map_variableChange, e, WeierstrassCurve.map_map]
      unfold V
      rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)])
  rw [lp, WeierstrassCurve.localPolynomial, ite_eq_left hg, he, res_card,
    VC.point_card_congr PadicInt.residueField]
  unfold V Conjectures.Bsd.SeedEc.curveTrace
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]



end BsdClosureAttackHw

open BsdClosureAttackHw in
theorem Conjectures.Bsd.ClosureHwExistsEnvGeneral : (∀ (hec : Conjectures.Bsd.SeedEc.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℕ), (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point → ∃ e : Conjectures.Bsd.SeedEc.Env, (r = 0 ∨ (r = e.r ∧ e.Untwisted)) ∧ ∀ᶠ p : Nat.Primes in Filter.cofinite, Conjectures.Bsd.SeedTests.HW.Nice E p (e.angle p) ∧ ∃ a : ℤ, 2 * Real.sqrt p.val * Real.cos (e.angle p) = a) := by
  intro hec E _ r hr
  obtain ⟨W,hW,c,hc⟩ := exists_short E
  have hle : (r : Cardinal) ≤ Module.rank ℤ (W.map (Int.castRingHom ℚ)).toAffine.Point := by
    rwa [← hc, (VC.equiv E c).toIntLinearEquiv.rank_eq]
  obtain ⟨P,hP⟩ := Module.le_rank_iff.mp hle
  obtain ⟨e,he⟩ := hec W hW r P hP
  refine ⟨e,he.rank_or,?_⟩
  have hcof : ∀ᶠ p in Filter.cofinite, p ∉ e.bad :=
    e.bad.finite_toSet.subset (fun _ h => not_not.mp h)
  filter_upwards [eventually_lp hW.2.2.2 c hc, hcof] with p hp hp'
  refine ⟨fun s => ?_, _, he.cos p hp'⟩
  rw [he.cos p hp', Conjectures.Bsd.SeedTests.HW.den]
  change Polynomial.eval₂ _ _ (lp E p) = _
  rw [hp]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  simp [Polynomial.eval₂_mul]

