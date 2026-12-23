import Mathlib

open Polynomial

namespace HilbertStep

private theorem rootFree {q : ℚ[X]} (h : Irreducible q) (d : 2 ≤ q.natDegree)
    (t : ℚ) : q.eval t ≠ 0 :=
  h.not_isRoot_of_natDegree_ne_one (by omega) (x := t)

private theorem scaled {R : Type} [CommRing R] [IsDomain R] (p : R[X]) (hp : p ≠ 0) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = p.natDegree ∧
      p.scaleRoots p.leadingCoeff = C p.leadingCoeff * g := by
  have ha := leadingCoeff_ne_zero.mpr hp
  have hd : C p.leadingCoeff ∣ p.scaleRoots p.leadingCoeff := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | h | h
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · subst i
      exact dvd_mul_of_dvd_left (dvd_refl _) _
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact dvd_zero _
  obtain ⟨g, hg⟩ := hd
  refine ⟨g, ?_, ?_, hg⟩
  · have e := congrArg leadingCoeff hg
    rw [leadingCoeff_scaleRoots, leadingCoeff_mul, leadingCoeff_C] at e
    exact mul_left_cancel₀ ha (e.symm.trans (mul_one _).symm)
  · simpa only [natDegree_scaleRoots, natDegree_C_mul ha] using
      (congrArg natDegree hg).symm

private theorem scaleForward {K : Type} [Field K] {p : K[X]} (h : Irreducible p)
    {a : K} (ha : a ≠ 0) : Irreducible (p.scaleRoots a) := by
  have back (u : K[X]) : (u.scaleRoots a).scaleRoots a⁻¹ = u := by
    rw [← scaleRoots_mul, mul_inv_cancel₀ ha, scaleRoots_one]
  have unitScale (u : K[X]) (r : K) (hu : IsUnit u) : IsUnit (u.scaleRoots r) := by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    exact IsUnit.of_mul_eq_one (v.scaleRoots r) (by
      rw [← mul_scaleRoots_of_noZeroDivisors, hv, one_scaleRoots])
  refine ⟨fun hu => h.not_isUnit (by simpa only [back] using unitScale (p.scaleRoots a) a⁻¹ hu), ?_⟩
  intro u v huv
  have e := congrArg (fun z : K[X] => z.scaleRoots a⁻¹) huv
  simp only [back, mul_scaleRoots_of_noZeroDivisors] at e
  have restore (w : K[X]) (hw : IsUnit (w.scaleRoots a⁻¹)) : IsUnit w := by
    simpa only [← scaleRoots_mul, inv_mul_cancel₀ ha, scaleRoots_one] using unitScale _ a hw
  exact (h.2 e).imp (restore u) (restore v)

private theorem transfer {R K : Type} [CommRing R] [Field K] {p g : R[X]}
    (e : p.scaleRoots p.leadingCoeff = C p.leadingCoeff * g)
    (f : R →+* K) (ha : f p.leadingCoeff ≠ 0) :
    Irreducible (p.map f) ↔ Irreducible (g.map f) := by
  have eq := congrArg (Polynomial.map f) e
  rw [map_scaleRoots _ _ _ ha, Polynomial.map_mul, map_C] at eq
  rw [← irreducible_isUnit_mul (y := g.map f) ((isUnit_iff_ne_zero.mpr ha).map (C : K →+* K[X])), ← eq]
  refine ⟨fun h => scaleForward h ha, fun h => ?_⟩
  simpa only [← scaleRoots_mul, mul_inv_cancel₀ ha, scaleRoots_one] using
    scaleForward h (inv_ne_zero ha)

private structure Test (R : Type) [CommRing R] [IsDomain R] where
  b : R
  nz : b ≠ 0
  g : R[X]
  mon : g.Monic
  free : ∀ z : FractionRing R, aeval z g ≠ 0

private def Pass {R : Type} [CommRing R] [IsDomain R] (t : Test R) (f : R →+* ℚ) :=
  f t.b ≠ 0 ∧ ∀ z : ℚ, (t.g.map f).eval z ≠ 0

private theorem component (R S : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (none : ¬ Nonempty (S →ₐ[R] R)) :
    ∃ t : Test R, ∀ [Algebra R ℚ], Pass t (algebraMap R ℚ) → ¬ Nonempty (S →ₐ[R] ℚ) := by
  by_cases hin : Function.Injective (algebraMap R S)
  · have ns : ¬ Function.Surjective (algebraMap R S) := by
      intro sur
      let e := AlgEquiv.ofBijective (Algebra.ofId R S) ⟨hin, sur⟩
      exact none ⟨e.symm.toAlgHom⟩
    unfold Function.Surjective at ns
    push Not at ns
    obtain ⟨s, hs⟩ := ns
    have hi : IsIntegral R s := Algebra.IsIntegral.isIntegral s
    have hd : (minpoly R s).natDegree ≠ 1 := by
      intro h
      obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one R s
        ((Polynomial.degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mpr h)
      exact hs r hr
    have free : ∀ z : FractionRing R, aeval z (minpoly R s) ≠ 0 := by
      intro z hz
      obtain ⟨r, rfl⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp
        (inferInstance : IsIntegrallyClosed R) (show IsIntegral R z from
          ⟨_, minpoly.monic hi, hz⟩)
      rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      exact (minpoly.irreducible hi).not_isRoot_of_natDegree_ne_one hd (x := r)
        (IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm))
    refine ⟨⟨1, one_ne_zero, _, minpoly.monic hi, free⟩, ?_⟩
    intro inst good hom
    obtain ⟨f⟩ := hom
    apply good.2 (f s)
    change ((minpoly R s).map (algebraMap R ℚ)).eval (f s) = 0
    rw [eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  · obtain ⟨r, hr, hz⟩ : ∃ r : R, r ≠ 0 ∧ algebraMap R S r = 0 := by
      by_contra! h
      exact hin (fun a b hab => sub_eq_zero.mp (by
        by_contra ne
        exact h _ ne (by rw [map_sub, hab, sub_self])))
    refine ⟨⟨r, hr, 1, monic_one, fun z => by simp⟩, ?_⟩
    intro inst good hom
    obtain ⟨f⟩ := hom
    exact good.1 ((f.commutes r).symm.trans (by rw [hz, map_zero]))

private abbrev A (n : ℕ) := MvPolynomial (Fin n) ℚ

open Filter

private theorem clearSum {α : Type} (u v : α → ℚ)
    (hu : ∃ a : ℕ, 0 < a ∧ ∀ x, IsIntegral ℤ ((a : ℚ) * u x))
    (hv : ∃ a : ℕ, 0 < a ∧ ∀ x, IsIntegral ℤ ((a : ℚ) * v x)) :
    ∃ a : ℕ, 0 < a ∧ ∀ x, IsIntegral ℤ ((a : ℚ) * (u x + v x)) := by
  obtain ⟨a, ha, h⟩ := hu
  obtain ⟨b, hb, g⟩ := hv
  refine ⟨a*b, Nat.mul_pos ha hb, fun x => ?_⟩
  rw [Nat.cast_mul, mul_add, mul_assoc _ _ (v x), mul_comm (a : ℚ) (b : ℚ), mul_assoc]
  exact ((isIntegral_natCast b).mul (h x)).add ((isIntegral_natCast a).mul (g x))

private theorem clearEval (p : ℚ[X]) :
    ∃ a : ℕ, 0 < a ∧ ∀ x : ℕ, IsIntegral ℤ ((a : ℚ) * p.eval (x : ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact clearSum (fun x : ℕ => p.eval (x : ℚ)) (fun x : ℕ => q.eval (x : ℚ)) hp hq
  | monomial n r =>
    refine ⟨r.den, r.den_pos, fun x => ?_⟩
    rw [eval_monomial, ← mul_assoc, Rat.den_mul_eq_num]
    exact (isIntegral_intCast _).mul ((isIntegral_natCast _).pow _)

private theorem clearCoeffs (p : ℚ[X][X]) :
    ∃ a : ℕ, 0 < a ∧ ∀ x : ℕ × ℕ, IsIntegral ℤ ((a : ℚ) * (p.coeff x.1).eval (x.2 : ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [coeff_add, eval_add]
    exact clearSum (fun x : ℕ × ℕ => (p.coeff x.1).eval (x.2 : ℚ))
      (fun x : ℕ × ℕ => (q.coeff x.1).eval (x.2 : ℚ)) hp hq
  | monomial n r =>
    obtain ⟨a, ha, h⟩ := clearEval r
    refine ⟨a, ha, fun x => ?_⟩
    rw [coeff_monomial, Finsupp.single_apply]
    split
    · exact h _
    · simp [isIntegral_zero]

private theorem scaleIntegral (p : ℚ[X][X]) (hm : p.Monic) (hn : p ≠ 1) :
    ∃ a : ℕ, 0 < a ∧ ∀ (x : ℕ) (z : ℚ), (p.map (evalRingHom (x : ℚ))).eval z = 0 →
      IsIntegral ℤ ((a : ℚ) * z) := by
  obtain ⟨a, ha, h⟩ := clearCoeffs p
  refine ⟨a, ha, fun x z hz => ?_⟩
  let q := p.map (evalRingHom (x : ℚ))
  have mq : q.Monic := hm.map _
  have dq : q.natDegree = p.natDegree := hm.natDegree_map _
  apply IsIntegral.of_aeval_monic_of_isIntegral_coeff
    ((monic_scaleRoots_iff (a : ℚ)).mpr mq)
  · rw [natDegree_scaleRoots, dq]
    exact mt hm.natDegree_eq_zero.mp hn
  · change q.eval z = 0 at hz
    rw [scaleRoots_eval_mul, hz, mul_zero]
    exact isIntegral_zero
  · intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with hi | hi | hi
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show q.natDegree - i ≠ 0 by omega)
      rw [hj, pow_succ', ← mul_assoc, mul_comm (q.coeff i)]
      have hi' : IsIntegral ℤ ((a : ℚ) * q.coeff i) := by
        unfold q
        simpa only [coeff_map, coe_evalRingHom] using h (i,x)
      exact hi'.mul ((isIntegral_natCast _).pow _)
    · subst i
      simp [mq.coeff_natDegree, isIntegral_one]
    · simp [coeff_eq_zero_of_natDegree_lt hi, isIntegral_zero]

private theorem subBound (p : ℚ[X][X]) (k : ℕ) :
    ∃ d : ℕ, ∀ q : ℚ[X], q.natDegree ≤ k → (p.eval q).natDegree ≤ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨max a b, fun r hr => by
      rw [eval_add]
      exact (natDegree_add_le _ _).trans (max_le_max (ha r hr) (hb r hr))⟩
  | monomial n r =>
    exact ⟨r.natDegree + n*k, fun q hq => by
      rw [eval_monomial]
      exact natDegree_mul_le_of_le le_rfl (natDegree_pow_le_of_le _ hq)⟩

private noncomputable def node {H : ℕ} (j : Fin H) : ℚ := j.val

private noncomputable def weight {H : ℕ} (s : Finset (Fin H)) (j : Fin H) : ℕ :=
  ∏ i ∈ s, ((Lagrange.basis s node i).eval (node j)).den

private theorem exactFit {H a : ℕ} (ha : 0 < a) (s : Finset (Fin H)) (z : Fin H → ℚ)
    (j : Fin H) (hj : IsIntegral ℤ ((a : ℚ) * z j))
    (hs : ∀ i ∈ s, IsIntegral ℤ ((a : ℚ) * z i))
    (small : |(weight s j : ℚ) * a * (z j - (Lagrange.interpolate s node z).eval (node j))| < 1) :
    z j = (Lagrange.interpolate s node z).eval (node j) := by
  have pos : 0 < weight s j := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hi : IsIntegral ℤ ((weight s j : ℚ) * a *
      (z j - (Lagrange.interpolate s node z).eval (node j))) := by
    rw [mul_sub, mul_assoc]
    apply ((isIntegral_natCast _).mul hj).sub
    rw [Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum]
    apply IsIntegral.sum
    intro i h
    rw [eval_mul, eval_C]
    let r := (Lagrange.basis s node i).eval (node j)
    have dv : r.den ∣ weight s j := Finset.dvd_prod_of_mem _ h
    obtain ⟨b, hb⟩ := dv
    rw [hb, Nat.cast_mul]
    have int : IsIntegral ℤ (((b : ℚ) * (r.num : ℚ)) * ((a : ℚ) * z i)) :=
      ((isIntegral_natCast b).mul (isIntegral_intCast r.num)).mul (hs i h)
    convert int using 1
    rw [← Rat.den_mul_eq_num]
    unfold r
    ring
  obtain ⟨m, em⟩ := (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) hi
  rw [← em] at small
  change |(m : ℚ)| < 1 at small
  have mz : m = 0 := by
    have h : |m| < 1 := by exact_mod_cast small
    rw [abs_lt] at h
    omega
  rw [mz, map_zero] at em
  exact sub_eq_zero.mp ((mul_eq_zero.mp em.symm).resolve_left (by positivity))

private def hit (p : ℚ[X][X]) (x : ℕ) (z : ℚ) :=
  (p.map (evalRingHom (x : ℚ))).eval z = 0

open scoped Topology

private noncomputable def spec (p : ℚ[X][X]) (x : ℝ) : ℝ[X] := p.map (aeval x).toRingHom

private noncomputable def curve (p : ℚ[X][X]) (u : ℝ × ℝ) := (spec p u.1).eval u.2

private theorem specSep (p : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p) :
    ∀ᶠ x : ℝ in atTop, (spec p x).Separable := by
  let K := FractionRing (ℚ[X])
  let f := algebraMap (ℚ[X]) K
  have ir : Irreducible (p.map f) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  let d := resultant p p.derivative p.natDegree p.derivative.natDegree
  have hd : d ≠ 0 := by
    have hu := (isUnit_resultant_iff_isCoprime (hm.map f)).mpr ir.separable
    rw [natDegree_derivative, hm.natDegree_map, derivative_map, resultant_map_map,
      ← natDegree_derivative p] at hu
    exact fun h => hu.ne_zero (by change f d = 0; rw [h, map_zero])
  let r := d.map (algebraMap ℚ ℝ)
  have hr : r ≠ 0 := by
    intro h
    exact hd (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective
      (h.trans (Polynomial.map_zero _).symm))
  filter_upwards [atTop_le_cofinite (r.roots.toFinset.finite_toSet.compl_mem_cofinite)] with x hx
  have hx' : aeval x d ≠ 0 := by
    intro h
    apply hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hr).mpr (by
      change r.eval x = 0
      unfold r
      rw [eval_map]
      exact h))
  unfold spec
  apply (isUnit_resultant_iff_isCoprime (hm.map _)).mp
  rw [natDegree_derivative, hm.natDegree_map, derivative_map, resultant_map_map,
    ← natDegree_derivative p]
  exact isUnit_iff_ne_zero.mpr hx'

private theorem smoothCurve (p : ℚ[X][X]) : ContDiff ℝ ⊤ (curve p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : curve (p+q) = curve p + curve q := by
      ext u
      simp [curve, spec]
    rw [e]
    exact hp.add hq
  | monomial n q =>
    have e : curve (monomial n q) = fun u => aeval u.1 q * u.2 ^ n := by
      ext u
      simp [curve, spec, map_monomial, eval_monomial]
    rw [e]
    apply ContDiff.mul _ (contDiff_snd.pow n)
    clear e
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial m c =>
      simp only [aeval_monomial]
      fun_prop

private theorem chart (p : ℚ[X][X]) (x y : ℝ) (sep : (spec p x).Separable)
    (root : curve p (x,y) = 0) :
    ∃ g : ℝ → ℝ, g x = y ∧ ContDiffAt ℝ ⊤ g x ∧
      (∀ᶠ t in 𝓝 x, curve p (t,g t) = 0) ∧
      ∀ᶠ u in 𝓝 (x,y), curve p u = 0 → g u.1 = u.2 := by
  let L := (fderiv ℝ (curve p) (x,y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have sm : ContDiffAt ℝ ⊤ (curve p) (x,y) := (smoothCurve p).contDiffAt
  have nz : (spec p x).derivative.eval y ≠ 0 :=
    sep.eval₂_derivative_ne_zero (RingHom.id ℝ) root
  have hd : HasFDerivAt (fun t => (x,t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y :=
    (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have eq : L = (1 : ℝ →L[ℝ] ℝ).smulRight ((spec p x).derivative.eval y) :=
    ((sm.differentiableAt (by simp)).hasFDerivAt.comp y hd).unique
      ((spec p x).hasDerivAt y).hasFDerivAt
  have inv : L.IsInvertible := by
    have bij : Function.Bijective L := by
      rw [eq]
      constructor
      · intro u v h
        exact mul_right_cancel₀ nz h
      · intro t
        exact ⟨t / (spec p x).derivative.eval y, div_mul_cancel₀ t nz⟩
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr bij.1)
      (LinearMap.range_eq_top.mpr bij.2), rfl⟩
  have pn : (⊤ : WithTop ENat) ≠ 0 := by simp
  refine ⟨sm.implicitFunction pn inv, sm.implicitFunction_apply_self pn inv,
    sm.contDiffAt_implicitFunction pn inv, ?_, ?_⟩
  · exact (sm.eventually_apply_implicitFunction pn inv).mono fun _ h => h.trans root
  · exact (sm.eventually_apply_eq_iff_implicitFunction pn inv).mono fun _ h e =>
      h.mp (e.trans root.symm)

private noncomputable def fiber (p : ℚ[X][X]) (x : ℝ) : Finset ℝ :=
  (spec p x).roots.toFinset

private theorem inFiber {p : ℚ[X][X]} (hm : p.Monic) {x y : ℝ} :
    y ∈ fiber p x ↔ curve p (x,y) = 0 :=
  Multiset.mem_toFinset.trans (mem_roots (hm.map _).ne_zero)

private theorem boundedNear (p : ℚ[X][X]) (hm : p.Monic) (x : ℝ) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝 x, ∀ y ∈ fiber p t, y ∈ Metric.closedBall (0 : ℝ) B := by
  let b := (Finset.range p.natDegree).sup (fun i => ‖(spec p x).coeff i‖₊)
  have cont (i : ℕ) : Continuous (fun t => ‖(spec p t).coeff i‖₊) := by
    have e : (fun t => (spec p t).coeff i) = fun t : ℝ => aeval t (p.coeff i) := by
      funext t
      simp [spec]
    exact (show Continuous (fun t => (spec p t).coeff i) by
      rw [e]; exact Polynomial.continuous_aeval _).nnNorm
  have hc : ∀ᶠ t in 𝓝 x, ∀ i ∈ Finset.range p.natDegree, ‖(spec p t).coeff i‖₊ < b+1 :=
    (eventually_all_finset _).mpr fun i hi => (cont i).continuousAt.eventually_lt
      continuousAt_const ((Finset.le_sup (f := fun i => ‖(spec p x).coeff i‖₊) hi).trans_lt
        (lt_add_one b))
  refine ⟨((b+1+1 : NNReal) : ℝ), ?_⟩
  filter_upwards [hc] with t ht
  intro y hy
  have mt : (spec p t).Monic := hm.map _
  have h := IsRoot.norm_lt_cauchyBound mt.ne_zero (show (spec p t).IsRoot y from
    (inFiber hm).mp hy)
  have db : (spec p t).natDegree = p.natDegree := hm.natDegree_map _
  rw [cauchyBound, mt.leadingCoeff, nnNorm_one, div_one, db] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact NNReal.coe_le_coe.mpr (h.le.trans (add_le_add (Finset.sup_le fun i hi => (ht i hi).le) le_rfl))

private noncomputable def ranked (p : ℚ[X][X]) (i : Fin p.natDegree) (x : ℝ) :=
  if h : i.val < (fiber p x).card then (fiber p x).orderEmbOfFin rfl ⟨i.val,h⟩ else 0

private theorem rankEq {s : Finset ℝ} {n : ℕ} (e : s.card = n) (j : ℕ)
    (h : j < s.card) (h' : j < n) :
    s.orderEmbOfFin e ⟨j,h'⟩ = s.orderEmbOfFin rfl ⟨j,h⟩ := by
  subst n
  rfl

private theorem rankedSmooth (p : ℚ[X][X]) (hm : p.Monic) (x : ℝ)
    (sep : (spec p x).Separable) (i : Fin p.natDegree) :
    ContDiffAt ℝ ⊤ (ranked p i) x ∧ (∀ᶠ t in 𝓝 x, (fiber p t).card = (fiber p x).card) := by
  classical
  let n := (fiber p x).card
  let r : Fin n ↪o ℝ := (fiber p x).orderEmbOfFin rfl
  have rx (j : Fin n) : curve p (x,r j) = 0 :=
    (inFiber hm).mp (Finset.orderEmbOfFin_mem _ _ _)
  choose g hg using fun j => chart p x (r j) sep (rx j)
  have mono : ∀ᶠ t in 𝓝 x, StrictMono (fun j => g j t) := by
    have aux : ∀ᶠ t in 𝓝 x, ∀ j l : Fin n, j < l → g j t < g l t := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
      by_cases h : j < l
      · exact ((hg j).2.1.continuousAt.eventually_lt (hg l).2.1.continuousAt
          (by rw [(hg j).1, (hg l).1]; exact r.strictMono h)).mono fun _ e _ => e
      exact Eventually.of_forall fun _ e => (h e).elim
    exact aux.mono fun _ h {_ _} hij => h _ _ hij
  obtain ⟨B, hb⟩ := boundedNear p hm x
  have all : ∀ᶠ t in 𝓝 x, ∀ y ∈ Metric.closedBall (0 : ℝ) B,
      curve p (t,y) = 0 → ∃ j, g j t = y := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro y _
    by_cases h : curve p (x,y) = 0
    · have hy : y ∈ Set.range r := by
        rw [show Set.range r = ↑(fiber p x) from Finset.range_orderEmbOfFin _ rfl]
        exact (inFiber hm).mpr h
      obtain ⟨j, rfl⟩ := hy
      exact (hg j).2.2.2.mono fun _ he hz => ⟨j, he hz⟩
    exact ((smoothCurve p).continuous.continuousAt.eventually_ne h).mono
      fun _ hn hz => (hn hz).elim
  have order : ∀ᶠ t in 𝓝 x, ∀ j : Fin n, g j t ∈ fiber p t :=
    eventually_all.mpr fun j => (hg j).2.2.1.mono fun _ h => (inFiber hm).mpr h
  have localEq : ∀ᶠ t in 𝓝 x, (fiber p t).card = n ∧ ranked p i t =
      (if h : i.val < n then g ⟨i.val,h⟩ t else 0) := by
    filter_upwards [hb, all, order, mono] with t ht hall ho hm'
    have e : fiber p t = Finset.univ.image (fun j => g j t) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h => hall y (ht y h) ((inFiber hm).mp h), by
        rintro ⟨j,rfl⟩; exact ho j⟩
    have card : (fiber p t).card = n := by
      rw [e, Finset.card_image_of_injective _ hm'.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨card, ?_⟩
    have eq := Finset.orderEmbOfFin_unique card ho hm'
    unfold ranked
    by_cases h : i.val < n
    · rw [dite_eq_left (show i.val < (fiber p t).card by omega), dite_eq_left h]
      have aux := congrFun eq ⟨i.val,h⟩
      exact (rankEq card i.val (by omega) h).symm.trans aux.symm
    · rw [dite_eq_right (show ¬i.val < (fiber p t).card by omega), dite_eq_right h]
  refine ⟨?_, localEq.mono fun _ h => h.1⟩
  have localEq := localEq.mono fun _ h => h.2
  by_cases h : i.val < n
  · simp only [dite_eq_left h] at localEq
    exact (hg ⟨i.val,h⟩).2.1.congr_of_eventuallyEq localEq
  · simp only [dite_eq_right h] at localEq
    exact contDiffAt_const.congr_of_eventuallyEq localEq

private theorem nearTail {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ x in atTop, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop a] with x hx
  exact (eventually_ge_nhds hx).mono ha

private theorem tailChoice (P : ℝ → Prop)
    (h : ∀ᶠ x in atTop, (∀ᶠ y in 𝓝 x, P y) ∨ (∀ᶠ y in 𝓝 x, ¬ P y)) :
    (∀ᶠ x in atTop, P x) ∨ (∀ᶠ x in atTop, ¬ P x) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  have cover : Set.Ici a ⊆ interior {x | P x} ∪ interior {x | ¬ P x} :=
    fun x hx => (ha x hx).imp mem_interior_iff_mem_nhds.mpr mem_interior_iff_mem_nhds.mpr
  have dis : Disjoint (interior {x | P x}) (interior {x | ¬ P x}) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (interior_subset h₂) (interior_subset h₁)
  exact (isPreconnected_Ici.subset_or_subset isOpen_interior isOpen_interior dis cover).imp
    (fun e => eventually_atTop.mpr ⟨a, fun _ h' => interior_subset (e h')⟩)
    (fun e => eventually_atTop.mpr ⟨a, fun _ h' => interior_subset (e h')⟩)

private noncomputable def evB (f : ℝ → ℝ) (x : ℝ) : ℚ[X][X] →+* ℝ :=
  (evalRingHom (f x)).comp (mapRingHom (aeval x).toRingHom)

private theorem chainB (f : ℝ → ℝ) (q : ℚ[X][X]) :
    ∃ b : ℚ[X][X], ∀ x, DifferentiableAt ℝ f x →
      HasDerivAt (fun y => evB f y q)
        (evB f x b + evB f x q.derivative * deriv f x) x := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨c,hc⟩ := hq
    refine ⟨b+c, fun x hx => ?_⟩
    simp only [map_add]
    convert (hb x hx).fun_add (hc x hx) using 1
    ring
  | monomial n a =>
    refine ⟨monomial n a.derivative, fun x hx => ?_⟩
    have e (r : ℚ[X]) (m : ℕ) (t : ℝ) :
        evB f t (monomial m r) = aeval t r * f t ^ m := by
      simp [evB, map_monomial, eval_monomial]
    simp only [derivative_monomial, e, map_mul, map_natCast]
    convert (a.hasDerivAt_aeval x).fun_mul (hx.hasDerivAt.fun_pow n) using 1
    ring

private def RatioB (f g : ℝ → ℝ) :=
  ∃ u v : ℚ[X][X], ∀ᶠ x in atTop, evB f x v ≠ 0 ∧ g x = evB f x u / evB f x v

private theorem implicitRatio {f : ℝ → ℝ} {p : ℚ[X][X]}
    (h : ∀ᶠ x in atTop, evB f x p = 0)
    (hs : ∀ᶠ x in atTop, (spec p x).Separable)
    (hd : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) : RatioB f (deriv f) := by
  obtain ⟨b,hb⟩ := chainB f p
  refine ⟨-b, p.derivative, ?_⟩
  filter_upwards [nearTail h, hs, hd] with x hx sep dx
  have nz : evB f x p.derivative ≠ 0 := by
    change ((p.derivative.map (aeval x).toRingHom).eval (f x)) ≠ 0
    rw [← derivative_map]
    exact sep.eval₂_derivative_ne_zero (RingHom.id ℝ) hx.self_of_nhds
  have eq := (hb x dx).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx)
  refine ⟨nz, (eq_div_iff nz).mpr ?_⟩
  rw [map_neg, mul_comm]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact eq)

private theorem nextRatio {f g : ℝ → ℝ} (hd : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (hf : RatioB f (deriv f)) (hg : RatioB f g) :
    RatioB f (deriv g) ∧ ∀ᶠ x in atTop, DifferentiableAt ℝ g x := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨u,v,huv⟩ := hg
  obtain ⟨c,hc⟩ := chainB f u
  obtain ⟨d,hd'⟩ := chainB f v
  let w := (c*b + u.derivative*a)*v - u*(d*b + v.derivative*a)
  have step : ∀ᶠ x in atTop, evB f x (b*v^2) ≠ 0 ∧
      HasDerivAt g (evB f x w / evB f x (b*v^2)) x := by
    filter_upwards [hd, hab, nearTail huv] with x dx hx hy
    have nv := hy.self_of_nhds.1
    have nz := hx.1
    refine ⟨by rw [map_mul, map_pow]; exact mul_ne_zero nz (pow_ne_zero _ nv), ?_⟩
    have e := ((hc x dx).fun_div (hd' x dx) nv).congr_of_eventuallyEq
      (show g =ᶠ[𝓝 x] (fun t => evB f t u / evB f t v) from hy.mono fun _ h => h.2)
    convert e using 1
    simp only [w, map_mul, map_sub, map_add, map_pow, hx.2]
    field_simp
  exact ⟨⟨w, b*v^2, step.mono fun _ h => ⟨h.1,h.2.deriv⟩⟩,
    step.mono fun _ h => h.2.differentiableAt⟩

private theorem polyDichotomy (p q : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p)
    (f : ℝ → ℝ) (h : ∀ᶠ x in atTop, evB f x p = 0) :
    (∀ᶠ x in atTop, evB f x q = 0) ∨ (∀ᶠ x in atTop, evB f x q ≠ 0) := by
  let K := FractionRing (ℚ[X])
  let j := algebraMap (ℚ[X]) K
  have ir : Irreducible (p.map j) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  rcases ir.isCoprime_or_dvd (q.map j) with cop | dvd
  · right
    let d := resultant p q p.natDegree q.natDegree
    have inj : Function.Injective j := IsFractionRing.injective _ _
    have nd : d ≠ 0 := by
      have ne := resultant_ne_zero _ _ cop
      rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,
        resultant_map_map] at ne
      exact fun e => ne (by change j d = 0; rw [e, map_zero])
    have ne : d.map (algebraMap ℚ ℝ) ≠ 0 := fun e => nd
      (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective (e.trans (Polynomial.map_zero _).symm))
    obtain ⟨a,b,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant p q le_rfl le_rfl
      (Or.inl (mt hm.natDegree_eq_zero.mp hi.ne_one))
    filter_upwards [h, Polynomial.eventually_atTop_not_isRoot ne] with x hx hn
    intro hq
    have e := congrArg (evB f x) eq
    rw [map_add, map_mul, map_mul, hx, hq, zero_mul, zero_mul, add_zero] at e
    apply hn
    change (d.map (algebraMap ℚ ℝ)).eval x = 0
    rw [eval_map]
    change 0 = evB f x (C d) at e
    change aeval x d = 0
    simpa [evB] using e.symm
  · left
    obtain ⟨r, rfl⟩ := (Polynomial.map_dvd_map j (IsFractionRing.injective _ _) hm).mp dvd
    filter_upwards [h] with x hx
    rw [map_mul, hx, zero_mul]

private theorem majorant (p : ℚ[X][X]) (hm : p.Monic) :
    ∃ B : ℝ[X], ∀ i x, |ranked p i x| ≤ B.eval x := by
  let c (j : ℕ) := (p.coeff j).map (algebraMap ℚ ℝ)
  let S := Finset.range p.natDegree
  let B : ℝ[X] := (∑ j ∈ S, (c j)^2) + C 2
  refine ⟨B, fun i x => ?_⟩
  let s := ∑ j ∈ S, ((c j).eval x)^2
  have sp : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eb : B.eval x = s + 2 := by simp [B, s, eval_finsetSum]
  rw [eb]
  unfold ranked
  split
  · rename_i h
    let y := (fiber p x).orderEmbOfFin rfl ⟨i.val,h⟩
    have root : (spec p x).IsRoot y := (inFiber hm).mp (Finset.orderEmbOfFin_mem _ _ _)
    have mt : (spec p x).Monic := hm.map _
    have bound := root.norm_lt_cauchyBound mt.ne_zero
    have db : (spec p x).natDegree = p.natDegree := hm.natDegree_map _
    rw [cauchyBound, mt.leadingCoeff, nnNorm_one, div_one, db] at bound
    let b : NNReal := ⟨s+1, by linarith⟩
    have su : S.sup (fun j => ‖(spec p x).coeff j‖₊) ≤ b := by
      apply Finset.sup_le
      intro j hj
      have le : ((c j).eval x)^2 ≤ s :=
        Finset.single_le_sum (f := fun j => ((c j).eval x)^2) (fun _ _ => sq_nonneg _) hj
      have e : (spec p x).coeff j = (c j).eval x := by
        unfold spec c
        rw [coeff_map, eval_map]
        rfl
      rw [e]
      apply NNReal.coe_le_coe.mp
      change ‖(c j).eval x‖ ≤ s + 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg ((c j).eval x - 1), sq_nonneg ((c j).eval x + 1)]
    have le := NNReal.coe_le_coe.mpr (bound.le.trans (add_le_add su le_rfl))
    change ‖y‖ ≤ s + 1 + 1 at le
    rw [Real.norm_eq_abs] at le
    change |y| ≤ s+2
    linarith
  · rw [abs_zero]
    linarith

private theorem smallSomewhere (f : ℝ → ℝ) (B : ℝ[X]) (k : ℕ)
    (hb : ∀ x, |f x| ≤ B.eval x) (dk : B.natDegree ≤ k)
    (sm : ∀ᶠ x in atTop, ContDiffAt ℝ ⊤ f x) (ε : ℝ) (he : 0 < ε) (M : ℝ) :
    ∃ y ≥ M, |iteratedDeriv (k+1) f y| < ε := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (sm.and (eventually_ge_atTop M))
  have sa := (ha a le_rfl).1
  let T : ℝ[X] := ∑ j ∈ Finset.range (k+1),
    monomial j ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f a)
  let P := T.comp (X - C a)
  let Q := (X - C a) ^ (k+1)
  have dt : T.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have dp : P.natDegree ≤ k := by
    unfold P
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
    exact dt
  have big (r : ℝ[X]) (dr : r.natDegree ≤ k) : r.degree < Q.degree := by
    apply lt_of_le_of_lt (degree_le_of_natDegree_le dr)
    have e : Q.degree = ↑(k+1 : ℕ) := by
      unfold Q
      rw [degree_eq_natDegree ((monic_X_sub_C a).pow (k+1)).ne_zero,
        Monic.natDegree_pow (monic_X_sub_C a), natDegree_X_sub_C, mul_one]
    rw [e]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  let F : ℝ := (k+1).factorial
  have fp : 0 < F := by unfold F; positivity
  have cp : 0 < ε / (3*F) := by positivity
  obtain ⟨x, hx, hB, hP⟩ := ((eventually_gt_atTop a).and
    (((B.isLittleO_atTop_of_degree_lt Q (big B dk)).def cp).and
      ((P.isLittleO_atTop_of_degree_lt Q (big P dp)).def cp))).exists
  have hf : ContDiffOn ℝ (k+1 : ℕ) f (Set.Icc a x) :=
    fun y hy => ((ha y hy.1).1.of_le (by simp)).contDiffWithinAt
  have hfd := hf.differentiableOn_iteratedDerivWithin (m := k)
    (by exact_mod_cast Nat.lt_succ_self k) (uniqueDiffOn_Icc hx)
  have t := taylor_mean_remainder_lagrange (f := f) (n := k) hx.ne
  rw [Set.uIcc_of_le hx.le, Set.uIoo_of_le hx.le] at t
  obtain ⟨y, hy, eq⟩ := t (hf.of_le (by exact_mod_cast Nat.le_succ k)) (hfd.mono Set.Ioo_subset_Icc_self)
  have et : taylorWithinEval f k (Set.Icc a x) a x = P.eval x := by
    unfold P T
    rw [taylor_within_apply, eval_comp, eval_sub, eval_X, eval_C, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc hx) (sa.of_le (by simp)) (Set.left_mem_Icc.mpr hx.le)]
    ring
  rw [et, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
    ((ha y hy.1.le).1.of_le (by simp)) (Set.Ioo_subset_Icc_self hy)] at eq
  refine ⟨y, (ha y hy.1.le).2, ?_⟩
  have pos : 0 < (x-a)^(k+1) := pow_pos (sub_pos.mpr hx) _
  have eqQ : ‖Q.eval x‖ = (x-a)^(k+1) := by
    rw [Real.norm_eq_abs, show Q = (X-C a)^(k+1) from rfl, eval_pow, eval_sub,
      eval_X, eval_C, abs_of_pos pos]
  rw [eqQ, Real.norm_eq_abs] at hB hP
  have bd := (abs_sub (f x) (P.eval x)).trans (add_le_add
    ((hb x).trans ((le_abs_self _).trans hB)) hP)
  rw [eq, abs_div, abs_mul, abs_of_pos pos, abs_of_pos fp] at bd
  have le := (div_le_iff₀ fp).mp bd
  apply (mul_lt_mul_iff_left₀ pos).mp
  refine le.trans_lt ?_
  have ep : 0 < ε * (x-a)^(k+1) := mul_pos he pos
  calc
    _ = (2/3 : ℝ) * (ε * (x-a)^(k+1)) := by field_simp; ring
    _ < _ := by linarith

private theorem decayActive (p : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p)
    (f : ℝ → ℝ) (root : ∀ᶠ x in atTop, evB f x p = 0)
    (sm : ∀ᶠ x in atTop, ContDiffAt ℝ ⊤ f x)
    (B : ℝ[X]) (hb : ∀ x, |f x| ≤ B.eval x) :
    Tendsto (iteratedDeriv (B.natDegree+1) f) atTop (𝓝 0) := by
  have df : ∀ᶠ x in atTop, DifferentiableAt ℝ f x :=
    sm.mono fun _ h => h.differentiableAt (by simp)
  have rd := implicitRatio root (specSep p hm hi) df
  have rep (n : ℕ) : RatioB f (iteratedDeriv n f) := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      refine ⟨X, 1, Eventually.of_forall fun x => ?_⟩
      simp [evB]
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact (nextRatio df rd ih).1
  let g := iteratedDeriv (B.natDegree+1) f
  have rg : RatioB f g := rep _
  have cg : ∀ᶠ x in atTop, ContinuousAt g x :=
    (nextRatio df rd rg).2.mono fun _ h => h.continuousAt
  obtain ⟨u,v,rat⟩ := rg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨q, hq, eq⟩ := exists_rat_btwn he
  have often (a : ℝ) : ∃ y ≥ a, |g y| < (q : ℝ) :=
    smallSomewhere f B _ hb le_rfl sm _ hq a
  let w := u^2 - C (C (q^2)) * v^2
  have test (x : ℝ) (hn : evB f x v ≠ 0) (hx : g x = evB f x u / evB f x v) :
      evB f x w = 0 ↔ |g x| = (q : ℝ) := by
    have ev : evB f x (C (C (q^2))) = (q : ℝ)^2 := by simp [evB]
    unfold w
    rw [map_sub, map_mul, ev, map_pow, map_pow, sub_eq_zero, hx,
      ← div_eq_iff (pow_ne_zero 2 hn), ← div_pow, ← sq_abs (evB f x u / evB f x v)]
    exact sq_eq_sq₀ (abs_nonneg _) hq.le
  have ne : ∀ᶠ x in atTop, |g x| ≠ (q : ℝ) := by
    rcases polyDichotomy p w hm hi f root with hz | hz
    · obtain ⟨a,ha⟩ := eventually_atTop.mp (rat.and hz)
      obtain ⟨y,hy,lt⟩ := often a
      obtain ⟨⟨hn,hx⟩,hw⟩ := ha y hy
      exact (lt.ne ((test y hn hx).mp hw)).elim
    filter_upwards [rat, hz] with x hx h
    exact mt (test x hx.1 hx.2).mpr h
  have small : ∀ᶠ x in atTop, |g x| < (q : ℝ) := by
    have loc : ∀ᶠ x in atTop, (∀ᶠ y in 𝓝 x, |g y| < (q : ℝ)) ∨
        (∀ᶠ y in 𝓝 x, ¬ |g y| < (q : ℝ)) := by
      filter_upwards [cg, ne] with x hx hn
      rcases hn.lt_or_gt with h | h
      · exact Or.inl (hx.abs.eventually_lt continuousAt_const h)
      · exact Or.inr ((continuousAt_const.eventually_lt hx.abs h).mono fun _ l => l.not_gt)
    rcases tailChoice _ loc with h | h
    · exact h
    obtain ⟨a,ha⟩ := eventually_atTop.mp h
    obtain ⟨y,hy,lt⟩ := often a
    exact (ha y hy lt).elim
  filter_upwards [small] with x hx
  rw [Real.dist_eq, sub_zero]
  exact hx.trans eq


private theorem rankedDecay (p : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p) :
    ∃ k : ℕ, ∀ i, Tendsto (iteratedDeriv (k+1) (ranked p i)) atTop (𝓝 0) := by
  obtain ⟨B,hb⟩ := majorant p hm
  refine ⟨B.natDegree, fun i => ?_⟩
  have hs := specSep p hm hi
  have sm : ∀ᶠ x in atTop, ContDiffAt ℝ ⊤ (ranked p i) x :=
    hs.mono fun x hx => (rankedSmooth p hm x hx i).1
  let P (x : ℝ) := i.val < (fiber p x).card
  have loc : ∀ᶠ x in atTop, (∀ᶠ y in 𝓝 x, P y) ∨ (∀ᶠ y in 𝓝 x, ¬ P y) := by
    filter_upwards [hs] with x hx
    have card := (rankedSmooth p hm x hx i).2
    by_cases h : P x
    · exact Or.inl (card.mono fun y hy => by unfold P; rw [hy]; exact h)
    exact Or.inr (card.mono fun y hy => by unfold P; rw [hy]; exact h)
  rcases tailChoice P loc with h | h
  · refine decayActive p hm hi _ ?_ sm B (hb i)
    filter_upwards [h] with x hx
    change curve p (x, ranked p i x) = 0
    apply (inFiber hm).mp
    unfold ranked
    rw [dite_eq_left hx]
    exact Finset.orderEmbOfFin_mem _ _ _
  have z : ∀ᶠ x in atTop, ranked p i x = 0 := by
    filter_upwards [h] with x hx
    unfold ranked
    rw [dite_eq_right hx]
  apply tendsto_const_nhds.congr'
  filter_upwards [nearTail z] with x hx
  have eq : ranked p i =ᶠ[𝓝 x] (fun _ => 0) := hx
  rw [eq.iteratedDeriv_eq, iteratedDeriv_fun_const_zero]



private theorem smoothRoots (p : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p) :
    ∃ (k : ℕ) (f : Fin p.natDegree → ℝ → ℝ),
      (∀ᶠ m : ℕ in atTop, ∀ z, hit p m z → ∃ i, f i m = (z : ℝ)) ∧
      ∀ i, (∀ᶠ x in atTop, ContDiffAt ℝ (k + 1) (f i) x) ∧
        Tendsto (iteratedDeriv (k+1) (f i)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := rankedDecay p hm hi
  refine ⟨k, ranked p, ?_, fun i => ⟨?_, hk i⟩⟩
  · refine Eventually.of_forall fun m z hz => ?_
    let a := algebraMap ℚ ℝ
    have eq : (aeval (m : ℝ) : ℚ[X] →ₐ[ℚ] ℝ).toRingHom =
        a.comp (evalRingHom (m : ℚ)) := by
      apply RingHom.ext
      intro q
      have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (m : ℚ) q
      simpa [a] using h
    have mem : (z : ℝ) ∈ fiber p m := by
      apply (inFiber hm).mpr
      change (p.map (aeval (m : ℝ) : ℚ[X] →ₐ[ℚ] ℝ).toRingHom).eval (a z) = 0
      rw [eq, ← Polynomial.map_map, eval_map_apply]
      exact (congrArg a hz).trans (map_zero _)
    have card : (fiber p m).card ≤ p.natDegree := by
      have deg : (spec p m).natDegree = p.natDegree := hm.natDegree_map _
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq deg)
    have hr : (z : ℝ) ∈ Set.range ((fiber p m).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact mem
    obtain ⟨j, hj⟩ := hr
    refine ⟨⟨j.val, j.isLt.trans_le card⟩, ?_⟩
    unfold ranked
    rw [dite_eq_left j.isLt]
    exact hj
  · filter_upwards [specSep p hm hi] with x sep
    exact (rankedSmooth p hm x sep i).1.of_le (by simp)


private noncomputable def offset {H : ℕ} (j : Fin H) : ℝ := (node j : ℝ)

private noncomputable def blockPoly (f : ℝ → ℝ) (k H m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (k+1), monomial i
    ((i.factorial : ℝ)⁻¹ * iteratedDerivWithin i f
      (Set.Icc (m : ℝ) (m + (H : ℝ) + 1)) m)

private theorem blockDegree (f : ℝ → ℝ) (k H m : ℕ) :
    (blockPoly f k H m).natDegree ≤ k := by
  unfold blockPoly
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem blockError {f : ℝ → ℝ} {k H : ℕ}
    (smooth : ∀ᶠ x in atTop, ContDiffAt ℝ (k+1) f x)
    (decay : Tendsto (iteratedDeriv (k+1) f) atTop (𝓝 0)) (j : Fin H) :
    Tendsto (fun m : ℕ => f (m + offset j) - (blockPoly f k H m).eval (offset j))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := (offset j) ^ (k+1) / (k.factorial : ℝ)
  have nj : 0 ≤ offset j := by simp [offset, node]
  have nb : 0 ≤ B := by unfold B; positivity
  let δ := ε / (B+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1 (smooth.and
    (decay.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop M)] with m hm
  let b := (m : ℝ) + H + 1
  have lt : (m : ℝ) < b := by unfold b; linarith [(Nat.cast_nonneg (α := ℝ) H)]
  have hx : (m : ℝ) + offset j ∈ Set.Icc (m : ℝ) b := by
    have hj : offset j < (H : ℝ) := by
      simp only [offset, node, Rat.cast_natCast]
      exact_mod_cast j.isLt
    exact ⟨by linarith, by unfold b; linarith⟩
  have hf : ContDiffOn ℝ (k+1) f (Set.Icc (m : ℝ) b) :=
    fun y hy => (hM y (hm.trans hy.1)).1.contDiffWithinAt
  have bound : ∀ y ∈ Set.Icc (m : ℝ) b,
      ‖iteratedDerivWithin (k+1) f (Set.Icc (m : ℝ) b) y‖ ≤ δ := by
    intro y hy
    obtain ⟨h, h'⟩ := hM y (hm.trans hy.1)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc lt) (by simpa using h) hy]
    simpa only [dist_zero_right] using h'.le
  have e := taylor_mean_remainder_bound (n := k) hf hx bound
  have eq : taylorWithinEval f k (Set.Icc (m : ℝ) b) m (m + offset j) =
      (blockPoly f k H m).eval (offset j) := by
    rw [taylor_within_apply, blockPoly, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_monomial, smul_eq_mul, add_sub_cancel_left]
    unfold b
    ring
  rw [eq, add_sub_cancel_left, mul_div_assoc] at e
  rw [dist_zero_right]
  exact e.trans_lt (show δ * B < ε from calc
    δ * B < δ * (B+1) := by linarith
    _ = ε := div_mul_cancel₀ _ (by positivity))

private theorem smallResidual {f : ℝ → ℝ} {k H : ℕ}
    (smooth : ∀ᶠ x in atTop, ContDiffAt ℝ (k+1) f x)
    (decay : Tendsto (iteratedDeriv (k+1) f) atTop (𝓝 0))
    (s : Finset (Fin H)) (j : Fin H) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, s.card = k+1 →
      |(weight s j : ℝ) * a * (f (m + offset j) -
        (Lagrange.interpolate s offset (fun i => f (m + offset i))).eval (offset j))| < 1 := by
  let err (m : ℕ) (i : Fin H) := f (m + offset i) - (blockPoly f k H m).eval (offset i)
  let D (v : Fin H → ℝ) := (weight s j : ℝ) * a *
    (v j - (Lagrange.interpolate s offset v).eval (offset j))
  have cont : Continuous D := by
    simp only [D, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
    fun_prop
  have te : Tendsto err atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr (fun i => blockError smooth decay i)
  have td : Tendsto (fun m => D (err m)) atTop (𝓝 0) := by
    have h := (cont.tendsto 0).comp te
    rw [show D 0 = 0 by simp [D]] at h
    exact h
  filter_upwards [td.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with m hm
  intro hs
  have inj : Function.Injective (@offset H) := by
    intro i l e
    simp only [offset, node, Rat.cast_natCast, Nat.cast_inj] at e
    exact Fin.ext e
  have deg : (blockPoly f k H m).degree < s.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact WithBot.coe_lt_coe.mpr (by rw [hs]; exact Nat.lt_succ_of_le (blockDegree f k H m))
  let v (i : Fin H) := f (m + offset i)
  let w (i : Fin H) := (blockPoly f k H m).eval (offset i)
  have eq : Lagrange.interpolate s offset w = blockPoly f k H m :=
    (Lagrange.eq_interpolate inj.injOn deg).symm
  rw [Real.dist_eq, sub_zero] at hm
  change |D (v - w)| < 1 at hm
  unfold D at hm
  rw [Pi.sub_apply, map_sub, eq, eval_sub] at hm
  unfold w at hm
  rwa [sub_sub_sub_cancel_right] at hm

private theorem interpCast {H : ℕ} (s : Finset (Fin H)) (j : Fin H)
    (z : Fin H → ℚ) (v : Fin H → ℝ) (hv : ∀ i ∈ s, v i = (z i : ℝ)) :
    (((Lagrange.interpolate s node z).eval (node j) : ℚ) : ℝ) =
      (Lagrange.interpolate s offset v).eval (offset j) := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Rat.cast_sum,
    Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hv i hi]
  simp [Lagrange.basis, Lagrange.basisDivisor, eval_prod, offset]


private theorem branchEstimate (p : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p)
    (a : ℕ) (_ha : 0 < a) :
    ∃ k : ℕ, ∀ H : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ (S U : Fin p.natDegree → Finset (Fin H)) (z : Fin p.natDegree → Fin H → ℚ),
        (∀ j : Fin H, (∃ r, hit p (m+j.val) r) → ∃ i, j ∈ S i) ∧
        ∀ i, U i ⊆ S i ∧ (U i).card ≤ k ∧ ∀ j ∈ S i,
          hit p (m+j.val) (z i j) ∧
          |(weight (U i) j : ℚ) * a * (z i j -
            (Lagrange.interpolate (U i) node (z i)).eval (node j))| < 1 := by
  classical
  obtain ⟨k, f, cover, reg⟩ := smoothRoots p hm hi
  refine ⟨k+1, fun H => ?_⟩
  have estimates : ∀ᶠ m : ℕ in atTop, ∀ i (s : Finset (Fin H)) (j : Fin H),
      s.card = k+1 →
      |(weight s j : ℝ) * a * (f i (m + offset j) -
        (Lagrange.interpolate s offset (fun l => f i (m + offset l))).eval (offset j))| < 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => eventually_all.mpr fun j =>
      smallResidual (reg i).1 (reg i).2 s j a
  obtain ⟨M, hM⟩ := eventually_atTop.mp cover
  filter_upwards [estimates, eventually_ge_atTop M] with m est hm'
  let R (i : Fin p.natDegree) (j : Fin H) (z : ℚ) :=
    hit p (m+j.val) z ∧ f i (m + offset j) = (z : ℝ)
  let S (i) := Finset.univ.filter (fun j => ∃ z, R i j z)
  have samples (i j) : ∃ z, j ∈ S i → R i j z := by
    by_cases h : j ∈ S i
    · obtain ⟨z, hz⟩ := (Finset.mem_filter.mp h).2
      exact ⟨z, fun _ => hz⟩
    exact ⟨0, fun hj => (h hj).elim⟩
  choose z hz using samples
  have pick (i) : ∃ s ⊆ S i, s.card ≤ k+1 ∧ (s = S i ∨ s.card = k+1) := by
    rcases le_total (S i).card (k+1) with h | h
    · exact ⟨S i, le_refl _, h, Or.inl rfl⟩
    obtain ⟨s, hs, e⟩ := Finset.exists_subset_card_eq h
    exact ⟨s, hs, e.le, Or.inr e⟩
  choose U hU using pick
  have sub (i) := (hU i).1
  have size (i) := (hU i).2.1
  have casesU (i) := (hU i).2.2
  refine ⟨S, U, z, ?_, fun i => ⟨sub i, size i, fun j hj => ⟨(hz i j hj).1, ?_⟩⟩⟩
  · rintro j ⟨r, hr⟩
    obtain ⟨i, ei⟩ := hM (m+j.val) (by omega) r hr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, ?_⟩⟩
    simpa [offset, node] using ei
  rcases casesU i with e | e
  · have inj : Function.Injective (@node H) :=
      fun _ _ h => Fin.ext (Nat.cast_injective (R := ℚ) h)
    rw [Lagrange.eval_interpolate_at_node (z i) inj.injOn (show j ∈ U i by rwa [e])]
    simp
  have small := est i (U i) j e
  rw [← interpCast (U i) j (z i) (fun l => f i (m + offset l)) (fun l hl => (hz i l (sub i hl)).2),
    (hz i j hj).2] at small
  exact_mod_cast small


private def Sparse (P : ℕ → Prop) :=
  ∃ d : ℕ, ∀ H : ℕ, ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin H),
    S.card ≤ d ∧ ∀ j : Fin H, P (m+j.val) → j ∈ S

private theorem rootCount {H : ℕ} (m : ℕ) (q : ℚ[X]) (hq : q ≠ 0)
    (s : Finset (Fin H)) (hs : ∀ j ∈ s, q.eval ((m+j.val : ℕ) : ℚ) = 0) :
    s.card ≤ q.natDegree := by
  let v (j : Fin H) : ℚ := ↑(m+j.val)
  have hv : Function.Injective v := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective (R := ℚ) e))
  rw [← Finset.card_image_of_injective s hv]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
  exact (mem_roots hq).mpr (hs j hj)

private theorem sparseZero (q : ℚ[X]) (hq : q ≠ 0) :
    Sparse (fun x => q.eval (x : ℚ) = 0) := by
  classical
  refine ⟨q.natDegree, fun H => Eventually.of_forall fun m => ?_⟩
  let s := Finset.univ.filter (fun j : Fin H => q.eval ((m+j.val : ℕ) : ℚ) = 0)
  exact ⟨s, rootCount m q hq s (fun _ h => (Finset.mem_filter.mp h).2),
    fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private theorem sparseOr {P Q : ℕ → Prop} (hp : Sparse P) (hq : Sparse Q) :
    Sparse (fun x => P x ∨ Q x) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a+b, fun H => ?_⟩
  filter_upwards [ha H, hb H] with m h g
  obtain ⟨s, hs, fs⟩ := h
  obtain ⟨t, ht, ft⟩ := g
  exact ⟨s ∪ t, (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun j e => Finset.mem_union.mpr (e.imp (fs j) (ft j))⟩

private theorem sparseIrred (p : ℚ[X][X]) (hm : p.Monic) (hi : Irreducible p)
    (fr : ∀ q, p.eval q ≠ 0) : Sparse (fun x => ∃ z, hit p x z) := by
  obtain ⟨a, ha, integral⟩ := scaleIntegral p hm hi.ne_one
  obtain ⟨k, hk⟩ := branchEstimate p hm hi a ha
  obtain ⟨d, hd⟩ := subBound p k
  refine ⟨p.natDegree*d, fun H => ?_⟩
  filter_upwards [hk H] with m h
  obtain ⟨S, U, z, cover, fit⟩ := h
  refine ⟨Finset.univ.biUnion S, ?_, fun j hj => ?_⟩
  · suffices hb : ∀ i ∈ Finset.univ, (S i).card ≤ d by
      simpa using Finset.card_biUnion_le_card_mul Finset.univ S d hb
    intro i _
    obtain ⟨sub, size, vals⟩ := fit i
    let r := Lagrange.interpolate (U i) node (z i)
    let q := r.comp (X - C (m : ℚ))
    have inj : Function.Injective (@node H) :=
      fun _ _ e => Fin.ext (Nat.cast_injective (R := ℚ) e)
    have dr : r.natDegree ≤ k :=
      (natDegree_le_of_degree_le (Lagrange.degree_interpolate_le (z i) inj.injOn
        (s := U i))).trans (by omega)
    have dq : q.natDegree ≤ k := by
      unfold q
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact dr
    refine (rootCount m _ (fr q) (S i) ?_).trans (hd q dq)
    intro j hj
    have iz (l) (hl : l ∈ S i) := integral _ _ (vals l hl).1
    have eq : q.eval ((m+j.val : ℕ) : ℚ) = z i j := by
      rw [show q = r.comp (X - C (m : ℚ)) from rfl, eval_comp, eval_sub, eval_X,
        eval_C, Nat.cast_add, add_sub_cancel_left]
      exact (exactFit ha (U i) (z i) j (iz j hj) (fun l hl => iz l (sub hl))
        (vals j hj).2).symm
    have e := eval_map_apply (p := p) (evalRingHom ((m+j.val : ℕ) : ℚ)) q
    simp only [coe_evalRingHom, eq] at e
    exact e.symm.trans (vals j hj).1
  · obtain ⟨i, hi'⟩ := cover j hj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi'⟩

private theorem sparsePoly (p : ℚ[X][X]) (hm : p.Monic) (fr : ∀ q, p.eval q ≠ 0) :
    Sparse (fun x => ∃ z, hit p x z) := by
  classical
  by_cases one : p = 1
  · subst p
    exact ⟨0, fun H => Eventually.of_forall fun m =>
      ⟨∅, le_rfl, fun j h => by simp [hit] at h⟩⟩
  by_cases hi : Irreducible p
  · exact sparseIrred p hm hi fr
  rw [irreducible_of_monic hm one] at hi
  push Not at hi
  obtain ⟨u, v, mu, mv, e, hu, hv⟩ := hi
  have du := mt mu.natDegree_eq_zero.mp hu
  have dv := mt mv.natDegree_eq_zero.mp hv
  subst p
  have h (q) : u.eval q * v.eval q ≠ 0 := by rw [← eval_mul]; exact fr q
  have su := sparsePoly u mu (fun q => left_ne_zero_of_mul (h q))
  have sv := sparsePoly v mv (fun q => right_ne_zero_of_mul (h q))
  simpa only [hit, Polynomial.map_mul, eval_mul, mul_eq_zero, exists_or] using sparseOr su sv
termination_by p.natDegree
decreasing_by all_goals (rw [← e, mu.natDegree_mul mv]; omega)

private theorem sparseAny {ι : Type} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ i, Sparse (P i)) : Sparse (fun x => ∃ i, P i x) := by
  classical
  let _ := Fintype.ofFinite ι
  unfold Sparse at h
  choose d hd using h
  refine ⟨∑ i, d i, fun H => ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hd i H)] with m hm
  choose S hs using hm
  refine ⟨Finset.univ.biUnion S, Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => (hs i).1), ?_⟩
  rintro j ⟨i, hi⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hs i).2 j hi⟩


private theorem fracFree {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {p : R[X]} (hm : p.Monic) (h : ∀ r, p.eval r ≠ 0) :
    ∀ z : FractionRing R, aeval z p ≠ 0 := by
  intro z hz
  obtain ⟨r, rfl⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp
    (inferInstance : IsIntegrallyClosed R) (show IsIntegral R z from ⟨p, hm, hz⟩)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hz
  exact h r (IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm))

private theorem ringFree {R : Type} [CommRing R] [IsDomain R] (t : Test R)
    (r : R) : t.g.eval r ≠ 0 := by
  intro h
  apply t.free (algebraMap R (FractionRing R) r)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, h, map_zero]

private theorem avoidOne (ι : Type) [Finite ι] (t : ι → Test ℚ[X])
    (b : ℚ[X]) (hb : b ≠ 0) :
    ∃ y : ℚ, b.eval y ≠ 0 ∧ ∀ i, Pass (t i) (evalRingHom y) := by
  classical
  have all := sparseAny (fun i x => (t i).b.eval (x : ℚ) = 0 ∨ ∃ z, hit (t i).g x z)
    (fun i => sparseOr (sparseZero _ (t i).nz) (sparsePoly _ (t i).mon (ringFree (t i))))
  obtain ⟨d, hd⟩ := sparseOr (sparseZero b hb) all
  obtain ⟨m, S, hs, cover⟩ := (hd (d+1)).exists
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin (d+1))).card by simpa using Nat.lt_succ_of_le hs)
  refine ⟨↑(m+j.val), fun h => hj (cover j (.inl h)), fun i => ⟨?_, ?_⟩⟩
  · exact fun h => hj (cover j (.inr ⟨i, .inl h⟩))
  · exact fun z h => hj (cover j (.inr ⟨i, .inr ⟨z, h⟩⟩))

section Grid
variable {n : ℕ} {ι : Type} (l : Filter ι) (f : ι → A n →+* ℚ)
  (good : ∀ t : Test (A n), ∀ᶠ i in l, Pass t (f i))

include good

private theorem stays {p : (A n)[X]} (hp : p ≠ 0) :
    ∀ᶠ i in l, p.map (f i) ≠ 0 := by
  filter_upwards [good ⟨p.leadingCoeff, leadingCoeff_ne_zero.mpr hp, 1, monic_one,
    fun _ => by simp⟩] with i hi
  intro e
  apply hi.1
  change f i (p.coeff p.natDegree) = 0
  rw [← coeff_map, e, coeff_zero]

private theorem liftRoots (p : (A n)[X]) (hm : p.Monic) :
    ∀ᶠ i in l, ∀ z : ℚ, (p.map (f i)).eval z = 0 →
      ∃ r : A n, p.eval r = 0 ∧ f i r = z := by
  classical
  by_cases h : ∃ r, p.eval r = 0
  · obtain ⟨r, hr⟩ := h
    obtain ⟨q, eq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot r from hr)
    have mq := (monic_X_sub_C r).of_mul_monic_left (show ((X - C r) * q).Monic from eq ▸ hm)
    have lt : q.natDegree < p.natDegree := by
      rw [eq, natDegree_mul (monic_X_sub_C r).ne_zero mq.ne_zero, natDegree_X_sub_C]
      omega
    filter_upwards [liftRoots q mq] with i hi
    intro z hz
    rw [eq, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X,
      eval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with hz | hz
    · exact ⟨r, hr, hz.symm⟩
    obtain ⟨s, hs, es⟩ := hi z hz
    exact ⟨s, by rw [eq, eval_mul, hs, mul_zero], es⟩
  · push Not at h
    filter_upwards [good ⟨1, one_ne_zero, p, hm, fracFree hm h⟩] with i hi
    exact fun z hz => (hi.2 z hz).elim
termination_by p.natDegree

private theorem grid (p : (A n)[X][X]) (hm : p.Monic) (free : ∀ r, p.eval r ≠ 0) :
    ∀ᶠ i in l, ∀ z : ℚ[X], (p.map (mapRingHom (f i))).eval z ≠ 0 := by
  classical
  let a := p.coeff 0
  have ha : a ≠ 0 := by simpa only [a, coeff_zero_eq_eval_zero] using free 0
  let I := Fin (a.natDegree + 1)
  let v : I → ℚ := fun j => (j.val : ℚ)
  have inj : Function.Injective v := fun j k h => Fin.ext (Nat.cast_injective (R := ℚ) h)
  let c : ℚ →+* A n := MvPolynomial.C
  let g (j : I) := p.map (evalRingHom (c (v j)))
  let B (j : I) := ↥((g j).roots.toFinset)
  let H (u : ∀ j, B j) : (A n)[X] :=
    ∑ j : I, C (u j).val * (Lagrange.basis Finset.univ v j).map c
  have hl : ∀ᶠ i in l, ∀ j : I, ∀ z : ℚ, ((g j).map (f i)).eval z = 0 →
      ∃ r : A n, (g j).eval r = 0 ∧ f i r = z :=
    eventually_all.mpr fun j => liftRoots l f good _ (hm.map _)
  have he : ∀ᶠ i in l, ∀ u : ∀ j, B j, (p.eval (H u)).map (f i) ≠ 0 :=
    eventually_all.mpr fun u => stays l f good (free _)
  filter_upwards [hl, he, stays l f good ha] with i hi avoid nz
  intro z hz
  have fc : (f i).comp c = RingHom.id ℚ := by
    exact Subsingleton.elim _ _
  have bound : z.natDegree ≤ a.natDegree := by
    have dv := IsRoot.dvd_coeff_zero (show (p.map (mapRingHom (f i))).IsRoot z from hz)
    rw [coeff_map] at dv
    exact (natDegree_le_of_dvd dv nz).trans natDegree_map_le
  have node (j : I) : ∃ r : B j, f i r.val = z.eval (v j) := by
    have comm : (f i).comp (evalRingHom (c (v j))) =
        (evalRingHom (v j)).comp (mapRingHom (f i)) := by
      apply RingHom.ext
      intro w
      have e : f i (c (v j)) = v j := DFunLike.congr_fun fc _
      change f i (w.eval _) = (w.map (f i)).eval (v j)
      have heq := eval_map_apply (p := w) (f i) (c (v j))
      rw [e] at heq
      exact heq.symm
    obtain ⟨r, hr, er⟩ := hi j (z.eval (v j)) (by
      unfold g
      rw [Polynomial.map_map, comm, ← Polynomial.map_map]
      change ((p.map (mapRingHom (f i))).map (evalRingHom (v j))).eval
        (evalRingHom (v j) z) = 0
      rw [eval_map_apply, hz, map_zero])
    exact ⟨⟨r, Multiset.mem_toFinset.mpr ((mem_roots (hm.map _).ne_zero).mpr hr)⟩, er⟩
  choose u hu using node
  have deg : z.degree < (Finset.univ : Finset I).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact WithBot.coe_lt_coe.mpr (by simpa [I] using Nat.lt_succ_of_le bound)
  have eq : (H u).map (f i) = z := by
    conv_rhs => rw [Lagrange.eq_interpolate inj.injOn deg]
    simp only [H, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, fc, Polynomial.map_id,
      Lagrange.interpolate_apply, hu]
  apply avoid u
  change mapRingHom (f i) (p.eval (H u)) = 0
  rw [← eval_map_apply]
  change (p.map (mapRingHom (f i))).eval ((H u).map (f i)) = 0
  rw [eq, hz]

end Grid


private theorem avoid (n : ℕ) (ι : Type) [Finite ι] (t : ι → Test (A n))
    (b : A n) (hb : b ≠ 0) :
    ∃ x : Fin n → ℚ, MvPolynomial.eval x b ≠ 0 ∧ ∀ i, Pass (t i) (MvPolynomial.eval x) := by
  classical
  induction n generalizing ι with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)
    have eq : MvPolynomial.eval (fun _ : Fin 0 => (0 : ℚ)) = e.toRingHom := by
      apply RingHom.ext
      intro y
      obtain ⟨r, rfl⟩ := e.symm.surjective y
      change MvPolynomial.eval _ (e.symm r) = e (e.symm r)
      rw [e.apply_symm_apply]
      simp [e]
    refine ⟨fun _ => 0, ?_⟩
    rw [eq]
    have nz (r : A 0) (hr : r ≠ 0) : e.toRingHom r ≠ 0 :=
      fun h => hr (e.injective (h.trans (map_zero e).symm))
    refine ⟨nz _ hb, fun i => ⟨nz _ (t i).nz, ?_⟩⟩
    intro z
    obtain ⟨r, hr⟩ := e.surjective z
    change e.toRingHom r = z at hr
    subst z
    rw [eval_map_apply]
    exact nz _ (ringFree (t i) r)
  | succ n ih =>
    let L := Finset (Test (A n))
    have pick (s : L) : ∃ x : Fin n → ℚ, ∀ u ∈ s, Pass u (MvPolynomial.eval x) := by
      obtain ⟨x, _, hx⟩ := ih (↥s) (fun u => u.val) 1 one_ne_zero
      exact ⟨x, fun u hu => hx ⟨u, hu⟩⟩
    choose x hx using pick
    let f (s : L) := MvPolynomial.eval (x s)
    have good (u : Test (A n)) : ∀ᶠ s in (atTop : Filter L), Pass u (f s) := by
      filter_upwards [eventually_ge_atTop ({u} : L)] with s hs
      exact hx s u (hs (Finset.mem_singleton_self u))
    let E := MvPolynomial.finSuccEquiv ℚ n
    let e := E.toAlgHom.toRingHom
    have nz (r : A (n+1)) (hr : r ≠ 0) : e r ≠ 0 :=
      fun h => hr (E.injective (h.trans (map_zero E).symm))
    let F (s : L) := (mapRingHom (f s)).comp e
    have ok (j : ι) : ∀ᶠ s in (atTop : Filter L), F s (t j).b ≠ 0 ∧
        ∀ z : ℚ[X], ((t j).g.map (F s)).eval z ≠ 0 := by
      have fr (r : (A n)[X]) : ((t j).g.map e).eval r ≠ 0 := by
        obtain ⟨a, ha⟩ := E.surjective r
        change e a = r at ha
        rw [← ha, eval_map_apply]
        exact nz _ (ringFree (t j) a)
      filter_upwards [stays atTop f good (nz _ (t j).nz),
        grid atTop f good _ ((t j).mon.map e) fr] with s hs hg
      simp only [Polynomial.map_map] at hg
      exact ⟨hs, hg⟩
    obtain ⟨s, bs, ts⟩ := ((stays atTop f good (nz b hb)).and
      (eventually_all.mpr ok)).exists
    let T (j : ι) : Test ℚ[X] := ⟨_, (ts j).1, _, (t j).mon.map (F s),
      fracFree ((t j).mon.map (F s)) (ts j).2⟩
    obtain ⟨y, by', ty⟩ := avoidOne ι T (F s b) bs
    have eq : MvPolynomial.eval (Fin.cons y (x s) : Fin (n+1) → ℚ) =
        (evalRingHom y).comp (F s) := by
      apply RingHom.ext
      intro r
      exact MvPolynomial.eval_eq_eval_mv_eval' (x s) y r
    refine ⟨Fin.cons y (x s), ?_⟩
    rw [eq]
    refine ⟨by', fun j => ⟨(ty j).1, ?_⟩⟩
    rw [← Polynomial.map_map]
    exact (ty j).2


private theorem monicCase {n : ℕ} {p : (A n)[X]} (hm : p.Monic)
    (hi : Irreducible p) (hd : 2 ≤ p.natDegree) (b : A n) (hb : b ≠ 0) :
    ∃ x : Fin n → ℚ, MvPolynomial.eval x b ≠ 0 ∧ Irreducible (p.map (MvPolynomial.eval x)) := by
  classical
  let D := ↥(Finset.Ioc 0 (p.natDegree / 2))
  let P := MonicDegreeEq.mk p hm (rfl : p.natDegree = p.natDegree)
  have split (i : D) : p.natDegree = i.val + (p.natDegree - i.val) := by
    have h := Finset.mem_Ioc.mp i.property
    omega
  let S (i : D) := UniversalFactorizationRing i.val (p.natDegree - i.val) (split i) P
  have no (i : D) : ¬ Nonempty (S i →ₐ[A n] A n) := by
    rintro ⟨f⟩
    obtain ⟨⟨u, v⟩, e⟩ := UniversalFactorizationRing.homEquiv (A n) i.val
      (p.natDegree - i.val) (split i) P f
    change u.val * v.val = p.map (algebraMap (A n) (A n)) at e
    rw [Algebra.algebraMap_self, Polynomial.map_id] at e
    have h := Finset.mem_Ioc.mp i.property
    rcases hi.2 e.symm with hu | hv
    · have := u.natDegree.symm.trans (natDegree_eq_zero_of_isUnit hu)
      omega
    · have := v.natDegree.symm.trans (natDegree_eq_zero_of_isUnit hv)
      omega
  have (i : D) : IsNoetherianRing (S i) := IsNoetherianRing.of_finite (A n) _
  let J (i : D) := ↥((⊥ : Ideal (S i)).minimalPrimes)
  have (i : D) : Finite (J i) := (Ideal.finite_minimalPrimes_of_isNoetherianRing (S i)
    (⊥ : Ideal (S i))).to_subtype
  have tests (w : Σ i, J i) : ∃ t : Test (A n), ∀ [Algebra (A n) ℚ],
      Pass t (algebraMap (A n) ℚ) → ¬ Nonempty ((S w.1 ⧸ w.2.val) →ₐ[A n] ℚ) := by
    have : w.2.val.IsPrime := w.2.property.1.1
    apply component
    rintro ⟨f⟩
    exact no w.1 ⟨f.comp (Ideal.Quotient.mkₐ _ _)⟩
  choose t ht using tests
  obtain ⟨x, hx, good⟩ := avoid n _ t b hb
  refine ⟨x, hx, ?_⟩
  let : Algebra (A n) ℚ := (MvPolynomial.eval x).toAlgebra
  let q := p.map (algebraMap (A n) ℚ)
  have mq : q.Monic := hm.map _
  have dq : q.natDegree = p.natDegree := hm.natDegree_map _
  change Irreducible q
  apply (irreducible_iff_lt_natDegree_lt mq.ne_zero (fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega)).mpr
  rintro u mu du ⟨v, e⟩
  rw [dq] at du
  let i : D := ⟨u.natDegree, du⟩
  have mv := mu.of_mul_monic_left (show (u * v).Monic from e ▸ mq)
  have dv : v.natDegree = p.natDegree - i.val := by
    rw [e, natDegree_mul mu.ne_zero mv.ne_zero] at dq
    change v.natDegree = p.natDegree - u.natDegree
    omega
  let f : S i →ₐ[A n] ℚ := (UniversalFactorizationRing.homEquiv ℚ i.val
    (p.natDegree - i.val) (split i) P).symm
      ⟨(MonicDegreeEq.mk u mu rfl, MonicDegreeEq.mk v mv dv), e.symm⟩
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨j, hj, le⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal (S i)) ≤ RingHom.ker f from bot_le)
  let w : Σ i, J i := ⟨i, j, hj⟩
  exact ht w (good w) ⟨Ideal.Quotient.liftₐ j f (fun _ ha => le ha)⟩

private theorem zeroCase (p : (A 0)[X]) (hp : Irreducible p) (b : A 0) (hb : b ≠ 0) :
    ∃ x : Fin 0 → ℚ, MvPolynomial.eval x b ≠ 0 ∧ Irreducible (p.map (MvPolynomial.eval x)) := by
  let e := MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)
  have eq : MvPolynomial.eval (fun _ : Fin 0 => (0 : ℚ)) = e.toRingHom := by
    apply RingHom.ext
    intro y
    obtain ⟨r, rfl⟩ := e.symm.surjective y
    change MvPolynomial.eval _ (e.symm r) = e (e.symm r)
    rw [e.apply_symm_apply]
    simp [e]
  refine ⟨fun _ => 0, ?_⟩
  rw [eq]
  exact ⟨fun h => hb (e.injective (h.trans (map_zero e).symm)),
    hp.map (mapEquiv e).toMulEquiv⟩

end HilbertStep

open HilbertStep

theorem Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization : (by
  classical
  exact ∀ (n : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℚ)) (b : MvPolynomial (Fin n) ℚ), Irreducible P → 2 ≤ P.natDegree → b ≠ 0 → ∃ x : Fin n → ℚ, MvPolynomial.eval x b ≠ 0 ∧ let q := P.map (MvPolynomial.eval x); Irreducible q ∧ q.natDegree = P.natDegree ∧ ∀ t : ℚ, q.eval t ≠ 0) := by
  intro n p b hp hd hb
  have ha := leadingCoeff_ne_zero.mpr hp.ne_zero
  have aux : ∃ x : Fin n → ℚ, MvPolynomial.eval x (b * p.leadingCoeff) ≠ 0 ∧
      Irreducible (p.map (MvPolynomial.eval x)) := by
    by_cases hn : n = 0
    · subst n
      exact zeroCase p hp _ (mul_ne_zero hb ha)
    obtain ⟨g, hm, dg, e⟩ := scaled p hp.ne_zero
    let K := FractionRing (A n)
    have inj := IsFractionRing.injective (A n) K
    have hg : Irreducible (g.map (algebraMap (A n) K)) :=
      (transfer e _ (fun h => ha (inj (h.trans (map_zero _).symm)))).mp
        (((hp.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hp)
    have ig := (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mpr hg
    obtain ⟨x, hx, hq⟩ := monicCase hm ig (dg.symm ▸ hd) _ (mul_ne_zero hb ha)
    refine ⟨x, hx, (transfer e _ ?_).mpr hq⟩
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  obtain ⟨x, hx, hq⟩ := aux
  rw [map_mul] at hx
  have d := natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval x)
    (p := p) (right_ne_zero_of_mul hx)
  exact ⟨x, left_ne_zero_of_mul hx, hq, d, rootFree hq (d.symm ▸ hd)⟩
