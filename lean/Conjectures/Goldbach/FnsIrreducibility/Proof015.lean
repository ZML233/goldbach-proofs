import Conjectures.Goldbach.FnsIrreducibility.Proof009
import Conjectures.Goldbach.FnsIrreducibility.Proof010
import Conjectures.Goldbach.FnsIrreducibility.Proof011
import Conjectures.Goldbach.FnsIrreducibility.Proof012
import Conjectures.Goldbach.FnsIrreducibility.Proof014
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionChange

/- AllVectors -/
section
namespace Mazur9
open FNS29 Mazur8 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical NumberField

set_option maxHeartbeats 600000 in
theorem all_vectors {p : ℕ} {a b c : ℤ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (h6 : 6 ∣ c) (hs0 : Stable p (frey a b)) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) :
    ∃ R : GeometricPoint (frey a b), R ≠ 0 ∧ p • R = 0 ∧
      (Point.map (W' := (frey a b).toAffine) g.toAlgHom R = R ∨
       Point.map (W' := (frey a b).toAffine) g.toAlgHom R = -R) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hn,ht,hs⟩ := hs0
  obtain ⟨I,hI,hi,V,hv,hr⟩ := inertia_place p hp
  by_cases hint : LineIntegral V.valuation P
  · obtain ⟨m,hm,hm2⟩ := integral_sign hp11 ha hc cop he I hi V hv hr P hn ht hs hint g
    have ho := addOrderOf_eq_prime ht hn
    have heq (n : ℤ) : (m : ZMod p) = n ↔ m • P = n • P := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← ho, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,eq_comm]
    refine ⟨P,hn,ht,?_⟩
    rw [hm]
    rcases sq_eq_one_iff.mp hm2 with e|e
    · exact Or.inl (by simpa using (heq 1).mp (by simpa using e))
    exact Or.inr (by simpa using (heq (-1)).mp (by simpa using e))
  unfold LineIntegral at hint
  push Not at hint
  obtain ⟨x,⟨k,y,h,hk⟩,hx⟩ := hint
  have ht' : p • Point.some x y h = 0 := by rw [← hk,smul_comm,ht,zsmul_zero]
  have hs' (σ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) σ.toAlgHom
      (Point.some x y h) = m • Point.some x y h := by
    obtain ⟨m,hm⟩ := hs σ
    exact ⟨m, by rw [← hk,map_zsmul,hm,smul_comm]⟩
  let := frey_elliptic hc he
  obtain ⟨X,Y,H,hq,_,hout'⟩ := exists_outside_line V.valuation hp hp11 hv h ht' hx hs'
  have hout (j : ℤ) : Point.some X Y H ≠ j • Point.some x y h :=
    fun e => hout' ⟨j,Y,H,e.symm⟩
  have hsign := quotient_sign hp hp11 (Point.some_ne_zero h) ht' hq hout hs' I hi
    (quotient_at V.valuation hp hp11 hv cop h ht' hx hs' hq hout I hr)
    (fun J _ hj => quotient_away hp hp11 hc cop he h6 (Point.some_ne_zero h)
      ht' hq hout hs' J hj)
  exact signed_vector hp (Point.some_ne_zero h) ht' hq hout g (hs' g) (hsign g)

end Mazur9
end

/- AllXs -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

theorem all_xs {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (a b : ℤ) :
    ∃ s : Finset (AlgebraicClosure ℚ), ∀ (x y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      p • Point.some x y h = 0 → x ∈ s := by
  refine ⟨(((integralFrey a b).preΨ p).aroots (AlgebraicClosure ℚ)).toFinset, fun x y h ht => ?_⟩
  rw [Multiset.mem_toFinset,mem_aroots]
  exact ⟨(integralFrey a b).preΨ_ne_zero (by simp [hp.ne_zero]),
    line_root hp hp11 ht ⟨1,y,h,one_smul _ _⟩⟩

theorem away_integral {p q : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hq : q.Prime)
    (hne : q ≠ p) (V : ValuationSubring (AlgebraicClosure ℚ)) (hv : V.valuation (q:(AlgebraicClosure ℚ)) < 1)
    {a b : ℤ} {x y : (AlgebraicClosure ℚ)} (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) : V.valuation x ≤ 1 := by
  have hvp : V.valuation (p : (AlgebraicClosure ℚ)) = 1 := by
    simpa using cast_unit V.valuation hq hv (k := (p : ℤ))
      (by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne)
  by_contra! hx
  have hr := leading_approx V.valuation ((integralFrey a b).preΨ p) hx
  erw [line_root hp hp11 ht ⟨1,y,h,one_smul _ _⟩,zero_sub,V.valuation.map_neg,map_mul,
    map_pow,leading_odd hp hp11 a b,Int.cast_natCast,hvp,one_mul] at hr
  exact lt_irrefl _ hr

end Mazur9
end

/- FrobAway -/
section
namespace Mazur9
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

private theorem frob_finite {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [NumberField K] [IsGalois ℚ K] {q : ℕ} (hq : q.Prime)
    (v : Valuation K Γ₀) (hv : v (q : K) < 1) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : K, v x ≤ 1 → v (g x - x ^ q) < 1 := by
  let j := algebraMap (𝓞 K) K
  let P := valuationPrime v
  have hm : (q : 𝓞 K) ∈ P :=
    (mem_valuationPrime v _).mpr (by simpa only [map_natCast] using hv)
  have hP₀ : P ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hm
    exact hq.ne_zero (Nat.cast_eq_zero.mp hm)
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP₀
  have hUnder : Ideal.span {(q : ℤ)} = P.under ℤ :=
    ((Ideal.liesOver_span_iff (P := P) Ideal.IsPrime.ne_top'
      (Nat.prime_iff_prime_int.mp hq)).mpr (by simpa using hm)).1
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = q := by
    rw [← hUnder,Nat.card_congr (Int.quotientSpanEquivZMod q).toEquiv]
    exact Nat.card_zmod q
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  have hf (a : 𝓞 K) : v (g (j a) - (j a) ^ q) < 1 := by
    have ha := hg a
    change g • a - a ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P at ha
    rw [hcard] at ha
    have hh := (mem_valuationPrime v _).mp ha
    rw [map_sub,map_pow,algebraMap.smul'] at hh
    exact hh
  refine ⟨g,fun x hx => ?_⟩
  obtain ⟨n,d,hd,he⟩ := valuation_fraction v P hP₀ (mem_valuationPrime v)
    (valuation_le_one_of_algebraicInteger v) hx
  have hdq : v ((j d) ^ q) = 1 := by rw [map_pow,hd,one_pow]
  have hdg : v (g (j d)) = 1 :=
    (v.map_eq_of_sub_lt (by rw [hdq]; exact hf d)).trans hdq
  have hex : g x * g (j d) = g (j n) := by rw [← map_mul,he]
  have hexq : x ^ q * (j d) ^ q = (j n) ^ q := by rw [← mul_pow,he]
  have hmul : v (x ^ q * (g (j d) - j d ^ q)) < 1 := by
    rw [map_mul]
    have hxq : v (x ^ q) ≤ 1 := by rw [map_pow,← one_pow (n := q)]; gcongr; exact zero_le
    calc
      _ ≤ 1 * v (g (j d) - j d ^ q) := by gcongr
      _ < 1 := by rw [one_mul]; exact hf d
  calc
    v (g x - x ^ q) = v ((g x - x ^ q) * g (j d)) := by rw [map_mul,hdg,mul_one]
    _ = v ((g (j n) - (j n) ^ q) - x ^ q * (g (j d) - j d ^ q)) := by
      congr 1
      linear_combination hex - hexq
    _ < 1 := v.map_sub_lt (hf n) hmul
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem frob_away {q : ℕ} (hq : q.Prime) (s : Finset (AlgebraicClosure ℚ)) :
    ∃ (V : ValuationSubring (AlgebraicClosure ℚ)) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))), V.valuation (q : (AlgebraicClosure ℚ)) < 1 ∧
      ∀ z ∈ s, V.valuation z ≤ 1 → V.valuation (g z - z^q) < 1 := by
  obtain ⟨_,_,_,V,hv,_⟩ := inertia_place q hq
  let M := (FiniteGaloisIntermediateField.adjoin ℚ (s : Set (AlgebraicClosure ℚ))).toIntermediateField
  let : NumberField M := NumberField.of_module_finite ℚ M
  let w := V.valuation.comap (algebraMap M (AlgebraicClosure ℚ))
  obtain ⟨g₀,hg₀⟩ := frob_finite hq w (by
    simpa only [w,Valuation.comap_apply,map_natCast] using hv)
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g₀
  refine ⟨V,g,hv,fun z hz hi => ?_⟩
  let y : M := ⟨z,FiniteGaloisIntermediateField.subset_adjoin ℚ _ hz⟩
  have hmap : algebraMap M (AlgebraicClosure ℚ) (g₀ y) = g (algebraMap M (AlgebraicClosure ℚ) y) := by
    rw [← hg]
    exact AlgEquiv.restrictNormal_commutes g M y
  have hzy : algebraMap M (AlgebraicClosure ℚ) y = z := rfl
  simpa only [w,Valuation.comap_apply,map_sub,map_pow,hmap,hzy] using hg₀ y hi

end Mazur9
end

/- ProductReduction -/
section
namespace Mazur9
open Polynomial

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}

private theorem map_eval_int {A B : Type*} [CommRing A] [CommRing B]
    (F : A →+* B) (x : A) (f : Polynomial ℤ) :
    F (aeval x f) = aeval (F x) f := by
  let u : A →ₐ[ℤ] B := { F with commutes' := fun n => by simp }
  exact (aeval_algHom_apply u x f).symm

theorem residue_rat (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hv : v (p:(AlgebraicClosure ℚ))<1)
    (q : ℚ) (Q : v.valuationSubring) (he : (Q:(AlgebraicClosure ℚ)) = (q:(AlgebraicClosure ℚ))) :
    let _ : CharP (IsLocalRing.ResidueField v.valuationSubring) p := cyclo_residue_char v hp hv
    ∃ t : ZMod p, ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField v.valuationSubring)
      t = IsLocalRing.residue v.valuationSubring Q := by
  let R := v.valuationSubring
  let K := IsLocalRing.ResidueField R
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := cyclo_residue_char v hp hv
  let i := ZMod.castHom (dvd_refl p) K
  have hd := rat_den_prime v hv (q:=q) (by rw [← he]; exact Q.2)
  have hn : (q.den:K) ≠ 0 := (CharP.cast_eq_zero_iff K p q.den).not.mpr hd
  have hQ : Q * (q.den:R) = (q.num:R) := by
    apply R.subtype_injective
    rw [map_mul,map_natCast,map_intCast, show R.subtype Q = (q:(AlgebraicClosure ℚ)) from he,
      Rat.cast_def,div_mul_cancel₀ _ (by simp [q.den_ne_zero])]
  have h := congrArg (IsLocalRing.residue R) hQ
  rw [map_mul,map_natCast,map_intCast] at h
  refine ⟨(q.num:ZMod p) / q.den,?_⟩
  change i _ = _
  rw [map_div₀,map_intCast,map_natCast,div_eq_iff hn]
  exact h.symm

theorem product_root (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hv : v (p:(AlgebraicClosure ℚ))<1)
    {x : (AlgebraicClosure ℚ)} (hx : v x ≤ 1) (s : Finset (AlgebraicClosure ℚ)) (hc : s.card = p)
    (hg : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ z ∈ s, g z ∈ s)
    (hi : ∀ z ∈ s, v z ≤ 1) (hr : ∀ z ∈ s, v (z - x) < 1)
    {f : Polynomial ℤ} (hf : aeval x f = 0) :
    ∃ t : ZMod p, aeval t f = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := v.valuationSubring
  let K := IsLocalRing.ResidueField R
  let : CharP K p := cyclo_residue_char v hp hv
  let ρ := IsLocalRing.residue R
  let i := ZMod.castHom (dvd_refl p) K
  let X₀ : R := ⟨x,hx⟩
  let z : s → R := fun y => ⟨y,hi y y.property⟩
  let Q := ∏ y : s, z y
  obtain ⟨q,hq⟩ := invariant_product s hg
  have he : (Q:(AlgebraicClosure ℚ)) = (q:(AlgebraicClosure ℚ)) := by
    change R.subtype (∏ y : s, z y) = _
    rw [map_prod,hq]
    exact Finset.prod_attach s id
  have hr' (y : s) : ρ (z y) = ρ X₀ := by
    rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff]
    exact hr y y.property
  have hQ : ρ Q = (ρ X₀)^p := by
    unfold Q
    simp only [map_prod,hr',Finset.prod_const,Finset.card_univ,Fintype.card_coe,hc]
  have hX : aeval X₀ f = 0 := by
    apply R.subtype_injective
    rw [map_eval_int,map_zero]
    exact hf
  obtain ⟨t,ht⟩ := residue_rat v hp hv q Q he
  change i t = ρ Q at ht
  have hg' : i t = frobenius K p (ρ X₀) := ht.trans hQ
  refine ⟨t,i.injective ?_⟩
  rw [map_eval_int,hg',← map_eval_int,← map_eval_int,hX,map_zero,map_zero,map_zero]

end Mazur9
end

/- RootAway -/
section
namespace Mazur9
open Polynomial

private theorem map_aeval_integer {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (x : A) (f : Polynomial ℤ) :
    i (aeval x f) = aeval (i x) f := by
  let j : A →ₐ[ℤ] B := { i with commutes' := fun n => by simp }
  exact (aeval_algHom_apply j x f).symm

theorem frob_fixed_source {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K]
    (i : ZMod q →+* K) {z : K} (hz : z = z^q) : ∃ r : ZMod q, i r = z := by
  have hs : (X^q-X : Polynomial (ZMod q)).Splits := by
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X,ZMod.card] using
      (FiniteField.splits_X_pow_card_sub_X q (K := ZMod q))
  have hm : z ∈ ((X^q-X : Polynomial (ZMod q)).map i).roots := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,mem_roots (X_pow_sub_X_ne_zero hq.out.one_lt),
      IsRoot.def,eval_sub,eval_pow,eval_X,← hz,sub_self]
  rw [hs.roots_map_of_injective i.injective] at hm
  obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp hm
  exact ⟨r,hr⟩

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {q : ℕ}

theorem frob_root_lift (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hq : q.Prime) (hv : v (q:(AlgebraicClosure ℚ)) < 1)
    {x : (AlgebraicClosure ℚ)} (hx : v x ≤ 1) (hf : v (x-x^q) < 1) {f : Polynomial ℤ}
    (hr : aeval x f = 0) :
    ∃ r : ZMod q, aeval r f = 0 ∧ v (x - (r.val : (AlgebraicClosure ℚ))) < 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let R := v.valuationSubring
  let K := IsLocalRing.ResidueField R
  let : CharP K q := cyclo_residue_char v hq hv
  let ρ := IsLocalRing.residue R
  let i := ZMod.castHom (dvd_refl q) K
  let u : R := ⟨x,hx⟩
  have he : ρ u = (ρ u)^q := by
    rw [← map_pow,← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
      v.mem_maximalIdeal_iff]
    exact hf
  obtain ⟨r,hr'⟩ := frob_fixed_source i he
  have hu : aeval u f = 0 := by
    apply R.subtype_injective
    rw [map_aeval_integer,map_zero]
    exact hr
  refine ⟨r,i.injective ?_,?_⟩
  · rw [map_aeval_integer,hr',← map_aeval_integer,hu,map_zero,map_zero]
  have ht : ρ u = ρ (r.val : R) := by
    rw [map_natCast,← hr',← map_natCast i,ZMod.natCast_zmod_val]
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff] at ht
  change v (R.subtype (u - (r.val : R))) < 1 at ht
  rw [map_sub,map_natCast] at ht
  exact ht

theorem frob_root (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hq : q.Prime) (hv : v (q:(AlgebraicClosure ℚ)) < 1)
    {x : (AlgebraicClosure ℚ)} (hx : v x ≤ 1) (hf : v (x-x^q) < 1) {f : Polynomial ℤ}
    (hr : aeval x f = 0) : ∃ r : ZMod q, aeval r f = 0 := by
  obtain ⟨r,hr',_⟩ := frob_root_lift v hq hv hx hf hr
  exact ⟨r,hr'⟩

end Mazur9
end

/- TwistRoot -/
section
namespace Mazur9
open Mazur8 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical
variable {p q : ℕ} [hq : Fact q.Prime] {a b c : ℤ}

theorem good_at_q (h3 : 3 < q) (he : a^2 + b^3 = c^p) (hc : ¬ (q : ℤ) ∣ c) :
    (residueFrey q a b).IsElliptic := by
  have e : (a : ZMod q)^2 + (b : ZMod q)^3 = (c : ZMod q)^p := by
    simpa only [map_add,map_pow,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod q)) he
  have hd : (residueFrey q a b).Δ = -1728*(c : ZMod q)^p := by
    simp only [residueFrey,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    rw [← e]
    ring
  have hn : ¬ q ∣ 1728 := by
    rw [show (1728 : ℕ) = 2^6*3^3 by decide]
    intro hx
    rcases hq.out.dvd_mul.mp hx with hx | hx
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.out.dvd_of_dvd_pow hx)
      omega
    have := Nat.le_of_dvd (by decide : 0 < 3) (hq.out.dvd_of_dvd_pow hx)
    omega
  have h1728 : (1728 : ZMod q) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 1728 q).mp hn)
  rw [isElliptic_iff,hd,isUnit_iff_ne_zero]
  exact mul_ne_zero (neg_ne_zero.mpr h1728)
    (pow_ne_zero _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hc))

private theorem scale {K : Type*} [Field K] [Algebra (ZMod q) K] {d : ℤ} (u : Kˣ)
    (hu : (u : K)^2 = (d : K)) :
    (⟨u,0,0,0⟩ : VariableChange K) •
      (residueFrey q (a*d^3) (b*d^2)).baseChange K = (residueFrey q a b).baseChange K := by
  ext <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,residueFrey,
    variableChange_def, Units.val_inv_eq_inv_val,← hu]
  all_goals field_simp

set_option maxHeartbeats 600000 in
theorem twist_root (hp : p.Prime) (h3 : 3 < q) (hE : (residueFrey q a b).IsElliptic)
    {r : ZMod q} (hr : aeval r ((integralFrey a b).ΨSq p) = 0) :
    ∃ d : ℤ, (d : ZMod q) ≠ 0 ∧ p ∣ pointCount q (a*d^3) (b*d^2) := by
  have : Fact p.Prime := ⟨hp⟩
  let t := r^3 + 3*(b : ZMod q)*r - 2*(a : ZMod q)
  obtain ⟨d,y,hd,hy⟩ : ∃ (d : ℤ) (y : ZMod q), (d : ZMod q) ≠ 0 ∧
      y^2 = (d : ZMod q)^3*t := by
    by_cases ht : t = 0
    · exact ⟨1,0,by simp,by simp [ht]⟩
    exact ⟨t.val,t^2,by simpa using ht,by simp; ring⟩
  let W := residueFrey q (a*d^3) (b*d^2)
  have : W.IsElliptic := residue_twist_elliptic hE hd
  have H : W.toAffine.Nonsingular (d*r) y := by
    rw [← equation_iff_nonsingular,equation_iff,hy]
    simp [W,t,residueFrey]
    ring
  refine ⟨d,hd,?_⟩
  let : DecidableEq (ZMod q) := fun a b => Classical.propDecidable (a = b)
  suffices ht : p • Point.some _ _ H = 0 by
    have hdv := addOrderOf_dvd_natCard (Point.some _ _ H)
    rw [addOrderOf_eq_prime ht (Point.some_ne_zero H)] at hdv
    exact hdv
  let K := AlgebraicClosure (ZMod q)
  let i := algebraMap (ZMod q) K
  have hd' : (d : K) ≠ 0 := by simpa using (map_ne_zero_iff i i.injective).mpr hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (d : K) two_pos
  let u := Units.mk0 z (show z ≠ 0 from fun h => hd' (by rw [← hz,h]; norm_num))
  let C : VariableChange K := ⟨u,0,0,0⟩
  have hC : C • W.baseChange K = (residueFrey q a b).baseChange K :=
    scale u (show (u : K)^2 = (d : K) from hz)
  have hv : (integralFrey a b).map (algebraMap ℤ (ZMod q)) = residueFrey q a b := by
    ext <;> simp [integralFrey,WeierstrassCurve.map,residueFrey]
  rw [aeval_def,← eval_map,← WeierstrassCurve.map_ΨSq,hv] at hr
  have hx : changeX C (i (d*r)) = i r := by
    simp [changeX,C,show (u : K)^2 = (d : K) from hz]
    field_simp
  have : NeZero (2 : K) := ⟨by
    change ((2 : ℕ) : K) ≠ 0
    exact mt (CharP.cast_eq_zero_iff K q _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩
  have : NeZero (2 : ZMod q) := ⟨by
    change ((2 : ℕ) : ZMod q) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩
  apply (smul_eq_zero_iff_ΨSq (by simp [W,residueFrey]) (by simp [W,residueFrey]) H p).mpr
  apply i.injective
  rw [map_zero,← eval_map_apply,← WeierstrassCurve.map_ΨSq]
  have H' : (W.baseChange K).toAffine.Nonsingular (i (d*r)) (i y) := by
    exact (W.toAffine.map_nonsingular i.injective _ _).mpr H
  apply (smul_eq_zero_iff_ΨSq (by simp [W,residueFrey,WeierstrassCurve.baseChange,WeierstrassCurve.map])
    (by simp [W,residueFrey,WeierstrassCurve.baseChange,WeierstrassCurve.map]) H' p).mp
  apply (changePointBetween C hC).injective
  rw [map_nsmul,map_zero,changePointBetween_some]
  apply (smul_eq_zero_iff_ΨSq _ _ _ p).mpr
  · change (((residueFrey q a b).map i).ΨSq p).eval (changeX C (i (d*r))) = 0
    rw [hx,WeierstrassCurve.map_ΨSq,eval_map_apply,hr,map_zero]
  all_goals simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,residueFrey]

end Mazur9
end
