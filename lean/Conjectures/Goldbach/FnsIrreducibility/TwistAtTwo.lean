import Conjectures.Goldbach.FnsIrreducibility.Proof002
import Conjectures.Goldbach.FnsTwistsAtTwo.FiniteInertia

/- OddTwist -/
section
namespace Mazur8
open FNS29
open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

private abbrev TwistField := AlgebraicClosure ℚ

theorem SignatureLine.of_congruent {p : ℕ} {E F : WeierstrassCurve ℚ} (h : SignatureLine p E)
    (hc : TorsionCongruent p E F) : SignatureLine p F := by
  obtain ⟨ζ,hζ,P,hn,hp,hs⟩ := h
  obtain ⟨u, hu, he⟩ := hc
  let Q : torsion p E := ⟨P, by
    change (p : ℤ) • P = 0
    rwa [natCast_zsmul]⟩
  refine ⟨ζ,hζ,(u Q).val, ?_, ?_, ?_⟩
  · intro hz
    have hz' : u Q = u 0 := by rw [map_zero]; exact Subtype.ext hz
    exact hn (congrArg Subtype.val (hu.injective hz'))
  · rw [← natCast_zsmul]
    exact (u Q).property
  · intro g
    obtain ⟨m,hm,hpow⟩ := hs g
    have hQ : torsionAction p E g Q = m • Q := Subtype.ext hm
    have huQ := he g Q
    rw [hQ, map_zsmul] at huQ
    exact ⟨m, congrArg Subtype.val huQ.symm,hpow⟩

theorem SignatureLine.frey_twist {p : ℕ} {a b : ℤ} (hs : SignatureLine p (frey a b))
    {d : ℤ} (hd : d ≠ 0) : SignatureLine p (freyCurve a b d) := by
  rw [show frey a b = freyCurve a b 1 by ext <;> simp [frey, freyCurve]] at hs
  obtain ⟨ζ,hζ,P,hn,hp,hP⟩ := hs
  have hd' : (d : TwistField) ≠ 0 := by exact_mod_cast hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : TwistField)⁻¹) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact inv_ne_zero hd' hz.symm
  let u := Units.mk0 z hz₀
  have hu : (u : TwistField) ^ 2 * (d : TwistField) = ((1 : ℤ) : TwistField) := by
    rw [Int.cast_one, show (u : TwistField) ^ 2 = _ from hz, inv_mul_cancel₀ hd']
  let e := freyTwistPointEquiv a b u hu
  refine ⟨ζ,hζ,e P, fun h => hn (e.injective (h.trans e.map_zero.symm)), ?_, ?_⟩
  · rw [← map_nsmul, hp, map_zero]
  · intro g
    obtain ⟨m,hm,hpow⟩ := hP g
    have hsq : g (u : TwistField) ^ 2 = (u : TwistField) ^ 2 := by
      change g z ^ 2 = z ^ 2
      rw [← map_pow, hz, map_inv₀, map_intCast]
    have heq := (congrArg e hm).trans (map_zsmul e m P)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨m,(freyTwistPointEquiv_intertwines_fixed a b u hu g h P).symm.trans heq,hpow⟩
    · have he := (freyTwistPointEquiv_intertwines_neg a b u hu g h P).symm.trans heq
      refine ⟨-m,(neg_eq_iff_eq_neg.mp he).trans (neg_smul m (e P)).symm,?_⟩
      simpa only [Int.cast_neg,(by decide : Even 12).neg_pow] using hpow

theorem signature_good_twist {p : ℕ} {a b : ℤ} (ha : a % 2 = 1) (hb : (4 : ℤ) ∣ b)
    (hs : SignatureLine p (frey a b)) :
    ∃ A B : ℤ, (2 ∣ A ↔ (8 : ℤ) ∣ b) ∧ SignatureLine p (goodCurve A B) := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨δ, hδ, hm⟩ : ∃ δ : ℤ, δ ^ 2 = 1 ∧ (4 : ℤ) ∣ δ ^ 3 * a + 1 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
    · exact ⟨-1, by decide, by norm_num; omega⟩
    · exact ⟨1, by decide, by norm_num; omega⟩
  obtain ⟨m,hm⟩ := hm
  have hd : 2 * δ ≠ 0 :=
    mul_ne_zero (by decide) (fun h => by rw [h] at hδ; norm_num at hδ)
  have hc : scaleTwo 0 0 4 • freyCurve a b (2 * δ) = goodCurve (3 * k) (-m) := by
    rw [good_model_change a b δ k m (by rw [hδ, one_mul, hk]) hm]
    ext <;> simp [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  refine ⟨3 * k, -m, by omega, ?_⟩
  rw [← hc]
  exact (hs.frey_twist hd).of_congruent (rational_change_torsion_congruent _ _ _)

theorem odd_no_signature {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) {a b c : ℤ}
    (ha : a ≠ 0) (he : a^2 + b^3 = c^p) (ho : c % 2 = 1) :
    ¬ SignatureLine p (frey a b) := by
  intro hs
  have hb := four_dvd_of_odd_base hp (by omega) ha he ho hs.stable
  have ha' : a % 2 = 1 := by
    have := parity_of_odd_sum (odd_sum_of_odd_c he ho)
    omega
  obtain ⟨_,_,_,h⟩ := signature_good_twist ha' hb hs
  exact no_signature_good hp hp17 h

theorem odd_no_line_of_signature {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) {a b c : ℤ}
    (ha : a ≠ 0) (he : a^2 + b^3 = c^p) (ho : c % 2 = 1)
    (hsig : SignatureAtTwo p (frey a b)) : ¬ Stable p (frey a b) :=
  fun hs => odd_no_signature hp hp17 ha he ho (hsig.line hs)

end Mazur8
end
/- TwoInertia -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in

theorem residue_at_two (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) :
    ∃ V : ValuationSubring (AlgebraicClosure ℚ), V.valuation 2 < 1 ∧
      ∀ x : (AlgebraicClosure ℚ), V.valuation x ≤ 1 → V.valuation (g x - x) < 1 := by
  let A : Subring (AlgebraicClosure ℚ) := (integralClosure ℤ (AlgebraicClosure ℚ)).toSubring
  obtain ⟨V,_,hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) I
    Ideal.IsPrime.ne_top'
  let v := V.valuation
  have hv (z : 𝓞 (AlgebraicClosure ℚ)) (hz : z ∈ I) : v (z : (AlgebraicClosure ℚ)) < 1 :=
    V.mem_nonunits_iff.mp (hV ⟨z,hz,rfl⟩)
  have hv2 : v 2 < 1 := by simpa only [map_ofNat] using hv 2 h2
  refine ⟨V,hv2,fun x hx => ?_⟩
  let M := (FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))).toIntermediateField
  let y : M := ⟨x,FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp)⟩
  let : NumberField M := NumberField.of_module_finite ℚ M
  let w := v.comap (algebraMap M (AlgebraicClosure ℚ))
  have hw2 : w 2 < 1 := by simpa only [w, Valuation.comap_apply,map_ofNat] using hv2
  let f := AlgEquiv.restrictNormalHom M g
  have hf : f ∈ (valuationPrime w).inertia (M ≃ₐ[ℚ] M) := by
    apply Ideal.mem_inertia.mpr
    intro z
    apply (mem_valuationPrime w _).mpr
    let Z := algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) z
    have h := hv _ (hg Z)
    have e : algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) (f • z) = g • Z :=
      NumberField.RingOfIntegers.coe_injective (AlgEquiv.restrictNormal_commutes g M (z : M))
    rw [show w = _ from rfl,Valuation.comap_apply,
      ← IsScalarTower.algebraMap_apply (𝓞 M) M (AlgebraicClosure ℚ),
      IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ),map_sub (algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ))),e]
    exact h
  have hh := (mem_valuationPrime_inertia_iff w hw2 f).mp hf y (show w y ≤ 1 from hx)
  have hy : algebraMap M (AlgebraicClosure ℚ) (f y) = g x := AlgEquiv.restrictNormal_commutes g M y
  simpa only [w,v, Valuation.comap_apply, map_sub, hy, show algebraMap M (AlgebraicClosure ℚ) y = x from rfl] using hh
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in

private theorem good_fixed
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v (2 : (AlgebraicClosure ℚ)) < 1)
    {p : ℕ} (hp : Odd p) (g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) (hres : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    {A B : ℤ} (P : torsion p (goodCurve A B)) : torsionAction p (goodCurve A B) g P = P := by
  let W := ((goodCurve A B).baseChange (AlgebraicClosure ℚ)).toAffine
  let F := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  apply Subtype.ext
  change F P.val = P.val
  cases hP : P.val with
  | zero => exact map_zero F
  | some x y h =>
    have hPt : p • Point.some x y h = 0 := by
      rw [← hP]
      simpa only [natCast_zsmul] using (show (p : ℤ) • P.val = 0 from P.property)
    obtain ⟨hx, hy⟩ := good_coords_integral v h2 hp h hPt
    obtain ⟨hG, hF⟩ : ∃ hG : W.Nonsingular (g x) (g y),
        F (Point.some x y h) = Point.some (g x) (g y) hG := by
      dsimp only [F]
      rw [Point.map_some]
      exact ⟨_, rfl⟩
    have hKillG : p • Point.some (g x) (g y) hG = 0 := by
      rw [← hF, ← map_nsmul, hPt, map_zero]
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ :
        v W.a₁ < 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ = 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
      norm_num [W, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, intCast_valuation_le_one v]
    rw [hF]
    exact odd_torsion_eq_of_close v hp h2 ha₁ ha₂ ha₃ ha₄ ha₆ hG h hKillG hPt
      (hres x hx) (hres y hy)

variable {p : ℕ} {a b c : ℤ}
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in

theorem twist_inertia_sign (hp : Odd p) (ha : a % 2 = 1) (hb : (4 : ℤ) ∣ b)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (ht : p • P = 0) :
    Point.map (W' := (frey a b).toAffine) g.toAlgHom P = P ∨
    Point.map (W' := (frey a b).toAffine) g.toAlgHom P = -P := by
  obtain ⟨V,hv2,hr⟩ := residue_at_two I h2 g hg
  obtain ⟨k, hk⟩ := hb
  obtain ⟨δ, hδ, hm⟩ : ∃ δ : ℤ, δ ^ 2 = 1 ∧ (4 : ℤ) ∣ δ ^ 3 * a + 1 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
    · exact ⟨-1, by decide, by norm_num; omega⟩
    · exact ⟨1, by decide, by norm_num; omega⟩
  obtain ⟨m,hm⟩ := hm
  let d := 2 * δ
  have hd : d ≠ 0 :=
    mul_ne_zero (by decide) (fun h => by rw [h] at hδ; norm_num at hδ)
  have hc : scaleTwo 0 0 4 • freyCurve a b d = goodCurve (3 * k) (-m) := by
    unfold d
    rw [good_model_change a b δ k m (by rw [hδ, one_mul, hk]) hm]
    ext <;> simp [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  obtain ⟨f, hf, hfeq⟩ : TorsionCongruent p (freyCurve a b d) (goodCurve (3*k) (-m)) := by
    rw [← hc]
    exact rational_change_torsion_congruent p _ _
  have hfix (R : GeometricPoint (freyCurve a b d)) (hR : p • R = 0) :
      Point.map (W' := (freyCurve a b d).toAffine) g.toAlgHom R = R := by
    let Q : torsion p (freyCurve a b d) := ⟨R,by
      change (p:ℤ) • R = 0
      rwa [natCast_zsmul]⟩
    have hQ : torsionAction p (freyCurve a b d) g Q = Q := by
      apply hf.injective
      rw [hfeq, good_fixed V.valuation hv2 hp g hr (f Q)]
    exact congrArg Subtype.val hQ
  revert P
  rw [show frey a b = freyCurve a b 1 by ext <;> simp [frey, freyCurve]]
  intro P ht
  have hd' : (d : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : (AlgebraicClosure ℚ))⁻¹) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact inv_ne_zero hd' hz.symm
  let u := Units.mk0 z hz₀
  have hu : (u : (AlgebraicClosure ℚ)) ^ 2 * (d : (AlgebraicClosure ℚ)) = ((1 : ℤ) : (AlgebraicClosure ℚ)) := by
    rw [Int.cast_one, show (u : (AlgebraicClosure ℚ)) ^ 2 = _ from hz, inv_mul_cancel₀ hd']
  let e := freyTwistPointEquiv a b u hu
  have he := hfix (e P) (by rw [← map_nsmul, ht, map_zero])
  have hsq : g (u : (AlgebraicClosure ℚ)) ^ 2 = (u : (AlgebraicClosure ℚ)) ^ 2 := by
    change g z ^ 2 = z ^ 2
    rw [← map_pow, hz, map_inv₀, map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact Or.inl (e.injective ((freyTwistPointEquiv_intertwines_fixed a b u hu g h P).trans he))
  · refine Or.inr (e.injective ?_)
    rw [map_neg]
    exact (freyTwistPointEquiv_intertwines_neg a b u hu g h P).trans (congrArg Neg.neg he)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in

theorem frey_two_square (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0)
    (he : a^2 + b^3 = c^p) (ho : c % 2 = 1)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ u : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) u.toAlgHom P = m • P)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  have hb := four_dvd_of_odd_base hp hp5 ha he ho ⟨P,hn,ht,hs⟩
  have ha' : a % 2 = 1 := by
    have := parity_of_odd_sum (odd_sum_of_odd_c he ho)
    omega
  have hsign := twist_inertia_sign (hp.odd_of_ne_two (by omega)) ha' hb I h2 g hg P ht
  rw [hm] at hsign
  let : Fact p.Prime := ⟨hp⟩
  have hord : addOrderOf P = p := addOrderOf_eq_prime ht hn
  have heq (n : ℤ) : (m : ZMod p) = n ↔ m • P = n • P := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← hord, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,
      eq_comm]
  rcases hsign with h|h
  · rw [(heq 1).mpr (by simpa using h), Int.cast_one, one_pow]
  · rw [(heq (-1)).mpr (by simpa using h)]
    norm_num

end Mazur8
end
