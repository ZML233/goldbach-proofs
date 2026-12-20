import Conjectures.Goldbach.FnsIrreducibility.Proof002

/- GoodAway -/
section
namespace Mazur8
open WeierstrassCurve hiding IsIntegral
open FNS29 WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical

noncomputable def cubic (A B C : ℤ) : WeierstrassCurve ℚ := ⟨0,A,0,B,C⟩
noncomputable abbrev cubicAffine (A B C : ℤ) := (cubic A B C).toAffine.baseChange (AlgebraicClosure ℚ)
variable {p : ℕ} {A B C : ℤ} {x y : (AlgebraicClosure ℚ)}

theorem cubic_xint (hp : p.Prime) (h : (cubicAffine A B C).Nonsingular x y)
    (ht : p • Point.some x y h = 0) : IsIntegral ℤ ((p : (AlgebraicClosure ℚ))^2 * x) := by
  let V : WeierstrassCurve ℤ := ⟨0,A,0,B,C⟩
  have he : V.map (algebraMap ℤ (AlgebraicClosure ℚ)) = cubicAffine A B C := by
    ext <;> simp [V,cubicAffine,cubic,Affine.baseChange,WeierstrassCurve.map]
  have hq : aeval x (V.ΨSq p) = 0 := by
    rw [aeval_def, ← eval_map, ← V.map_ΨSq, he]
    apply (TorsionCount.smul_eq_zero_iff_ΨSq _ _ h p).mp ht <;>
      simp [cubicAffine,cubic,Affine.baseChange]
  have hr := isIntegral_leadingCoeff_smul (V.ΨSq p) x hq
  rw [V.leadingCoeff_ΨSq (by simp [hp.ne_zero]), Algebra.smul_def,map_pow] at hr
  simpa using hr

theorem cubic_sint (hp : p.Prime) (h : (cubicAffine A B C).Nonsingular x y)
    (ht : p • Point.some x y h = 0) {u v : (AlgebraicClosure ℚ)} (h' : (cubicAffine A B C).Nonsingular u v)
    (ht' : p • Point.some u v h' = 0) {m : (AlgebraicClosure ℚ)}
    (hm : IsIntegral ℤ ((p : (AlgebraicClosure ℚ))^2 * (cubicAffine A B C).addX x u m)) :
    IsIntegral ℤ ((p : (AlgebraicClosure ℚ)) * m) := by
  have h₁ : (cubicAffine A B C).a₁ = 0 := by simp [cubicAffine,cubic,Affine.baseChange]
  have h₂ : (cubicAffine A B C).a₂ = A := by simp [cubicAffine,cubic,Affine.baseChange]
  apply IsIntegral.of_pow (n := 2) (by decide)
  have hi : IsIntegral ℤ ((p : (AlgebraicClosure ℚ))^2 * A) := by
    exact ((isIntegral_natCast p).pow 2).mul (isIntegral_intCast A)
  convert ((hm.add (cubic_xint hp h ht)).add (cubic_xint hp h' ht')).add hi using 1
  simp only [addX,h₁,h₂]
  ring

private theorem iveq {X Y : 𝓞 (AlgebraicClosure ℚ)} (e : (X : (AlgebraicClosure ℚ)) = (Y : (AlgebraicClosure ℚ))) : X = Y :=
  NumberField.RingOfIntegers.coe_injective e

theorem moved_reduction (hp : p.Prime) (hp5 : 5 ≤ p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (h : (cubicAffine A B C).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hn : g x ≠ x) :
    let X : 𝓞 (AlgebraicClosure ℚ) := ⟨_, cubic_xint hp h ht⟩
    let r := Ideal.Quotient.mk I
    3 * (r X)^2 + 2 * A * p^2 * r X + B * p^4 = 0 ∧
      (r X)^3 + A * p^2 * (r X)^2 + B * p^4 * r X + C * p^6 = 0 := by
  have h₁ : (cubicAffine A B C).a₁ = 0 := by simp [cubicAffine,cubic,Affine.baseChange]
  have h₃ : (cubicAffine A B C).a₃ = 0 := by simp [cubicAffine,cubic,Affine.baseChange]
  have h₄ : (cubicAffine A B C).a₄ = B := by simp [cubicAffine,cubic,Affine.baseChange]
  have eq : y^2 = x^3 + A*x^2 + B*x + C := by
    have e := ((cubicAffine A B C).equation_iff x y).mp h.1
    simpa [cubicAffine,cubic,Affine.baseChange,WeierstrassCurve.map] using e
  let X : 𝓞 (AlgebraicClosure ℚ) := ⟨_, cubic_xint hp h ht⟩
  have ey : ((p : (AlgebraicClosure ℚ))^3*y)^2 = (X:(AlgebraicClosure ℚ))^3 + A*p^2*(X:(AlgebraicClosure ℚ))^2 + B*p^4*(X:(AlgebraicClosure ℚ))+C*p^6 := by
    change _ = ((p:(AlgebraicClosure ℚ))^2*x)^3 + A*p^2*((p:(AlgebraicClosure ℚ))^2*x)^2 + B*p^4*((p:(AlgebraicClosure ℚ))^2*x)+C*p^6
    rw [mul_pow,eq]
    ring
  have hy : IsIntegral ℤ ((p : (AlgebraicClosure ℚ))^3*y) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [ey]
    have hi0 := (show IsIntegral ℤ ((X^3 + A*p^2*X^2 + B*p^4*X+C*p^6 : 𝓞 (AlgebraicClosure ℚ)) : (AlgebraicClosure ℚ)) from (X^3 + A*p^2*X^2 + B*p^4*X+C*p^6 : 𝓞 (AlgebraicClosure ℚ)).property)
    simp only [map_add,map_pow,map_mul,map_natCast,map_intCast] at hi0
    exact hi0
  let Y : 𝓞 (AlgebraicClosure ℚ) := ⟨_,hy⟩
  have eqI : Y^2 = X^3 + A*p^2*X^2 + B*p^4*X+C*p^6 := by
    apply iveq
    simp only [map_add,map_pow,map_mul,map_natCast,map_intCast]
    exact ey
  have hG := congrArg (Point.map (W' := (cubic A B C).toAffine) g.toAlgHom) ht
  rw [map_nsmul,Point.map_some,map_zero] at hG
  have hb : p • (Point.map (W' := (cubic A B C).toAffine) g.toAlgHom (Point.some x y h)
      - Point.some x y h) = 0 := by rw [nsmul_sub,← map_nsmul,ht,map_zero,sub_zero]
  rw [Point.map_some,sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne (show g.toAlgHom x ≠ x from hn)] at hb
  let M := (cubicAffine A B C).slope (g x) x (g y) ((cubicAffine A B C).negY x y)
  have hm : IsIntegral ℤ ((p:(AlgebraicClosure ℚ))*M) := cubic_sint hp _ hG h ht (cubic_xint hp _ hb)
  let U : 𝓞 (AlgebraicClosure ℚ) := ⟨_,hm⟩
  have hu : U * (g • X - X) = g • Y + Y := by
    apply iveq
    change (p:(AlgebraicClosure ℚ))*M*(g ((p:(AlgebraicClosure ℚ))^2*x) - (p:(AlgebraicClosure ℚ))^2*x) = g ((p:(AlgebraicClosure ℚ))^3*y)+(p:(AlgebraicClosure ℚ))^3*y
    simp only [M,slope_of_X_ne hn,negY,h₁,h₃,zero_mul,sub_zero,map_mul,map_pow,map_natCast]
    field_simp [sub_ne_zero.mpr hn]
    ring
  have hne : y ≠ (cubicAffine A B C).negY x y := by
    intro hy'
    have htwo : 2 • (Point.some x y h) = 0 := by rw [two_nsmul,Point.add_self_of_Y_eq hy']
    let : Fact p.Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime ht (Point.some_ne_zero h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : (0:ℕ) < 2) (by omega : 2 < p)) (ho ▸ addOrderOf_dvd_of_nsmul_eq_zero htwo)
  have hd : p • (Point.some x y h + Point.some x y h) = 0 := by rw [nsmul_add,ht,zero_add]
  rw [Point.add_self_of_Y_ne hne] at hd
  let N := (cubicAffine A B C).slope x x y y
  have hn' : IsIntegral ℤ ((p:(AlgebraicClosure ℚ))*N) := cubic_sint hp h ht h ht (cubic_xint hp _ hd)
  let V : 𝓞 (AlgebraicClosure ℚ) := ⟨_,hn'⟩
  have hv : V * (2 * Y) = 3 * X^2 + 2*A*p^2*X + B*p^4 := by
    apply iveq
    simp only [map_mul,map_pow,map_natCast,map_intCast,map_ofNat,map_add]
    change (p:(AlgebraicClosure ℚ))*N*(2*(p^3*y)) = 3*(p^2*x)^2 + 2*A*p^2*(p^2*x) + B*p^4
    have h₂ : (cubicAffine A B C).a₂ = A := by simp [cubicAffine,cubic,Affine.baseChange]
    simp only [N,slope_of_Y_ne rfl hne,h₁,h₂,h₄,zero_mul,sub_zero]
    have hden : 2*y = y - (cubicAffine A B C).negY x y := by simp only [negY,h₁,h₃];ring
    rw [show 2*((p:(AlgebraicClosure ℚ))^3*y) = p^3*(y - (cubicAffine A B C).negY x y) by rw [← hden];ring]
    field_simp [sub_ne_zero.mpr hne]
  let r := Ideal.Quotient.mk I
  have h2' : (2 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa [map_ofNat] using mt Ideal.Quotient.eq_zero_iff_mem.mp h2
  have ry : r Y = 0 := by
    have e := congrArg r hu
    rw [map_mul,map_sub,map_add,show r (g • X) = r X from Ideal.Quotient.eq.mpr (hg X),
      show r (g • Y) = r Y from Ideal.Quotient.eq.mpr (hg Y),sub_self,mul_zero,← two_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left h2'
  have e := congrArg r hv
  simp only [map_mul,ry,mul_zero,map_add,map_pow,map_ofNat,map_intCast,map_natCast] at e
  have f := congrArg r eqI
  simp only [map_mul,ry,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    map_add,map_pow,map_intCast,map_natCast] at f
  exact ⟨e.symm,f.symm⟩

variable {a b c : ℤ}

noncomputable abbrev FreyAffine (a b : ℤ) := (frey a b).toAffine.baseChange (AlgebraicClosure ℚ)

theorem frey_cubic (a b : ℤ) : frey a b = cubic 0 (3*b) (-2*a) := by
  simp [frey,cubic]

private theorem no_good_root {R : Type*} [CommRing R] [IsDomain R]
    (he : a^2 + b^3 = c^p) (h2' : (2 : R) ≠ 0) (h3' : (3 : R) ≠ 0)
    (hp' : (p : R) ≠ 0) (hc' : (c : R) ≠ 0) (z : R)
    (ef : 3*z^2+2*(↑(0:ℤ):R)*p^2*z+↑(3*b)*p^4 = 0 ∧
      z^3+↑(0:ℤ)*p^2*z^2+↑(3*b)*p^4*z+↑(-2*a)*p^6=0) : False := by
  obtain ⟨e,f⟩ := ef
  simp only [Int.cast_zero,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at e f
  have ex : z ^ 2 = -(b : R) * p^4 := by
    apply mul_left_cancel₀ h3'
    linear_combination e
  have ax : (a : R)*p^6 = -(z)^3 := by
    apply mul_left_cancel₀ h2'
    linear_combination -f + 3*(z)*ex
  apply mul_ne_zero (pow_ne_zero p hc') (pow_ne_zero 12 hp')
  have he' : (a : R)^2 + b^3 = c^p := by simpa using congrArg (Int.castRingHom (R)) he
  rw [← he',show ((a:R)^2+b^3)*p^12=(a*p^6)^2-(-b*p^4)^3 by ring,ax,← ex]
  ring

theorem frey_good_fixed (hp : p.Prime) (hp5 : 5 ≤ p) (he : a^2 + b^3 = c^p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (hc : (c : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (h : (cubicAffine 0 (3*b) (-2*a)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) : g x = x := by
  by_contra hn
  have h2' : (2 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa [map_ofNat] using mt Ideal.Quotient.eq_zero_iff_mem.mp h2
  have h3' : (3 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa [map_ofNat] using mt Ideal.Quotient.eq_zero_iff_mem.mp h3
  have hp' : (p : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa using mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  have hc' : (c : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa using mt Ideal.Quotient.eq_zero_iff_mem.mp hc
  exact no_good_root he h2' h3' hp' hc' _ (moved_reduction hp hp5 I h2 g hg h ht hn)

theorem good_away_square (hp : p.Prime) (hp5 : 5 ≤ p) (he : a^2 + b^3 = c^p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (hc : (c : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  revert P
  rw [frey_cubic]
  intro P hn ht hm
  let : Fact p.Prime := ⟨hp⟩
  have ho : addOrderOf P = p := addOrderOf_eq_prime ht hn
  have heq (n : ℤ) : (m : ZMod p) = n ↔ m • P = n • P := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← ho, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,
      eq_comm]
  have hs : m • P = P ∨ m • P = -P := by
    rw [← hm]
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      have hx := frey_good_fixed hp hp5 he I hi h2 h3 hc g hg h ht
      rw [Point.map_some,Point.neg_some,Point.some.injEq,Point.some.injEq]
      have hh := (WeierstrassCurve.Affine.baseChange_nonsingular (cubic 0 (3*b) (-2*a)).toAffine
        (RingHom.injective g.toAlgHom.toRingHom) x y).mpr h
      exact (Y_eq_of_X_eq hh.1 h.1 hx).imp (fun z => ⟨hx,z⟩) (fun z => ⟨hx,z⟩)
  rcases hs with hs|hs
  · rw [(heq 1).mpr (by simpa using hs), Int.cast_one, one_pow]
  · rw [(heq (-1)).mpr (by simpa using hs)]
    norm_num

def BadSignature (p : ℕ) (a b c : ℤ) : Prop :=
  ∀ P : GeometricPoint (frey a b), P ≠ 0 → p • P = 0 →
    (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) →
    ∀ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal → (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I → (6 * c : 𝓞 (AlgebraicClosure ℚ)) ∈ I →
      ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P →
        (m : ZMod p) ^ 12 = 1

theorem signature_away (hp : p.Prime) (hp5 : 5 ≤ p) (he : a^2 + b^3 = c^p)
    (hbad : BadSignature p a b c) : SignatureAway p (frey a b) := by
  intro P hn ht hs I hI hi g hg m hm
  by_cases h : (6 * c : 𝓞 (AlgebraicClosure ℚ)) ∈ I
  · exact hbad P hn ht hs I hI hi h g hg m hm
  have h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I := by
    intro hh
    apply h
    rw [show (6 : 𝓞 (AlgebraicClosure ℚ)) = 2 * 3 by norm_num]
    exact I.mul_mem_right _ (I.mul_mem_right _ hh)
  have h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∉ I := by
    intro hh
    apply h
    rw [show (6 : 𝓞 (AlgebraicClosure ℚ)) = 2 * 3 by norm_num]
    exact I.mul_mem_right _ (I.mul_mem_left _ hh)
  have hc : (c : 𝓞 (AlgebraicClosure ℚ)) ∉ I := fun hh => h (I.mul_mem_left _ hh)
  rw [show 12 = 2 * 6 by rfl, pow_mul,
    good_away_square hp hp5 he I hi h2 h3 hc g hg P hn ht m hm, one_pow]

end Mazur8
end
