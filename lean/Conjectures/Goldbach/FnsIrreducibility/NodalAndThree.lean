import Conjectures.Goldbach.FnsIrreducibility.GoodAway

/- NodalAway -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical

variable {p : ℕ} {A B C : ℤ} {x y : (AlgebraicClosure ℚ)}

private theorem periodic (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (y : (AlgebraicClosure ℚ)) : ∃ n : ℕ, 0 < n ∧ (g^n) y = y := by
  let M := (FiniteGaloisIntermediateField.adjoin ℚ ({y} : Set (AlgebraicClosure ℚ))).toIntermediateField
  let z : M := ⟨y,FiniteGaloisIntermediateField.subset_adjoin ℚ {y} (by simp)⟩
  let f := AlgEquiv.restrictNormalHom M g
  refine ⟨orderOf f, orderOf_pos f, ?_⟩
  have h : AlgEquiv.restrictNormalHom M (g ^ orderOf f) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one f
  have e := AlgEquiv.restrictNormal_commutes (g ^ orderOf f) M z
  change algebraMap M (AlgebraicClosure ℚ) ((AlgEquiv.restrictNormalHom M (g ^ orderOf f)) z) = _ at e
  rw [h,AlgEquiv.one_apply] at e
  exact e.symm

theorem same_residue_zero (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (A B : 𝓞 (AlgebraicClosure ℚ)) (hy : y ≠ 0) (h : (A : (AlgebraicClosure ℚ)) * g y = B * y) :
    Ideal.Quotient.mk I A = 0 ↔ Ideal.Quotient.mk I B = 0 := by
  let r := Ideal.Quotient.mk I
  have aux (n : ℕ) : ∃ U V : 𝓞 (AlgebraicClosure ℚ), r U = r A ^ n ∧ r V = r B ^ n ∧
      (U : (AlgebraicClosure ℚ)) * (g ^ n) y = V * y := by
    induction n with
    | zero => exact ⟨1,1,by simp,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨U,V,hU,hV,e⟩ := ih
      refine ⟨(g • U)*A,(g • V)*B,?_,?_,?_⟩
      · rw [map_mul,show r (g • U) = r U from Ideal.Quotient.eq.mpr (hg U),hU,pow_succ]
      · rw [map_mul,show r (g • V) = r V from Ideal.Quotient.eq.mpr (hg V),hV,pow_succ]
      have e' := congrArg g e
      rw [map_mul,map_mul] at e'
      rw [pow_succ',AlgEquiv.mul_apply]
      change g (U : (AlgebraicClosure ℚ)) * A * g ((g ^ n) y) = g (V : (AlgebraicClosure ℚ)) * B * y
      linear_combination (A : (AlgebraicClosure ℚ))*e' + g (V : (AlgebraicClosure ℚ))*h
  obtain ⟨n,hn,he⟩ := periodic g y
  obtain ⟨U,V,hU,hV,e⟩ := aux n
  rw [he] at e
  have e' : U = V := NumberField.RingOfIntegers.coe_injective (mul_right_cancel₀ hy e)
  change r A = 0 ↔ r B = 0
  rw [← pow_eq_zero_iff hn.ne' (a := r A),← hU,e',hV,pow_eq_zero_iff hn.ne']

theorem line_moved (hp : p.Prime)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (h : (cubicAffine A B C).Nonsingular x y) (ht : p • Point.some x y h = 0)
    {m : ℤ} (hm : (m : ZMod p)^2 ≠ 1)
    (he : Point.map (W' := (cubic A B C).toAffine) g.toAlgHom (Point.some x y h) =
      m • Point.some x y h) : g x ≠ x := by
  let : Fact p.Prime := ⟨hp⟩
  intro hx
  have ho := addOrderOf_eq_prime ht (Point.some_ne_zero h)
  have heq (n : ℤ) : (m : ZMod p) = n ↔ m • Point.some x y h = n • Point.some x y h := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,← ho,addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,eq_comm]
  have hs : m • Point.some x y h = Point.some x y h ∨
      m • Point.some x y h = -Point.some x y h := by
    rw [← he,Point.map_some,Point.neg_some,Point.some.injEq,Point.some.injEq]
    have hh := (WeierstrassCurve.Affine.baseChange_nonsingular (cubic A B C).toAffine
      (RingHom.injective g.toAlgHom.toRingHom) x y).mpr h
    exact (Y_eq_of_X_eq hh.1 h.1 hx).imp (fun z => ⟨hx,z⟩) (fun z => ⟨hx,z⟩)
  apply hm
  rcases hs with hs|hs
  · rw [(heq 1).mpr (by simpa using hs),Int.cast_one,one_pow]
  · rw [(heq (-1)).mpr (by simpa using hs)]
    norm_num

set_option maxHeartbeats 550000 in
private theorem nodal_point (hp : p.Prime) (hp5 : 5 ≤ p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (hdisc : (A:𝓞 (AlgebraicClosure ℚ) ⧸ I)^2 - 3*B ≠ 0)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (h : (cubicAffine A B C).Nonsingular x y) (ht : p • Point.some x y h = 0) (m : ℤ)
    (he : Point.map (W' := (cubic A B C).toAffine) g.toAlgHom (Point.some x y h) =
      m • Point.some x y h) : (m : ZMod p)^2 = 1 := by
  by_contra hm
  let W := cubicAffine A B C
  let X : 𝓞 (AlgebraicClosure ℚ) := ⟨_,cubic_xint hp h ht⟩
  let r := Ideal.Quotient.mk I
  have hn := line_moved hp g h ht hm he
  obtain ⟨ex,ax⟩ := moved_reduction hp hp5 I h2 g hg h ht hn
  let D : 𝓞 (AlgebraicClosure ℚ) ⧸ I := ((A:𝓞 (AlgebraicClosure ℚ) ⧸ I)^2 - 3*B)*p^4
  have hp' : (p : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa using mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  have hD : D ≠ 0 := mul_ne_zero hdisc (pow_ne_zero _ hp')
  have hx : 3 * r X + A*p^2 ≠ 0 := by
    have e : (3 * r X + A*p^2)^2 = D := by unfold D; linear_combination 3*ex
    exact fun hh => hD (by rw [← e,hh,zero_pow two_ne_zero])
  have h2' : (2 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa [map_ofNat] using mt Ideal.Quotient.eq_zero_iff_mem.mp h2
  let f := Point.map (W' := (cubic A B C).toAffine) g.toAlgHom
  have unique {u v : (AlgebraicClosure ℚ)} (h' : W.Nonsingular u v)
      (ht' : p • Point.some u v h' = 0) (he' : f (Point.some u v h') = m • Point.some u v h') :
      r (⟨_,cubic_xint hp h' ht'⟩ : 𝓞 (AlgebraicClosure ℚ)) = r X := by
    have hn' := line_moved hp g h' ht' hm he'
    obtain ⟨eq,aq⟩ := moved_reduction hp hp5 I h2 g hg h' ht' hn'
    apply mul_left_cancel₀ (mul_ne_zero h2' hD)
    let Z : 𝓞 (AlgebraicClosure ℚ) := ⟨_,cubic_xint hp h' ht'⟩
    unfold D
    linear_combination (A*p^2 + 3*r Z)*eq - 9*aq - (A*p^2 + 3*r X)*ex + 9*ax
  have h₁ : W.a₁ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₂ : W.a₂ = A := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₃ : W.a₃ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have slope (t u : (AlgebraicClosure ℚ)) (h' : W.Nonsingular (W.addX (g x) x t) u)
      (ht' : p • Point.some _ _ h' = 0) (he' : f (Point.some _ _ h') = m • Point.some _ _ h') :
      ∃ U : 𝓞 (AlgebraicClosure ℚ), (U:(AlgebraicClosure ℚ)) = p*t ∧ r U ^ 2 = 3 * r X + A*p^2 := by
    have hG := congrArg f ht
    unfold f at hG
    rw [map_nsmul,Point.map_some,map_zero] at hG
    let U : 𝓞 (AlgebraicClosure ℚ) := ⟨_,cubic_sint hp _ hG h ht (m := t) (cubic_xint hp h' ht')⟩
    refine ⟨U,rfl,?_⟩
    let Z : 𝓞 (AlgebraicClosure ℚ) := ⟨_,cubic_xint hp h' ht'⟩
    have eu : U^2 = Z + g • X + X + A*p^2 := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [map_pow,map_add,map_add,map_add,map_mul,map_intCast,map_pow,map_natCast]
      change ((p:(AlgebraicClosure ℚ))*t)^2 = p^2 * W.addX (g x) x t + g ((p:(AlgebraicClosure ℚ))^2*x) + p^2*x + A*p^2
      simp only [map_mul,map_pow,map_natCast,addX,h₁,h₂]
      ring
    rw [← map_pow,eu,map_add,map_add,map_add,map_mul,map_intCast,map_pow,map_natCast,show r (g • X) = r X from Ideal.Quotient.eq.mpr (hg X),
      show r Z = r X from unique h' ht' he']
    ring
  let P := Point.some x y h
  have eP : f P = m • P := he
  have eP' : p • f P = 0 := by rw [← map_nsmul,show p • P = 0 from ht,map_zero]
  have pa : p • (f P + P) = 0 ∧ f (f P + P) = m • (f P + P) := by
    rw [nsmul_add,eP',show p • P = 0 from ht,zero_add,map_add,eP,map_zsmul,smul_add,eP]
    exact ⟨rfl,rfl⟩
  have ps : p • (f P - P) = 0 ∧ f (f P - P) = m • (f P - P) := by
    rw [nsmul_sub,eP',show p • P = 0 from ht,sub_zero,map_sub,eP,map_zsmul,smul_sub,eP]
    exact ⟨rfl,rfl⟩
  have hn' : g.toAlgHom x ≠ x := hn
  unfold f P at pa ps
  rw [Point.map_some,Point.add_of_X_ne hn'] at pa
  rw [Point.map_some,sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hn'] at ps
  obtain ⟨U,hu,ru⟩ := slope (W.slope (g x) x (g y) (W.negY x y)) _ _ ps.1 ps.2
  obtain ⟨V,hv,rv⟩ := slope (W.slope (g x) x (g y) y) _ _ pa.1 pa.2
  have hy : y ≠ 0 := by
    intro e
    have hy' : y = W.negY x y := by simp only [negY,h₁,h₃,e,zero_mul,sub_zero,neg_zero]
    have htwo : 2 • P = 0 := by unfold P; rw [two_nsmul,Point.add_self_of_Y_eq hy']
    let : Fact p.Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime ht (Point.some_ne_zero h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : (0:ℕ) < 2) (by omega : 2 < p))
      (ho ▸ addOrderOf_dvd_of_nsmul_eq_zero htwo)
  have hu' : ((U-V : 𝓞 (AlgebraicClosure ℚ)):(AlgebraicClosure ℚ)) * g y = ((U+V : 𝓞 (AlgebraicClosure ℚ)):(AlgebraicClosure ℚ)) * y := by
    change ((U:(AlgebraicClosure ℚ))-V) * g y = ((U:(AlgebraicClosure ℚ))+V) * y
    simp only [hu,hv,slope_of_X_ne hn,negY,h₁,h₃,zero_mul,sub_zero]
    ring
  have hz : r U - r V = 0 ↔ r U + r V = 0 := by
    simpa only [map_sub,map_add] using same_residue_zero I g hg (U-V) (U+V) hy hu'
  have hd : (r U - r V) * (r U + r V) = 0 := by
    linear_combination ru - rv
  have hl := (mul_eq_zero.mp hd).elim id hz.mpr
  have hu0 := hz.mp hl
  rw [← sub_eq_zero.mp hl, ← two_mul] at hu0
  rw [(mul_eq_zero.mp hu0).resolve_left h2',zero_pow two_ne_zero] at ru
  exact hx ru.symm

theorem cubic_square (hp : p.Prime) (hp5 : 5 ≤ p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (hdisc : (A:𝓞 (AlgebraicClosure ℚ) ⧸ I)^2 - 3*B ≠ 0)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (cubic A B C)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (cubic A B C).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h => exact nodal_point hp hp5 I hi h2 hdisc g hg h ht m hm

variable {a b c : ℤ}
theorem nodal_square (hp : p.Prime) (hp5 : 5 ≤ p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (hb : (b : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  revert P
  rw [frey_cubic]
  intro P hn ht hm
  refine cubic_square hp hp5 I hi h2 ?_ g hg P hn ht m hm
  have h3' : (3 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa [map_ofNat] using mt Ideal.Quotient.eq_zero_iff_mem.mp h3
  have hb' : (b : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by simpa using mt Ideal.Quotient.eq_zero_iff_mem.mp hb
  simp [h3',hb']

theorem frey_away_square (hp : p.Prime) (hp5 : 5 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsPrime] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  by_cases hc : (c : 𝓞 (AlgebraicClosure ℚ)) ∈ I
  · have hb : (b : 𝓞 (AlgebraicClosure ℚ)) ∉ I := by
      intro h
      let r := Int.castRingHom (𝓞 (AlgebraicClosure ℚ) ⧸ I)
      have hc' : (c : 𝓞 (AlgebraicClosure ℚ) ⧸ I) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hc
      have hb' : (b : 𝓞 (AlgebraicClosure ℚ) ⧸ I) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h
      have ha : (a : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ^ 2 = 0 := by
        simpa [r,hb',hc',hp.ne_zero] using congrArg r he
      have hcop := (Int.isCoprime_iff_nat_coprime.mpr cop).map r
      have ha' : r a = 0 := (pow_eq_zero_iff two_ne_zero).mp ha
      have hb'' : r b = 0 := hb'
      obtain ⟨u,v,huv⟩ := hcop
      simp [ha',hb''] at huv
    exact nodal_square hp hp5 I hi h2 h3 hb g hg P hn ht m hm
  exact good_away_square hp hp5 he I hi h2 h3 hc g hg P hn ht m hm

def PowerSmall (d p : ℕ) (a b : ℤ) : Prop :=
  ∀ P : GeometricPoint (frey a b), P ≠ 0 → p • P = 0 →
    (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) →
    ∀ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal → ((2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I ∨ (3 : 𝓞 (AlgebraicClosure ℚ)) ∈ I) →
      ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P →
        (m : ZMod p) ^ d = 1

theorem power_away_of_small {d : ℕ} (hd : 2 ∣ d) (hp : p.Prime) (hp5 : 5 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hsmall : PowerSmall d p a b) : PowerAway d p (frey a b) := by
  intro P hn ht hs I hI hi g hg m hm
  by_cases h : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I ∨ (3 : 𝓞 (AlgebraicClosure ℚ)) ∈ I
  · exact hsmall P hn ht hs I hI h g hg m hm
  obtain ⟨h2,h3⟩ := not_or.mp h
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul, frey_away_square hp hp5 cop he I hi h2 h3 g hg P hn ht m hm,
    one_pow]

abbrev SignatureSmall := PowerSmall 12

theorem signature_away_of_small (hp : p.Prime) (hp5 : 5 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hsmall : SignatureSmall p a b) : SignatureAway p (frey a b) :=
  power_away_of_small (by decide : 2 ∣ 12) hp hp5 cop he hsmall

end Mazur8
end
/- ThreeAway -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical

variable {p : ℕ} {a b c d : ℤ}

private noncomputable def atThree (a b : ℤ) (u : (AlgebraicClosure ℚ)ˣ) : VariableChange (AlgebraicClosure ℚ) :=
  ⟨u,(a:(AlgebraicClosure ℚ))/b,0,0⟩

private theorem change_three (hb : (b:(AlgebraicClosure ℚ)) ≠ 0) (u : (AlgebraicClosure ℚ)ˣ) (hu : (u:(AlgebraicClosure ℚ))^2 = 3 / (b:(AlgebraicClosure ℚ))^2)
    (hd : a^2+b^3 = 27*d) :
    atThree a b u • ((frey a b).baseChange (AlgebraicClosure ℚ)) =
      (cubic (a*b) (9*b^2*d) (a*b^3*d)).baseChange (AlgebraicClosure ℚ) := by
  have hd' : (a:(AlgebraicClosure ℚ))^2+b^3 = 27*d := by exact_mod_cast hd
  ext <;> simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,atThree,frey,cubic,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    Units.val_inv_eq_inv_val,inv_pow]
  · rw [hu]
    field_simp
  · rw [show (u:(AlgebraicClosure ℚ))^4 = (3 / (b:(AlgebraicClosure ℚ))^2)^2 by rw [← hu,←pow_mul]]
    field_simp
    ring_nf
    linear_combination hd'
  · rw [show (u:(AlgebraicClosure ℚ))^6 = (3 / (b:(AlgebraicClosure ℚ))^2)^3 by rw [← hu,←pow_mul]]
    field_simp
    ring_nf
    linear_combination (a:(AlgebraicClosure ℚ))*hd'

private theorem change_three_map {u : (AlgebraicClosure ℚ)ˣ}
    (hu : (u:(AlgebraicClosure ℚ))^2 = 3 / (b:(AlgebraicClosure ℚ))^2)
    (he : atThree a b u • ((frey a b).baseChange (AlgebraicClosure ℚ)) =
      (cubic (a*b) (9*b^2*d) (a*b^3*d)).baseChange (AlgebraicClosure ℚ))
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (P : GeometricPoint (frey a b)) :
    let T := changePointBetween _ he
    let f := Point.map (W' := (cubic (a*b) (9*b^2*d) (a*b^3*d)).toAffine) g.toAlgHom
    let Q := Point.map (W' := (frey a b).toAffine) g.toAlgHom P
    f (T P) = T Q ∨ f (T P) = -(T Q) := by
  have hgu : (g (u:(AlgebraicClosure ℚ)))^2 = (u:(AlgebraicClosure ℚ))^2 := by rw [← map_pow,hu,map_div₀,map_ofNat,map_pow,map_intCast]
  dsimp only
  cases P with
  | zero => exact Or.inl (by simp only [← Point.zero_def,map_zero])
  | some x y h =>
    rw [Point.map_some,changePointBetween_some,changePointBetween_some,Point.map_some,
      Point.neg_some,Point.some.injEq,Point.some.injEq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgu with hu'|hu'
    · left
      simp [changeX,changeY,atThree,hu']
    · right
      simp [changeX,changeY,atThree,hu',negY,cubic,Odd.neg_pow (by decide : Odd 3),WeierstrassCurve.baseChange,
        WeierstrassCurve.map,div_neg]

theorem frey_three_square (hp : p.Prime) (hp5 : 5 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ u : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) u.toAlgHom P = m • P)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  have h3c : (3:ℤ) ∣ c := by
    by_contra h
    exact no_line_at_three hp hp5 h he P ht hn hs
  obtain ⟨d,hd⟩ : (27:ℤ) ∣ a^2 + b^3 := by
    rw [he,show (27:ℤ) = 3^3 by decide]
    exact (pow_dvd_pow_of_dvd h3c 3).trans (pow_dvd_pow _ (by omega))
  let R := 𝓞 (AlgebraicClosure ℚ) ⧸ I
  have h3' : (3 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) = 0 := by simpa [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h3
  have h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∉ I := by
    intro hh
    have h' : (2 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) = 0 := by simpa [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr hh
    exact one_ne_zero (show (1 : 𝓞 (AlgebraicClosure ℚ) ⧸ I) = 0 by linear_combination h3' - h')
  have ed : (a:R)^2+b^3 = 0 := by
    have h : (a:R)^2+b^3 = 27*d := by simpa using congrArg (Int.castRingHom R) hd
    rw [h,show (27:R) = 3^3 by ring,h3',zero_pow (by decide : 3 ≠ 0),zero_mul]
  have hab : (a:R) * b ≠ 0 := by
    intro hh
    obtain ⟨ha,hb⟩ : (a:R) = 0 ∧ (b:R) = 0 := by
      rcases mul_eq_zero.mp hh with e|e
      · simpa [e] using ed
      · simpa [e] using ed
    obtain ⟨u,v,e⟩ := (Int.isCoprime_iff_nat_coprime.mpr cop).map (Int.castRingHom R)
    simp [ha,hb] at e
  have hb : (b:(AlgebraicClosure ℚ)) ≠ 0 := by
    intro h
    have hb0 : b = 0 := by exact_mod_cast h
    exact hab (by simp [hb0])
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((3:(AlgebraicClosure ℚ)) / b^2) (by decide : 0 < 2)
  have hz0 : z ≠ 0 := fun h => by rw [h,zero_pow two_ne_zero] at hz; exact
    (div_ne_zero (by norm_num : (3:(AlgebraicClosure ℚ)) ≠ 0) (pow_ne_zero 2 hb)) hz.symm
  let u := Units.mk0 z hz0
  have hcurve := change_three hb u hz hd
  let T := changePointBetween _ hcurve
  have hT : T P ≠ 0 := by simpa using T.injective.ne hn
  have htp : p • T P = 0 := by rw [← map_nsmul,ht,map_zero]
  have hh := change_three_map (u := u) hz hcurve g P
  have hdisc : ((a*b : ℤ) : 𝓞 (AlgebraicClosure ℚ) ⧸ I)^2 - 3*((9*b^2*d:ℤ) : 𝓞 (AlgebraicClosure ℚ) ⧸ I) ≠ 0 := by
    rw [h3',zero_mul,sub_zero,Int.cast_mul]
    exact pow_ne_zero _ hab
  dsimp only at hh
  rw [hm,map_zsmul] at hh
  rcases hh with h|h
  · exact cubic_square hp hp5 I hi h2 hdisc g hg (T P) hT htp m h
  · have aux := cubic_square hp hp5 I hi h2 hdisc g hg (T P) hT htp (-m) (by rw [neg_smul]; exact h)
    simpa using aux

def PowerTwo (k p : ℕ) (a b : ℤ) : Prop :=
  ∀ P : GeometricPoint (frey a b), P ≠ 0 → p • P = 0 →
    (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) →
    ∀ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal → (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I →
      ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P →
        (m : ZMod p) ^ k = 1

theorem power_away_of_two {d : ℕ} (hd : 2 ∣ d) (hp : p.Prime) (hp5 : 5 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (htwo : PowerTwo d p a b) : PowerAway d p (frey a b) := by
  intro P hn ht hs I hI hi g hg m hm
  by_cases h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I
  · exact htwo P hn ht hs I hI h2 g hg m hm
  have hsq : (m : ZMod p)^2 = 1 := by
    by_cases h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∈ I
    · exact frey_three_square hp hp5 cop he I hi h3 g hg P hn ht hs m hm
    exact frey_away_square hp hp5 cop he I hi h2 h3 g hg P hn ht m hm
  obtain ⟨n,rfl⟩ := hd
  rw [pow_mul, hsq, one_pow]

end Mazur8
end
