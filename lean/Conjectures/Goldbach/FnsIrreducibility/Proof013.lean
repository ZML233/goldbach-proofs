import Conjectures.Goldbach.FnsIrreducibility.Proof002
import Conjectures.Goldbach.FnsIrreducibility.EvenAtTwo
import Conjectures.Goldbach.FnsIrreducibility.NodalAndThree
import Conjectures.Goldbach.FnsIrreducibility.TwistAtTwo
import Conjectures.Goldbach.FnsIrreducibility.Proof009
import Conjectures.Goldbach.FnsIrreducibility.Proof011
import Conjectures.Goldbach.FnsTwistsAtTwo.FreyNodalModel

/- InertiaAwayAny -/
section
namespace Mazur9
open Mazur8 FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical

variable {p : ℕ} {a b c d : ℤ}
set_option maxHeartbeats 650000 in

private def Squares (p : ℕ) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ P : GeometricPoint E, P ≠ 0 → p • P = 0 →
    ∀ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P → (m : ZMod p)^2 = 1
set_option maxHeartbeats 650000 in

private theorem Squares.congruent {E F : WeierstrassCurve ℚ} {g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))}
    (h : Squares p g F) (hcon : TorsionCongruent p E F) : Squares p g E := by
  intro P hn ht m hm
  obtain ⟨u,hu,he⟩ := hcon
  let Q : torsion p E := ⟨P,by
    change (p:ℤ) • P = 0
    rwa [natCast_zsmul]⟩
  apply h (u Q).val _ _ m
  · have hQ : torsionAction p E g Q = m • Q := Subtype.ext hm
    have huQ := he g Q
    rw [hQ,map_zsmul] at huQ
    exact congrArg Subtype.val huQ.symm
  · intro hz
    have heq : u Q = u 0 := by rw [map_zero]; exact Subtype.ext hz
    exact hn (congrArg Subtype.val (hu.injective heq))
  · rw [← natCast_zsmul]
    exact (u Q).property
set_option maxHeartbeats 650000 in

private theorem Squares.twist {g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))} (h : Squares p g (freyCurve a b d)) (hd : d ≠ 0) :
    Squares p g (frey a b) := by
  rw [show frey a b = freyCurve a b 1 by ext <;> simp [frey, freyCurve]]
  intro P hn ht m hm
  have hd' : (d : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : (AlgebraicClosure ℚ))⁻¹) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h,zero_pow two_ne_zero] at hz
    exact inv_ne_zero hd' hz.symm
  let u := Units.mk0 z hz₀
  have hu : (u : (AlgebraicClosure ℚ)) ^ 2 * (d : (AlgebraicClosure ℚ)) = ((1 : ℤ) : (AlgebraicClosure ℚ)) := by
    rw [Int.cast_one,show (u : (AlgebraicClosure ℚ)) ^ 2 = _ from hz,inv_mul_cancel₀ hd']
  let e := freyTwistPointEquiv a b u hu
  have hne : e P ≠ 0 := fun h => hn (e.injective (h.trans e.map_zero.symm))
  have htp : p • e P = 0 := by rw [← map_nsmul,ht,map_zero]
  have hsq : g (u : (AlgebraicClosure ℚ)) ^ 2 = (u : (AlgebraicClosure ℚ)) ^ 2 := by
    change g z ^ 2 = z ^ 2
    rw [← map_pow,hz,map_inv₀,map_intCast]
  have heq := (congrArg e hm).trans (map_zsmul e m P)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh|hh
  · exact h (e P) hne htp m
      ((freyTwistPointEquiv_intertwines_fixed a b u hu g hh P).symm.trans heq)
  · have he := (freyTwistPointEquiv_intertwines_neg a b u hu g hh P).symm.trans heq
    have aux := h (e P) hne htp (-m)
      ((neg_eq_iff_eq_neg.mp he).trans (neg_smul m (e P)).symm)
    simpa only [Int.cast_neg,neg_sq] using aux
set_option maxHeartbeats 650000 in

private theorem any_two_square (hp : p.Prime) (hp11 : 11 ≤ p) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (ho : c % 2 = 0)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : Squares p g (frey a b) := by
  obtain ⟨ha,_⟩ := even_c_residues (by omega) cop he ho
  obtain ⟨d,hdo,hda⟩ : ∃ d : ℤ, d % 2 = 1 ∧ (d^3*a) % 4 = 1 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h|h
    · exact ⟨1,by decide,by simpa using h⟩
    · exact ⟨-1,by decide,by norm_num; omega⟩
  obtain ⟨V,hv2,hr⟩ := residue_at_two I h2 g hg
  obtain ⟨hC,_,ha₂,_,ha₄,ha₆,_⟩ :=
    frey_nodal_model_at_two V.valuation hv2 hp11 ho hc hdo hda he
  let E := freyNodalCurve a b d
  have ha₁ : (E.baseChange (AlgebraicClosure ℚ)).a₁ = 1 := by
    simp [E,freyNodalCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have ha₃ : (E.baseChange (AlgebraicClosure ℚ)).a₃ = 0 := by
    simp [E,freyNodalCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hs : Squares p g E := nodal_two_square V.valuation hv2 hp (by omega)
    g hr E ha₁ ha₂ ha₃ ha₄.le ha₆.le
  have hcon : TorsionCongruent p (freyCurve a b d) E := by
    unfold E
    rw [← hC]
    exact rational_change_torsion_congruent p _ _
  exact (hs.congruent hcon).twist (by omega)
set_option maxHeartbeats 650000 in

private noncomputable def atThree (a b : ℤ) (u : (AlgebraicClosure ℚ)ˣ) : VariableChange (AlgebraicClosure ℚ) :=
  ⟨u,(a:(AlgebraicClosure ℚ))/b,0,0⟩
set_option maxHeartbeats 650000 in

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
set_option maxHeartbeats 650000 in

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
set_option maxHeartbeats 650000 in

private theorem any_three_square (hp : p.Prime) (hp5 : 5 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p) (h3c : (3:ℤ) ∣ c)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I) (h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : Squares p g (frey a b) := by
  intro P hn ht m hm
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
set_option maxHeartbeats 650000 in

theorem any_away_square (hp : p.Prime) (hp11 : 11 ≤ p) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : (6:ℤ) ∣ c)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ I)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  by_cases h2 : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ I
  · exact any_two_square hp hp11 hc cop he (by omega) I h2 g hg P hn ht m hm
  by_cases h3 : (3 : 𝓞 (AlgebraicClosure ℚ)) ∈ I
  · exact any_three_square hp (by omega) cop he (by omega) I hi h3 g hg P hn ht m hm
  exact frey_away_square hp (by omega) cop he I hi h2 h3 g hg P hn ht m hm

end Mazur9
end

/- IntegralLinePow -/
section
namespace Mazur9
open Mazur8 FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} {a b : ℤ}

theorem inertia_residue_pow (v : Valuation (AlgebraicClosure ℚ) Γ₀) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1) (k : ℕ)
    (z : (AlgebraicClosure ℚ)) (hz : v z ≤ 1) : v ((g^k) z - z) < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := v.map_add_lt (show v (g ((g^k) z - z)) < 1 by
      rw [inertia_preserves_value v g hg]; exact ih) (hg z hz)
    rwa [pow_succ',AlgEquiv.mul_apply,← sub_add_sub_cancel _ (g z),← map_sub]

theorem integral_line_square_pow (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hvp : v p < 1)
    (hp : p.Prime) (hp11 : 11 ≤ p) (cop : Nat.Coprime a.natAbs b.natAbs)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (k : ℕ) (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) (g^k).toAlgHom P = m • P)
    (hi : ∀ (j : ℤ) (x y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      j • P = Point.some x y h → v x ≤ 1) : (m : ZMod p)^2 = 1 :=
  integral_line_square v hvp hp hp11 cop (g^k) (inertia_residue_pow v g hg k) P hn ht m hm hi

end Mazur9
end

/- RootSaturated -/
section
namespace Mazur9
open Polynomial
noncomputable section

variable {K Γ₀ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ₀]

theorem saturated_extra (v : Valuation K Γ₀) (f : Polynomial ℤ) (s : Multiset K)
    (hsat : 1 ≤ v (f.leadingCoeff : K) * (s.map v).prod)
    (t : Multiset K) (ht : s + t ≤ f.aroots K) (y : K) (hy : y ∈ t) :
    v y ≤ 1 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hsat
  have hy' : s + {y} ≤ f.aroots K :=
    (Multiset.add_le_add_left (Multiset.singleton_le.mpr hy)).trans ht
  have hb := root_multiset_bound v f hf _ hy'
  rw [Multiset.map_add,Multiset.map_singleton,Multiset.prod_add,Multiset.prod_singleton,
    ← mul_assoc] at hb
  have hm : 1 ≤ v (f.leadingCoeff : K) * (s.map (fun r => max 1 (v r))).prod :=
    hsat.trans (mul_le_mul_right (Multiset.prod_map_le_prod_map _ _
      (fun r _ => le_max_right 1 (v r))) _)
  exact (le_max_right 1 (v y)).trans ((le_mul_of_one_le_left' hm).trans hb)

theorem saturated_large_roots (v : Valuation K Γ₀) (f : Polynomial ℤ) (s : Multiset K)
    (hs : s ≤ f.aroots K) (hlarge : ∀ y ∈ s, 1 < v y)
    (hsat : 1 ≤ v (f.leadingCoeff : K) * (s.map v).prod) :
    (f.aroots K).filter (fun y => 1 < v y) = s := by
  obtain ⟨t,ht⟩ := exists_add_of_le hs
  have ht' : t.filter (fun y => 1 < v y) = 0 :=
    Multiset.filter_eq_nil.mpr fun y hy => (saturated_extra v f s hsat t ht.ge y hy).not_gt
  rw [ht,Multiset.filter_add,Multiset.filter_eq_self.mpr hlarge,ht',add_zero]

theorem line_saturated {p : ℕ} (v : Valuation K Γ₀) (f : Polynomial ℤ)
    (hlead : f.leadingCoeff = (p : ℤ)) (x : K) (hx : 1 < v x)
    (s : Finset K) (hs : s.card = p/2) (hval : ∀ y ∈ s, v y = v x)
    (he : ∀ y ∈ s, aeval y f = 0) (hsat : v (p : K) * v x^(p/2) = 1) :
    (∀ y : K, aeval y f = 0 → y ∉ s → v y ≤ 1) ∧
    (f.aroots K).filter (fun y => 1 < v y) = s.val ∧
    ∀ y ∈ s, rootMultiplicity y (f.map (algebraMap ℤ K)) = 1 := by
  classical
  have hprod : v (f.leadingCoeff : K) * (s.val.map v).prod = 1 := by
    change v (f.leadingCoeff : K) * (∏ y ∈ s, v y) = 1
    rw [hlead,Int.cast_natCast,Finset.prod_congr rfl hval,Finset.prod_const,hs,hsat]
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hprod
  have hi : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  have hroot (y : K) (hy : aeval y f = 0) : y ∈ f.aroots K := by
    rw [aroots,mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf),IsRoot.def,
      eval_map,← aeval_def]
    exact hy
  have hsub : s.val ≤ f.aroots K :=
    (Multiset.le_iff_subset s.nodup).mpr fun y hy => hroot y (he y hy)
  have hlarge (y : K) (hy : y ∈ s.val) : 1 < v y := (hval y hy).symm ▸ hx
  have hfull := saturated_large_roots v f s.val hsub hlarge hprod.ge
  refine ⟨?_,hfull,?_⟩
  · intro y hy hout
    by_contra! hn
    apply hout
    change y ∈ s.val
    rw [← hfull,Multiset.mem_filter]
    exact ⟨hroot y hy,hn⟩
  intro y hy
  have hm := congrArg (Multiset.count y) hfull
  rw [Multiset.count_filter,ite_eq_left (hlarge y hy),aroots,count_roots,
    Multiset.count_eq_one_of_mem s.nodup hy] at hm
  exact hm

end
end Mazur9
end

/- OutsideLine -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {p : ℕ} {a b : ℤ} {x y : (AlgebraicClosure ℚ)}
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hp11 : 11 ≤ p)
  (hvp : v (p:(AlgebraicClosure ℚ)) < 1) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
  (ht : p • Point.some x y h = 0) (hx : 1 < v x)
  (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
    (Point.some x y h) = m • Point.some x y h)

include hp hp11 hvp ht hx hs

theorem large_roots_line :
    ∃ s : Finset (AlgebraicClosure ℚ), s.card = p/2 ∧ (∀ z, z ∈ s ↔ LineXs (Point.some x y h) z) ∧
      ((((integralFrey a b).preΨ p).aroots (AlgebraicClosure ℚ)).filter (fun z => 1 < v z)) = s.val ∧
      ∀ z ∈ s, rootMultiplicity z
        (((integralFrey a b).preΨ p).map (algebraMap ℤ (AlgebraicClosure ℚ))) = 1 := by
  obtain ⟨s,hc,hm,_⟩ := line_set hp hp11 _ (Point.some_ne_zero h) ht hs
  have he (z : (AlgebraicClosure ℚ)) (hz : z ∈ s) : v z = v x := by
    obtain ⟨k,Y,H,hk⟩ := (hm z).mp hz
    exact (multiple_ratio v hp hp11 hvp h ht hx k H hk).2
  have hsat := line_size v hp hp11 hvp h ht hx hs
  exact ⟨s,hc,hm,(line_saturated v _ (leading_odd hp hp11 a b) x hx s hc he
    (fun z hz => line_root hp hp11 ht ((hm z).mp hz)) hsat).2⟩

theorem outside_line_integral {X Y : (AlgebraicClosure ℚ)}
    (H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular X Y)
    (hQ : p • Point.some X Y H = 0) (hout : ¬ LineXs (Point.some x y h) X) : v X ≤ 1 := by
  obtain ⟨s,_,hm,hfull,_⟩ := large_roots_line v hp hp11 hvp h ht hx hs
  by_contra! hn
  apply hout
  apply (hm X).mp
  change X ∈ s.val
  rw [← hfull,Multiset.mem_filter,mem_aroots]
  exact ⟨⟨(integralFrey a b).preΨ_ne_zero (by simp [hp.ne_zero]),
    line_root hp hp11 hQ ⟨1,Y,H,one_smul _ _⟩⟩,hn⟩

theorem large_point_in_line {X Y : (AlgebraicClosure ℚ)}
    (H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular X Y)
    (hQ : p • Point.some X Y H = 0) (hX : 1 < v X) :
    ∃ k : ℤ, k • Point.some x y h = Point.some X Y H := by
  have hmem : LineXs (Point.some x y h) X := by
    by_contra hn
    exact hX.not_ge (outside_line_integral v hp hp11 hvp h ht hx hs H hQ hn)
  obtain ⟨k,Z,hZ,hk⟩ := hmem
  have he : Point.some X Z hZ = Point.some X Y H ∨ Point.some X Z hZ = -Point.some X Y H :=
    Point.X_eq_iff.mp rfl
  rcases he with he|he
  · exact ⟨k,hk.trans he⟩
  exact ⟨-k,by rw [neg_smul,hk,he,neg_neg]⟩

theorem integral_root_card :
    ((((integralFrey a b).preΨ p).aroots (AlgebraicClosure ℚ)).filter (fun z => v z ≤ 1)).card = p*(p/2) := by
  obtain ⟨s,hc,_,hfull,_⟩ := large_roots_line v hp hp11 hvp h ht hx hs
  let f := (integralFrey a b).preΨ p
  have hd : (f.aroots (AlgebraicClosure ℚ)).card = (p^2-1)/2 := by
    have hi : Function.Injective (algebraMap ℤ (AlgebraicClosure ℚ)) := Int.cast_injective
    have ho : ¬ Even (p : ℤ) := by
      rw [Int.even_natCast,even_iff_two_dvd,Nat.dvd_prime hp]; omega
    rw [aroots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map_eq_of_injective hi]
    unfold f
    rw [(integralFrey a b).natDegree_preΨ (n := (p:ℤ)) (by simp [hp.ne_zero]),Int.natAbs_natCast,ite_eq_right ho]
  have he := congrArg Multiset.card (Multiset.filter_add_not (fun z => 1 < v z) (f.aroots (AlgebraicClosure ℚ)))
  rw [Multiset.card_add,hfull,hd] at he
  simp only [not_lt] at he
  have hsc : s.val.card = p/2 := hc
  change ((f.aroots (AlgebraicClosure ℚ)).filter (fun z => v z ≤ 1)).card = _
  have hp' : p = 2*(p/2) + 1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hm : p^2 = 2*(p*(p/2)) + p := by nlinarith [congrArg (p * ·) hp']
  omega

theorem exists_outside_line [(frey a b).IsElliptic] :
    ∃ X Y : (AlgebraicClosure ℚ), ∃ H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular X Y,
      p • Point.some X Y H = 0 ∧ v X ≤ 1 ∧ ¬ LineXs (Point.some x y h) X := by
  have hc := integral_root_card v hp hp11 hvp h ht hx hs
  have hpos : 0 < p*(p/2) := Nat.mul_pos hp.pos (by omega)
  rw [← hc,Multiset.card_pos_iff_exists_mem] at hpos
  obtain ⟨X,hX⟩ := hpos
  rw [Multiset.mem_filter,mem_aroots] at hX
  obtain ⟨⟨_,he⟩,hv⟩ := hX
  have ha₁ : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).a₁ = 0 := by simp [frey,Affine.baseChange]
  have ha₃ : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).a₃ = 0 := by simp [frey,Affine.baseChange]
  have : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    change ((frey a b).map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    infer_instance
  obtain ⟨Y,H⟩ := TorsionCount.exists_point ha₁ ha₃ X
  refine ⟨X,Y,H,?_,hv,?_⟩
  · rw [aeval_def,← eval_map,← WeierstrassCurve.map_preΨ] at he
    erw [integralFrey_map] at he
    apply (TorsionCount.smul_eq_zero_iff_ΨSq ha₁ ha₃ H p).mpr
    have ho : ¬ Even (p : ℤ) := by
      rw [Int.even_natCast,even_iff_two_dvd,Nat.dvd_prime hp]; omega
    rw [ΨSq,ite_eq_right ho,mul_one,eval_pow,he,zero_pow two_ne_zero]
  rintro ⟨k,Z,hZ,hk⟩
  rw [(multiple_ratio v hp hp11 hvp h ht hx k hZ hk).2] at hv
  exact hx.not_ge hv

end Mazur9
end

/- QuotientCharacter -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical Topology

variable {p : ℕ}

theorem quotient_coeff_unique {M : Type*} [AddCommGroup M] (hp : p.Prime)
    {P Q : M} (hq : p • Q = 0) (hout : ∀ k : ℤ, Q ≠ k • P)
    {m k n l : ℤ} (e : m • Q + k • P = n • Q + l • P) :
    (m : ZMod p) = n := by
  let : Fact p.Prime := ⟨hp⟩
  let H := AddSubgroup.zmultiples P
  let f := QuotientAddGroup.mk' H
  have hf (x : M) : f x = 0 ↔ x ∈ H := QuotientAddGroup.eq_zero_iff x
  have hP : f P = 0 := (hf P).mpr (AddSubgroup.mem_zmultiples P)
  have hQ : f Q ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp ((hf Q).mp he)
    exact hout j hj.symm
  have ho := addOrderOf_eq_prime (show p • f Q = 0 by rw [← map_nsmul, hq, map_zero]) hQ
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← ho,
    addOrderOf_dvd_sub_iff_zsmul_eq_zsmul, eq_comm]
  simpa only [map_add, map_zsmul, hP, smul_zero, add_zero] using congrArg f e

private theorem fixes_element (x : (AlgebraicClosure ℚ)) : ∀ᶠ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) in 𝓝 1, g x = x := by
  let M := (FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))).toIntermediateField
  filter_upwards [M.fixingSubgroup_isOpen.mem_nhds M.fixingSubgroup.one_mem] with g hg
  exact (M.mem_fixingSubgroup_iff g).mp hg x
    (FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp))

private theorem fixes_point {E : WeierstrassCurve ℚ} (Q : GeometricPoint E) :
    ∀ᶠ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) in 𝓝 1, Point.map (W' := E.toAffine) g.toAlgHom Q = Q := by
  cases Q with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | some x y h =>
    filter_upwards [fixes_element x, fixes_element y] with g hx hy
    rw [Point.map_some, Point.some.injEq]
    exact ⟨hx,hy⟩

theorem quotient_character {a b : ℤ} (hp : p.Prime) {P Q : GeometricPoint (frey a b)}
    (_ht : p • P = 0) (hq : p • Q = 0) (hout : ∀ k : ℤ, Q ≠ k • P)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hspan : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m k : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom Q =
      m • Q + k • P) :
    ∃ χ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) →* (ZMod p)ˣ, Continuous χ ∧ ∀ (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (m k : ℤ),
      Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = m • Q + k • P →
      (χ g : ZMod p) = m := by
  choose c d hc using hspan
  have h1 : Point.map (W' := (frey a b).toAffine) (1 : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))).toAlgHom Q = Q := by
    cases Q <;> rfl
  have hmul (g h : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : (c (g*h) : ZMod p) = (c g : ZMod p) * c h := by
    obtain ⟨u,hu⟩ := hs g
    rw [← Int.cast_mul]
    apply quotient_coeff_unique hp hq hout (k := d (g*h)) (l := c h * d g + d h * u)
    rw [← hc, point_map_mul, hc h, map_add, map_zsmul, map_zsmul, hc g, hu,
      smul_add, mul_comm (c g), add_smul (c h * d g) (d h * u) P,
      mul_smul (c h) (c g) Q, mul_smul (c h) (d g) P, mul_smul (d h) u P, add_assoc]
  let χ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) →* ZMod p :=
    { toFun := fun g => c g
      map_one' := by
        rw [← Int.cast_one (R := ZMod p)]
        apply quotient_coeff_unique hp hq hout (k := d 1) (l := 0)
        rw [← hc, h1, one_smul, zero_zsmul, add_zero]
      map_mul' := hmul }
  refine ⟨χ.toHomUnits, continuous_of_continuousAt_one _ ?_, fun g m k hm =>
    quotient_coeff_unique hp hq hout ((hc g).symm.trans hm)⟩
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [fixes_point Q] with g hg
  exact Units.ext (quotient_coeff_unique hp hq hout
    ((hc g).symm.trans (hg.trans (h1.symm.trans (hc 1)))))

end Mazur9
end

/- OutsideIntegral -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

theorem coset_integral {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hv : v (p : (AlgebraicClosure ℚ)) < 1)
    {a b : ℤ} {x y : (AlgebraicClosure ℚ)} (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hx : 1 < v x)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h)
    {Q : GeometricPoint (frey a b)} (hq : p • Q = 0)
    (hout : ∀ k : ℤ, Q ≠ k • Point.some x y h) (j l : ℤ) (u w : (AlgebraicClosure ℚ))
    (H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular u w)
    (hu : l • (Q + j • Point.some x y h) = Point.some u w H) : v u ≤ 1 := by
  have hj : p • (Q + j • Point.some x y h) = 0 := by
    rw [nsmul_add, smul_comm p j, ht, hq, zsmul_zero, add_zero]
  have hT : p • Point.some u w H = 0 := by
    rw [← hu, smul_comm p l, hj, zsmul_zero]
  by_contra! hn
  obtain ⟨k,hk⟩ := large_point_in_line v hp hp11 hv h ht hx hs H hT hn
  have he : l • Q + (l*j) • Point.some x y h =
      (0 : ℤ) • Q + k • Point.some x y h := by
    rw [zero_zsmul, zero_add, hk, mul_smul l j, ← zsmul_add, hu]
  have hl := quotient_coeff_unique hp hq hout he
  rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hl
  obtain ⟨n,rfl⟩ := hl
  apply Point.some_ne_zero H
  rw [← hu, mul_comm, mul_smul, natCast_zsmul, hj, zsmul_zero]

end Mazur9
end
