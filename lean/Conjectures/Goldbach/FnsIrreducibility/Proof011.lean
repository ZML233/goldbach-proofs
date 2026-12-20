import Conjectures.Goldbach.FnsIrreducibility.EvenAtTwo
import Conjectures.Goldbach.FnsIrreducibility.LineSet
import Conjectures.Goldbach.FnsIrreducibility.NodalAndThree
import Conjectures.Goldbach.FnsIrreducibility.Proof009
import Conjectures.Goldbach.FnsIrreducibility.Proof010
import Conjectures.Goldbach.FnsTwistsAtTwo.FiniteInertia

/- IntegralLine -/
section
namespace Mazur9
open Mazur8 FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable {p : ℕ} {a b : ℤ} {x y : (AlgebraicClosure ℚ)}

private theorem mul_small (v : Valuation (AlgebraicClosure ℚ) Γ₀) {x y : (AlgebraicClosure ℚ)} (hx : v x ≤ 1)
    (hy : v y < 1) : v (x*y) < 1 := by
  rw [map_mul]
  exact (mul_le_mul_left hx _).trans_lt (by simpa using hy)

private theorem cop_unit (v : Valuation (AlgebraicClosure ℚ) Γ₀) (cop : Nat.Coprime a.natAbs b.natAbs)
    (ha : v a < 1) : v b = 1 := by
  refine (intCast_valuation_le_one v b).eq_or_lt.resolve_right fun hb => ?_
  obtain ⟨u,w,huw⟩ := Int.isCoprime_iff_nat_coprime.mpr cop
  have e : (u:(AlgebraicClosure ℚ))*a+w*b = 1 := by exact_mod_cast huw
  have h := v.map_add_lt (mul_small v (intCast_valuation_le_one v u) ha)
    (mul_small v (intCast_valuation_le_one v w) hb)
  rw [e,map_one] at h
  exact lt_irrefl _ h

private theorem small_unit (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hvp : v p < 1)
    (hp : p.Prime) (n : ℕ) (hn : 0 < n) (hnp : n < p) : v n = 1 := by
  have h := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hnp)
  exact_mod_cast cop_unit v (a := p) (b := n) (by simpa using h) (by simpa using hvp)

private noncomputable abbrev W (a b : ℤ) := cubicAffine 0 (3*b) (-2*a)
private def IntegralLine (v : Valuation (AlgebraicClosure ℚ) Γ₀) {a b : ℤ} (P : (W a b).Point) : Prop :=
  ∀ (k : ℤ) (x y : (AlgebraicClosure ℚ)) (h : (W a b).Nonsingular x y),
    k • P = Point.some x y h → v x ≤ 1

private theorem IntegralLine.smul (v : Valuation (AlgebraicClosure ℚ) Γ₀) {P : (W a b).Point}
    (hi : IntegralLine v P) (n : ℤ) : IntegralLine v (n • P) := by
  intro k x y h e
  exact hi (k*n) x y h (by rw [mul_smul,e])

private theorem slope_integral (v : Valuation (AlgebraicClosure ℚ) Γ₀) {x z t : (AlgebraicClosure ℚ)} (hx : v x ≤ 1)
    (hz : v z ≤ 1) (hs : v ((W a b).addX x z t) ≤ 1) : v t ≤ 1 := by
  have h₁ : (W a b).a₁ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₂ : (W a b).a₂ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have e := v.map_add_le (v.map_add_le hs hx) hz
  rw [show (W a b).addX x z t + x + z = t^2 by simp only [addX,h₁,h₂]; ring,
    map_pow] at e
  by_contra! h
  exact (one_lt_pow₀ h two_ne_zero).not_ge e

set_option maxHeartbeats 500000 in
private theorem moved_node (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hp : p.Prime) (hp11 : 11 ≤ p) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (h : (W a b).Nonsingular x y) (ht : p • Point.some x y h = 0)
    {m : ℤ} (hm : (m : ZMod p)^2 ≠ 1)
    (he : Point.map (W' := (cubic 0 (3*b) (-2*a)).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h) (hi : IntegralLine v (Point.some x y h)) :
    v (x^2+b) < 1 ∧ v (b*x-a) < 1 ∧ y ≠ 0 := by
  let Q := Point.some x y h
  let f := Point.map (W' := (cubic 0 (3*b) (-2*a)).toAffine) g.toAlgHom
  have eq : f Q = m • Q := he
  have hn := line_moved hp g h ht hm he
  have hn' : g.toAlgHom x ≠ x := hn
  have h₁ : (W a b).a₁ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₂ : (W a b).a₂ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₃ : (W a b).a₃ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₄ : (W a b).a₄ = 3*b := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have hx := hi 1 x y h (one_smul _ _)
  have hgx : v (g x) ≤ 1 := by rw [inertia_preserves_value v g hg]; exact hx
  have pa : (m+1) • Q = f Q + Q := by rw [eq,add_smul m (1:ℤ) Q,one_smul]
  have ps : (m-1) • Q = f Q - Q := by rw [eq,sub_smul,one_smul]
  unfold f Q at pa ps
  rw [Point.map_some,Point.add_of_X_ne hn'] at pa
  rw [Point.map_some,sub_eq_add_neg _ (Point.some x y h),Point.neg_some,Point.add_of_X_ne hn'] at ps
  let U := (W a b).slope (g x) x (g y) ((W a b).negY x y)
  let V := (W a b).slope (g x) x (g y) y
  have hu : v U ≤ 1 := slope_integral v hgx hx (hi _ _ _ _ ps)
  have hv : v V ≤ 1 := slope_integral v hgx hx (hi _ _ _ _ pa)
  have hy : v y < 1 := by
    have hh := mul_small v (v.map_sub_le hu hv) (hg x hx)
    rw [show (U - V) * (g x - x) = 2*y by
      simp only [U,V,slope_of_X_ne hn,negY,h₁,h₃,zero_mul,sub_zero]
      field_simp [sub_ne_zero.mpr hn]
      ring, map_mul,h2,one_mul] at hh
    exact hh
  have hne : y ≠ (W a b).negY x y := by
    intro hh
    have htwo : 2 • Q = 0 := by unfold Q; rw [two_nsmul,Point.add_self_of_Y_eq hh]
    let : Fact p.Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime ht (Point.some_ne_zero h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : (0:ℕ) < 2) (by omega : 2 < p))
      (ho ▸ addOrderOf_dvd_of_nsmul_eq_zero htwo)
  have hd : (2 : ℤ) • Q = Q + Q := by simp [two_zsmul]
  unfold Q at hd
  rw [Point.add_self_of_Y_ne hne] at hd
  let T := (W a b).slope x x y y
  have hT : v T ≤ 1 := slope_integral v hx hx (hi _ _ _ _ hd)
  have ht' : v (x^2+b) < 1 := by
    have hh := mul_small v hT (mul_small v h2.le hy)
    have et : T*(2*y) = 3*(x^2+b) := by
      simp only [T,slope_of_Y_ne rfl hne,h₁,h₂,h₄,zero_mul,sub_zero]
      rw [show 2*y = y - (W a b).negY x y by simp only [negY,h₁,h₃];ring]
      field_simp [sub_ne_zero.mpr hne]
      ring
    rw [et,map_mul,h3,one_mul] at hh
    exact hh
  refine ⟨ht',?_,fun e => hne (by simp only [negY,h₁,h₃,e,zero_mul,sub_zero,neg_zero])⟩
  have ec : y^2 = x^3 + 3*b*x + -2*a := by
    have e := ((W a b).equation_iff x y).mp h.1
    simpa [W,cubicAffine,cubic,Affine.baseChange,WeierstrassCurve.map] using e
  have hh := v.map_sub_lt (mul_small v hy.le hy) (mul_small v hx ht')
  rw [show y*y-x*(x^2+b) = 2*(b*x-a) by linear_combination ec,map_mul,h2,one_mul] at hh
  exact hh

private theorem slope_clash (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 = 1)
    {U V z : (AlgebraicClosure ℚ)} (hz : v z = 1) (hu : v (U^2-z) < 1) (hv : v (V^2-z) < 1)
    (he : v (U-V) = v (U+V)) : False := by
  have heq := v.map_sub_lt hu hv
  rw [show U^2-z-(V^2-z) = (U-V)*(U+V) by ring,map_mul,← he,← pow_two] at heq
  have hdiff : v (U-V) < 1 := by
    by_contra! h
    exact heq.not_ge (one_le_pow₀ h)
  have hsum : v (U+V) < 1 := he ▸ hdiff
  have h := v.map_add_lt hdiff hsum
  rw [show U-V+(U+V) = 2*U by ring,map_mul,h2,one_mul] at h
  have hh := v.map_sub_lt (mul_small v h.le h) hu
  rw [← pow_two,sub_sub_cancel,hz] at hh
  exact lt_irrefl _ hh

set_option maxHeartbeats 650000 in
private theorem integral_point_square (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hvp : v p < 1)
    (hp : p.Prime) (hp11 : 11 ≤ p) (cop : Nat.Coprime a.natAbs b.natAbs)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (h : (W a b).Nonsingular x y) (ht : p • Point.some x y h = 0)
    (m : ℤ) (hm : Point.map (W' := (cubic 0 (3*b) (-2*a)).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h) (hi : IntegralLine v (Point.some x y h)) :
    (m : ZMod p)^2 = 1 := by
  by_contra hbad
  let Q := Point.some x y h
  let f := Point.map (W' := (cubic 0 (3*b) (-2*a)).toAffine) g.toAlgHom
  have he : f Q = m • Q := hm
  have hn := line_moved hp g h ht hbad hm
  have hn' : g.toAlgHom x ≠ x := hn
  have h2 : v 2 = 1 := by simpa using small_unit v hvp hp 2 (by decide) (by omega)
  have h3 : v 3 = 1 := by simpa using small_unit v hvp hp 3 (by decide) (by omega)
  obtain ⟨hx2,hbx,hy⟩ := moved_node v h2 h3 hp hp11 g hg h ht hbad hm hi
  have hx := hi 1 x y h (one_smul _ _)
  have hb : v b = 1 := by
    refine (intCast_valuation_le_one v b).eq_or_lt.resolve_right fun hbl => ?_
    have ha := v.map_sub_lt (mul_small v hx hbl) hbx
    rw [mul_comm x,sub_sub_cancel] at ha
    exact hbl.ne (cop_unit v cop ha)
  have hxu : v x = 1 := by
    refine hx.eq_or_lt.resolve_right fun hxl => ?_
    have hh := v.map_sub_lt hx2 (mul_small v hx hxl)
    rw [← pow_two,add_sub_cancel_left,hb] at hh
    exact lt_irrefl _ hh
  have h₁ : (W a b).a₁ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₂ : (W a b).a₂ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have h₃ : (W a b).a₃ = 0 := by simp [W,cubicAffine,cubic,Affine.baseChange]
  have slope (k : ℤ) (t u : (AlgebraicClosure ℚ)) (h' : (W a b).Nonsingular ((W a b).addX (g x) x t) u)
      (hk : k • Q = Point.some _ _ h') : v (t^2-3*x) < 1 := by
    have ht' : p • Point.some _ _ h' = 0 := by
      rw [← hk,smul_comm,show p • Q = 0 from ht]
      exact zsmul_zero k
    have he' : f (Point.some _ _ h') = m • Point.some _ _ h' := by
      rw [← hk,map_zsmul,he,smul_comm]
    have hi' : IntegralLine v (Point.some _ _ h') := by
      rw [← hk]
      exact IntegralLine.smul v hi k
    obtain ⟨_,e,_⟩ := moved_node v h2 h3 hp hp11 g hg h' ht' hbad he' hi'
    have hh := v.map_sub_lt e hbx
    rw [sub_sub_sub_cancel_right,← mul_sub,map_mul,hb,one_mul] at hh
    have hf := v.map_add_lt hh (hg x hx)
    rw [show (W a b).addX (g x) x t - x + (g x - x) = t^2-3*x by
      simp only [addX,h₁,h₂]; ring] at hf
    exact hf
  have pa : (m+1) • Q = f Q + Q := by rw [he,add_smul m (1:ℤ) Q,one_smul]
  have ps : (m-1) • Q = f Q - Q := by rw [he,sub_smul,one_smul]
  unfold f Q at pa ps
  rw [Point.map_some,Point.add_of_X_ne hn'] at pa
  rw [Point.map_some,sub_eq_add_neg _ (Point.some x y h),Point.neg_some,Point.add_of_X_ne hn'] at ps
  let U := (W a b).slope (g x) x (g y) ((W a b).negY x y)
  let V := (W a b).slope (g x) x (g y) y
  have hu := slope _ U _ _ ps
  have hv := slope _ V _ _ pa
  have e : (U-V)*g y = (U+V)*y := by
    simp only [U,V,slope_of_X_ne hn,negY,h₁,h₃,zero_mul,sub_zero]
    ring
  have ee := congrArg v e
  rw [map_mul,map_mul,inertia_preserves_value v g hg] at ee
  exact slope_clash v h2 (by rw [map_mul,h3,hxu,one_mul]) hu hv
    (mul_right_cancel₀ ((map_ne_zero v).mpr hy) ee)

theorem integral_line_square (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hvp : v p < 1)
    (hp : p.Prime) (hp11 : 11 ≤ p) (cop : Nat.Coprime a.natAbs b.natAbs)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hi : ∀ (k : ℤ) (x y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      k • P = Point.some x y h → v x ≤ 1) : (m : ZMod p)^2 = 1 := by
  revert P
  rw [frey_cubic]
  intro P hn ht hm hi
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h => exact integral_point_square v hvp hp hp11 cop g hg h ht m hm hi

end Mazur9
end

/- PrimeInertia -/
section
namespace Mazur9
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem prime_fraction {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime) (hvp : v (p : (AlgebraicClosure ℚ)) < 1)
    {x : (AlgebraicClosure ℚ)} (hx : v x ≤ 1) :
    ∃ n d : 𝓞 (AlgebraicClosure ℚ), v (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) d) = 1 ∧
      x * algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) d = algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) n := by
  let M := (FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))).toIntermediateField
  let y : M := ⟨x,FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp)⟩
  let : NumberField M := NumberField.of_module_finite ℚ M
  let w := v.comap (algebraMap M (AlgebraicClosure ℚ))
  have hP : valuationPrime w ≠ ⊥ := by
    have hm : (p : 𝓞 M) ∈ valuationPrime w :=
      (mem_valuationPrime w _).mpr (by
        simpa only [w,Valuation.comap_apply,map_natCast] using hvp)
    intro h
    rw [h,Ideal.mem_bot] at hm
    exact hp.ne_zero (Nat.cast_eq_zero.mp hm)
  obtain ⟨n,d,hd,he⟩ := valuation_fraction w (valuationPrime w) hP
    (mem_valuationPrime w) (valuation_le_one_of_algebraicInteger w) (show w y ≤ 1 from hx)
  refine ⟨algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) n,algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) d,?_,?_⟩
  · rw [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ),
      IsScalarTower.algebraMap_apply (𝓞 M) M (AlgebraicClosure ℚ)]
    exact hd
  · rw [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ),
      ← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ),
      IsScalarTower.algebraMap_apply (𝓞 M) M (AlgebraicClosure ℚ),IsScalarTower.algebraMap_apply (𝓞 M) M (AlgebraicClosure ℚ)]
    simpa only [map_mul,show algebraMap M (AlgebraicClosure ℚ) y = x from rfl] using congrArg (algebraMap M (AlgebraicClosure ℚ)) he
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem residue_at_prime {p : ℕ} (hp : p.Prime)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I) :
    ∃ V : ValuationSubring (AlgebraicClosure ℚ), V.valuation (p : (AlgebraicClosure ℚ)) < 1 ∧
      ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ z : (AlgebraicClosure ℚ), V.valuation z ≤ 1 → V.valuation (g z - z) < 1 := by
  let A : Subring (AlgebraicClosure ℚ) := (integralClosure ℤ (AlgebraicClosure ℚ)).toSubring
  obtain ⟨V,_,hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) I
    Ideal.IsPrime.ne_top'
  let v := V.valuation
  let j := algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)
  have hv (z : 𝓞 (AlgebraicClosure ℚ)) (hz : z ∈ I) : v (j z) < 1 :=
    V.mem_nonunits_iff.mp (hV ⟨z,hz,rfl⟩)
  have hvp : v (p : (AlgebraicClosure ℚ)) < 1 := by simpa only [map_natCast] using hv p hi
  refine ⟨V,hvp,?_⟩
  intro g hg x hx
  have hz (a : 𝓞 (AlgebraicClosure ℚ)) : v (g (j a) - j a) < 1 := by
    have ha := hv _ (hg a)
    rw [map_sub,algebraMap.smul'] at ha
    exact ha
  obtain ⟨n,d,hd,he⟩ := prime_fraction v hp hvp hx
  have hdg : v (g (j d)) = 1 :=
    (v.map_eq_of_sub_lt (by rw [hd]; exact hz d)).trans hd
  have hex : g x * g (j d) = g (j n) := by rw [← map_mul, he]
  have hmul : v (x * (g (j d) - j d)) < 1 := by
    rw [map_mul]
    calc
      v x * v (g (j d) - j d) ≤ 1 * v (g (j d) - j d) := by gcongr
      _ < 1 := by rw [one_mul]; exact hz d
  calc
    v (g x - x) = v ((g x - x) * g (j d)) := by rw [map_mul,hdg,mul_one]
    _ = v ((g (j n) - j n) - x * (g (j d) - j d)) := by
      congr 1
      linear_combination hex - he
    _ < 1 := v.map_sub_lt (hz n) hmul
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem inertia_place (p : ℕ) (hp : p.Prime) :
    ∃ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal ∧ (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I ∧
      ∃ V : ValuationSubring (AlgebraicClosure ℚ), V.valuation (p : (AlgebraicClosure ℚ)) < 1 ∧
        ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ z : (AlgebraicClosure ℚ), V.valuation z ≤ 1 → V.valuation (g z - z) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨I,hI,h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (AlgebraicClosure ℚ)) (Ideal.span {(p : ℤ)})
  have hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I := by
    simpa using (Ideal.liesOver_span_iff hI.ne_top (Nat.prime_iff_prime_int.mp hp)).mp h
  exact ⟨I,hI,hi,residue_at_prime hp I hi⟩

end Mazur9
end

/- PrimeSignature -/
section
namespace Mazur9
open FNS29 Mazur8 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical NumberField

variable {p : ℕ} {a b : ℤ} {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

def LineIntegral (v : Valuation (AlgebraicClosure ℚ) Γ₀) (P : GeometricPoint (frey a b)) : Prop :=
  ∀ x, LineXs P x → v x ≤ 1

theorem nonintegral_scalar (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hvp : v (p:(AlgebraicClosure ℚ)) < 1) (P : GeometricPoint (frey a b)) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hx : ¬ LineIntegral v P) {ζ : (AlgebraicClosure ℚ)} (hz : IsPrimitiveRoot ζ p)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (m : ℤ) (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (n : ℕ) (hn : n < p) (hgn : g ζ = ζ^n) : (m : ZMod p)^2 = (n : ZMod p)^2 := by
  unfold LineIntegral at hx
  push Not at hx
  obtain ⟨x,⟨k,y,H,hk⟩,hx⟩ := hx
  have ht' : p • Point.some x y H = 0 := by rw [← hk,smul_comm,ht,zsmul_zero]
  have hmul (u : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (z : ℤ)
      (hu : Point.map (W' := (frey a b).toAffine) u.toAlgHom P = z • P) :
      Point.map (W' := (frey a b).toAffine) u.toAlgHom (Point.some x y H) =
        z • Point.some x y H := by
    rw [← hk,map_zsmul,hu,smul_comm]
  have hv := line_size v hp hp11 hvp H ht' hx (by
    intro u
    obtain ⟨z,hu⟩ := hs u
    exact ⟨z,hmul u z hu⟩)
  have hgm := (hmul g m hm).symm
  rw [Point.map_some] at hgm
  exact cyclo_ratio v hp hp11 hvp hz g hg m n hn hgn hv
    (multiple_ratio v hp hp11 hvp H ht' hx m _ hgm).1

theorem power_one_two (hp : p.Prime) (hp11 : 11 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) : PowerOne 2 p (frey a b) := by
  let : Fact p.Prime := ⟨hp⟩
  intro P hn ht hs
  obtain ⟨I,hI,hi,V,hv,hg⟩ := inertia_place p hp
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) p
  by_cases hx : LineIntegral V.valuation P
  · refine ⟨ζ,hζ,0,Or.inl rfl,I,hI,hi,?_⟩
    intro g hgi m hm n _ _
    rw [pow_zero]
    exact integral_line_square _ hv hp hp11 cop g (hg g hgi) P hn ht m hm
      (fun k x y H h => hx x ⟨k,y,H,h⟩)
  · exact ⟨ζ,hζ,2,Or.inr rfl,I,hI,hi,fun g hgi =>
      nonintegral_scalar _ hp hp11 hv P ht hs hx hζ g (hg g hgi)⟩

theorem power_above_two (hp : p.Prime) (hp11 : 11 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) : PowerAbove 2 p (frey a b) :=
  above_of_one hp (power_one_two hp hp11 cop)

theorem power_one_twelve (hp : p.Prime) (hp11 : 11 ≤ p)
    (cop : Nat.Coprime a.natAbs b.natAbs) : PowerOne 12 p (frey a b) := by
  intro P hn ht hs
  obtain ⟨ζ,hζ,k,hk,I,hI,hi,h⟩ := power_one_two hp hp11 cop P hn ht hs
  refine ⟨ζ,hζ,k*6,by omega,I,hI,hi,?_⟩
  intro g hg m hm n hn' he
  rw [show 12 = 2*6 from rfl,pow_mul,pow_mul,h g hg m hm n hn' he]

end Mazur9
end

/- RationalLine -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

theorem rat_line_x {a b : ℤ} {p : ℕ} (hp : p.Prime) {x y : (AlgebraicClosure ℚ)}
    (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h ∧ (m : ZMod p)^2 = 1) :
    ∃ q : ℚ, (q : (AlgebraicClosure ℚ)) = x := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := addOrderOf_eq_prime ht (Point.some_ne_zero h)
  have hx : x ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro g
    obtain ⟨m,hm,hm2⟩ := hs g
    have heq (n : ℤ) : (m : ZMod p) = n ↔ m • Point.some x y h = n • Point.some x y h := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← ho, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,
        eq_comm]
    have he : Point.map (W' := (frey a b).toAffine) g.toAlgHom (Point.some x y h) =
        Point.some x y h ∨
        Point.map (W' := (frey a b).toAffine) g.toAlgHom (Point.some x y h) =
        -Point.some x y h := by
      rw [hm]
      rcases sq_eq_one_iff.mp hm2 with h1 | h1
      · exact Or.inl (by simpa using (heq 1).mp (by simpa using h1))
      · exact Or.inr (by simpa using (heq (-1)).mp (by simpa using h1))
    rw [Point.map_some] at he
    exact Point.X_eq_iff.mpr he
  obtain ⟨q,hq⟩ := hx
  exact ⟨q, by simpa using hq⟩

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}

theorem rat_den_prime (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hv : v (p : (AlgebraicClosure ℚ)) < 1) {q : ℚ} (hq : v (q : (AlgebraicClosure ℚ)) ≤ 1) :
    ¬ p ∣ q.den := by
  intro hd
  have hden : v (q.den : (AlgebraicClosure ℚ)) < 1 := by
    obtain ⟨d,hd'⟩ := hd
    rw [hd', Nat.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' (by simpa using intCast_valuation_le_one v (d : ℤ))).trans_lt hv
  have hnum : v (q.num : (AlgebraicClosure ℚ)) < 1 := by
    have he : (q : (AlgebraicClosure ℚ)) * q.den = q.num := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by simp [q.den_ne_zero])]
    rw [← he, map_mul]
    exact (mul_le_of_le_one_left' hq).trans_lt hden
  obtain ⟨r,s,he⟩ := q.isCoprime_num_den
  have e : (r : (AlgebraicClosure ℚ))*q.num + (s : (AlgebraicClosure ℚ))*q.den = 1 := by exact_mod_cast he
  have hr : v ((r : (AlgebraicClosure ℚ))*q.num) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (intCast_valuation_le_one v r)).trans_lt hnum
  have hs : v ((s : (AlgebraicClosure ℚ))*q.den) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (intCast_valuation_le_one v s)).trans_lt hden
  have hf := v.map_add_lt hr hs
  rw [e, map_one] at hf
  exact lt_irrefl _ hf

theorem rat_root_mod (hp : p.Prime) {q : ℚ} (hd : ¬ p ∣ q.den) {f : Polynomial ℤ}
    (hf : aeval (q : (AlgebraicClosure ℚ)) f = 0) : ∃ r : ZMod p, aeval r f = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : eval q.num (f.scaleRoots (q.den : ℤ)) = 0 := by
    have he := scaleRoots_aeval_eq_zero (r := (q.den : ℤ)) hf
    have hn : algebraMap ℤ (AlgebraicClosure ℚ) (q.den : ℤ) * (q : (AlgebraicClosure ℚ)) = algebraMap ℤ (AlgebraicClosure ℚ) q.num := by
      change ((q.den : ℤ) : (AlgebraicClosure ℚ)) * (q : (AlgebraicClosure ℚ)) = (q.num : (AlgebraicClosure ℚ))
      rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (by simp [q.den_ne_zero])]
    rw [hn, aeval_algebraMap_apply_eq_algebraMap_eval] at he
    exact (Int.cast_eq_zero (α := (AlgebraicClosure ℚ))).mp he
  let d := algebraMap ℤ (ZMod p) (q.den : ℤ)
  have hd' : d ≠ 0 := by
    unfold d
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hd
  let r := algebraMap ℤ (ZMod p) q.num / d
  have he := scaleRoots_eval₂_mul (p := f) (algebraMap ℤ (ZMod p)) r (q.den : ℤ)
  have hr : d * r = algebraMap ℤ (ZMod p) q.num := mul_div_cancel₀ _ hd'
  rw [hr, eval₂_at_apply, hz, map_zero] at he
  exact ⟨r, (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hd')⟩

theorem rat_root_at (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hv : v (p : (AlgebraicClosure ℚ)) < 1)
    {q : ℚ} (hq : v (q : (AlgebraicClosure ℚ)) ≤ 1) {f : Polynomial ℤ} (hf : aeval (q : (AlgebraicClosure ℚ)) f = 0) :
    ∃ r : ZMod p, aeval r f = 0 :=
  rat_root_mod hp (rat_den_prime v hv hq) hf

end Mazur9
end
