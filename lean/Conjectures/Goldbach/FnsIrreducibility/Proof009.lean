import Conjectures.Goldbach.FnsIrreducibility.GoodAway
import Conjectures.Goldbach.FnsIrreducibility.LineSet
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionReduction
import Mathlib

/- MultipleRatio -/
section
namespace Mazur9
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

section Coordinates
variable {K : Type*} [Field K] [CharZero K] {W : Affine K}
  {x y X Y : K}

omit [CharZero K] in
private theorem eds_pair (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (h : W.Nonsingular x y) (n : ℤ) :
    TorsionCount.eds W x y (n+1) * TorsionCount.eds W x y (n-1) =
      (W.preΨ (n+1)).eval x * (W.preΨ (n-1)).eval x *
        eval x (if Even n then 1 else W.Ψ₂Sq) := by
  simp only [TorsionCount.eds,normEDS,TorsionCount.preΨ_eval ha₁ ha₃ h]
  rw [apply_ite (eval x),eval_one,TorsionCount.Ψ₂Sq_eval_eq ha₁ ha₃ h]
  by_cases he : Even n
  · have ho := mt Int.not_even_iff_odd.mpr (not_not.mpr he)
    simp [he,ho]
  · have ho := Int.not_even_iff_odd.mp he
    simp [he,ho]
    ring

private theorem nat_multiple (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (h : W.Nonsingular x y) (n : ℕ) (H : W.Nonsingular X Y)
    (hk : n • Point.some x y h = Point.some X Y H) :
    X * (W.ΨSq n).eval x = (W.Φ n).eval x := by
  have hg := TorsionCount.good ha₁ ha₃ h n
  have hn := hg.eds_ne_zero (hk.trans_ne (Point.some_ne_zero H))
  obtain ⟨U,V,hUV,he,ex,_⟩ := hg.2 hn
  have hux := (Point.some.inj (he.symm.trans hk)).1
  rw [hux,eds_pair ha₁ ha₃ h,TorsionCount.eds_sq_eq ha₁ ha₃ h] at ex
  rw [WeierstrassCurve.Φ,eval_sub,eval_mul,eval_X,eval_mul,eval_mul]
  exact ex

theorem mul_coord (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (h : W.Nonsingular x y) (k : ℤ) (H : W.Nonsingular X Y)
    (hk : k • Point.some x y h = Point.some X Y H) :
    X * (W.ΨSq k).eval x = (W.Φ k).eval x := by
  rcases Int.natAbs_eq k with e|e
  · rw [e,natCast_zsmul] at hk
    rw [e]
    exact nat_multiple ha₁ ha₃ h _ H hk
  · rw [e,neg_smul,natCast_zsmul,neg_eq_iff_eq_neg,Point.neg_some] at hk
    rw [e,WeierstrassCurve.Φ_neg,WeierstrassCurve.ΨSq_neg]
    exact nat_multiple ha₁ ha₃ h _ _ hk

end Coordinates

section Value
variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem cast_unit {p : ℕ} (hp : p.Prime) (hvp : v (p : K) < 1) {k : ℤ}
    (hk : ¬ (p : ℤ) ∣ k) : v (k : K) = 1 := by
  have hcop : IsCoprime (p : ℤ) k :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      rw [Int.natAbs_natCast,hp.coprime_iff_not_dvd]
      simpa using (mt Int.natAbs_dvd_natAbs.mp hk))
  obtain ⟨a,b,hab⟩ := hcop
  have he : (a : K)*p + b*k = 1 := by simpa using congrArg (Int.castRingHom K) hab
  apply (intCast_valuation_le_one v _).eq_or_lt.resolve_right
  intro h
  have hs := v.map_add_lt
    (show v ((a : K) * p) < 1 by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (intCast_valuation_le_one v a)).trans_lt hvp)
    (show v ((b : K) * k) < 1 by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (intCast_valuation_le_one v b)).trans_lt h)
  rw [he,map_one] at hs
  exact lt_irrefl _ hs

theorem leading_approx (f : Polynomial ℤ) {x : K} (hx : 1 < v x) :
    v (aeval x f - (f.leadingCoeff : K)*x^f.natDegree) < v x ^ f.natDegree := by
  rw [aeval_def,eval₂_eq_sum_range,Finset.sum_range_succ,leadingCoeff,algebraMap_int_eq,
    Int.coe_castRingHom,add_sub_cancel_right]
  apply v.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans hx).ne')
  intro i hi
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le (intCast_valuation_le_one v _)).trans_lt
    (pow_lt_pow_right₀ hx (Finset.mem_range.mp hi))

private theorem ratio_step {x X c R A B : K} (hx : x ≠ 0) (hc : v c = 1)
    (hr : R ≠ 0) (ha : v (A - R) < v R) (hb : v (B - c * R) < v R)
    (he : X * B = x * A) : v (c * X / x - 1) < 1 ∧ v X = v x := by
  have hvr : v R ≠ 0 := (map_ne_zero v).mpr hr
  have hvc : v (c*R) = v R := by rw [map_mul,hc,one_mul]
  have hvb : v B = v R :=
    (v.map_eq_of_sub_lt (by rw [hvc]; exact hb)).trans hvc
  have hb0 : B ≠ 0 := (map_ne_zero v).mp (hvb.trans_ne hvr)
  have hd : v (c*A-B) < v R := by
    rw [show c*A-B = c*(A-R)-(B-c*R) by ring]
    exact v.map_sub_lt (by rw [map_mul,hc,one_mul]; exact ha) hb
  have heq : c * X / x - 1 = (c*A-B) / B := by
    field_simp
    linear_combination c * he
  have hratio : v (c * X / x - 1) < 1 := by
    rw [heq,v.map_div,hvb,div_lt_one₀ (zero_lt_iff.mpr hvr)]
    exact hd
  have hv := v.map_eq_of_sub_lt (x := 1) (y := c * X / x) (by rw [map_one];exact hratio)
  rw [v.map_div,map_mul,hc,one_mul,map_one,div_eq_one_iff_eq ((map_ne_zero v).mpr hx)] at hv
  exact ⟨hratio,hv⟩

theorem ratio_of_division (V : WeierstrassCurve ℤ) {x X : K} (hx : 1 < v x)
    {k : ℤ} (hkn : k ≠ 0) (hku : v (k : K) = 1)
    (he : X * aeval x (V.ΨSq k) = aeval x (V.Φ k)) :
    v ((k : K)^2 * X / x - 1) < 1 ∧ v X = v x := by
  have hx0 : x ≠ 0 := (map_ne_zero v).mp (zero_lt_one.trans hx).ne'
  have hn : ((k : ℤ) : ℤ) ≠ 0 := hkn
  have ht : 0 < k.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hkn) _
  have ha := leading_approx v (V.Φ k) hx
  rw [V.natDegree_Φ,V.leadingCoeff_Φ,Int.cast_one,one_mul,← map_pow] at ha
  have hb := leading_approx v (Polynomial.X * V.ΨSq k) hx
  rw [natDegree_X_mul (V.ΨSq_ne_zero hn),V.natDegree_ΨSq hn,Nat.sub_add_cancel ht,
    leadingCoeff_mul,leadingCoeff_X,one_mul,V.leadingCoeff_ΨSq hn,Int.cast_pow,Int.cast_id,
    ← map_pow] at hb
  refine ratio_step v hx0 (by rw [map_pow,hku,one_pow]) (pow_ne_zero _ hx0) ha hb ?_
  rw [map_mul,aeval_X,← he]
  ring

end Value

open FNS29

theorem multiple_ratio {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation (AlgebraicClosure ℚ) Γ₀)
    {p : ℕ} (hp : p.Prime) (_hp11 : 11 ≤ p) (hvp : v (p : (AlgebraicClosure ℚ)) < 1)
    {a b : ℤ} {x y X Y : (AlgebraicClosure ℚ)} (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hx : 1 < v x) (k : ℤ)
    (H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular X Y)
    (hk : k • Point.some x y h = Point.some X Y H) :
    v ((k : (AlgebraicClosure ℚ))^2 * X / x - 1) < 1 ∧ v X = v x := by
  let V : WeierstrassCurve ℤ := ⟨0,0,0,3*b,-2*a⟩
  have he : V.map (algebraMap ℤ (AlgebraicClosure ℚ)) = (frey a b).toAffine.baseChange (AlgebraicClosure ℚ) := by
    ext <;> simp [V,frey,Affine.baseChange,WeierstrassCurve.map]
  have hnd : ¬ (p : ℤ) ∣ k := by
    intro hd
    let : Fact p.Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime ht (Point.some_ne_zero h)
    rw [← ho,addOrderOf_dvd_iff_zsmul_eq_zero,hk] at hd
    exact Point.some_ne_zero H hd
  refine ratio_of_division v V hx (fun h => hnd (h ▸ dvd_zero _)) (cast_unit v hp hvp hnd) ?_
  rw [aeval_def,aeval_def,← eval_map,← eval_map,← V.map_ΨSq,← V.map_Φ]
  erw [he]
  exact mul_coord (by simp [frey,Affine.baseChange]) (by simp [frey,Affine.baseChange]) h k H hk

end Mazur9
end

/- RationalProduct -/
section
namespace Mazur9
open Conjectures.Goldbach.FnsTwistsAtTwoAux

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ}

private theorem unit_of_coprime {a b : ℤ} (hab : IsCoprime a b)
    (hb : v (b:(AlgebraicClosure ℚ)) < 1) : v (a:(AlgebraicClosure ℚ)) = 1 := by
  apply le_antisymm (intCast_valuation_le_one _ _)
  by_contra! ha
  obtain ⟨r,s,he⟩ := hab
  have h := congrArg (Int.castRingHom (AlgebraicClosure ℚ)) he
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom] at h
  have H := v.map_add (r*a) (s*b)
  rw [h, map_one, map_mul, map_mul] at H
  exact (not_lt_of_ge H) (max_lt
    ((mul_le_of_le_one_left' (intCast_valuation_le_one v r)).trans_lt ha)
    ((mul_le_of_le_one_left' (intCast_valuation_le_one v s)).trans_lt hb))

theorem rational_bound (hp : p.Prime) (hv : v (p:(AlgebraicClosure ℚ)) < 1)
    (q : ℚ) (hq : 1 < v (q:(AlgebraicClosure ℚ))) : 1 ≤ v (p:(AlgebraicClosure ℚ)) * v (q:(AlgebraicClosure ℚ)) := by
  have he : v (q:(AlgebraicClosure ℚ)) * v (q.den:(AlgebraicClosure ℚ)) = v (q.num:(AlgebraicClosure ℚ)) := by
    rw [← map_mul,Rat.cast_def,div_mul_cancel₀ _ (by simp [q.den_ne_zero])]
  have hd : v (q.den:(AlgebraicClosure ℚ)) ≠ 0 := by simp [q.den_ne_zero]
  have hlt : v (q.den:(AlgebraicClosure ℚ)) < v (q.num:(AlgebraicClosure ℚ)) := by
    rw [← he]
    simpa using (mul_lt_mul_of_pos_right hq (lt_of_le_of_ne zero_le (Ne.symm hd)))
  have hl : v (q.den:(AlgebraicClosure ℚ)) < 1 := hlt.trans_le (intCast_valuation_le_one v q.num)
  have hn := unit_of_coprime v q.isCoprime_num_den (by simpa using hl)
  have hdv : p ∣ q.den := by
    by_contra hdv
    have hcop : IsCoprime (q.den:ℤ) (p:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr hdv).symm
    have hu := unit_of_coprime v hcop (by rw [Int.cast_natCast]; exact hv)
    rw [Int.cast_natCast] at hu
    exact hl.ne hu
  have hle : v (q.den:(AlgebraicClosure ℚ)) ≤ v (p:(AlgebraicClosure ℚ)) := by
    obtain ⟨d,hd'⟩ := hdv
    rw [hd',Nat.cast_mul,map_mul]
    exact mul_le_of_le_one_right' (by simpa using intCast_valuation_le_one v (d:ℤ))
  rw [mul_comm,← hn,← he]
  exact mul_le_mul_of_nonneg_left hle zero_le

theorem invariant_product (s : Finset (AlgebraicClosure ℚ)) (h : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ x ∈ s, g x ∈ s) :
    ∃ q : ℚ, (q:(AlgebraicClosure ℚ)) = ∏ x ∈ s, x := by
  have hu : (∏ x ∈ s, x) ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rw [map_prod]
    exact Finset.prod_nbij' g g.symm (h g) (h g.symm)
      (fun x _ => g.symm_apply_apply x) (fun x _ => g.apply_symm_apply x) (fun _ _ => rfl)
  obtain ⟨q,hq⟩ := hu
  exact ⟨q, by simpa using hq⟩

theorem product_lower (hp : p.Prime) (hv : v (p:(AlgebraicClosure ℚ)) < 1)
    (s : Finset (AlgebraicClosure ℚ)) (hg : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ x ∈ s, g x ∈ s) (r : Γ₀)
    (hr : 1 < r) (hs : s.card = p/2) (h : ∀ x ∈ s, v x = r) :
    1 ≤ v (p:(AlgebraicClosure ℚ)) * r^(p/2) := by
  obtain ⟨q,hq⟩ := invariant_product s hg
  have he : v (q:(AlgebraicClosure ℚ)) = r^(p/2) := by
    rw [hq,map_prod,Finset.prod_congr rfl h,Finset.prod_const,hs]
  rw [← he]
  apply rational_bound v hp hv
  rw [he]
  have := hp.two_le
  exact one_lt_pow₀ hr (by omega)

end Mazur9
end

/- RootProduct -/
section
namespace Mazur9
open Polynomial
noncomputable section

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private theorem step_bound (v : Valuation K Γ₀) (A : Γ₀) (r : K) (g : Polynomial K)
    (h : ∀ n, A * v (((X-C r)*g).coeff n) ≤ 1) :
    ∀ n, (A * max 1 (v r)) * v (g.coeff n) ≤ 1 := by
  have he (n : ℕ) : A * v (g.coeff n - r*g.coeff (n+1)) ≤ 1 := by
    simpa only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] using h (n+1)
  rcases le_total (v r) 1 with hr|hr
  · rw [max_eq_left hr,mul_one]
    intro n
    let m := max n (g.natDegree+1)
    have hm : g.natDegree < m := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    refine Nat.decreasingInduction' (motive := fun k => A * v (g.coeff k) ≤ 1)
      (fun k _ _ ih => ?_) (le_max_left n (g.natDegree+1)) ?_
    · have hu := (mul_le_mul_right (v.map_add
        (g.coeff k - r*g.coeff (k+1)) (r*g.coeff (k+1))) A)
      rw [sub_add_cancel,mul_max,v.map_mul] at hu
      refine hu.trans (max_le (he k) ?_)
      exact (mul_le_mul_right (mul_le_of_le_one_left' hr) A).trans ih
    rw [coeff_eq_zero_of_natDegree_lt hm,v.map_zero,mul_zero]
    exact zero_le_one
  rw [max_eq_right hr]
  intro n
  induction n with
  | zero =>
    have h0 := h 0
    rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,v.map_neg,
      v.map_mul,← mul_assoc] at h0
    exact h0
  | succ n ih =>
    have hu := mul_le_mul_right (v.map_sub (g.coeff n)
      (g.coeff n - r*g.coeff (n+1))) A
    rw [sub_sub_cancel,mul_max,v.map_mul,← mul_assoc] at hu
    refine hu.trans (max_le ?_ (he n))
    exact (mul_le_mul_left (le_mul_of_one_le_right' hr) _).trans ih

private theorem weighted_bound (v : Valuation K Γ₀) (s : Multiset K)
    (f : Polynomial K) (A : Γ₀)
    (h : ∀ n, A * v (f.coeff n) ≤ 1) (hd : (s.map (fun r => X-C r)).prod ∣ f) :
    A * (s.map (fun r => max 1 (v r))).prod * v f.leadingCoeff ≤ 1 := by
  induction s using Multiset.induction_on generalizing f A with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,mul_one]
    exact h _
  | @cons r s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons] at hd
    obtain ⟨g,hg⟩ := hd
    rw [mul_assoc] at hg
    subst f
    rw [Multiset.map_cons,Multiset.prod_cons,← mul_assoc,leadingCoeff_mul,
      leadingCoeff_X_sub_C,one_mul]
    exact ih _ _ (step_bound v A r _ h) (dvd_mul_right _ _)

theorem factor_product_bound (v : Valuation K Γ₀) (f : Polynomial K) (s : Multiset K)
    (h : ∀ n, v (f.coeff n) ≤ 1) (hd : (s.map (fun r => X-C r)).prod ∣ f) :
    v f.leadingCoeff * (s.map (fun r => max 1 (v r))).prod ≤ 1 := by
  have hb := weighted_bound v s f 1 (by simpa using h) hd
  rwa [one_mul,mul_comm] at hb

theorem int_val_le_one (v : Valuation K Γ₀) (z : ℤ) : v (z : K) ≤ 1 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one]
    exact (v.map_add _ _).trans (max_le ih v.map_one.le)
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one]
    exact (v.map_sub _ _).trans (max_le ih v.map_one.le)

variable [CharZero K]

theorem root_multiset_bound (v : Valuation K Γ₀) (f : Polynomial ℤ) (hf : f ≠ 0)
    (s : Multiset K) (hs : s ≤ (f.map (algebraMap ℤ K)).roots) :
    v (f.leadingCoeff : K) * (s.map (fun r => max 1 (v r))).prod ≤ 1 := by
  have hi : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots ((Polynomial.map_ne_zero_iff hi).mpr hf) s).mpr hs
  have h (n : ℕ) : v ((f.map (algebraMap ℤ K)).coeff n) ≤ 1 := by
    rw [coeff_map]
    exact int_val_le_one v _
  have hb := factor_product_bound v _ _ h hd
  rw [leadingCoeff_map_of_injective hi] at hb
  exact hb

theorem root_product_max {ι : Type*} (v : Valuation K Γ₀) (f : Polynomial ℤ)
    (hf : f ≠ 0) (s : Finset ι) (x : ι → K) (hx : Set.InjOn x ↑s)
    (he : ∀ i ∈ s, aeval (x i) f = 0) :
    v (f.leadingCoeff : K) * (∏ i ∈ s, max 1 (v (x i))) ≤ 1 := by
  have hi : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  have hn : (s.val.map x).Nodup := s.nodup.map_on fun _ ha _ hb => hx ha hb
  have hs : s.val.map x ≤ (f.map (algebraMap ℤ K)).roots := by
    apply (Multiset.le_iff_subset hn).mpr
    intro a ha
    obtain ⟨i,hi',rfl⟩ := Multiset.mem_map.mp ha
    rw [mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf),IsRoot.def,eval_map,← aeval_def]
    exact he i hi'
  have hb := root_multiset_bound v f hf _ hs
  rw [Multiset.map_map] at hb
  exact hb

theorem root_product_bound (v : Valuation K Γ₀) (f : Polynomial ℤ) (hf : f ≠ 0)
    {ι : Type*} (s : Finset ι) (x : ι → K) (hx : Set.InjOn x ↑s)
    (he : ∀ i ∈ s, aeval (x i) f = 0) :
    v (f.leadingCoeff : K) * (∏ i ∈ s, v (x i)) ≤ 1 := by
  exact (mul_le_mul_right (Finset.prod_le_prod fun i _ => le_max_right 1 (v (x i)))
    _).trans (root_product_max v f hf s x hx he)

end
end Mazur9
end

/- LineBound -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {p : ℕ} {a b : ℤ} {x y : (AlgebraicClosure ℚ)}

noncomputable def integralFrey (a b : ℤ) : WeierstrassCurve ℤ :=
  ⟨0,0,0,3*b,-2*a⟩

theorem integralFrey_map (a b : ℤ) :
    (integralFrey a b).map (algebraMap ℤ (AlgebraicClosure ℚ)) = (frey a b).toAffine.baseChange (AlgebraicClosure ℚ) := by
  ext <;> simp [integralFrey,frey,Affine.baseChange,WeierstrassCurve.map]

theorem frey_division_zero (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) :
    aeval x ((integralFrey a b).ΨSq p) = 0 := by
  rw [aeval_def,← eval_map,← WeierstrassCurve.map_ΨSq]
  erw [integralFrey_map]
  apply (TorsionCount.smul_eq_zero_iff_ΨSq _ _ h p).mp ht <;>
    simp [frey,Affine.baseChange]

theorem leading_odd (hp : p.Prime) (hp11 : 11 ≤ p) (a b : ℤ) :
    ((integralFrey a b).preΨ p).leadingCoeff = (p:ℤ) := by
  have ho : ¬ Even (p:ℤ) := by
    rw [Int.even_natCast,even_iff_two_dvd,Nat.dvd_prime hp]; omega
  rw [(integralFrey a b).leadingCoeff_preΨ (n := (p:ℤ)) (by simp [hp.ne_zero]),ite_eq_right ho,Int.cast_id]

theorem line_root (hp : p.Prime) (hp11 : 11 ≤ p)
    {P : GeometricPoint (frey a b)} (ht : p • P = 0) (h : LineXs P x) :
    aeval x ((integralFrey a b).preΨ p) = 0 := by
  obtain ⟨k,Y,H,hk⟩ := h
  have hq := frey_division_zero H
    (show p • Point.some x Y H = 0 by rw [← hk,smul_comm,ht,zsmul_zero])
  have ho : ¬ Even (p:ℤ) := by
    rw [Int.even_natCast,even_iff_two_dvd,Nat.dvd_prime hp]; omega
  rw [ΨSq,ite_eq_right ho,mul_one,map_pow,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hq
  exact hq

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem line_size (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hvp : v (p:(AlgebraicClosure ℚ)) < 1) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hx : 1 < v x)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h) :
    v (p:(AlgebraicClosure ℚ)) * v x^(p/2) = 1 := by
  obtain ⟨s,hc,hm,hg⟩ := line_set hp hp11 _ (Point.some_ne_zero h) ht hs
  have he (t : (AlgebraicClosure ℚ)) (ht' : t ∈ s) : v t = v x := by
    obtain ⟨k,Y,H,hk⟩ := (hm t).mp ht'
    exact (multiple_ratio v hp hp11 hvp h ht hx k H hk).2
  refine le_antisymm ?_ (product_lower v hp hvp s hg _ hx hc he)
  let V := integralFrey a b
  have hb := root_product_bound v (V.preΨ p) (V.preΨ_ne_zero (by simp [hp.ne_zero]))
    s (fun z => z) (fun _ _ _ _ e => e) (fun t hu => line_root hp hp11 ht ((hm t).mp hu))
  rw [show (V.preΨ p).leadingCoeff = (p:ℤ) from leading_odd hp hp11 a b,
    Int.cast_natCast,Finset.prod_congr rfl he,Finset.prod_const,hc] at hb
  exact hb

end Mazur9
end

/- ResidueDivision -/
section
namespace Mazur9
open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux.TorsionCount
open scoped Classical

variable {K : Type*} [Field K] {W : Affine K} {x y : K}

theorem smul_eq_zero_iff_ΨSq [NeZero (2 : K)] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (h : W.Nonsingular x y) (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [smul_eq_zero_iff_eds ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, pow_eq_zero_iff two_ne_zero]

theorem residue_division {p : ℕ} [CharP K p] (hp : 2 < p)
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (h : W.Nonsingular x y) :
    p • Point.some x y h = 0 ↔ (W.ΨSq p).eval x = 0 := by
  have : NeZero (2 : K) := ⟨by
    change ((2 : ℕ) : K) ≠ 0
    exact mt (CharP.cast_eq_zero_iff K p _).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)⟩
  exact smul_eq_zero_iff_ΨSq ha₁ ha₃ h p

end Mazur9
end
