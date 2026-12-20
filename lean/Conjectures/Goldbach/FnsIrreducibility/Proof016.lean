import Conjectures.Goldbach.FnsIrreducibility.Proof006
import Conjectures.Goldbach.FnsIrreducibility.LineSet
import Conjectures.Goldbach.FnsIrreducibility.Proof009
import Conjectures.Goldbach.FnsIrreducibility.Proof010
import Conjectures.Goldbach.FnsIrreducibility.Proof012
import Conjectures.Goldbach.FnsIrreducibility.Proof013
import Conjectures.Goldbach.FnsIrreducibility.Proof014
import Conjectures.Goldbach.FnsIrreducibility.Proof015

/- AwayTrace -/
section
namespace Mazur9
open FNS29 Mazur8 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

variable {p q : ℕ} {a b c : ℤ}

theorem away_root (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : 6 ∣ c)
    (hs : Stable p (frey a b)) (hq : q.Prime) (hne : q ≠ p) :
    ∃ r : ZMod q, aeval r ((integralFrey a b).ΨSq p) = 0 := by
  obtain ⟨s,hmem⟩ := all_xs hp hp11 a b
  obtain ⟨V,g,hv,hf⟩ := frob_away hq s
  obtain ⟨P,hn,ht,hg⟩ := all_vectors hp hp11 ha hc cop he h6 hs g
  rcases P with _|⟨x,y,h⟩
  · exact (hn rfl).elim
  rw [Point.map_some] at hg
  have hx := away_integral hp hp11 hq hne V hv h ht
  have hgx : g x = x := Point.X_eq_iff.mpr hg
  have hu := hf x (hmem x y h ht) hx
  rw [hgx] at hu
  exact frob_root V.valuation hq hv hx hu (frey_division_zero h ht)

theorem away_count (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : 6 ∣ c)
    (hs : Stable p (frey a b)) [hq : Fact q.Prime] (h3 : 3 < q) (hne : q ≠ p)
    (hd : ¬ (q : ℤ) ∣ c) :
    ∃ d : ℤ, (d : ZMod q) ≠ 0 ∧ p ∣ pointCount q (a*d^3) (b*d^2) := by
  obtain ⟨r,hr⟩ := away_root hp hp11 ha hc cop he h6 hs hq.out hne
  exact twist_root hp h3 (good_at_q h3 he hd) hr

theorem away_trace (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : 6 ∣ c)
    (hs : Stable p (frey a b)) [Fact q.Prime] (h3 : 3 < q) (hne : q ≠ p)
    (hd : ¬ (q : ℤ) ∣ c) :
    (intTrace q a b : ZMod p)^2 = ((q:ZMod p)+1)^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hu,hdiv⟩ := away_count hp hp11 ha hc cop he h6 hs h3 hne hd
  have hc' := count_eq h3 (residue_twist_elliptic (good_at_q h3 he hd) hu)
  have heq := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rw [twist_int_trace a b hu] at hc'
  have hh := congrArg (Int.castRingHom (ZMod p)) hc'
  simp only [map_add,map_natCast,map_mul,map_one,Int.coe_castRingHom, heq] at hh
  rcases quadraticChar_dichotomy hu with h|h
  · rw [h,Int.cast_one,one_mul] at hh
    exact (sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inr (by linear_combination -hh)))
  · rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at hh
    exact (sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inl (by linear_combination hh)))

theorem small_dvd (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : 6 ∣ c)
    (hs : Stable p (frey a b)) (hq : q.Prime) (h3 : 3 < q) (hl : 2*q+1 < p) : (q : ℤ) ∣ c := by
  let : Fact q.Prime := ⟨hq⟩
  by_contra hd
  obtain ⟨d,hu,hdiv⟩ := away_count hp hp11 ha hc cop he h6 hs h3 (by omega : q ≠ p) hd
  have hc' := count_eq h3 (residue_twist_elliptic (good_at_q h3 he hd) hu)
  have hb := abs_le.mp (intTrace_bound q (a*d^3) (b*d^2))
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdiv

end Mazur9
end

/- CosetClose -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

theorem translate_close {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation (AlgebraicClosure ℚ) Γ₀)
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hv : v (p : (AlgebraicClosure ℚ)) < 1)
    {a b : ℤ} {x y X Y u w : (AlgebraicClosure ℚ)}
    (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hx : 1 < v x)
    (H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular X Y) (hX : v X ≤ 1)
    (h' : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular u w) (hu : v u ≤ 1)
    (k : ℤ) (hk : Point.some X Y H + k • Point.some x y h = Point.some u w h') :
    v (u - X) < 1 := by
  by_contra! he
  let W := (frey a b).toAffine.baseChange (AlgebraicClosure ℚ)
  have hne : u ≠ X := by
    intro hz
    rw [hz,sub_self,map_zero] at he
    exact one_ne_zero (le_antisymm he zero_le)
  have ha₁ : W.a₁ = 0 := by simp [W,frey,Affine.baseChange]
  have ha₂ : W.a₂ = 0 := by simp [W,frey,Affine.baseChange]
  have ha₃ : W.a₃ = 0 := by simp [W,frey,Affine.baseChange]
  have ha₄ : v W.a₄ ≤ 1 := by
    simpa [W,frey,Affine.baseChange] using intCast_valuation_le_one v (3*b)
  have ha₆ : v W.a₆ ≤ 1 := by
    simpa [W,frey,Affine.baseChange] using intCast_valuation_le_one v (-2*a)
  have ord {r s : (AlgebraicClosure ℚ)} (hr : W.Nonsingular r s) (hr' : v r ≤ 1) : v s ≤ 1 :=
    integral_y_of_integral_x v hr.1 hr' (by rw [ha₁,map_zero];exact zero_le_one)
      (by rw [ha₂,map_zero];exact zero_le_one) (by rw [ha₃,map_zero];exact zero_le_one)
      ha₄ ha₆
  have hm : v (W.slope u X w (W.negY X Y)) ≤ 1 := by
    rw [slope_of_X_ne hne,negY,ha₁,ha₃,zero_mul,sub_zero,sub_zero,v.map_div]
    apply (div_le_one₀ (zero_lt_one.trans_le he)).mpr
    exact (v.map_sub _ _).trans ((max_le (ord h' hu)
      (by rw [v.map_neg]; exact ord H hX)).trans he)
  have heq : k • Point.some x y h = Point.some u w h' - Point.some X Y H := by
    rw [← hk,add_sub_cancel_left]
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hne] at heq
  have hh := (multiple_ratio v hp hp11 hv h ht hx k _ heq).2
  apply hx.not_ge
  rw [← hh]
  change v (W.addX u X (W.slope u X w (W.negY X Y))) ≤ 1
  rw [addX,ha₁,ha₂,zero_mul,add_zero,sub_zero]
  exact (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans (max_le
    (by rw [map_pow];exact pow_le_one₀ zero_le hm) hu)) hX)

end Mazur9
end

/- CosetProduct -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {p : ℕ} {a b : ℤ}

private theorem index_mod {M : Type*} [AddCommGroup M] {P : M} [Fact p.Prime]
    (ho : addOrderOf P = p) (k : ℤ) : ∃ i : Fin p, i.val • P = k • P := by
  refine ⟨⟨(k : ZMod p).val,(k : ZMod p).val_lt⟩,?_⟩
  rw [← natCast_zsmul,eq_comm,← addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,ho,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast]
  exact ZMod.natCast_zmod_val _

private theorem coset_no_neg {M : Type*} [AddCommGroup M] {P Q : M}
    (ho : Odd p) (hq : p • Q = 0) (hout : ∀ k : ℤ, Q ≠ k • P) (i j : ℕ) :
    Q + i • P ≠ -(Q + j • P) := by
  intro h
  have hh : (2 : ℤ) • Q = -((i : ℤ)+j) • P := by
    rw [two_zsmul,neg_smul,add_smul,natCast_zsmul,natCast_zsmul]
    apply eq_neg_of_add_eq_zero_left
    rw [add_add_add_comm,h,neg_add_cancel]
  obtain ⟨n,hn⟩ := ho
  have h2 : ((n+1 : ℕ) : ℤ) * 2 = (p : ℤ)+1 := by omega
  apply hout (((n+1 : ℕ) : ℤ) * -((i : ℤ)+j))
  rw [mul_smul,← hh,← mul_smul,h2,add_smul,natCast_zsmul,hq,one_smul,zero_add]

theorem coset_set {P Q : GeometricPoint (frey a b)}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hn : P ≠ 0) (ht : p • P = 0) (hq : p • Q = 0)
    (hout : ∀ k : ℤ, Q ≠ k • P)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hsign : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ k : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom Q =
        Q + k • P ∨ Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = -Q + k • P) :
    ∃ s : Finset (AlgebraicClosure ℚ), s.card = p ∧
      (∀ x ∈ s, ∃ (k : ℤ) (y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
        Q + k • P = Point.some x y h) ∧
      ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ x ∈ s, g x ∈ s := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := addOrderOf_eq_prime ht hn
  have hcoord (i : Fin p) :
      ∃ (x y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
        Q + i.val • P = Point.some x y h := by
    cases he : Q + i.val • P with
    | zero =>
      apply False.elim
      apply hout (-(i.val : ℤ))
      rw [neg_smul,natCast_zsmul]
      exact eq_neg_of_add_eq_zero_left he
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose X Y hXY he using hcoord
  have hi : Function.Injective X := by
    intro i j hij
    have hh : Q + i.val • P = Q + j.val • P ∨ Q + i.val • P = -(Q + j.val • P) := by
      rw [he i,he j]
      exact Point.X_eq_iff.mp hij
    have hn' := coset_no_neg (hp.odd_of_ne_two (by omega)) hq hout i.val j.val
    have hm := nsmul_inj_mod.mp (add_left_cancel (hh.resolve_right hn'))
    rw [ho,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hm
    exact Fin.ext hm
  let s := Finset.univ.image X
  have hmem (k : ℤ) {x y : (AlgebraicClosure ℚ)} {H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y}
      (hh : Q + k • P = Point.some x y H ∨ Q + k • P = -Point.some x y H) : x ∈ s := by
    obtain ⟨i,hi'⟩ := index_mod ho k
    rw [← hi',he i] at hh
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Point.X_eq_iff.mpr hh⟩
  refine ⟨s,?_,?_,?_⟩
  · unfold s
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i.val,Y i,hXY i,by rw [natCast_zsmul,he]⟩
  intro g x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨m,hm⟩ := hs g
  obtain ⟨k,hk⟩ := hsign g
  have hg := congrArg (Point.map (W' := (frey a b).toAffine) g.toAlgHom) (he i)
  rw [← natCast_zsmul,map_add,map_zsmul,hm,← mul_smul,Point.map_some] at hg
  rcases hk with hk|hk
  · rw [hk,add_assoc,← add_smul] at hg
    exact hmem (k+i.val*m) (Or.inl hg)
  rw [hk,add_assoc,← add_smul] at hg
  have hh := congrArg Neg.neg hg
  rw [neg_add,neg_neg,← neg_smul] at hh
  exact hmem (-(k+i.val*m)) (Or.inr hh)

end Mazur9
end

/- CosetFixed -/
section
namespace Mazur9
open Mazur8 FNS29 WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem coset_fixed {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp11 : 11 ≤ p)
    (hv : v (p : (AlgebraicClosure ℚ)) < 1) {a b c : ℤ}
    (he : a^2+b^3=c^p) (hd : ¬ (p : ℤ) ∣ c) {x y X Y : (AlgebraicClosure ℚ)}
    (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hx : 1 < v x)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h)
    (H : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular X Y)
    (hq : p • Point.some X Y H = 0) (hX : v X ≤ 1)
    (hout : ∀ k : ℤ, Point.some X Y H ≠ k • Point.some x y h)
    (hsign : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ k : ℤ,
      Point.map (W' := (frey a b).toAffine) g.toAlgHom (Point.some X Y H) =
        Point.some X Y H + k • Point.some x y h ∨
      Point.map (W' := (frey a b).toAffine) g.toAlgHom (Point.some X Y H) =
        -Point.some X Y H + k • Point.some x y h) : FixedAtP p a b := by
  obtain ⟨s,hc,hm,hg⟩ := coset_set hp hp11 (Point.some_ne_zero h) ht hq hout hs hsign
  have hi (z : (AlgebraicClosure ℚ)) (hz : z ∈ s) : v z ≤ 1 := by
    obtain ⟨k,w,h',hk⟩ := hm z hz
    exact coset_integral v hp hp11 hv h ht hx hs hq hout k 1 z w h' (by rw [one_smul,hk])
  have hclose (z : (AlgebraicClosure ℚ)) (hz : z ∈ s) : v (z-X) < 1 := by
    obtain ⟨k,w,h',hk⟩ := hm z hz
    exact translate_close v hp hp11 hv h ht hx H hX h' (hi z hz) k hk
  obtain ⟨r,hr⟩ := product_root v hp hv hX s hc hg hi hclose (frey_division_zero H hq)
  exact fixed_of_root (by omega) he hd hr

end Mazur9
end

/- FreyFixed -/
section
namespace Mazur9
open FNS29 Mazur8 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical NumberField
set_option maxHeartbeats 600000 in

theorem frey_fixed {p : ℕ} [hpr : Fact p.Prime] {a b c : ℤ}
    (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : 6 ∣ c)
    (hd : ¬ (p : ℤ) ∣ c) (hs0 : Stable p (frey a b)) : FixedAtP p a b := by
  have hp := hpr.out
  obtain ⟨P,hn,ht,hs⟩ := hs0
  obtain ⟨I,hI,hi,V,hv,hr⟩ := inertia_place p hp
  by_cases hint : LineIntegral V.valuation P
  · exact integral_fixed hp11 ha hc cop he hd I hi V hv hr P hn ht hs hint
  unfold LineIntegral at hint
  push Not at hint
  obtain ⟨x,⟨k,y,h,hk⟩,hx⟩ := hint
  have ht' : p • Point.some x y h = 0 := by rw [← hk,smul_comm,ht,zsmul_zero]
  have hs' (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
      (Point.some x y h) = m • Point.some x y h := by
    obtain ⟨m,hm⟩ := hs g
    exact ⟨m, by rw [← hk,map_zsmul,hm,smul_comm]⟩
  let := frey_elliptic hc he
  obtain ⟨X,Y,H,hq,hX,hout'⟩ := exists_outside_line V.valuation hp hp11 hv h ht' hx hs'
  have hout (j : ℤ) : Point.some X Y H ≠ j • Point.some x y h :=
    fun e => hout' ⟨j,Y,H,e.symm⟩
  apply coset_fixed V.valuation hp hp11 hv he hd h ht' hx hs' H hq hX hout
  exact quotient_sign hp hp11 (Point.some_ne_zero h) ht' hq hout hs' I hi
    (quotient_at V.valuation hp hp11 hv cop h ht' hx hs' hq hout I hr)
    (fun J _ hj => quotient_away hp hp11 hc cop he h6 (Point.some_ne_zero h)
      ht' hq hout hs' J hj)

end Mazur9
end
