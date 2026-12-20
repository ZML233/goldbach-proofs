import Conjectures.Goldbach.FnsIrreducibility.Proof002
import Conjectures.Goldbach.FnsIrreducibility.Proof005
import Conjectures.Goldbach.FnsIrreducibility.Proof009
import Mathlib

/- FixedOfRoot -/
section
namespace Mazur9
open Mazur8 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

theorem fixed_of_root {p : ℕ} [Fact p.Prime] {a b c : ℤ} (hp : 3 < p)
    (he : a^2+b^3=c^p) (hc : ¬ (p:ℤ) ∣ c) {r : ZMod p}
    (hr : aeval r ((integralFrey a b).ΨSq p) = 0) : FixedAtP p a b := by
  let L := AlgebraicClosure (ZMod p)
  let i := algebraMap (ZMod p) L
  let W := (residueFrey p a b).toAffine.baseChange L
  let t := r^3 + 3*(b : ZMod p)*r - 2*(a : ZMod p)
  have : W.IsElliptic := by
    have := residue_elliptic hp he hc
    change ((residueFrey p a b).map i).IsElliptic
    infer_instance
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (i t) two_pos
  have hxy : W.Nonsingular (i r) y := by
    rw [← equation_iff_nonsingular,equation_iff,hy]
    simp [t,W,i,Affine.baseChange,residueFrey,sub_eq_add_neg]
  refine ⟨Point.some (i r) y hxy,Point.some_ne_zero hxy,?_,?_⟩
  · have hi : (integralFrey a b).map (algebraMap ℤ (ZMod p)) = residueFrey p a b := by
      ext <;> simp [integralFrey,WeierstrassCurve.map,residueFrey]
    rw [aeval_def,← eval_map,← WeierstrassCurve.map_ΨSq,hi] at hr
    apply (residue_division (p := p) (by omega) _ _ hxy).mpr
    · change (((residueFrey p a b).map i).ΨSq p).eval (i r) = 0
      rw [WeierstrassCurve.map_ΨSq,eval_map_apply,hr,map_zero]
    · simp [W,Affine.baseChange,residueFrey]
    · simp [W,Affine.baseChange,residueFrey]
  · let f := FiniteField.frobeniusAlgHom (ZMod p) L
    have hfy : f y ^ 2 = y ^ 2 := by rw [← map_pow,hy]; exact f.commutes t
    have hff : f (f y) = y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfy with h|h
      · rw [h,h]
      · rw [h,map_neg,h,neg_neg]
    rw [residueFrob,Point.map_some,Point.map_some,Point.some.injEq]
    exact ⟨(congrArg f (f.commutes r)).trans (f.commutes r),hff⟩

end Mazur9
end

/- AboveOne -/
section
namespace Mazur8
open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical Topology Pointwise
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

private theorem lift_int (M : IntermediateField ℚ (AlgebraicClosure ℚ)) {x : 𝓞 (AlgebraicClosure ℚ)} (hx : (x : (AlgebraicClosure ℚ)) ∈ M) :
    ∃ y : 𝓞 M, algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) y = x := by
  let y : M := ⟨x,hx⟩
  have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := (AlgebraicClosure ℚ))).mp x.property
  exact ⟨⟨y,hy⟩, NumberField.RingOfIntegers.coe_injective rfl⟩
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

private theorem restrict_int (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ M] (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (x : 𝓞 M) :
    algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) (AlgEquiv.restrictNormalHom M g • x) =
      g • algebraMap (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) x := by
  apply NumberField.RingOfIntegers.coe_injective
  exact AlgEquiv.restrictNormal_commutes g M (x : M)
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem maximal_conjugate {p : ℕ} (hp : p.Prime)
    (I J : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] [J.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (hj : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ J) : ∃ σ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), σ • I = J := by
  let : Fact p.Prime := ⟨hp⟩
  let t (s : Finset (𝓞 (AlgebraicClosure ℚ))) : Set (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) := ⋂ x ∈ s, {g | g • x ∈ J ↔ x ∈ I}
  have hclosedx (x : 𝓞 (AlgebraicClosure ℚ)) : IsClosed {g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) | g • x ∈ J ↔ x ∈ I} := by
    let N := (FiniteGaloisIntermediateField.adjoin ℚ ({x.val} : Set (AlgebraicClosure ℚ))).toIntermediateField
    obtain ⟨y,hy⟩ := lift_int N (x := x)
      (FiniteGaloisIntermediateField.subset_adjoin ℚ {x.val} (by simp))
    let S : Set (N ≃ₐ[ℚ] N) := {f | algebraMap (𝓞 N) (𝓞 (AlgebraicClosure ℚ)) (f • y) ∈ J ↔ x ∈ I}
    convert (isClosed_discrete S).preimage (InfiniteGalois.restrictNormalHom_continuous N) using 1
    ext g
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, restrict_int, hy]
  have hclosed (s : Finset (𝓞 (AlgebraicClosure ℚ))) : IsClosed (t s) :=
    isClosed_iInter fun x => isClosed_iInter fun _ => hclosedx x
  have hne (s : Finset (𝓞 (AlgebraicClosure ℚ))) : (t s).Nonempty := by
    let S := s.image (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
    let N := (FiniteGaloisIntermediateField.adjoin ℚ (S : Set (AlgebraicClosure ℚ))).toIntermediateField
    have : NumberField N := NumberField.of_module_finite ℚ N
    have hI : (I.under (𝓞 N)).IsPrime := Ideal.IsPrime.comap _
    have hJ : (J.under (𝓞 N)).IsPrime := Ideal.IsPrime.comap _
    let π := Ideal.span {(p : ℤ)}
    have hi' : (I.under (𝓞 N)).LiesOver π := by
      refine ⟨Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p)
        Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
      change algebraMap (𝓞 N) (𝓞 (AlgebraicClosure ℚ)) (algebraMap ℤ (𝓞 N) (p : ℤ)) ∈ I
      simpa using hi
    have hj' : (J.under (𝓞 N)).LiesOver π := by
      refine ⟨Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p)
        Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
      change algebraMap (𝓞 N) (𝓞 (AlgebraicClosure ℚ)) (algebraMap ℤ (𝓞 N) (p : ℤ)) ∈ J
      simpa using hj
    obtain ⟨τ,hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup π (I.under (𝓞 N))
      (J.under (𝓞 N)) (N ≃ₐ[ℚ] N)
    obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ
    refine ⟨g, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    have hxN : (x : (AlgebraicClosure ℚ)) ∈ N := FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set (AlgebraicClosure ℚ))
      (Finset.mem_image_of_mem _ hx)
    obtain ⟨y,hy⟩ := lift_int N hxN
    have he : τ • y ∈ J.under (𝓞 N) ↔ y ∈ I.under (𝓞 N) := by
      rw [← hτ,Ideal.smul_mem_pointwise_smul_iff]
    change algebraMap (𝓞 N) (𝓞 (AlgebraicClosure ℚ)) (τ • y) ∈ J ↔ algebraMap (𝓞 N) (𝓞 (AlgebraicClosure ℚ)) y ∈ I at he
    rwa [← hg, restrict_int, hy] at he
  have hd : Directed (· ⊇ ·) t := by
    intro s s'
    have hsub {a b : Finset (𝓞 (AlgebraicClosure ℚ))} (hab : a ⊆ b) : t b ⊆ t a := by
      intro g hg
      exact Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx =>
        Set.mem_iInter.mp (Set.mem_iInter.mp hg x) (hab hx)
    exact ⟨s ∪ s', hsub Finset.subset_union_left, hsub Finset.subset_union_right⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd hne
    (fun s => (hclosed s).isCompact) hclosed
  refine ⟨g,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := (MulAction.toPerm g).surjective x
  change g • y ∈ g • I ↔ g • y ∈ J
  rw [Ideal.smul_mem_pointwise_smul_iff]
  exact (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hg {y}) y) (by simp) :
    g • y ∈ J ↔ y ∈ I).symm
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

def PowerOne (d p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ P : GeometricPoint E, P ≠ 0 → p • P = 0 →
    (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P) →
    ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (k : ℕ), (k = 0 ∨ k = d) ∧
      ∃ I : Ideal (𝓞 (AlgebraicClosure ℚ)), I.IsMaximal ∧ (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I ∧
        ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P →
          ∀ n : ℕ, n < p → g ζ = ζ ^ n → (m : ZMod p) ^ d = (n : ZMod p) ^ k
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 450000 in

theorem above_of_one {d p : ℕ} {E : WeierstrassCurve ℚ} (hp : p.Prime)
    (h : PowerOne d p E) : PowerAbove d p E := by
  let : Fact p.Prime := ⟨hp⟩
  intro P hn ht hs
  obtain ⟨ζ,hζ,k,hk,I,hI,hi,hg⟩ := h P hn ht hs
  obtain ⟨χ,_,hχ⟩ := stable_character hp hn ht hs
  refine ⟨ζ,hζ,k,hk,?_⟩
  intro J hJ hj
  obtain ⟨σ,rfl⟩ := maximal_conjugate hp I J hi hj
  rw [Ideal.inertia_smul]
  rintro _ ⟨g,hg',rfl⟩ m hm n hn' he
  have hconj (φ : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))) →* (ZMod p)ˣ) : φ (MulAut.conj σ g) = φ g := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,mul_comm (φ σ),mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨m',hm'⟩ := hs g
  have he' : g ζ = ζ ^ n := by
    rw [← hζ.autToPow_spec ℚ g,← hconj (hζ.autToPow ℚ), hζ.autToPow_spec ℚ (MulAut.conj σ g)]
    exact he
  rw [← hχ _ _ hm]
  change (χ (MulAut.conj σ g) : ZMod p) ^ d = _
  rw [hconj χ,hχ g m' hm']
  exact hg g hg' m' hm' n hn' he'

end Mazur8
end

/- CycloRatio -/
section
namespace Mazur9

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem cyclo_residue_char (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : (AlgebraicClosure ℚ)) < 1) : CharP (IsLocalRing.ResidueField v.valuationSubring) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (IsLocalRing.residue v.valuationSubring),
    IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  change v (v.valuationSubring.subtype p) < 1
  rwa [map_natCast]

theorem cyclo_geom (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : (AlgebraicClosure ℚ)) < 1) {ζ : (AlgebraicClosure ℚ)} (hz : IsPrimitiveRoot ζ p) (n : ℕ) :
    ∃ s : v.valuationSubring, (s : (AlgebraicClosure ℚ)) * (ζ - 1) = ζ^n - 1 ∧
      IsLocalRing.residue v.valuationSubring s = n := by
  have : Fact p.Prime := ⟨hp⟩
  have := cyclo_residue_char v hp hvp
  have hv : v ζ = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).mp
    rw [← map_pow, hz.pow_eq_one, map_one]
  let R := v.valuationSubring
  let ρ := IsLocalRing.residue R
  let z : R := ⟨ζ, hv.le⟩
  have hpow : z^p = 1 := by
    apply R.subtype_injective
    rw [map_pow, map_one]
    exact hz.pow_eq_one
  have hred : ρ z = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [sub_pow_char, ← map_pow, hpow, map_one, one_pow, sub_self]
  refine ⟨∑ i ∈ Finset.range n, z^i, ?_, ?_⟩
  · change R.subtype (∑ i ∈ Finset.range n, z^i) * (ζ - 1) = _
    simp only [map_sum, map_pow, show R.subtype z = ζ from rfl]
    exact geom_sum_mul ζ n
  · change ρ (∑ i ∈ Finset.range n, z^i) = _
    simp [map_sum, hred]

theorem cyclo_uniformizer (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : (AlgebraicClosure ℚ)) < 1) {ζ : (AlgebraicClosure ℚ)} (hz : IsPrimitiveRoot ζ p) :
    v (ζ-1)^(p-1) = v (p : (AlgebraicClosure ℚ)) := by
  have := cyclo_residue_char v hp hvp
  have hprod : ∏ i ∈ Finset.range (p-1), (1 - ζ^(i+1)) = (p : (AlgebraicClosure ℚ)) := by
    have hz' : IsPrimitiveRoot ζ (p-1+1) := by rwa [Nat.sub_add_cancel hp.pos]
    rw [hz'.prod_one_sub_pow_eq_order, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
  rw [← hprod, map_prod]
  calc
    _ = ∏ _i ∈ Finset.range (p-1), v (ζ - 1) := by rw [Finset.prod_const, Finset.card_range]
    _ = _ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨s, hs, hr⟩ := cyclo_geom v hp hvp hz (i+1)
      have hv : v (s : (AlgebraicClosure ℚ)) = 1 := by
        apply le_antisymm s.2
        by_contra! h
        have he := (IsLocalRing.residue_eq_zero_iff s).mpr (v.mem_maximalIdeal_iff.mpr h)
        rw [hr, CharP.cast_eq_zero_iff _ p] at he
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega) he
      rw [v.map_sub_swap 1 _, ← hs, map_mul, hv, one_mul]

private theorem cyclo_compare (v : Valuation (AlgebraicClosure ℚ) Γ₀) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (m : ℤ) (s : v.valuationSubring) {x t : (AlgebraicClosure ℚ)} (hu : v (x*t^2) = 1)
    (hs : g t = (s : (AlgebraicClosure ℚ)) * t) (he : v ((m : (AlgebraicClosure ℚ))^2*g x/x-1) < 1) :
    (m : IsLocalRing.ResidueField v.valuationSubring)^2 =
      (IsLocalRing.residue v.valuationSubring s)^2 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h,zero_mul,map_zero] at hu
    exact zero_ne_one hu
  have he' : v (g x / x * (s : (AlgebraicClosure ℚ))^2 - 1) < 1 := by
    calc
      _ = v ((g x / x * (s : (AlgebraicClosure ℚ))^2 - 1) * (x*t^2)) := by rw [map_mul,hu,mul_one]
      _ = v (g (x*t^2) - x*t^2) := by
        rw [map_mul g, map_pow g, hs]
        congr 1
        field_simp
      _ < 1 := hg _ hu.le
  have hmul {a b : (AlgebraicClosure ℚ)} (ha : v a < 1) (hb : v b ≤ 1) : v (a*b^2) < 1 := by
    rw [map_mul, map_pow]
    calc
      _ ≤ v a * 1^2 := by gcongr; exact zero_le
      _ < 1 := by rwa [one_pow,mul_one]
  let R := v.valuationSubring
  have hm : v (m : (AlgebraicClosure ℚ)) ≤ 1 := by
    rw [← map_intCast R.subtype m]
    exact (m : R).2
  have hdiff : v ((m : (AlgebraicClosure ℚ))^2 - (s : (AlgebraicClosure ℚ))^2) < 1 := by
    rw [show (m : (AlgebraicClosure ℚ))^2 - (s : (AlgebraicClosure ℚ))^2 =
      ((m : (AlgebraicClosure ℚ))^2*g x/x-1)*(s : (AlgebraicClosure ℚ))^2 - (g x/x*(s : (AlgebraicClosure ℚ))^2-1)*(m : (AlgebraicClosure ℚ))^2 by ring]
    exact v.map_sub_lt (hmul he s.2) (hmul he' hm)
  rw [← sub_eq_zero, ← map_intCast (IsLocalRing.residue R) m, ← map_pow, ← map_pow,
    ← map_sub, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  change v (R.subtype ((m : R)^2 - s^2)) < 1
  rw [map_sub, map_pow, map_pow, map_intCast]
  exact hdiff

theorem cyclo_ratio (v : Valuation (AlgebraicClosure ℚ) Γ₀) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hvp : v (p : (AlgebraicClosure ℚ)) < 1) {ζ : (AlgebraicClosure ℚ)} (hz : IsPrimitiveRoot ζ p) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (m : ℤ) (n : ℕ) (_hn : n < p) (hgn : g ζ = ζ^n)
    {x : (AlgebraicClosure ℚ)} (hx : v (p : (AlgebraicClosure ℚ)) * v x^(p/2) = 1) (he : v ((m : (AlgebraicClosure ℚ))^2*g x/x-1) < 1) :
    (m : ZMod p)^2 = (n : ZMod p)^2 := by
  have hu : v (x*(ζ-1)^2) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by omega : p/2 ≠ 0)).mp
    have ho : 2 * (p/2) = p-1 := by
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
      omega
    rw [map_mul, map_pow, mul_pow, ← pow_mul, ho, cyclo_uniformizer v hp hvp hz, mul_comm]
    exact hx
  obtain ⟨s, hs, hr⟩ := cyclo_geom v hp hvp hz n
  have hd := cyclo_compare v g hg m s hu (by rw [map_sub, map_one, hgn, hs]) he
  rw [hr] at hd
  have : Fact p.Prime := ⟨hp⟩
  have := cyclo_residue_char v hp hvp
  let φ := ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField v.valuationSubring)
  apply φ.injective
  rw [map_pow, map_pow, map_intCast, map_natCast]
  exact hd

end Mazur9
end
