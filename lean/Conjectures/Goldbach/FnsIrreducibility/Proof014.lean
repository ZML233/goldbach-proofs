import Conjectures.Goldbach.FnsIrreducibility.GoodAway
import Conjectures.Goldbach.FnsIrreducibility.Proof009
import Conjectures.Goldbach.FnsIrreducibility.Proof010
import Conjectures.Goldbach.FnsIrreducibility.Proof013

/- QuotientBasis -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

private theorem pair_cover (W : Affine (AlgebraicClosure ℚ)) (x : (AlgebraicClosure ℚ)) :
    ∃ s : Finset W.Point, s.card ≤ 2 ∧ ∀ y (h : W.Nonsingular x y), Point.some x y h ∈ s := by
  by_cases he : ∃ y, W.Nonsingular x y
  · obtain ⟨y,h⟩ := he
    let U := Point.some x y h
    refine ⟨{U,-U},Finset.card_le_two,?_⟩
    intro z hz
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact Point.X_eq_iff.mp rfl
  · exact ⟨∅,by simp,fun y hy => (he ⟨y,hy⟩).elim⟩

variable {p : ℕ} {a b : ℤ}

theorem torsion_cover (hp : p.Prime) (hp11 : 11 ≤ p) (a b : ℤ) :
    ∃ s : Finset (GeometricPoint (frey a b)), s.card ≤ p^2 ∧ ∀ T, p • T = 0 → T ∈ s := by
  let W := (frey a b).toAffine.baseChange (AlgebraicClosure ℚ)
  choose pairs hb hm using pair_cover W
  let f := (integralFrey a b).preΨ p
  let roots := (f.aroots (AlgebraicClosure ℚ)).toFinset
  have hr : roots.card ≤ (p^2-1)/2 := by
    refine Multiset.toFinset_card_le _ |>.trans ?_
    rw [aroots]
    apply card_roots' _ |>.trans
    apply natDegree_map_le |>.trans
    have h := (integralFrey a b).natDegree_preΨ_le p
    rw [Int.natAbs_natCast] at h
    exact h.trans (by split <;> omega)
  refine ⟨insert 0 (roots.biUnion pairs),?_,?_⟩
  · have hpair : (roots.biUnion pairs).card ≤ roots.card * 2 := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using Finset.sum_le_sum (s := roots) (fun z _ => hb z)
    have hpos := pow_pos hp.pos 2
    exact (Finset.card_insert_le _ _).trans (by omega)
  · intro T ht
    cases T with
    | zero => exact Finset.mem_insert_self _ _
    | some x y h =>
      apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨x,?_,hm x y h⟩
      rw [show roots = _ from rfl,Multiset.mem_toFinset,mem_aroots]
      exact ⟨(integralFrey a b).preΨ_ne_zero (by simp [hp.ne_zero]),
        line_root hp hp11 ht ⟨1,y,h,one_smul _ _⟩⟩

private theorem span_of_cover {M : Type*} [AddCommGroup M] {P Q : M} (hp : p.Prime)
    (hn : P ≠ 0) (ht : p • P = 0) (hq : p • Q = 0) (hout : ∀ k : ℤ, Q ≠ k • P)
    (s : Finset M) (hc : s.card ≤ p^2) (hs : ∀ T, p • T = 0 → T ∈ s)
    (T : M) (hT : p • T = 0) : ∃ m k : ℤ, T = m • Q + k • P := by
  let : Fact p.Prime := ⟨hp⟩
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples P)
  have hπ : π P = 0 := (QuotientAddGroup.eq_zero_iff P).mpr (AddSubgroup.mem_zmultiples P)
  have hq' : π Q ≠ 0 := by
    intro he
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff Q).mp he)
    exact hout k hk.symm
  have ho : addOrderOf (π Q) = p := addOrderOf_eq_prime
    (by rw [← map_nsmul,hq,map_zero]) hq'
  let coord : Fin p × Fin p → M := fun z => z.1.val • Q + z.2.val • P
  have hi : Function.Injective coord := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change i.val • Q + j.val • P = k.val • Q + l.val • P at h
    have e := congrArg π h
    simp only [map_add,map_nsmul,hπ,smul_zero,add_zero] at e
    rw [nsmul_inj_mod,ho,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt] at e
    have hik : i = k := Fin.ext e
    subst k
    have e' := add_left_cancel h
    rw [nsmul_inj_mod,addOrderOf_eq_prime ht hn,Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt l.isLt] at e'
    exact Prod.ext rfl (Fin.ext e')
  have hsub : Finset.univ.image coord ⊆ s := by
    intro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hz
    apply hs
    change p • (i.val • Q + j.val • P) = 0
    rw [smul_add,smul_comm p i.val,smul_comm p j.val,hq,ht,smul_zero,smul_zero,add_zero]
  have he : Finset.univ.image coord = s := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      ← pow_two]
    exact hc)
  obtain ⟨⟨i,j⟩,_,e⟩ := Finset.mem_image.mp (he.symm ▸ hs T hT : T ∈ Finset.univ.image coord)
  exact ⟨i.val,j.val,by rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]; exact e.symm⟩

theorem torsion_span (hp : p.Prime) (hp11 : 11 ≤ p)
    {P Q : GeometricPoint (frey a b)} (hn : P ≠ 0) (ht : p • P = 0)
    (hq : p • Q = 0) (hout : ∀ k : ℤ, Q ≠ k • P)
    (T : GeometricPoint (frey a b)) (hT : p • T = 0) :
    ∃ m k : ℤ, T = m • Q + k • P := by
  obtain ⟨s,hc,hs⟩ := torsion_cover hp hp11 a b
  exact span_of_cover hp hn ht hq hout s hc hs T hT

end Mazur9
end

/- QuotientGlobal -/
section
namespace Mazur9
open Mazur8 FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical Pointwise

def OneInertiaSign (p : ℕ) {a b : ℤ} (P Q : GeometricPoint (frey a b)) (I : Ideal (𝓞 (AlgebraicClosure ℚ))) : Prop :=
  ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ m k : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom Q =
    m • Q + k • P → (m : ZMod p)^2 = 1

theorem quotient_sign {p : ℕ} {a b : ℤ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {P Q : GeometricPoint (frey a b)} (hn : P ≠ 0) (ht : p • P = 0)
    (hq : p • Q = 0) (hout : ∀ k : ℤ, Q ≠ k • P)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ))) [I.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ I)
    (hsig : OneInertiaSign p P Q I)
    (ha : ∀ J : Ideal (𝓞 (AlgebraicClosure ℚ)), J.IsMaximal → (p : 𝓞 (AlgebraicClosure ℚ)) ∉ J → OneInertiaSign p P Q J) :
    ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ k : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = Q + k • P ∨
      Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = -Q + k • P := by
  let : Fact p.Prime := ⟨hp⟩
  have hspan (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : ∃ m k : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom Q =
      m • Q + k • P := by
    apply torsion_span hp hp11 hn ht hq hout
    rw [← map_nsmul, hq, map_zero]
  obtain ⟨χ, hc, hχ⟩ := quotient_character hp ht hq hout hs hspan
  have hlocal (J : Ideal (𝓞 (AlgebraicClosure ℚ))) (hj : OneInertiaSign p P Q J) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
      (hg : g ∈ J.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : χ g ^ 2 = 1 := by
    obtain ⟨m,k,he⟩ := hspan g
    apply Units.ext
    change (χ g : ZMod p)^2 = 1
    rw [hχ g m k he]
    exact hj g hg m k he
  have hall (J : Ideal (𝓞 (AlgebraicClosure ℚ))) (hJ : J.IsMaximal) : ∀ g ∈ J.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), χ g ^ 2 = 1 := by
    by_cases hj : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ J
    · obtain ⟨σ,rfl⟩ := maximal_conjugate hp I J hi hj
      rw [Ideal.inertia_smul]
      rintro _ ⟨g,hg,rfl⟩
      have hconj : χ (MulAut.conj σ g) = χ g := by
        rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm (χ σ),
          mul_assoc, mul_inv_cancel, mul_one]
      change χ (MulAut.conj σ g) ^ 2 = 1
      rw [hconj]
      exact hlocal I hsig g hg
    · exact hlocal J (ha J hJ hj)
  intro g
  obtain ⟨m,k,he⟩ := hspan g
  have hpow : χ g ^ 2 = 1 := by
    simpa using absolute_pow_of_inertia χ 1 hc continuous_const 2
      (fun J hJ σ hσ => by simpa using hall J hJ σ hσ) g
  have hm : (m : ZMod p)^2 = 1 := by
    rw [← hχ g m k he]
    exact congrArg Units.val hpow
  have hQ : Q ≠ 0 := fun h => hout 0 (by rw [h,zero_zsmul])
  have ho := addOrderOf_eq_prime hq hQ
  have hscalar (n : ℤ) : (m : ZMod p) = n ↔ m • Q = n • Q := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← ho, addOrderOf_dvd_sub_iff_zsmul_eq_zsmul, eq_comm]
  refine ⟨k, ?_⟩
  rw [he]
  rcases sq_eq_one_iff.mp hm with hm | hm
  · exact Or.inl (by rw [(hscalar 1).mp (by simpa using hm), one_smul])
  · exact Or.inr (by rw [(hscalar (-1)).mp (by simpa using hm), neg_one_smul])

end Mazur9
end

/- QuotientLift -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

private theorem torsion_eq_smul {M : Type*} [AddCommGroup M] {p : ℕ}
    {P : M} (ht : p • P = 0) {u w : ℤ} (he : (u : ZMod p) = w) :
    u • P = w • P := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub u w p).mp he
  rw [eq_comm, ← sub_eq_zero, ← sub_smul]
  obtain ⟨k, hk⟩ := hd
  rw [hk, mul_comm, mul_smul, natCast_zsmul, ht, smul_zero]

variable {p : ℕ} {a b : ℤ} {P Q : GeometricPoint (frey a b)}

private theorem quotient_power (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (m k : ℤ)
    (hu : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = m • Q + k • P)
    (i : ℕ) :
    Point.map (W' := (frey a b).toAffine) (g^(i+1)).toAlgHom Q =
      m^(i+1) • Q + (((i : ℤ)+1)*m^i*k) • P := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    rw [pow_succ' g, show (g * g^(i+1)).toAlgHom = g.toAlgHom.comp (g^(i+1)).toAlgHom from rfl,
      ← Point.map_map, ih, map_add, map_zsmul, map_zsmul, hm, hu, smul_add,
      ← mul_smul, ← mul_smul, ← mul_smul, add_assoc, ← add_smul]
    rw [pow_succ m (i+1)]
    congr 2
    push_cast
    ring

theorem quotient_lift_cases (hp : p.Prime) (ht : p • P = 0) (hq : p • Q = 0)
    (hout : ∀ j : ℤ, Q ≠ j • P) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (u m k : ℤ)
    (hu : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = u • P)
    (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = m • Q + k • P) :
    ∃ n : ℕ, (n = 1 ∨ n = p) ∧ ∃ j : ℤ, Q + j • P ≠ 0 ∧
      Point.map (W' := (frey a b).toAffine) (g^n).toAlgHom (Q + j • P) = m • (Q + j • P) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne (j : ℤ) : Q + j • P ≠ 0 := by
    intro h
    apply hout (-j)
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  by_cases he : (u : ZMod p) = m
  · refine ⟨p, Or.inr rfl, 0, hne _, ?_⟩
    have hu' := hu.trans (torsion_eq_smul ht he)
    have h := quotient_power g m k hu' hm (p-1)
    have hp' : (↑(p-1) : ℤ) + 1 = (p : ℤ) := by have := hp.pos; omega
    have hpow : (m^p) • Q = m • Q :=
      torsion_eq_smul hq (by rw [Int.cast_pow, ZMod.pow_card])
    rw [Nat.sub_add_cancel hp.pos, hp', mul_assoc, mul_comm (p : ℤ),
      mul_smul, natCast_zsmul, ht, zsmul_zero, add_zero, hpow] at h
    rwa [zero_zsmul, add_zero]
  · let t : ZMod p := k / ((m : ZMod p) - u)
    let j : ℤ := t.val
    have hj : (j : ZMod p) = t := by rw [show j = _ from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hd : (k + j * u) • P = (m*j) • P := by
      apply torsion_eq_smul ht
      push_cast
      rw [hj]
      have ht' : t * ((m : ZMod p) - u) = k := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
      linear_combination -ht'
    refine ⟨1, Or.inl rfl, j, hne _, ?_⟩
    rw [pow_one, map_add, map_zsmul, hu, hm, zsmul_add, add_assoc, ← mul_smul,
      ← add_smul, hd, mul_smul]

theorem quotient_lift (hp : p.Prime) (ht : p • P = 0) (hq : p • Q = 0)
    (hout : ∀ j : ℤ, Q ≠ j • P) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (u m k : ℤ)
    (hu : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = u • P)
    (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = m • Q + k • P) :
    ∃ n : ℕ, ∃ j : ℤ,
      Point.map (W' := (frey a b).toAffine) (g^n).toAlgHom (Q + j • P) = m • (Q + j • P) := by
  obtain ⟨n, -, j, -, h⟩ := quotient_lift_cases hp ht hq hout g u m k hu hm
  exact ⟨n, j, h⟩

end Mazur9
end

/- QuotientInertia -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped NumberField Classical

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable {p : ℕ} {a b c : ℤ} {P Q : GeometricPoint (frey a b)}

private theorem shifted_torsion (ht : p • P = 0) (hq : p • Q = 0) (j : ℤ) :
    p • (Q + j • P) = 0 := by
  rw [nsmul_add,hq,smul_comm,ht,zsmul_zero,zero_add]

theorem quotient_away (hp : p.Prime) (hp11 : 11 ≤ p) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (h6 : (6:ℤ) ∣ c)
    (_hn : P ≠ 0) (ht : p • P = 0) (hq : p • Q = 0) (hout : ∀ j : ℤ, Q ≠ j • P)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ u : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = u • P)
    (J : Ideal (𝓞 (AlgebraicClosure ℚ))) [J.IsMaximal] (hi : (p : 𝓞 (AlgebraicClosure ℚ)) ∉ J) : OneInertiaSign p P Q J := by
  intro g hg m k hm
  obtain ⟨u,hu⟩ := hs g
  obtain ⟨n,_,j,hne,hact⟩ := quotient_lift_cases hp ht hq hout g u m k hu hm
  exact any_away_square hp hp11 hc cop he h6 J hi (g^n) ((J.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))).pow_mem hg n)
    _ hne (shifted_torsion ht hq j) m hact

theorem quotient_at {x y : (AlgebraicClosure ℚ)} (v : Valuation (AlgebraicClosure ℚ) Γ₀) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hv : v (p : (AlgebraicClosure ℚ)) < 1) (cop : Nat.Coprime a.natAbs b.natAbs)
    (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) (hx : 1 < v x)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ u : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom
      (Point.some x y h) = u • Point.some x y h)
    (hq : p • Q = 0) (hout : ∀ j : ℤ, Q ≠ j • Point.some x y h)
    (I : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (hr : ∀ g ∈ I.inertia (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1) :
    OneInertiaSign p (Point.some x y h) Q I := by
  intro g hg m k hm
  obtain ⟨u,hu⟩ := hs g
  obtain ⟨n,_,j,hne,hact⟩ := quotient_lift_cases hp ht hq hout g u m k hu hm
  exact integral_line_square_pow v hv hp hp11 cop g (hr g hg) n _ hne
    (shifted_torsion ht hq j) m hact (coset_integral v hp hp11 hv h ht hx hs hq hout j)

end Mazur9
end

/- SignedVector -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

theorem quotient_eigenvector {M : Type*} [AddCommGroup M] {p : ℕ} (hp : p.Prime)
    {P Q : M} (hn : P ≠ 0) (ht : p • P = 0) (hq : p • Q = 0)
    (hout : ∀ j : ℤ, Q ≠ j • P) (f : M →+ M) {m u k : ℤ}
    (hu : f P = u • P) (hm : f Q = m • Q + k • P) :
    ∃ R : M, R ≠ 0 ∧ p • R = 0 ∧ f R = m • R := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := addOrderOf_eq_prime ht hn
  have hscalar {z w : ℤ} (h : (z : ZMod p) = w) : z • P = w • P := by
    rwa [ZMod.intCast_eq_intCast_iff_dvd_sub, ← ho,
      addOrderOf_dvd_sub_iff_zsmul_eq_zsmul, eq_comm] at h
  by_cases he : (m : ZMod p) = u
  · exact ⟨P, hn, ht, hu.trans (hscalar he.symm)⟩
  let t : ZMod p := k / ((m : ZMod p) - u)
  let j : ℤ := t.val
  have hj : (j : ZMod p) = t := by rw [show j = _ from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd : (k+j*u) • P = (m*j) • P := by
    apply hscalar
    push_cast
    rw [hj]
    have hf : t * ((m : ZMod p) - u) = k := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    linear_combination -hf
  refine ⟨Q + j • P, ?_, ?_, ?_⟩
  · intro h
    apply hout (-j)
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  · rw [smul_add, hq, smul_comm p j, ht, smul_zero, add_zero]
  · rw [map_add, map_zsmul, hu, hm, smul_add, add_assoc, ← mul_smul,
      ← add_smul, hd, mul_smul]

theorem signed_vector {p : ℕ} {a b : ℤ} (hp : p.Prime)
    {P Q : GeometricPoint (frey a b)} (hn : P ≠ 0) (ht : p • P = 0) (hq : p • Q = 0)
    (hout : ∀ j : ℤ, Q ≠ j • P) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (hs : ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P)
    (hsign : ∃ k : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = Q + k • P ∨
      Point.map (W' := (frey a b).toAffine) g.toAlgHom Q = -Q + k • P) :
    ∃ R : GeometricPoint (frey a b), R ≠ 0 ∧ p • R = 0 ∧
      (Point.map (W' := (frey a b).toAffine) g.toAlgHom R = R ∨
       Point.map (W' := (frey a b).toAffine) g.toAlgHom R = -R) := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨k,hk|hk⟩ := hsign
  · obtain ⟨R,hR,htR,he⟩ := quotient_eigenvector hp hn ht hq hout _ hu (m := 1) (k := k)
      (by rw [one_smul]; exact hk)
    exact ⟨R,hR,htR,Or.inl (by rwa [one_smul] at he)⟩
  · obtain ⟨R,hR,htR,he⟩ := quotient_eigenvector hp hn ht hq hout _ hu (m := -1) (k := k)
      (by rw [neg_one_smul]; exact hk)
    exact ⟨R,hR,htR,Or.inr (by rwa [neg_one_smul] at he)⟩

end Mazur9
end
