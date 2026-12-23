import Mathlib

open MvPolynomial
namespace GeometricSystems
private theorem geo1 : (by
  classical
  exact let K := AlgebraicClosure ℚ; ∀ p : MvPolynomial (Fin 2) ℚ, 0 < p.totalDegree → (¬ Irreducible (MvPolynomial.map (algebraMap ℚ K) p) ↔ ∃ e : ℕ, 0 < e ∧ e < p.totalDegree ∧ ∃ g h : MvPolynomial (Fin 2) K, g.totalDegree = e ∧ h.totalDegree = p.totalDegree - e ∧ g * h = MvPolynomial.map (algebraMap ℚ K) p)) := by
  classical
  intro K p hp
  let q := MvPolynomial.map (algebraMap ℚ K) p
  have hq : q.totalDegree = p.totalDegree := by
    unfold q totalDegree
    rw [support_map_of_injective p (algebraMap ℚ K).injective]
  have ne : q ≠ 0 := by
    intro e
    rw [e,totalDegree_zero] at hq
    omega
  have deg (g : MvPolynomial (Fin 2) K) (hg : g ≠ 0) (h : ¬ IsUnit g) :
      0 < g.totalDegree := by
    by_contra! ht
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero ht)
    have hn : g.coeff 0 ≠ 0 := fun e => hg (by rw [hc,e,map_zero])
    exact h (hc.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  have unit (g : MvPolynomial (Fin 2) K) (hg : IsUnit g) : g.totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp hg).2
  constructor
  · intro h
    change ¬ Irreducible q at h
    have nu : ¬ IsUnit q := fun e => by have := unit q e; omega
    rw [irreducible_iff, and_iff_right nu] at h
    push Not at h
    obtain ⟨g,h,e,ug,uh⟩ := h
    have ng := left_ne_zero_of_mul (e ▸ ne : g*h ≠ 0)
    have nh := right_ne_zero_of_mul (e ▸ ne : g*h ≠ 0)
    have dg := deg g ng ug
    have dh := deg h nh uh
    rw [e,totalDegree_mul_of_isDomain ng nh] at hq
    exact ⟨g.totalDegree,dg,by omega,g,h,rfl,by omega,e.symm⟩
  · rintro ⟨e,ep,el,g,h,dg,dh,eq⟩ irr
    rcases irr.isUnit_or_isUnit eq.symm with ug|uh
    · have := unit g ug
      omega
    · have := unit h uh
      omega

private theorem geo3 : (by
  classical
  exact let K := AlgebraicClosure ℚ; let V := Bool × (Fin 2 →₀ ℕ); let R := MvPolynomial V ℚ; let form := fun (b : Bool) (d : ℕ) => ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset, (MvPolynomial.monomial m (MvPolynomial.X (b,m)) : MvPolynomial (Fin 2) R); let sub := fun x : V → K => MvPolynomial.map (σ := Fin 2) (MvPolynomial.aeval x : R →ₐ[ℚ] K).toRingHom; ∀ (e f : ℕ) (g h : MvPolynomial (Fin 2) K), ((g.totalDegree ≤ e ∧ h.totalDegree ≤ f) ↔ (∃ x : V → K, sub x (form false e) = g ∧ sub x (form true f) = h))) := by
  classical
  intro K V R form sub e f g h
  have coeff (x : V → K) (b : Bool) (d : ℕ) (m : Fin 2 →₀ ℕ) :
      (sub x (form b d)).coeff m = if m.degree ≤ d then x (b,m) else 0 := by
    unfold sub form
    rw [coeff_map,coeff_sum]
    simp only [coeff_monomial,Finset.sum_ite_eq',Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    split <;> simp
  have bound (x : V → K) (b : Bool) (d : ℕ) :
      (sub x (form b d)).totalDegree ≤ d := by
    apply Finset.sup_le
    intro m hm
    change m.degree ≤ d
    by_contra hn
    exact mem_support_iff.mp hm (by rw [coeff,ite_eq_right hn])
  have spec (x : V → K) (b : Bool) (d : ℕ) (q : MvPolynomial (Fin 2) K)
      (hq : q.totalDegree ≤ d) (hx : ∀ m, x (b,m) = q.coeff m) : sub x (form b d) = q := by
    ext m
    rw [coeff,hx]
    split
    · rfl
    · rename_i hn
      exact Eq.symm (not_ne_iff.mp (fun nz => hn ((le_totalDegree (mem_support_iff.mpr nz)).trans hq)))
  constructor
  · rintro ⟨hg,hh⟩
    let x : V → K := fun v => if v.1 then h.coeff v.2 else g.coeff v.2
    exact ⟨x,spec x false e g hg (fun _ => rfl),spec x true f h hh (fun _ => rfl)⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨bound x false e,bound x true f⟩

private theorem geo4 : (by
  classical
  exact ∀ (V : Type) (S : Finset (MvPolynomial V ℚ)), (Ideal.span (S : Set (MvPolynomial V ℚ)) ≠ ⊤ ↔ (∃ x : V → AlgebraicClosure ℚ, ∀ f ∈ S, MvPolynomial.aeval x f = 0))) := by
  classical
  intro V S
  let K := AlgebraicClosure ℚ
  let I := Ideal.span (S : Set (MvPolynomial V ℚ))
  constructor
  · intro hi
    let W := S.biUnion vars
    let ρ : ↥W → V := Subtype.val
    let J := Ideal.comap (rename (R := ℚ) ρ) I
    have hj : J ≠ ⊤ := Ideal.comap_ne_top _ hi
    obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal J hj
    obtain ⟨y,ey⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    let x : V → K := fun i => if h : i ∈ W then y ⟨i,h⟩ else 0
    have ex : x ∘ ρ = y := by
      funext i
      simp [x,ρ]
    refine ⟨x,?_⟩
    intro f hf
    obtain ⟨q,hq⟩ := exists_rename_eq_of_vars_subset_range f ρ Subtype.val_injective
      (fun i hi => ⟨⟨i,Finset.mem_biUnion.mpr ⟨f,hf,hi⟩⟩,rfl⟩)
    have hmem : q ∈ M := le (show rename ρ q ∈ I from hq.symm ▸
      (show f ∈ I from Ideal.subset_span hf))
    rw [ey,mem_vanishingIdeal_singleton_iff] at hmem
    rw [← hq,aeval_rename,ex]
    exact hmem
  · rintro ⟨x,hx⟩ he
    have h : x ∈ zeroLocus K I := by
      rw [show I = Ideal.span (S : Set (MvPolynomial V ℚ)) from rfl,zeroLocus_span]
      exact hx
    change I = ⊤ at he
    rw [he,zeroLocus_top] at h
    exact h

private theorem geo0 : (by
  classical
  exact let K := AlgebraicClosure ℚ; let V := Bool × (Fin 2 →₀ ℕ); let R := MvPolynomial V ℚ; let form := fun (b : Bool) (d : ℕ) => ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset, (MvPolynomial.monomial m (MvPolynomial.X (b,m)) : MvPolynomial (Fin 2) R); let delta := fun (p : MvPolynomial (Fin 2) ℚ) (e f : ℕ) => form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) p; let S := fun p e f => (delta p e f).support.image (delta p e f).coeff; ∀ (p : MvPolynomial (Fin 2) ℚ) (e f : ℕ), (Ideal.span (S p e f : Set R) ≠ ⊤ ↔ ∃ g h : MvPolynomial (Fin 2) K, g.totalDegree ≤ e ∧ h.totalDegree ≤ f ∧ g * h = MvPolynomial.map (algebraMap ℚ K) p)) := by
  classical
  intro K V R form delta S p e f
  let sub := fun x : V → K => MvPolynomial.map (σ := Fin 2) (aeval x : R →ₐ[ℚ] K).toRingHom
  have ev (x : V → K) : (∀ q ∈ S p e f, aeval x q = 0) ↔
      sub x (form false e) * sub x (form true f) = MvPolynomial.map (algebraMap ℚ K) p := by
    have eq : sub x (MvPolynomial.map (C : ℚ →+* R) p) =
        MvPolynomial.map (algebraMap ℚ K) p := by
      ext m
      simp [sub,coeff_map]
    have hh : sub x (delta p e f) = 0 ↔ _ :=
      (show sub x (delta p e f) = 0 ↔ sub x (form false e) * sub x (form true f) =
        MvPolynomial.map (algebraMap ℚ K) p by unfold delta; rw [map_sub,map_mul,eq,sub_eq_zero])
    rw [← hh]
    constructor
    · intro he
      ext m
      unfold sub
      rw [coeff_map]
      by_cases hm : m ∈ (delta p e f).support
      · exact he _ (Finset.mem_image.mpr ⟨m,hm,rfl⟩)
      simp [not_ne_iff.mp (mt mem_support_iff.mpr hm)]
    · intro he q hq
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
      have z := congrArg (fun P : MvPolynomial (Fin 2) K => P.coeff m) he
      simpa [sub,coeff_map] using z
  rw [geo4]
  constructor
  · rintro ⟨x,hx⟩
    have bd := (geo3 e f (sub x (form false e)) (sub x (form true f))).mpr ⟨x,rfl,rfl⟩
    exact ⟨_,_,bd.1,bd.2,(ev x).mp hx⟩
  · rintro ⟨g,h,hg,hh,egh⟩
    obtain ⟨x,hx,hy⟩ := (geo3 e f g h).mp ⟨hg,hh⟩
    refine ⟨x,(ev x).mpr ?_⟩
    change sub x (form false e) = g at hx
    change sub x (form true f) = h at hy
    rw [hx,hy,egh]

private theorem geo5 : (by
  classical
  exact ∀ (V : Type) (S : Finset (MvPolynomial V ℚ)), (Ideal.span (S : Set (MvPolynomial V ℚ)) ≠ ⊤ ↔ ∃ (m : Polynomial ℚ) (u : V → Polynomial ℚ), 0 < m.natDegree ∧ (Function.support u).Finite ∧ ∀ f ∈ S, m ∣ MvPolynomial.aeval u f)) := by
  classical
  intro V S
  let K := AlgebraicClosure ℚ
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (geo4 V S).mp h
    let W := S.biUnion vars
    let A := W.image x
    let E := IntermediateField.adjoin ℚ (A : Set K)
    let pb := Field.powerBasisOfFiniteOfSeparable ℚ E
    let α : K := pb.gen.val
    have repr (i : V) : ∃ g : Polynomial ℚ,
        (i ∈ W → Polynomial.aeval α g = x i) ∧ (i ∉ W → g = 0) := by
      by_cases hi : i ∈ W
      · have hm : x i ∈ E := IntermediateField.subset_adjoin ℚ _
          (show x i ∈ A from Finset.mem_image.mpr ⟨i,hi,rfl⟩)
        obtain ⟨g,hg⟩ := pb.exists_eq_aeval' ⟨x i,hm⟩
        refine ⟨g,fun _ => ?_,fun hn => (hn hi).elim⟩
        have t := congrArg E.val hg
        rw [← Polynomial.aeval_algHom_apply] at t
        exact t.symm
      exact ⟨0,fun e => (hi e).elim,fun _ => rfl⟩
    choose u hu hz using repr
    have int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
    refine ⟨minpoly ℚ α,u,minpoly.natDegree_pos int,
      W.finite_toSet.subset (fun i hi => Classical.byContradiction fun hn => hi (hz i hn)),?_⟩
    intro f hf
    apply minpoly.dvd ℚ α
    rw [MvPolynomial.comp_aeval_apply]
    let ρ : ↥W → V := Subtype.val
    obtain ⟨q,hq⟩ := exists_rename_eq_of_vars_subset_range f ρ Subtype.val_injective
      (fun i hi => ⟨⟨i,Finset.mem_biUnion.mpr ⟨f,hf,hi⟩⟩,rfl⟩)
    have same : (fun i => Polynomial.aeval α (u i)) ∘ ρ = x ∘ ρ :=
      funext (fun i => hu i i.property)
    rw [← hq,aeval_rename,same,← aeval_rename,hq]
    exact hx f hf
  · rintro ⟨m,u,hm,_,hu⟩ he
    let J := Ideal.span ({m} : Set (Polynomial ℚ))
    have nj : J ≠ ⊤ := fun e =>
      Polynomial.not_isUnit_of_natDegree_pos _ hm (Ideal.span_singleton_eq_top.mp e)
    have le : Ideal.span (S : Set (MvPolynomial V ℚ)) ≤ Ideal.comap (aeval u) J :=
      Ideal.span_le.mpr fun f hf => Ideal.mem_span_singleton.mpr (hu f hf)
    exact Ideal.comap_ne_top _ nj (top_unique (he ▸ le))

end GeometricSystems
open GeometricSystems
theorem Conjectures.CenterManuscripts.GeometricFactorCertificates : (by
  classical
  exact let K := AlgebraicClosure ℚ; let V := Bool × (Fin 2 →₀ ℕ); let R := MvPolynomial V ℚ; let form := fun (b : Bool) (d : ℕ) => ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset, (MvPolynomial.monomial m (MvPolynomial.X (b,m)) : MvPolynomial (Fin 2) R); let delta := fun (p : MvPolynomial (Fin 2) ℚ) (e f : ℕ) => form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) p; let S := fun p e f => (delta p e f).support.image (delta p e f).coeff; ∀ p : MvPolynomial (Fin 2) ℚ, 0 < p.totalDegree → ((Irreducible (MvPolynomial.map (algebraMap ℚ K) p) ↔ (∀ e : ℕ, 0 < e → e < p.totalDegree → ∃ c : R → R, ∑ f ∈ S p e (p.totalDegree-e), c f * f = 1)) ∧ (¬ Irreducible (MvPolynomial.map (algebraMap ℚ K) p) ↔ (∃ e : ℕ, 0 < e ∧ e < p.totalDegree ∧ ∃ (m : Polynomial ℚ) (u : V → Polynomial ℚ), 0 < m.natDegree ∧ (Function.support u).Finite ∧ ∀ f ∈ S p e (p.totalDegree-e), m ∣ MvPolynomial.aeval u f)))) := by
  classical
  intro K V R form delta S p hp
  let q := MvPolynomial.map (algebraMap ℚ K) p
  let I := fun e => Ideal.span (S p e (p.totalDegree-e) : Set R)
  have hq : q.totalDegree = p.totalDegree := by
    unfold q totalDegree
    rw [support_map_of_injective p (algebraMap ℚ K).injective]
  have ne : q ≠ 0 := by
    intro e
    rw [e,totalDegree_zero] at hq
    omega
  have key : ¬ Irreducible q ↔ ∃ e, 0 < e ∧ e < p.totalDegree ∧ I e ≠ ⊤ := by
    rw [show (¬ Irreducible q) ↔ _ from geo1 p hp]
    constructor
    · rintro ⟨e,ep,el,g,h,hg,hh,eq⟩
      exact ⟨e,ep,el,(geo0 p e _).mpr ⟨g,h,hg.le,hh.le,eq⟩⟩
    · rintro ⟨e,ep,el,hi⟩
      obtain ⟨g,h,hg,hh,eq⟩ := (geo0 p e (p.totalDegree-e)).mp hi
      change g*h = q at eq
      have nz : g*h ≠ 0 := eq.symm ▸ ne
      rw [← eq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz)
        (right_ne_zero_of_mul nz)] at hq
      exact ⟨e,ep,el,g,h,by omega,by omega,eq⟩
  have top (T : Finset R) :
      Ideal.span (T : Set R) = ⊤ ↔ ∃ c : R → R, ∑ a ∈ T, c a * a = 1 := by
    rw [Ideal.eq_top_iff_one]
    constructor
    · intro hx
      obtain ⟨c,_,hc⟩ := (Submodule.mem_span_finset (R := R) (s := T) (x := 1)).mp hx
      exact ⟨c,hc⟩
    · rintro ⟨c,hc⟩
      rw [← hc]
      exact Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ (Ideal.subset_span hx)
  constructor
  · constructor
    · intro irr e ep el
      apply (top _).mp
      exact Classical.byContradiction fun hi => key.mpr ⟨e,ep,el,hi⟩ irr
    · intro h
      by_contra hn
      obtain ⟨e,ep,el,hi⟩ := key.mp hn
      exact hi ((top _).mpr (h e ep el))
  · constructor
    · intro neg
      obtain ⟨e,ep,el,hi⟩ := key.mp neg
      exact ⟨e,ep,el,(geo5 V _).mp hi⟩
    · rintro ⟨e,ep,el,h⟩
      exact key.mpr ⟨e,ep,el,(geo5 V _).mpr h⟩
