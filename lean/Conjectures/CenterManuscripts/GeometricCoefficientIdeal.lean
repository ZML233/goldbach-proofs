import Mathlib

namespace GeometricSystems
open MvPolynomial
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

open MvPolynomial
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

end GeometricSystems
open MvPolynomial GeometricSystems
theorem Conjectures.CenterManuscripts.GeometricCoefficientIdeal : (by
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
