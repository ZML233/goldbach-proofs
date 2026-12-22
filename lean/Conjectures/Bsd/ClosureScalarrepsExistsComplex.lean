import Mathlib
noncomputable section
open Filter Cardinal
/- Use the image ultrafilter on the naturals to keep cardinalities in
one universe. Its ultrapower has continuum many elements by coding
successive initial segments. Polynomial evaluation commutes with the
quotient, so roots can be selected pointwise. Match transcendence bases
over the specified constant subfield before extending to the closures. -/
namespace CountableScalars

open Polynomial
variable {ι k : Type*} [Field k] (V : Ultrafilter ι)

lemma onto : Function.Surjective (Germ.coeRingHom (V : Filter ι) (R := k)) :=
  fun g => Germ.inductionOn g (fun f => ⟨f,rfl⟩)

lemma algClosed [IsAlgClosed k] : IsAlgClosed (Germ (V : Filter ι) k) := by
  classical
  let π := Germ.coeRingHom (V : Filter ι) (R := k)
  let ev := Pi.evalRingHom (fun _ : ι => k)
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  have hd : 0 < p.natDegree := hp.natDegree_pos
  obtain ⟨q,hq⟩ := Polynomial.map_surjective π (onto V) p
  have hz : ∀ᶠ i in (V : Filter ι), q.coeff p.natDegree i = 1 := by
    apply (Germ.coe_eq (l := (V : Filter ι)) (f := q.coeff p.natDegree) (g := fun _ => 1)).mp
    change π (q.coeff p.natDegree) = 1
    rw [← coeff_map,hq,hm.coeff_natDegree]
  have root (i : ι) : ∃ y : k, q.coeff p.natDegree i = 1 →
      Polynomial.eval y (q.map (ev i)) = 0 := by
    by_cases hi : q.coeff p.natDegree i = 1
    · have hne : (q.map (ev i)).degree ≠ 0 := by
        intro h
        have h0 := natDegree_le_of_degree_le (n := 0) (by simpa using h.le :
          (q.map (ev i)).degree ≤ ↑(0:ℕ))
        have h1 := natDegree_le_iff_coeff_eq_zero.mp h0 _ hd
        rw [coeff_map] at h1
        exact one_ne_zero (hi.symm.trans h1)
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ hne
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose y hy using root
  refine ⟨π y,?_⟩
  rw [← hq,eval_map_apply]
  refine (Germ.coe_eq (l := (V : Filter ι)) (g := fun _ => 0) (f := Polynomial.eval y q)).mpr ?_
  filter_upwards [hz] with i hi
  have e : Polynomial.eval (ev i y) (q.map (ev i)) = 0 := hy i hi
  rw [eval_map_apply] at e
  exact e

lemma size (k : Type) [Field k] [Countable k] [Infinite k]
    (V : Ultrafilter ℕ) (hv : (V : Filter ℕ) ≤ atTop) :
    #(Germ (V : Filter ℕ) k) = continuum := by
  classical
  have sz : #(ℕ → ℕ) = continuum := by simp only [mk_arrow, lift_id, mk_nat, aleph0_power_aleph0]
  apply le_antisymm
  · obtain ⟨e,he⟩ := Countable.exists_injective_nat k
    have hh : Function.Injective (fun g : ℕ → k => fun i => e (g i)) :=
      fun _ _ h => funext fun i => he (congrFun h i)
    exact (mk_le_of_surjective (onto (k := k) V)).trans ((mk_le_of_injective hh).trans_eq sz)
  · choose c hc using (fun m : ℕ => Countable.exists_injective_nat (Fin m → ℕ))
    let enc (x : ℕ → ℕ) (m : ℕ) := Infinite.natEmbedding k (c m (fun j => x j.val))
    let f (x : ℕ → ℕ) := (enc x : Germ (V : Filter ℕ) k)
    have hf : Function.Injective f := by
      intro x y he
      have ev : ∀ᶠ m in (V : Filter ℕ), enc x m = enc y m := Germ.coe_eq.mp he
      funext i
      obtain ⟨m,h,hm⟩ := (ev.and ((eventually_gt_atTop i).filter_mono hv)).exists
      exact congrFun (hc m ((Infinite.natEmbedding k).injective h)) (⟨i,hm⟩ : Fin m)
    exact sz.ge.trans (mk_le_of_injective hf)

lemma over_base (k K : Type) [Field k] [Field K] [Countable k]
    [Algebra k ℂ] [Algebra k K] [IsAlgClosed K] (hK : #K = continuum) :
    ∃ e : ℂ ≃+* K, ∀ a : k, e (algebraMap k ℂ a) = algebraMap k K a := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k ℂ
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis k K
  have hk : #k ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have eq : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hk
        (mk_complex.symm ▸ aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hk
        (hK.symm ▸ aleph0_lt_continuum),mk_complex,hK]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let A := Algebra.adjoin k (Set.range (fun i : s => (i:ℂ)))
  let B := Algebra.adjoin k (Set.range (fun i : t => (i:K)))
  haveI : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  haveI : IsAlgClosure B K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : A ≃ₐ[k] B :=
    (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv k e)).trans ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ K g.toRingEquiv,fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply k A ℂ, IsAlgClosure.equivOfEquiv_algebraMap]
  exact congrArg (algebraMap B K) (g.commutes a)

end CountableScalars
end

open Filter CountableScalars
theorem Conjectures.Bsd.ClosureScalarrepsExistsComplex : (by classical exact ∀ {ι : Type*} {k : Type} {U : Ultrafilter ι} [Field k] [Countable k] [IsAlgClosed k] [Algebra k ℂ] (h : ∃ n : ι → ℕ, Filter.Tendsto n U Filter.atTop), ∃ rep : ℂ → ι → k, (∀ a : k, ∀ᶠ i in U, rep (algebraMap k ℂ a) i = a) ∧ (∀ a b : ℂ, ∀ᶠ i in U, rep (a + b) i = rep a i + rep b i) ∧ (∀ a b : ℂ, ∀ᶠ i in U, rep (a * b) i = rep a i * rep b i)) := by
  intro ι k U _ _ _ _
  rintro ⟨n,hn⟩
  let V := U.map n
  let G := Germ (V : Filter ℕ) k
  let π := Germ.coeRingHom (V : Filter ℕ) (R := k)
  letI : Algebra k G := (π.comp (Pi.constRingHom ℕ k)).toAlgebra
  haveI : IsAlgClosed G := algClosed V
  haveI : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨e,he⟩ := over_base k G (size k V hn)
  choose y hy using (fun a => onto (k := k) V (e a))
  have transfer (u v : ℕ → k) (h : π u = π v) :
      ∀ᶠ i in (U : Filter ι), u (n i) = v (n i) := by
    have heq : u =ᶠ[(V : Filter ℕ)] v := Germ.coe_eq.mp h
    exact heq
  refine ⟨fun a i => y a (n i), ?_, ?_, ?_⟩
  · intro a
    exact transfer _ (fun _ => a) ((hy _).trans (he a))
  · intro a b
    apply transfer _ (y a + y b)
    change π (y _) = _
    rw [map_add]
    exact (hy _).trans ((map_add e a b).trans (congrArg₂ (·+·) (hy a).symm (hy b).symm))
  · intro a b
    apply transfer _ (y a * y b)
    change π (y _) = _
    rw [map_mul]
    exact (hy _).trans ((map_mul e a b).trans (congrArg₂ (·*·) (hy a).symm (hy b).symm))
