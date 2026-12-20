import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

open IntermediateField
open scoped IntermediateField

private lemma cv_substitute {M : Type} [Field M] [CharZero M] {u v : M}
    (hu : Transcendental ℚ u) (hv : Transcendental ℚ v) :
    ∃ σ : ℚ⟮u⟯ →ₐ[ℚ] M, σ (AdjoinSimple.gen ℚ u) = v := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let d := (RatFunc.algEquivOfTranscendental u hu).symm.trans
    (RatFunc.algEquivOfTranscendental v hv)
  refine ⟨(ℚ⟮v⟯).val.comp d.toAlgHom, ?_⟩
  change ↑(RatFunc.algEquivOfTranscendental v hv
    ((RatFunc.algEquivOfTranscendental u hu).symm (AdjoinSimple.gen ℚ u))) = v
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

private lemma cv_curve {M : Type} [Field M] [CharZero M] (f : B ℚ) (b : ℚ) (u : M) :
    Polynomial.aeval u (MvPolynomial.aeval ![Polynomial.X, Polynomial.C b] f) =
      MvPolynomial.aeval ![u,(b:M)] f := by
  rw [MvPolynomial.comp_aeval_apply]
  have eq : (fun i : Fin 2 => Polynomial.aeval u (![Polynomial.X,Polynomial.C b] i)) =
      ![u,(b:M)] := by
    funext i
    fin_cases i <;> simp
  rw [eq]

private lemma cv_curve_free {M : Type} [Field M] [CharZero M] (f : B ℚ) (b : ℚ) {u : M}
    (hu : Transcendental ℚ u) (hq : RationalBij f) :
    Transcendental ℚ (MvPolynomial.aeval ![u,(b:M)] f) := by
  let p : Polynomial ℚ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C b] f
  have hp : p.natDegree ≠ 0 := by
    intro hz
    have he : Polynomial.aeval (0:ℚ) p = Polynomial.aeval (1:ℚ) p := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.aeval_C, Polynomial.aeval_C]
    unfold p at he
    rw [cv_curve, cv_curve, MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval] at he
    have h := congrFun (hq.1 he) 0
    exact zero_ne_one h
  rw [← cv_curve]
  exact hu.aeval p hp (mem_nonZeroDivisors_of_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr (fun he => hp (by rw [he, Polynomial.natDegree_zero]))))

private lemma cv_lift {M : Type} [Field M] [CharZero M] (f : B ℚ)
    (x : Fin 2 → M) (D : IntermediateField ℚ M) (hx : ∀ i, x i ∈ D) :
    ((MvPolynomial.aeval (fun i => (⟨x i,hx i⟩ : D)) f : D) : M) =
      MvPolynomial.aeval x f := by
  exact MvPolynomial.comp_aeval_apply (fun i => (⟨x i,hx i⟩ : D)) D.val f

private lemma cv_no_section {M : Type} [Field M] [CharZero M] (f : B ℚ)
    (hf : OverBij M f) (hq : RationalBij f) {u : M} (hu : Transcendental ℚ u)
    (x : Fin 2 → M) (he : MvPolynomial.aeval x f = u) (hx : ∀ i, x i ∈ ℚ⟮u⟯) : False := by
  let z : Fin 2 → ℚ⟮u⟯ := fun i => ⟨x i, hx i⟩
  have hval : MvPolynomial.aeval z f = AdjoinSimple.gen ℚ u :=
    Subtype.ext ((cv_lift f x _ hx).trans he)
  have fixed (b : ℚ) : z 1 = algebraMap ℚ ℚ⟮u⟯ b := by
    obtain ⟨σ,hσ⟩ := cv_substitute hu (cv_curve_free f b hu hq)
    have eq : (fun i => σ (z i)) = ![u,(b:M)] := by
      apply hf.1
      change MvPolynomial.aeval (fun i => σ (z i)) f = _
      rw [← MvPolynomial.comp_aeval_apply z σ f, hval, hσ]
    apply σ.injective
    change σ (z 1) = σ (algebraMap ℚ ℚ⟮u⟯ b)
    rw [σ.commutes]
    simpa using congrFun eq 1
  have h0 := fixed 0
  have h1 := fixed 1
  rw [map_zero] at h0
  rw [map_one] at h1
  exact zero_ne_one (h0.symm.trans h1)

private lemma cv_alg {M : Type} [Field M] [CharZero M] (f : B ℚ)
    (x : Fin 2 → M) (D : IntermediateField ℚ M) (hx : ∀ i, IsAlgebraic D (x i)) :
    IsAlgebraic D (MvPolynomial.aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact (isAlgebraic_algebraMap a).tower_top D
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.aeval_X]
    exact hp.mul (hx i)

private lemma cv_ind {M : Type} [Field M] [CharZero M] (f : B ℚ)
    (x : Fin 2 → M) {u : M} (hu : Transcendental ℚ u) (he : MvPolynomial.aeval x f = u)
    (D : IntermediateField ℚ M) (hd : u ∈ D) (i j : Fin 2) (hij : ({j, i} : Set (Fin 2)) = Set.univ)
    (hi : Transcendental D (x i)) : AlgebraicIndependent ℚ x := by
  have hi' : Transcendental ℚ (x i) := hi.of_tower_top ℚ
  have hj : Transcendental ℚ⟮x i⟯ (x j) := by
    intro h
    have ha : ∀ m, IsAlgebraic ℚ⟮x i⟯ (x m) := by
      intro m
      have hm : m ∈ ({j,i} : Set (Fin 2)) := hij.symm ▸ Set.mem_univ m
      rcases hm with rfl|hm
      · exact h
      · rw [Set.mem_singleton_iff] at hm
        subst m
        exact isAlgebraic_algebraMap (AdjoinSimple.gen ℚ _)
    have hh := cv_alg f x _ ha
    rw [he] at hh
    have hr : IsAlgebraic ℚ⟮u⟯ (x i) := IntermediateField.isAlgebraic_adjoin_iff.mpr
      (IsAlgebraic.adjoin_singleton hi' hu (IntermediateField.isAlgebraic_adjoin_iff.mp hh))
    have ht : ℚ⟮u⟯ ≤ D := adjoin_simple_le_iff.mpr hd
    exact hi (IsAlgebraic.tower_top_of_subalgebra_le
      (A := (ℚ⟮u⟯).toSubalgebra) (B := D.toSubalgebra) ht hr)
  have h1 : AlgebraicIndepOn ℚ x {i} :=
    (algebraicIndependent_singleton_iff (⟨i,rfl⟩ : ↥({i} : Set (Fin 2)))).mpr hi'
  apply AlgebraicIndepOn.univ.mp
  rw [← hij]
  apply h1.insert
  rw [Set.image_singleton]
  exact IntermediateField.transcendental_adjoin_iff.mp hj

private lemma cv_fixes_sq {M : Type} [Field M] [CharZero M] (u : M)
    (σ : ℚ⟮u⟯ →ₐ[ℚ] M) (hσ : σ (AdjoinSimple.gen ℚ u) = -u)
    (z : M) (hz : z ∈ ℚ⟮u^2⟯) (hu : z ∈ ℚ⟮u⟯) : σ ⟨z, hu⟩ = z := by
  let j : ℚ⟮u^2⟯ →ₐ[ℚ] ℚ⟮u⟯ := IntermediateField.inclusion
    (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ u) 2))
  have he : σ.comp j = (ℚ⟮u^2⟯).val := by
    apply IntermediateField.adjoin_algHom_ext
    rintro _ rfl
    change σ (AdjoinSimple.gen ℚ u ^ 2) = u ^ 2
    rw [map_pow, hσ, neg_sq]
  exact DFunLike.congr_fun he ⟨z,hz⟩

private lemma cv_conj_repr {M : Type} [Field M] [CharZero M] (u : M)
    (σ : ℚ⟮u⟯ →ₐ[ℚ] M) (hσ : σ (AdjoinSimple.gen ℚ u) = -u)
    (z : M) (hz : z ∈ ℚ⟮u⟯) :
    ∃ a ∈ ℚ⟮u^2⟯, ∃ b ∈ ℚ⟮u^2⟯, z = a + b*u ∧ σ ⟨z,hz⟩ = a - b*u := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    have hx' : x = u := hx
    subst x
    exact ⟨0,zero_mem _,1,one_mem _,by ring, hσ.trans (by ring)⟩
  | algebraMap x =>
    refine ⟨_, (ℚ⟮u^2⟯).algebraMap_mem x, 0,zero_mem _,by ring, ?_⟩
    exact (σ.commutes x).trans (by ring)
  | add x y hx hy ih ik =>
    obtain ⟨a,ha,b,hb,e,g⟩ := ih
    obtain ⟨c,hc,d,hd,k,l⟩ := ik
    refine ⟨_,add_mem ha hc,_,add_mem hb hd,by rw [e,k]; ring,?_⟩
    change σ ((⟨x,hx⟩ : ℚ⟮u⟯) + ⟨y,hy⟩) = _
    rw [map_add,g,l]
    ring
  | mul x y hx hy ih ik =>
    obtain ⟨a,ha,b,hb,e,g⟩ := ih
    obtain ⟨c,hc,d,hd,k,l⟩ := ik
    have h₂ := mem_adjoin_simple_self ℚ (u^2)
    refine ⟨_,add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd) h₂),
      _,add_mem (mul_mem ha hd) (mul_mem hb hc),by rw [e,k]; ring,?_⟩
    change σ ((⟨x,hx⟩ : ℚ⟮u⟯) * ⟨y,hy⟩) = _
    rw [map_mul,g,l]
    ring
  | inv x hx ih =>
    by_cases hn : x = 0
    · subst x
      refine ⟨0,zero_mem _,0,zero_mem _,by simp,?_⟩
      change σ ((0 : ℚ⟮u⟯)⁻¹) = _
      simp
    obtain ⟨a,ha,b,hb,e,g⟩ := ih
    let t := a^2 - b^2*u^2
    have htm : t ∈ ℚ⟮u^2⟯ := sub_mem (pow_mem ha 2)
      (mul_mem (pow_mem hb 2) (mem_adjoin_simple_self _ _))
    have hn' : (⟨x,hx⟩ : ℚ⟮u⟯) ≠ 0 := fun h => hn (congrArg Subtype.val h)
    have hneg : a - b*u ≠ 0 := g ▸ (map_ne_zero σ).mpr hn'
    have hpos : a + b*u ≠ 0 := e ▸ hn
    have heq : t = (a + b*u) * (a - b*u) := by unfold t; ring
    refine ⟨_,div_mem ha htm,_,div_mem (neg_mem hb) htm,?_,?_⟩
    · rw [e,heq]
      field_simp
      ring
    · change σ ((⟨x,hx⟩ : ℚ⟮u⟯)⁻¹) = _
      rw [map_inv₀,g,heq]
      field_simp
      ring

private lemma cv_even {M : Type} [Field M] [CharZero M] (f : B ℚ) (hf : OverBij M f)
    (x : Fin 2 → M) {u : M} (hu : Transcendental ℚ u) (hx : ∀ i, x i ∈ ℚ⟮u⟯)
    (hy : MvPolynomial.aeval x f ∈ ℚ⟮u^2⟯) :
    ∀ i, x i ∈ ℚ⟮u^2⟯ := by
  have hn : Transcendental ℚ (-u) := fun h => hu (by simpa using h.neg)
  obtain ⟨σ,hσ⟩ := cv_substitute hu hn
  let z : Fin 2 → ℚ⟮u⟯ := fun i => ⟨x i,hx i⟩
  have hz : ((MvPolynomial.aeval z f : ℚ⟮u⟯) : M) = MvPolynomial.aeval x f :=
    cv_lift f x _ hx
  have hm : MvPolynomial.aeval x f ∈ ℚ⟮u⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ u) 2) hy
  have he : (fun i => σ (z i)) = x := by
    apply hf.1
    change MvPolynomial.aeval (fun i => σ (z i)) f = MvPolynomial.aeval x f
    rw [← MvPolynomial.comp_aeval_apply z σ f,
      show MvPolynomial.aeval z f = ⟨_,hm⟩ from Subtype.ext hz]
    exact cv_fixes_sq u σ hσ _ hy hm
  intro i
  obtain ⟨a,ha,b,_,hv,hs⟩ := cv_conj_repr u σ hσ (x i) (hx i)
  have h : x i = a - b*u := (congrFun he i).symm.trans hs
  rwa [show x i = a by linear_combination hv/2 + h/2]

private lemma cv_dep {M : Type} [Field M] [CharZero M] (f : B ℚ)
    {u v : M} (hu : Transcendental ℚ u) (hv : u ∈ ℚ⟮v⟯) (hc : RelClosed v)
    (x : Fin 2 → M) (he : MvPolynomial.aeval x f = u)
    (hx : ¬ AlgebraicIndependent ℚ x) : ∀ i, x i ∈ ℚ⟮v⟯ := by
  intro i
  apply hc
  by_contra hi
  let j : Fin 2 := 1-i
  have hj : ({j,i} : Set (Fin 2)) = Set.univ := by
    ext k
    fin_cases i <;> fin_cases k <;> norm_num [j]
  exact hx (cv_ind f x hu he _ hv i j hj hi)

private lemma cv_mobius {M : Type} [Field M] [CharZero M] (a b : ℚ)
    (hab : a ≠ b) {v : M} (hv : Transcendental ℚ v) :
    let z := ((a:M)-b*v)/(1-v)
    (z-a)/(z-b) = v ∧ Transcendental ℚ z := by
  let z := ((a:M)-b*v)/(1-v)
  have hne : 1-v ≠ 0 := sub_ne_zero.mpr fun h => hv (by rw [← h]; exact isAlgebraic_one)
  have ha : (a:M) ≠ (b:M) := fun h => hab (Rat.cast_injective h)
  have hz : z-b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply ha
    have he' := (div_eq_iff hne).mp he
    linear_combination he'
  have h : (z-a)/(z-b) = v := by
    apply (div_eq_iff hz).mpr
    have hh : z * (1-v) = (a:M)-b*v := div_mul_cancel₀ _ hne
    linear_combination hh
  refine ⟨h,fun halg => hv ?_⟩
  have hr (c : ℚ) : IsAlgebraic ℚ (c:M) := by simpa using (isAlgebraic_algebraMap (A := M) c)
  have h' : IsAlgebraic ℚ z := halg
  rw [← h,div_eq_mul_inv]
  exact (h'.sub (hr a)).mul (h'.sub (hr b)).inv

private lemma cv_mem_mobius {M : Type} [Field M] [CharZero M]
    (a b : ℚ) (D : IntermediateField ℚ M) {v : M} (hv : v ∈ D) :
    ((a:M)-b*v)/(1-v) ∈ D := by
  have hr (c : ℚ) : (c:M) ∈ D := by simp
  exact div_mem (sub_mem (hr a) (mul_mem (hr b) hv)) (sub_mem (one_mem D) hv)

theorem cover_points {M : Type} [Field M] [CharZero M] (f : B ℚ) (w : M)
    (ht : Transcendental ℚ w) (hc : RelClosed w)
    (hf : OverBij M f) (hq : RationalBij f) (a b : ℚ) (hab : a ≠ b) :
    (∃ x : Fin 2 → M, AlgebraicIndependent ℚ x ∧ MvPolynomial.aeval x f = w) ∧
    (∃ x : Fin 2 → M, AlgebraicIndependent ℚ x ∧
      (MvPolynomial.aeval x f - a) / (MvPolynomial.aeval x f - b) = w ^ 4) := by
  constructor
  · obtain ⟨x,hx⟩ := hf.2 w
    refine ⟨x,?_,hx⟩
    by_contra h
    exact cv_no_section f hf hq ht x hx (cv_dep f ht (mem_adjoin_simple_self _ _) hc x hx h)
  · let z := ((a:M)-b*w^4)/(1-w^4)
    obtain ⟨h,hz⟩ := cv_mobius a b hab (ht.pow (by decide : 0 < 4))
    obtain ⟨x,hx⟩ := hf.2 z
    change MvPolynomial.aeval x f = z at hx
    refine ⟨x,?_,by rw [hx]; exact h⟩
    by_contra hn
    have h₄ : z ∈ ℚ⟮w^4⟯ := cv_mem_mobius a b _ (mem_adjoin_simple_self _ _)
    have h₂ : z ∈ ℚ⟮w^2⟯ :=
      cv_mem_mobius a b _ (by rw [show w^4 = (w^2)^2 by ring]; exact pow_mem (mem_adjoin_simple_self _ _) 2)
    have h₀ : z ∈ ℚ⟮w⟯ := cv_mem_mobius a b _ (pow_mem (mem_adjoin_simple_self _ _) 4)
    have hmem := cv_dep f hz h₀ hc x hx hn
    have hm₂ := cv_even f hf x ht hmem (hx.symm ▸ h₂)
    have hm₄ : ∀ i, x i ∈ ℚ⟮w^4⟯ := by
      rw [show w^4 = (w^2)^2 by ring] at h₄ ⊢
      exact cv_even f hf x (ht.pow (by decide : 0 < 2)) hm₂ (hx.symm ▸ h₄)
    have heq : w^4 ∈ ℚ⟮z⟯ := by
      have hr (c : ℚ) : (c:M) ∈ ℚ⟮z⟯ := by simp
      have hzz := mem_adjoin_simple_self ℚ z
      rw [← h]
      exact div_mem (sub_mem hzz (hr a)) (sub_mem hzz (hr b))
    exact cv_no_section f hf hq hz x hx fun i => (adjoin_simple_le_iff.mpr heq) (hm₄ i)

end Paired
