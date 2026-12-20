import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

/- For a valued field embedded in a larger field, a local factor of its
valuation ring preserves precisely which elements have value at most one. -/
private theorem v_extend {A M Γ : Type} [Field A] [Field M]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ) (i : A →+* M) :
    ∃ V : ValuationSubring M, (V.valuation.comap i).IsEquiv v := by
  let R := v.valuationSubring
  let j : R →+* M := i.comp R.subtype
  obtain ⟨V, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing j
  let g : R →+* V := j.codRestrict V.toSubring h
  let : IsLocalHom g := hloc
  refine ⟨V, Valuation.isEquiv_of_val_le_one fun x => ?_⟩
  rw [Valuation.comap_apply, V.valuation_le_one_iff, ← v.mem_valuationSubring_iff]
  refine ⟨fun hix => ?_, fun hx => h ⟨x, hx⟩⟩
  by_contra hx
  have hne : x ≠ 0 := fun hzero => hx (hzero ▸ R.zero_mem)
  have hnu : x⁻¹ ∈ R.nonunits := R.inv_mem_nonunits_iff.mpr (.inr hx)
  let u : R := ⟨x⁻¹, R.nonunits_subset hnu⟩
  have hu : u ∈ IsLocalRing.maximalIdeal R :=
    ValuationSubring.coe_mem_nonunits_iff.mp hnu
  have hv : i (x⁻¹) ∈ V.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.mpr (map_nonunit g u hu)
  rw [map_inv₀, V.inv_mem_nonunits_iff] at hv
  exact hv.elim ((map_ne_zero i).mpr hne) (fun hh => hh hix)

private def v_of_real {M : Type} [Field M] (v : AbsoluteValue M ℝ)
    (hv : IsNonarchimedean v) : Valuation M NNReal where
  toFun x := ⟨v x, v.nonneg x⟩
  map_zero' := Subtype.ext (map_zero v)
  map_one' := Subtype.ext (map_one v)
  map_mul' x y := Subtype.ext (map_mul v x y)
  map_add_le_max' x y := hv x y

private theorem v_alg_le {M F Γ : Type} [Field M] [Field F] [Algebra F M]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)
    (hb : ∀ y : F, v (algebraMap F M y) ≤ 1) (x : M) (hx : IsAlgebraic F x) :
    v x ≤ 1 := by
  obtain ⟨n, r, hn, _, he⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  exact le_of_not_gt fun h => (one_lt_pow₀ h hn.ne').not_ge (he.le.trans (hb r))

theorem v_infty {M : Type} [Field M] [CharZero M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] :
    ∃ V : ValuationSubring M, Triv V ∧ V.valuation.IsTrivialOn K ∧
      1 < V.valuation (algebraMap (RatFunc K) M RatFunc.X) := by
  classical
  obtain ⟨V, hv⟩ := v_extend (RatFunc.inftyValuation K) (algebraMap (RatFunc K) M)
  have ht : V.valuation.IsTrivialOn K := by
    refine ⟨fun a ha => ?_⟩
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) M]
    exact hv.eq_one_iff_eq_one.mpr (RatFunc.inftyValuation.C K ha)
  refine ⟨V, ?_, ht, hv.one_lt_iff_one_lt.mpr ?_⟩
  · intro q
    simpa using Valuation.IsTrivialOn.valuation_algebraMap_le_one V.valuation (q : K)
  · simp

/- A transcendental residue would make the valuation trivial on k[z].
Then the element x of value greater than one would be transcendental over
k[z], contrary to the algebraic dependence in the opposite order. -/
private theorem v_residue_alg {M k : Type} [Field M] [Field k] [Algebra k M]
    (V : ValuationSubring M) [V.valuation.IsTrivialOn k] {x : M}
    (hx : 1 < V.valuation x) (z : V)
    (hz : IsAlgebraic (IntermediateField.adjoin k {x}) (z : M)) :
    IsAlgebraic k (IsLocalRing.residue V z) := by
  by_contra hres
  have hu (p : Polynomial k) (hp : p ≠ 0) :
      V.valuation (Polynomial.aeval (z : M) p) = 1 := by
    let a : V := Polynomial.aeval z p
    have hr : IsLocalRing.residue V a ≠ 0 := by
      intro h
      apply hres
      refine ⟨p, hp, ?_⟩
      exact (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)) z p).trans h
    have he : Polynomial.aeval (z : M) p = (a : M) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k V M) z p
    rw [he, ← V.valuation_eq_one_iff]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).mp hr
  have htr : Transcendental k (z : M) := by
    rintro ⟨p, hp, h⟩
    exact zero_ne_one ((map_zero V.valuation).symm.trans ((congrArg V.valuation h).symm.trans
      (hu p hp)))
  have ht : V.valuation.IsTrivialOn (Algebra.adjoin k {(z : M)}) := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨p, hp⟩ := (show (a : M) ∈ (Polynomial.aeval (z : M) (R := k)).range by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.property)
    change V.valuation (a : M) = 1
    rw [← hp]
    apply hu
    rintro rfl
    exact ha (Subtype.ext (hp.symm.trans (map_zero _)))
  have hnx : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi : AlgebraicIndepOn k id {(z : M)} := by
    exact (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ↥({(z : M)} : Set M))).mpr htr
  have hpair : AlgebraicIndepOn k id {x, (z : M)} := by
    apply hi.insert
    rw [Set.image_id]
    exact Valuation.transcendental_of_ne_one _ (v := V.valuation) x hnx hx.ne'
  have hne : (z : M) ∉ ({x} : Set M) := by
    intro h
    exact hx.not_ge ((Set.mem_singleton_iff.mp h) ▸ V.valuation_le_one z)
  rw [Set.pair_comm, AlgebraicIndepOn.insert_iff hne, Set.image_id] at hpair
  exact hpair.2 (IntermediateField.isAlgebraic_adjoin_iff.mp hz)

private theorem v_trivial_simple {M : Type} [Field M] [CharZero M] [Algebra K M]
    (V : ValuationSubring M) (ht : V.valuation.IsTrivialOn K) (a : K) :
    V.valuation.IsTrivialOn (IntermediateField.adjoin ℚ {algebraMap K M a}) := by
  let i : K →ₐ[ℚ] M := IsScalarTower.toAlgHom ℚ K M
  have hi : IntermediateField.adjoin ℚ {algebraMap K M a} ≤ i.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr ⟨a, rfl⟩
  refine ⟨fun b hb => ?_⟩
  obtain ⟨q, hq⟩ := hi b.property
  change V.valuation (b : M) = 1
  rw [← hq]
  apply ht.eq_one q
  rintro rfl
  exact hb (Subtype.ext (hq.symm.trans (map_zero _)))

private theorem v_map_mem {M N : Type} [Field M] [CharZero M] [Field N] [CharZero N]
    (a : M) (g : IntermediateField.adjoin ℚ {a} →+* N)
    (y : IntermediateField.adjoin ℚ {a}) :
    g y ∈ IntermediateField.adjoin ℚ {g (IntermediateField.AdjoinSimple.gen ℚ a)} := by
  let F := IntermediateField.adjoin ℚ {a}
  let u : F := IntermediateField.AdjoinSimple.gen ℚ a
  let i : F →ₐ[ℚ] N := g.toRatAlgHom
  have h : IntermediateField.adjoin ℚ {u} = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rfl
  have ht := IntermediateField.adjoin_map ℚ {u} i
  rw [h, Set.image_singleton] at ht
  have hy : i y ∈ (⊤ : IntermediateField ℚ F).map i := ⟨y, by simp, rfl⟩
  rw [ht] at hy
  exact hy

/- Constants in the rational field generated by a reduce into the rational
field generated by its image. The domain and codomain here are different
intermediate fields, so we specify the restriction of the residue map. -/
private theorem v_reduced_over {M : Type} [Field M] [CharZero M] [Algebra K M]
    (V : ValuationSubring M) [ht : V.valuation.IsTrivialOn K]
    [CharZero (IsLocalRing.ResidueField V)] (a : K) {x : M} (hx : 1 < V.valuation x)
    (z : V) (hz : IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap K M a, x}) (z : M)) :
    IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap K (IsLocalRing.ResidueField V) a})
      (IsLocalRing.residue V z) := by
  let R := IsLocalRing.ResidueField V
  let F := IntermediateField.adjoin ℚ {algebraMap K M a}
  let G := IntermediateField.adjoin ℚ {algebraMap K R a}
  have hF : V.valuation.IsTrivialOn F := v_trivial_simple V ht a
  have hzF : IsAlgebraic (IntermediateField.adjoin F {x}) (z : M) := by
    change IsAlgebraic ((IntermediateField.adjoin F {x}).restrictScalars ℚ) (z : M)
    dsimp only [F]
    rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact hz
  have hr := v_residue_alg V hx z hzF
  have hmem (y : F) : algebraMap F R y ∈ G := by
    exact v_map_mem (algebraMap K M a) (algebraMap F R) y
  let j : F →+* G := (algebraMap F R).codRestrict G hmem
  exact hr.ringHom_of_comp_eq j (RingHom.id R) j.injective rfl

theorem v_section_unit {M : Type} [Field M] [CharZero M] [Algebra K M]
    {f : B ℚ} {d : ℕ} {W : Submodule ℚ (B ℚ)} (s : SectionData f d W)
    (V : ValuationSubring M) (ht : V.valuation.IsTrivialOn K) {x : M}
    (hx : 1 < V.valuation x) (z : Fin d → M) (hb : ∀ i, V.valuation (z i) ≤ 1)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap K M (emb f),x}) (z i))
    (h0 : ∃ i, z i = 1) :
    V.valuation (∑ i, algebraMap K M (s.c i) * z i) = 1 := by
  let R := IsLocalRing.ResidueField V
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  let u (i : Fin d) : V := ⟨z i, (V.valuation_le_one_iff _).mp (hb i)⟩
  let b := ∑ i, algebraMap K V (s.c i) * u i
  have hres : IsLocalRing.residue V b ≠ 0 := by
    intro h
    have hlin : (∑ i, algebraMap K R (s.c i) * IsLocalRing.residue V (u i)) = 0 := by
      unfold b at h
      rw [map_sum] at h
      simp only [map_mul] at h
      exact h
    obtain ⟨i, hi⟩ := h0
    have hi' : u i = 1 := Subtype.ext hi
    have ht' := s.indep R (fun j => IsLocalRing.residue V (u j))
      (fun j => v_reduced_over V (emb f) hx (u j) (ha j)) hlin i
    rw [hi', map_one] at ht'
    exact one_ne_zero ht'
  have hv : V.valuation (b : M) = 1 := (V.valuation_eq_one_iff b).mp
    ((IsLocalRing.residue_ne_zero_iff_isUnit b).mp hres)
  change V.valuation (algebraMap V M b) = 1 at hv
  unfold b at hv
  rw [map_sum] at hv
  simp only [map_mul] at hv
  exact hv

theorem v_extend_real (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
    (hq : ∀ q : ℚ, v (q : K) ≤ 1) :
    ∃ V : ValuationSubring L, Triv V ∧ ∀ a b : K,
      V.valuation (liftK a) ≤ V.valuation (liftK b) ↔ v a ≤ v b := by
  obtain ⟨V, hV⟩ := v_extend (v_of_real v hn) liftK
  refine ⟨V, ?_, fun a b => hV a b⟩
  intro q
  have h : (V.valuation.comap liftK) (q : K) ≤ 1 := hV.le_one_iff_le_one.mpr (hq q)
  simpa only [Valuation.comap_apply, map_ratCast] using h

theorem v_const_le {M A : Type} [Field M] [CharZero M] [Field A] [CharZero A]
    [Algebra.IsAlgebraic ℚ A] {V : ValuationSubring M} (H : Triv V) (i : A →ₐ[ℚ] M)
    (a : A) : V.valuation (i a) ≤ 1 := by
  apply v_alg_le (F := ℚ) V.valuation
  · intro q
    exact H q
  · exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom i

theorem v_const_eq {M A : Type} [Field M] [CharZero M] [Field A] [CharZero A]
    [Algebra.IsAlgebraic ℚ A] {V : ValuationSubring M} (H : Triv V) (i : A →ₐ[ℚ] M)
    {a : A} (ha : a ≠ 0) : V.valuation (i a) = 1 := by
  refine le_antisymm (v_const_le H i a) ?_
  have hp : 0 < V.valuation (i a) := by
    exact zero_lt_iff.mpr ((map_ne_zero V.valuation).mpr ((map_ne_zero i).mpr ha))
  have h := v_const_le H i a⁻¹
  rwa [map_inv₀, map_inv₀, inv_le_one₀ hp] at h

theorem v_alg_real_le {M F : Type} [Field M] [Field F] [Algebra F M]
    (v : AbsoluteValue M ℝ) (hv : IsNonarchimedean v)
    (hb : ∀ y : F, v (algebraMap F M y) ≤ 1) (x : M) (hx : IsAlgebraic F x) :
    v x ≤ 1 := by
  exact v_alg_le (v_of_real v hv) hb x hx

end Paired
