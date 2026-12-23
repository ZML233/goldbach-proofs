import Conjectures.Erdos.MerelAllDimensions.M091
import Conjectures.Erdos.MerelAllDimensions.M093
import Conjectures.Erdos.MerelAllDimensions.M099
import Conjectures.Erdos.MerelAllDimensions.M107

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean, Alpöge et al., revision
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Selected sections, changed scopes and replaced size automation.
-/

-- Lib.Hermitian.Adele.Image
section
open Matrix ProfiniteInt FiniteAdele Module Pointwise

namespace Submodule

variable {ι κ : Type} [Fintype ι] {U U' U'' V V' : Submodule ℚ (ι → ℚ)}

noncomputable abbrev adelicSpan (U : Submodule ℚ (κ → ℚ)) :
    Submodule FiniteAdele (κ → FiniteAdele) :=
  U.piBaseChange FiniteAdele

variable [DecidableEq ι] {g g' : GL ι FiniteAdele}

theorem smul_eq_of_smul_le {R : Type} [CommRing R] {g g' : GL ι R} {M N : Submodule R (ι → R)}
    (forth : g • M ≤ N) (back : g' • N ≤ M) : g • M = N := by
  -- The product `g g'` keeps `N`. So does its inverse, which is a polynomial in it.
  have keeps (x) (hx : x ∈ N) : (g * g') • x ∈ N :=
    forth ⟨_, back ⟨x, hx, rfl⟩, (mul_smul ..).symm⟩
  have keeps_inv : ∀ x ∈ N, (g * g')⁻¹ • x ∈ N :=
    mulVec_mem_of_mem_adjoin_singleton (g * g').inv_mem_adjoin keeps
  exact forth.antisymm fun x hx ↦
    ⟨_, back ⟨_, keeps_inv x hx, rfl⟩, (mul_smul g g' _).symm.trans (smul_inv_smul ..)⟩

def IsAdelicImage (g : GL ι FiniteAdele) (U U' : Submodule ℚ (ι → ℚ)) : Prop :=
  g • U.adelicSpan = U'.adelicSpan

theorem isAdelicImage_iff :
    U.IsAdelicImage g U' ↔ ∀ x, g.1 *ᵥ x ∈ U'.adelicSpan ↔ x ∈ U.adelicSpan := by
  rw [IsAdelicImage, Submodule.ext_iff, (MulAction.surjective g).forall]
  exact forall_congr' fun _ ↦ iff_comm.trans (iff_congr .rfl (Set.smul_mem_smul_set_iff (a := g)))

theorem IsAdelicImage.mulVec_mem (h : U.IsAdelicImage g U') {a} (ha : a ∈ U) :
    g.1 *ᵥ ofRat ∘ a ∈ U'.adelicSpan :=
  h.le ⟨_, algebraMap_comp_mem_piBaseChange_iff.2 ha, rfl⟩

theorem isAdelicImage_ker {φ φ' : Matrix ι ι ℚ}
    (comm : SemiconjBy g.1 (φ.map ofRat) (φ'.map ofRat)) :
    φ.mulVecLin.ker.IsAdelicImage g φ'.mulVecLin.ker := by
  -- We have `φ' g x = g φ x`, and this vanishes if and only if `φ x` does.
  refine isAdelicImage_iff.2 fun x ↦ ?_
  simp only [piBaseChange_ker, LinearMap.mem_ker, mulVecLin_apply]
  calc φ'.map ofRat *ᵥ g.1 *ᵥ x = 0
    _ ↔ g.1 *ᵥ φ.map ofRat *ᵥ x = 0 := by rw [mulVec_mulVec, mulVec_mulVec, comm]
    _ ↔ φ.map ofRat *ᵥ x = 0 := smul_eq_zero_iff_eq g

theorem IsAdelicImage.exists_mulVecModEq {g : GL ι ProfiniteInt}
    (h : U.IsAdelicImage (g.map ofProfinite) U') {z : ι → ℤ} (hz : (↑) ∘ z ∈ U) (N : ℕ) [NeZero N] :
    ∃ z' : ι → ℤ, (↑) ∘ z' ∈ U' ∧ MulVecModEq N g.1 z z' := by
  -- An integral projection `q` onto `U'` fixes `g z`, which lies in `U' ⊗ 𝔸_f`.
  obtain ⟨q, mem : ∀ v, q.map Int.cast *ᵥ v ∈ U', fixes : ∀ v ∈ U', q.map Int.cast *ᵥ v = v⟩ :=
    U'.exists_projection_of_isDedekindDomain ℤ
  have fixed : q.map (↑) *ᵥ g.1 *ᵥ (↑) ∘ z = g.1 *ᵥ (↑) ∘ z := by
    apply ofProfinite_injective.comp_left
    simp only [RingHom.comp_mulVec]
    simpa [Function.comp_def] using map_mulVec_eq_of_mem_piBaseChange
      (fun v hv ↦ (fixes v hv).trans (one_mulVec v).symm) (h.mulVec_mem hz)
  -- So it fixes an integral vector `w ≡ g z` modulo `N`. Take `q w`.
  obtain ⟨w, hw : g.1.map (reduce N) *ᵥ _ = Int.cast ∘ w⟩ :=
    ProfiniteInt.exists_mulVecModEq N g.1 z
  have reduced : q.map (↑) *ᵥ ((↑) ∘ w : ι → ZMod N) = (↑) ∘ w := by
    simpa [RingHom.comp_mulVec, Function.comp_def (reduce N) Int.cast, ← Function.comp_assoc, ← hw]
      using congr(reduce N ∘ $fixed)
  refine ⟨q *ᵥ w, by simpa only [intCast_comp_mulVec] using mem _, ?_⟩
  rw [MulVecModEq, hw, intCast_comp_mulVec, reduced]

namespace IsAdelicImage

variable (h : U.IsAdelicImage g U')
include h

theorem symm : U'.IsAdelicImage g⁻¹ U := by
  refine isAdelicImage_iff.2 fun x ↦ ?_
  simpa only [mulVec_mulVec, g.mul_inv, one_mulVec] using
    (isAdelicImage_iff.1 h (g⁻¹.1 *ᵥ x)).symm

theorem trans (h' : U'.IsAdelicImage g' U'') : U.IsAdelicImage (g' * g) U'' := by
  refine isAdelicImage_iff.2 fun x ↦ ?_
  simpa only [Units.val_mul, mulVec_mulVec] using
    (isAdelicImage_iff.1 h' (g.1 *ᵥ x)).trans (isAdelicImage_iff.1 h x)

theorem inf (h' : V.IsAdelicImage g V') : (U ⊓ V).IsAdelicImage g (U' ⊓ V') := by
  simp_all [isAdelicImage_iff, piBaseChange_inf]

theorem sup (h' : V.IsAdelicImage g V') : (U ⊔ V).IsAdelicImage g (U' ⊔ V') := by
  simp_all [IsAdelicImage, piBaseChange_sup, Units.smul_def, smul_sup']

theorem mono (h' : V.IsAdelicImage g V') (le : U ≤ V) : U' ≤ V' :=
  piBaseChange_le_piBaseChange_iff.1 <|
    (h.ge.trans (map_mono (piBaseChange_mono le))).trans_eq h'

theorem smul_piBaseChange {K : Type} [CommRing K] [Algebra ℚ K] (f : FiniteAdele →+* K) :
    g.map f • U.piBaseChange K = U'.piBaseChange K := by
  -- For an inclusion it suffices to treat rational vectors `a`. Apply `f` to `g a ∈ U' ⊗ 𝔸_f`.
  have cast (a : ι → ℚ) : algebraMap ℚ K ∘ a = f ∘ ofRat ∘ a := funext (by simp)
  have le {g : GL ι FiniteAdele} {U U'} (h : IsAdelicImage g U U') :
      g.map f • U.piBaseChange K ≤ U'.piBaseChange K := by
    refine map_le_iff_le_comap.2 (piBaseChange_le.2 fun a ha ↦ ?_)
    change g.1.map f *ᵥ algebraMap ℚ K ∘ a ∈ U'.piBaseChange K
    rw [cast, ← RingHom.comp_mulVec]
    simpa only [piBaseChange, cast, Set.image_image] using comp_mem_span_image f (h.mulVec_mem ha)
  exact smul_eq_of_smul_le (le h) (le h.symm)

theorem finrank_eq : finrank ℚ U' = finrank ℚ U := by
  rw [← U.finrank_piBaseChange (L := ℚ_[2]), ← U'.finrank_piBaseChange (L := ℚ_[2]),
    ← h.smul_piBaseChange (component 2)]
  exact (DistribMulAction.toLinearEquiv _ _ (localPart 2 g)).finrank_map_eq _

theorem semiconjBy_orthogonalProj {G : Matrix ι ι ℚ} {c : FiniteAdele} (unit : IsUnit c)
    (similitude : g.1ᵀ * G.map ofRat * g.1 = c • G.map ofRat) :
    SemiconjBy g.1 ((G.orthogonalProj U).map ofRat) ((G.orthogonalProj U').map ofRat) := by
  -- At each prime `g` is a similitude that maps `U` onto `U'`.
  refine ext_component fun l _ ↦ ?_
  let G' := G.map (algebraMap ℚ ℚ_[l])
  have scales : (localPart l g).1ᵀ * G' * localPart l g = component l c • G' := by
    simpa only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul (component l))] using!
      congrArg (fun A ↦ Matrix.map A (component l)) similitude
  simpa only [Matrix.map_mul, ← G.map_orthogonalProj, G'] using!
    (Matrix.semiconjBy_orthogonalProj (unit.map _).ne_zero scales (h.smul_piBaseChange _)).eq

end IsAdelicImage

end Submodule

theorem SemiconjBy.den_eq {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι FiniteAdele}
    {π π' : Matrix ι ι ℚ} (conj : SemiconjBy g.1 (π.map ofRat) (π'.map ofRat))
    {N} (integral : g ∈ FiniteAdele.congruenceSubgroup ι N) : π'.den = π.den := by
  obtain ⟨v, rfl⟩ := exists_map_ofProfinite_eq integral
  exact den_eq_of_semiconjBy
    (fun _ _ eq ↦ (exists_intCast_of_ofRat_eq_ofProfinite eq).imp fun _ ↦ And.left) conj
end

-- Lib.Hermitian.Model.Marking
section
open Matrix

namespace HermitianDatum.CongruenceTower

variable {n N : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {u u' : T.K} {y y' : Fin n → ℝ}
  {σ : ℂ ≃+* ℂ}

theorem mem_closure_iff {A : Set T.K} :
    u ∈ closure A ↔ ∀ N : ℕ+, ∃ v ∈ A, (u : T.K ⧸ T.K.level N) = v := by
  simp only [closure_subtype, FiniteAdele.mem_closure_iff, Set.exists_mem_image, QuotientGroup.eq]
  exact Subtype.forall'

variable (T) in

noncomputable def markingOfΓ : T.Γ →* T.K :=
  ((GeneralLinearGroup.map (Int.castRingHom FiniteAdele)).comp
    (D.aut.subtype.comp T.Γ.subtype)).codRestrict _ fun γ ↦ ⟨γ.1.2.1.map _,
      FiniteAdele.map_intCast_mem_congruenceSubgroup_iff.2 (T.le_congruenceSubgroup_M γ.2)⟩

theorem coe_markingOfΓ (γ : T.Γ) : (T.markingOfΓ γ).1.1 = γ.1.1.1.map (↑) := rfl

theorem markingOfΓ_mem_level [NeZero N] {γ : T.Γ} :
    T.markingOfΓ γ ∈ T.K.level N ↔ γ.1 ∈ D.congruenceSubgroup N :=
  FiniteAdele.map_intCast_mem_congruenceSubgroup_iff

theorem marking_refl_act (hy : y ∈ D.domain) (γ : T.Γ) :
    T.Marking 1 y (γ.1 • y) (T.markingOfΓ γ) :=
  T.marking_refl y hy γ γ.2 _ rfl

theorem marking_act_right (marking : T.Marking σ y y' u) (γ : T.Γ) :
    T.Marking σ y (γ.1 • y') (T.markingOfΓ γ * u) :=
  T.marking_trans marking (marking_refl_act (T.mem_of_marking marking).2 γ)

theorem exists_marking_of_proportional (hσ : σ T.ζ = T.ζ) (hy : y ∈ D.domain) (hy' : y' ∈ D.domain)
    (same : Proportional (σ ∘ T.θ y) (T.θ y')) : ∃ u, T.Marking σ y y' u := by
  -- There is a marking to some `x`, which has the same image as `y'`.
  obtain ⟨x, u, marking⟩ := T.exists_marking σ hσ y hy
  obtain ⟨γ, hγ, rfl⟩ := (T.proportional_iff x (T.mem_of_marking marking).2 y' hy').1
    ((T.proportional_of_marking marking).symm.trans same)
  exact ⟨_, marking_act_right marking ⟨γ, hγ⟩⟩

variable (T) in

theorem marking_symm (marking : T.Marking σ y y' u) : T.Marking σ⁻¹ y' y u⁻¹ := by
  -- It has some marking `v` from `y'` to `y`, and `v u` is a marking of the identity.
  obtain ⟨hy, hy'⟩ := T.mem_of_marking marking
  have same : Proportional (σ.symm ∘ T.θ y') (T.θ y) := by
    simpa [Function.comp_def] using ((T.proportional_of_marking marking).map σ.symm).symm
  obtain ⟨v, back : T.Marking σ⁻¹ y' y v⟩ := exists_marking_of_proportional
    (σ.symm_apply_eq.2 (T.map_ζ_of_marking marking).symm) hy' hy same
  have inverse : v * u = 1 := T.eq_one_of_marking (by simpa using T.marking_trans marking back)
  rwa [eq_inv_of_mul_eq_one_left inverse] at back

theorem marking_act_left (marking : T.Marking σ y y' u) (γ : T.Γ) :
    T.Marking σ (γ.1 • y) y' (u * (T.markingOfΓ γ)⁻¹) :=
  T.marking_trans (T.marking_symm (marking_refl_act (T.mem_of_marking marking).1 γ)) marking

theorem marking_pow (hu : T.Marking σ y y u) (m : ℕ) :
    T.Marking (σ ^ m) y y (u ^ m) := by
  induction m with
  | zero => simpa using T.marking_refl_act (T.mem_of_marking hu).1 1
  | succ m ih => simpa only [pow_succ] using T.marking_trans hu ih

theorem eq_of_marking (marking : T.Marking σ y y' u) (marking' : T.Marking σ y y' u') : u = u' :=
  mul_inv_eq_one.1 <| T.eq_one_of_marking <| by
    simpa using T.marking_trans (T.marking_symm marking') marking

theorem exists_eq_act_of_marking {y'' : Fin n → ℝ} (marking : T.Marking σ y y' u)
    (marking' : T.Marking σ y y'' u') : ∃ γ : T.Γ, y'' = γ.1 • y' ∧ u' = T.markingOfΓ γ * u := by
  obtain ⟨γ, hγ, rfl⟩ := (T.proportional_iff _ (T.mem_of_marking marking).2 _
    (T.mem_of_marking marking').2).1
      ((T.proportional_of_marking marking).symm.trans (T.proportional_of_marking marking'))
  exact ⟨⟨γ, hγ⟩, rfl, eq_of_marking marking' (marking_act_right marking ⟨γ, hγ⟩)⟩

variable (T) in

noncomputable def padic (l : ℕ) [Fact l.Prime] : T.K →* GL (Fin n) ℚ_[l] :=
  (FiniteAdele.localPart l).comp (Subgroup.subtype _)

variable {k : IntermediateField ℚ ℂ}

theorem IsDefinedOver.act (hy : T.IsDefinedOver k y) (γ : T.Γ) :
    T.IsDefinedOver k (γ.1 • y) where
  __ := hy
  mem := act_mem_domain γ.1 hy.mem
  hasRatiosIn := hy.hasRatiosIn.of_proportional (f := id)
    (T.proportional_of_marking (marking_refl_act hy.mem γ)).symm

theorem IsDefinedOver.mono (hy : T.IsDefinedOver k y) {k' : IntermediateField ℚ ℂ} (le : k ≤ k')
    [FiniteDimensional ℚ k'] : T.IsDefinedOver k' y where
  mem := hy.mem
  finiteDimensional := inferInstance
  ζ_mem := le hy.ζ_mem
  hasRatiosIn := hy.hasRatiosIn.mono le

theorem IsDefinedOver.exists_marking (hy : T.IsDefinedOver k y)
    (fixes : σ ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)) : ∃ u, T.Marking σ y y u :=
  have same : Proportional (T.θ y) (σ ∘ T.θ y) := hy.hasRatiosIn.proportional_comp fixes
  exists_marking_of_proportional (fixes ⟨_, hy.ζ_mem⟩) hy.mem hy.mem same.symm

open Module in

theorem exists_isDefinedOver_of_encard_le [FiniteDimensional ℚ k] (hζ : T.ζ ∈ k) (hy : y ∈ D.domain)
    {𝔉 : Set (Fin n → ℝ)} (meets : ∀ x ∈ D.domain, ∃ γ ∈ T.Γ, γ • x ∈ 𝔉)
    {P : (Fin n → ℝ) → Prop} {N : ℕ} (few : {x ∈ 𝔉 | P x}.encard ≤ N)
    (conjugates : ∀ σ ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ), ∀ x u, T.Marking σ y x u → P x) :
    ∃ k₁ ≥ k, T.IsDefinedOver k₁ y ∧ finrank ℚ k₁ ≤ N * finrank ℚ k := by
  -- Each conjugate over `k` of the image of `y` is the image of a point of `𝔉` that satisfies `P`.
  have among (σ : Gal(ℂ/k)) : ℂ ∙ (σ ∘ T.θ y) ∈ (ℂ ∙ T.θ ·) '' {x ∈ 𝔉 | P x} := by
    obtain ⟨x, u, marking⟩ := T.exists_marking σ (σ.commutes ⟨_, hζ⟩) y hy
    obtain ⟨γ, hγ, mem⟩ := meets x (T.mem_of_marking marking).2
    have moved := marking_act_right marking ⟨γ, hγ⟩
    exact ⟨_, ⟨mem, conjugates σ σ.commutes _ _ moved⟩,
      (proportional_iff_span_eq.1 (T.proportional_of_marking moved)).symm⟩
  obtain ⟨E, _, degree_le, ratios⟩ :=
    exists_hasRatiosIn_of_encard_le ((Set.encard_image_le ..).trans few) among
  have le : k ≤ E.restrictScalars ℚ := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  refine ⟨_, le, ⟨hy, .trans ℚ k E, le hζ, ratios⟩, ?_⟩
  calc finrank ℚ E = finrank ℚ k * finrank k E := (finrank_mul_finrank ℚ k E).symm
    _ ≤ N * finrank ℚ k := by grw [degree_le, mul_comm]

end HermitianDatum.CongruenceTower
end

-- Lib.Hermitian.Adele.Marking
section
open Matrix Set Submodule FiniteAdele

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {u : T.K}
    {U U' : Submodule ℚ (Fin n → ℚ)}
  {y y' : Fin n → ℝ}

namespace Submodule.IsAdelicImage

variable (h : U.IsAdelicImage u.1 U')
include h

theorem transporter {W W'} (h' : W.IsAdelicImage u.1 W') :
    (U.transporter W).IsAdelicImage u.1 (U'.transporter W') := by
  simp only [IsAdelicImage, ← D.transporter_piBaseChange]
  exact (smul_transporter (g := u.1) u.2.1.mulVec_lie).trans (congrArg₂ _ h h')

theorem isSubalgebra (hU : U.IsSubalgebra) : U'.IsSubalgebra :=
  h.mono (h.transporter h) hU.le_normalizer

theorem semiconjBy_proj : SemiconjBy u.1.1 ((D.proj U).map ofRat) ((D.proj U').map ofRat) :=
  h.semiconjBy_orthogonalProj isUnit_one <| by
    rw [one_smul, D.map_killing, u.2.1.transpose_mul_killing_mul u.1.isUnit]

theorem den_eq : D.den U' = D.den U := h.semiconjBy_proj.den_eq u.2.2

end Submodule.IsAdelicImage

namespace HermitianDatum.CongruenceTower

theorem isAdelicImage_markingOfΓ (γ : T.Γ) : U.IsAdelicImage (T.markingOfΓ γ).1 (γ.1 • U) := by
  simpa [Function.comp_def] using! (U.piBaseChange_map FiniteAdele (γ.1.1.1.map (↑))).symm

variable (hU : D.IsNormalisedSubalgebra U y) (hU' : D.IsNormalisedSubalgebra U' y')
include hU hU'

theorem isAdelicImage_iff_semiconjBy : U.IsAdelicImage u.1 U' ↔
    SemiconjBy u.1.1 ((D.proj U).map ofRat) ((D.proj U').map ofRat) := by
  refine ⟨(·.semiconjBy_proj), fun conj ↦ ?_⟩
  -- A subspace is the kernel of `1 - π` for the projection `π` onto it.
  have ker {V} (hV : (D.killing ℚ).NondegenerateOn V) : (1 - D.proj V).mulVecLin.ker = V := by
    ext x
    simp [sub_eq_zero, eq_comm, ← hV.orthogonalProj_eq_self_iff, LieLattice.proj]
  have conj_sub : SemiconjBy u.1.1 ((1 - D.proj U).map ofRat) ((1 - D.proj U').map ofRat) := by
    simpa [Matrix.map_sub] using .sub_right (.one_right _) conj
  simpa only [ker hU.nondegenerateOn_killing, ker hU'.nondegenerateOn_killing] using
    isAdelicImage_ker conj_sub

omit hU hU' in

theorem isAdelicImage_self_of_pow
    (moves : ∀ k : ℕ, ∃ V, D.IsNormalisedSubalgebra V y ∧ U.IsAdelicImage (u ^ k).1 V) :
    U.IsAdelicImage u.1 U := by
  -- The images `V k` have the denominator of `U`, so there are finitely many. The first is `U`.
  choose V hV image using moves
  have den (k) : (D.proj (V k)).den = D.den U := (image k).den_eq
  have finite : (range V).Finite := (finite_setOf_isNormalisedSubalgebra_den_eq (hV 0).mem _).subset
    (range_subset_iff.2 fun k ↦ ⟨hV k, den k⟩)
  suffices (V 0).IsAdelicImage u.1 (V 0) by
    simpa using ((image 0).trans this).trans (image 0).symm
  -- Let `v` be `u` as a matrix over `ℤ̂`. It conjugates the numerators `X k` of the projections.
  obtain ⟨v, eq : v.map ofProfinite = u.1, level : v.1.map (ProfiniteInt.reduce 4) = 1⟩ :=
    mem_congruenceSubgroup_iff_exists_profinite.1
      (FiniteAdele.congruenceSubgroup_anti T.four_dvd u.2.2)
  have := HasUniqueDiv.of_module_rat (Matrix (Fin n) (Fin n) FiniteAdele)
  let X (k) := (D.proj (V k)).num
  have integral (i j) :
      (V i).IsAdelicImage u.1 (V j) ↔ v.1 * (X i).map (↑) = (X j).map (↑) * v.1 := by
    rw [isAdelicImage_iff_semiconjBy (hV i) (hV j)]
    simp [X, ← (map_injective ofProfinite_injective).eq_iff, ← eq, SemiconjBy, Function.comp_def,
      map_num_eq_den_smul_map ofRat, den, den_ne_zero, -nsmul_eq_mul]
  -- It takes each to the next, and is `1` modulo `4`. So it fixes them by Minkowski's lemma.
  have orbit (k) : v.1 * (X k).map (↑) = (X (k + 1)).map (↑) * v.1 :=
    (integral ..).1 (by simpa [pow_succ'] using (image k).symm.trans (image (k + 1)))
  have fixed : X 1 = X 0 := eq_of_finite_orbit (by omega) _ level level
    (by simpa only [← range_comp'] using finite.image fun V ↦ (D.proj V).num) orbit 1
  rw [integral, orbit, fixed]

end HermitianDatum.CongruenceTower
end
