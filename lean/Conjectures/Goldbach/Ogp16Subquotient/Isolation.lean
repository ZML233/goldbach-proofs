import Conjectures.Erdos.MerelAllDimensions.M109
import Conjectures.Goldbach.Ogp16Subquotient.Marking

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean, Alpöge et al., revision
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Selected sections, changed scopes and replaced size automation.
-/

-- Lib.Hermitian.Model.Product
section
open Matrix MvPolynomial

noncomputable section

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
  {γ : GL (Fin n) ℤ} {γ' : GL (Fin n') ℤ} {y : Fin n → ℝ} {y' : Fin n' → ℝ}
  {Γ : Subgroup D.aut} {Γ' : Subgroup D'.aut}

theorem append_mem_siegelSet_one {b : ℝ} (hy : y ∈ D.siegelSet 1 b)
    (hy' : y' ∈ D'.siegelSet 1 b) : Fin.append y y' ∈ (D.prod D').siegelSet 1 b := by
  rw [mem_siegelSet_one_iff] at *
  refine ⟨append_mem_domain_prod.2 ⟨hy.1, hy'.1⟩, ?_⟩
  change ((D.toLieLattice.prod D'.toLieLattice).hodgeForm (Fin.append y y')).IsWeaklyReduced b
  rw [LieLattice.hodgeForm_prod]
  exact (hy.2.fromBlocks_zero hy'.2).submatrix finSumFinEquiv.symm

theorem isEndomorphism_directSum {R : Type} [CommRing R] {L : LieLattice n} {L' : LieLattice n'}
    {g : Matrix (Fin n) (Fin n) R} {g' : Matrix (Fin n') (Fin n') R} :
    (L.prod L').IsEndomorphism (directSum finSumFinEquiv (g, g')) ↔
      L.IsEndomorphism g ∧ L'.IsEndomorphism g' := by
  simp only [LieLattice.IsHom, Fin.forall_append, directSum_mulVec_append, LieLattice.ad_prod,
    ← map_mul, Prod.mk_mul_mk, directSum_inj, forall_and, forall_const]

theorem act_directSum_append {K : Type} [Field K] {y : Fin n → K} {y' : Fin n' → K} :
    GeneralLinearGroup.directSum (γ, γ') • Fin.append y y' =
      Fin.append (γ • y) (γ' • y') :=
  (congrArg (· *ᵥ _) (map_directSum Int.cast_zero)).trans (directSum_mulVec_append ..)

theorem directSum_mem_aut :
    GeneralLinearGroup.directSum (γ, γ') ∈ (D.prod D').aut ↔ γ ∈ D.aut ∧ γ' ∈ D'.aut := by
  simp only [mem_aut_iff_act_base_mem]
  change (D.toLieLattice.prod D'.toLieLattice).IsEndomorphism
    (GeneralLinearGroup.directSum (γ, γ')).1 ∧
    GeneralLinearGroup.directSum (γ, γ') • Fin.append D.base D'.base ∈ (D.prod D').domain ↔ _
  simp only [act_directSum_append, append_mem_domain_prod,
    GeneralLinearGroup.coe_directSum, isEndomorphism_directSum]
  exact and_and_and_comm

def prodAut : D.aut × D'.aut →* (D.prod D').aut :=
  (GeneralLinearGroup.directSum.comp (D.aut.subtype.prodMap D'.aut.subtype)).codRestrict _
    fun γ ↦ directSum_mem_aut.2 ⟨γ.1.2, γ.2.2⟩

@[simp] theorem coe_prodAut (γ : D.aut) (γ' : D'.aut) :
    (prodAut (γ, γ')).1.1 = directSum finSumFinEquiv (γ.1.1, γ'.1.1) := rfl

theorem prodAut_smul_append (γ : D.aut) (γ' : D'.aut) :
    prodAut (γ, γ') • Fin.append y y' = Fin.append (γ • y) (γ' • y') :=
  act_directSum_append

theorem map_prodAut_le_congruenceSubgroup {N : ℕ} (le : Γ ≤ D.congruenceSubgroup N)
    (le' : Γ' ≤ D'.congruenceSubgroup N) :
    (Γ.prod Γ').map prodAut ≤ (D.prod D').congruenceSubgroup N := by
  rintro _ ⟨⟨γ, γ'⟩, ⟨hγ, hγ'⟩, rfl⟩
  exact map_directSum_eq_one (le hγ) (le' hγ') Int.cast_zero

theorem eq_zero_of_lie_mulVec_eq_zero {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin n) (Fin n') ℤ}
    (one : A.map ((↑) : ℤ → ZMod 3) = 1) (zero : ∀ x x', ⁅B *ᵥ x', A *ᵥ x⁆ = 0) : B = 0 := by
  have det : A.det ≠ 0 := fun eq ↦ by simpa [one, eq] using Int.cast_det (R := ZMod 3) A
  have regular := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero det).left
  refine ext_iff_mulVec.2 fun x' ↦ D.isKilling.ad_injective ℤ (regular.right ?_)
  simpa [ext_iff_mulVec, ← mulVec_mulVec] using (zero · x')

theorem congruenceSubgroup_three_le_range_prodAut :
    (D.prod D').congruenceSubgroup 3 ≤ prodAut.range := by
  -- Write `g` in blocks. The images of the two factors commute, so the blocks `B` and `C` vanish.
  rintro ⟨g, aut⟩ (one : g.1.map ((↑) : ℤ → ZMod 3) = 1)
  obtain ⟨A, B, C, E, blocks⟩ :
      ∃ A B C E, g.1 = reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C E) :=
    ⟨_, _, _, _, (Equiv.symm_apply_eq _).1 (fromBlocks_toBlocks _).symm⟩
  have reduces : (fromBlocks A B C E).map ((↑) : ℤ → ZMod 3) = 1 := by
    simpa [blocks, ← submatrix_map] using congr(($one).submatrix finSumFinEquiv finSumFinEquiv)
  rw [fromBlocks_map, ← fromBlocks_one, fromBlocks_inj] at reduces
  obtain ⟨A_one, -, -, E_one⟩ := reduces
  have commute (x x') : ⁅B *ᵥ x', A *ᵥ x⁆ = 0 ∧ ⁅E *ᵥ x', C *ᵥ x⁆ = 0 := by
    have hom := aut.1.mulVec_lie (Fin.append 0 x') (Fin.append x 0)
    simpa [blocks, reindex_fromBlocks_mulVec_append, LieLattice.append_lie_append,
      Fin.append_inj, eq_comm, -reindex_apply] using hom
  obtain rfl : B = 0 := eq_zero_of_lie_mulVec_eq_zero A_one fun x x' ↦ (commute x x').1
  obtain rfl : C = 0 :=
    eq_zero_of_lie_mulVec_eq_zero E_one fun x' x ↦ lie_eq_zero_comm.1 (commute x x').2
  obtain ⟨⟨γ, rfl⟩, γ', rfl⟩ : IsUnit A ∧ IsUnit E := by simpa [blocks] using g.isUnit
  obtain rfl : g = GeneralLinearGroup.directSum (γ, γ') := Units.ext blocks
  obtain ⟨hγ, hγ'⟩ := directSum_mem_aut.1 aut
  exact ⟨(⟨γ, hγ⟩, ⟨γ', hγ'⟩), rfl⟩

theorem index_map_prodAut_mem_Icc [Γ.FiniteIndex] [Γ'.FiniteIndex] :
    ((Γ.prod Γ').map prodAut).index ∈ Set.Icc 1 (Γ.index * Γ'.index * 3 ^ (n + n') ^ 2) := by
  -- Pass through the block diagonal automorphisms, which contain those of level three.
  have inner : (Γ.prod Γ').index ∈ Set.Icc 1 (Γ.index * Γ'.index) := by
    rw [Subgroup.index_prod]
    exact ⟨mul_pos Γ.index_pos Γ'.index_pos, le_rfl⟩
  exact Subgroup.index_map_mem_Icc inner <| Subgroup.index_mem_Icc_of_le
    congruenceSubgroup_three_le_range_prodAut
    ⟨Subgroup.index_pos, index_congruenceSubgroup_le_pow three_pos⟩

theorem mul_mem_growthLE_prod {a b : ℕ} {f : (Fin n → ℝ) → ℂ} {f' : (Fin n' → ℝ) → ℂ}
    (hf : f ∈ D.growthLE a) (hf' : f' ∈ D'.growthLE b) :
    (fun p => f (p ∘ Fin.castAdd n') * f' (p ∘ Fin.natAdd n)) ∈ (D.prod D').growthLE (a + b) := by
  simpa only [Function.comp_def, map_submatrix_one_mulVec] using! SetLike.mul_mem_graded
    (isMorphism_fst.comp_mem_growthLE hf) (isMorphism_snd.comp_mem_growthLE hf')

def segreMap {κ κ' : Type} (Φ : (Fin n → ℝ) → κ → ℂ) (Ψ : (Fin n' → ℝ) → κ' → ℂ)
    (p : Fin (n + n') → ℝ) : κ × κ' → ℂ :=
  segreProduct (Φ (p ∘ Fin.castAdd n')) (Ψ (p ∘ Fin.natAdd n))

@[simp] theorem segreMap_append {κ κ' : Type} {Φ : (Fin n → ℝ) → κ → ℂ}
    {Ψ : (Fin n' → ℝ) → κ' → ℂ} : segreMap Φ Ψ (Fin.append y y') = segreProduct (Φ y) (Ψ y') := by
  simp [segreMap, Function.comp_def]

section

open Filter Topology

variable {κ κ' : Type} {θ : (Fin n → ℝ) → κ → ℂ} {θ' : (Fin n' → ℝ) → κ' → ℂ}

theorem isHolomorphic_segreMap (h : ∀ i, D.IsHolomorphic (θ · i))
    (h' : ∀ j, D'.IsHolomorphic (θ' · j)) (l) : (D.prod D').IsHolomorphic (segreMap θ θ' · l) :=
  ⟨fun hβ => ((h l.1).analyticOnNhd_comp hβ.fst).mul ((h' l.2).analyticOnNhd_comp hβ.snd)⟩

theorem coneOver_segreMap {S S'} : coneOver (segreMap θ θ') (Set.image2 Fin.append S S') =
    {z | ∃ a ∈ coneOver θ S, ∃ b ∈ coneOver θ' S', Proportional (segreProduct a b) z} := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, y', hy', rfl⟩, above⟩
    exact ⟨_, ⟨y, hy, .rfl⟩, _, ⟨y', hy', .rfl⟩, by simpa using above⟩
  · rintro ⟨a, ⟨y, hy, ha⟩, b, ⟨y', hy', hb⟩, above⟩
    exact ⟨_, ⟨y, hy, y', hy', rfl⟩, by simpa using (ha.segreProduct hb).trans above⟩

theorem isSemiproperAt_segreMap {x : κ × κ' → ℂ} {i j}
    (h : IsSemiproperAt θ D.domain (x ∘ (·, j))) (h' : IsSemiproperAt θ' D'.domain (x ∘ (i, ·))) :
    IsSemiproperAt (segreMap θ θ') (D.prod D').domain x where
  point_ne_zero zero := h.point_ne_zero (by simp [zero])
  exists_isCompact := by
    -- Take the product of the two compact sets.
    obtain ⟨K, subset, compact, near⟩ := h.exists_isCompact
    obtain ⟨K', subset', compact', near'⟩ := h'.exists_isCompact
    refine ⟨Set.image2 Fin.append K K', (Set.image2_subset subset subset').trans domain_prod.ge,
      Set.image_prod _ ▸ (compact.prod compact').image (by fun_prop), ?_⟩
    -- Let `v` be near `x` and a multiple of `θ y ⊗ θ' y'`. Its column and its row are multiples of
    -- the factors, so these lie over `K` and `K'`.
    filter_upwards [(Pi.continuous_precomp (·, j)).continuousAt.eventually near,
      (Pi.continuous_precomp (i, ·)).continuousAt.eventually near'] with v in_K in_K' p hp line
    obtain ⟨hy, hy'⟩ := mem_domain_prod.1 hp
    obtain ⟨column, row⟩ := column_and_row_mem_span line
    exact coneOver_segreMap.ge ⟨_, in_K _ hy (column j), _, in_K' _ hy' (row i), .rfl⟩

theorem isBoundary_segreMap {𝓑 𝓑'} (h : IsBoundary θ D.domain 𝓑)
    (h' : IsBoundary θ' D'.domain 𝓑') :
    IsBoundary (segreMap θ θ') (D.prod D').domain (Set.image2 (· ×ˢ ·) 𝓑 𝓑') where
  isOffZeroLocus _ hp := (h.isOffZeroLocus _ (mem_domain_prod.1 hp).1).segreProduct
    (h'.isOffZeroLocus _ (mem_domain_prod.1 hp).2)
  isSemiproperAt _ off :=
    have ⟨_, _, column, row⟩ := off.exists_column_and_row h.nonempty h'.nonempty
    isSemiproperAt_segreMap (h.isSemiproperAt _ column) (h'.isSemiproperAt _ row)

end

abbrev Model.prod (P : D.Model) (P' : D'.Model) : (D.prod D').Model where
  κ := P.κ × P'.κ
  θ := segreMap P.θ P'.θ
  Γ := (P.Γ.prod P'.Γ).map prodAut
  le_congruenceSubgroup :=
    map_prodAut_le_congruenceSubgroup P.le_congruenceSubgroup P'.le_congruenceSubgroup
  finiteIndex := ⟨Nat.ne_of_gt index_map_prodAut_mem_Icc.1⟩
  exists_mem_growthLE :=
    have ⟨_, growth⟩ := P.exists_mem_growthLE
    have ⟨_, growth'⟩ := P'.exists_mem_growthLE
    ⟨_, fun i => mul_mem_growthLE_prod (growth i.1) (growth' i.2)⟩
  proportional_iff p hp q hq := by
    obtain ⟨x, hx, x', hx', rfl⟩ := domain_prod.subset hp
    obtain ⟨y, hy, y', hy', rfl⟩ := domain_prod.subset hq
    simp [proportional_segreProduct_iff (P.ne_zero x hx) (P'.ne_zero x' hx'),
      P.proportional_iff x hx y hy, P'.proportional_iff x' hx' y' hy', Subgroup.mem_prod,
      prodAut_smul_append, Fin.append_inj, and_and_and_comm (a := _ ∈ P.Γ) (b := _ ∈ P'.Γ),
      -Subtype.exists]
  isLocalEmbedding.isHolomorphic := isHolomorphic_segreMap P.isHolomorphic P'.isHolomorphic
  isLocalEmbedding.ne_zero p hp :=
    segreProduct_ne_zero.2 ((mem_domain_prod.1 hp).imp (P.ne_zero _) (P'.ne_zero _))
  isLocalEmbedding.immersion {_ _ _ β s w v}
      (hβ : (D.prod D').IsHolomorphicMap β s) hw radial := by
    -- The Segre map is an immersion, so both projections of `β` are stationary.
    obtain ⟨left, right⟩ := fderiv_mem_span_of_segreProduct
      (hβ.fst.analyticOnNhd_pi P.isLocalEmbedding.isHolomorphic w hw).differentiableAt
      (hβ.snd.analyticOnNhd_pi P'.isLocalEmbedding.isHolomorphic w hw).differentiableAt
      (P.ne_zero _ (hβ.fst.mapsTo hw)) (P'.ne_zero _ (hβ.snd.mapsTo hw)) radial
    have part {m} (e : Fin m → Fin (n + n')) : fderiv ℝ β w v ∘ e = fderiv ℝ (β · ∘ e) w v :=
      ((LinearMap.funLeft ℝ ℝ e).fderiv_comp_apply (hβ.analyticOnNhd w hw) v).symm
    exact funext <| Fin.addCases
      (congrFun ((part _).trans (P.isLocalEmbedding.immersion hβ.fst hw left)))
      (congrFun ((part _).trans (P'.isLocalEmbedding.immersion hβ.snd hw right)))
  exists_isSemiproperAt_off_hypersurface := by
    -- Multiply the polynomials that serve for the column and the row through a nonzero entry.
    rintro x ⟨p, hp, above⟩
    obtain ⟨hy, hy'⟩ := mem_domain_prod.1 hp
    obtain ⟨⟨i, j⟩, ne : x (i, j) ≠ 0⟩ :=
      Function.ne_iff.1 (above.ne_zero (segreProduct_ne_zero.2 ⟨P.ne_zero _ hy, P'.ne_zero _ hy'⟩))
    obtain ⟨F, F_ne, proper⟩ := P.exists_isSemiproperAt_off_hypersurface _
      ⟨_, hy, (above.column_and_row_of_segreProduct ne).1⟩
    obtain ⟨F', F'_ne, proper'⟩ := P'.exists_isSemiproperAt_off_hypersurface _
      ⟨_, hy', (above.column_and_row_of_segreProduct ne).2⟩
    refine ⟨rename (·, j) F * rename (i, ·) F', by simp [eval_rename, *], fun v off => ?_⟩
    simp only [map_mul, eval_rename, mul_ne_zero_iff] at off
    exact isSemiproperAt_segreMap (proper _ off.1) (proper' _ off.2)

end HermitianDatum
end
end

-- Lib.Hermitian.Model.TowerProduct
section
open Matrix IntermediateField

noncomputable section

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}

theorem isFaithful_prod (hD : D.IsFaithful) (hD' : D'.IsFaithful) : (D.prod D').IsFaithful := by
  simp only [IsFaithful, Fin.forall_append, append_mem_domain_prod, Fin.comp_append,
    LieLattice.append_lie_append, Fin.append_eq_zero_iff]
  exact fun a a' trivial => ⟨hD a fun y hy ↦ (trivial y _ ⟨hy, base_mem_domain⟩).1,
    hD' a' fun y' hy' ↦ (trivial _ y' ⟨base_mem_domain, hy'⟩).2⟩

theorem map_prodAut_le_inf {Λ Γ : Subgroup D.aut} {Λ' Γ' : Subgroup D'.aut} {N : ℕ}
    (le : Λ ≤ Γ ⊓ D.congruenceSubgroup N) (le' : Λ' ≤ Γ' ⊓ D'.congruenceSubgroup N) :
    (Λ.prod Λ').map prodAut ≤ (Γ.prod Γ').map prodAut ⊓ (D.prod D').congruenceSubgroup N :=
  le_inf (Subgroup.map_mono (Subgroup.prod_mono (le.trans inf_le_left) (le'.trans inf_le_left)))
    (map_prodAut_le_congruenceSubgroup (le.trans inf_le_right) (le'.trans inf_le_right))

namespace CongruenceTower

variable (T : D.CongruenceTower) (T' : D'.CongruenceTower)

theorem exists_primitive_element_compositum : ∃ c : Fin 2 → ℕ,
    (∀ i, c i ≤ Module.finrank ℚ ℚ⟮T.ζ, T'.ζ⟯) ∧
      ℚ⟮∑ i, c i * ![T.ζ, T'.ζ] i⟯ = ℚ⟮T.ζ, T'.ζ⟯ :=
  have := finiteDimensional_adjoin_pair (K := ℚ) T.isIntegral_ζ.tower_top T'.isIntegral_ζ.tower_top
  exists_primitive_element_coeff_le_finrank (congrArg _ (range_cons_cons_empty ..))

def prodζ : ℂ := ∑ i, (T.exists_primitive_element_compositum T').choose i * ![T.ζ, T'.ζ] i

section

variable {T T'}

theorem isIntegral_prodζ : IsIntegral ℤ (T.prodζ T') := by
  rw [prodζ, Fin.sum_univ_two]
  exact ((isIntegral_natCast _).mul T.isIntegral_ζ).add ((isIntegral_natCast _).mul T'.isIntegral_ζ)

theorem map_prodζ_iff {σ : ℂ ≃+* ℂ} :
    σ (T.prodζ T') = T.prodζ T' ↔ σ T.ζ = T.ζ ∧ σ T'.ζ = T'.ζ := by
  -- Both sides say that `σ` fixes the compositum.
  have generates : ℚ⟮T.prodζ T'⟯ = ℚ⟮T.ζ, T'.ζ⟯ :=
    (T.exists_primitive_element_compositum T').choose_spec.2
  have fixes := congr(∀ a ∈ $generates, σ • a = a)
  simp only [forall_mem_adjoin_smul_eq_self_iff] at fixes
  simpa using fixes

end

open FiniteAdele in

theorem directSum_mem_congruenceSubgroup {N : ℕ} [NeZero N] {a b}
    (ha : a ∈ FiniteAdele.congruenceSubgroup (Fin n) N)
    (hb : b ∈ FiniteAdele.congruenceSubgroup (Fin n') N) :
    GeneralLinearGroup.directSum (a, b) ∈ FiniteAdele.congruenceSubgroup _ N := by
  obtain ⟨⟨a, rfl, left⟩, b, rfl, right⟩ := mem_congruenceSubgroup_iff_exists_profinite.1 ha,
    mem_congruenceSubgroup_iff_exists_profinite.1 hb
  exact mem_congruenceSubgroup_iff_exists_profinite.2 ⟨GeneralLinearGroup.directSum (a, b),
    Units.ext (map_directSum (map_zero _)), map_directSum_eq_one left right⟩

open FiniteAdele in

def prodMarking : T.K × T'.K →* (D.prod D').adelicCongruenceSubgroup (T.M.gcd T'.M) :=
  (GeneralLinearGroup.directSum.comp
    ((Subgroup.subtype _).prodMap (Subgroup.subtype _))).codRestrict _
    fun (u, u') => ⟨isEndomorphism_directSum.2 ⟨u.2.1, u'.2.1⟩, directSum_mem_congruenceSubgroup
      (FiniteAdele.congruenceSubgroup_anti (Nat.gcd_dvd_left ..) u.2.2)
      (FiniteAdele.congruenceSubgroup_anti (Nat.gcd_dvd_right ..) u'.2.2)⟩

theorem continuous_prodMarking : Continuous (T.prodMarking T') := by
  -- This holds for the matrix of the block sum, hence for its inverse too.
  have blocks : Continuous fun k ↦ (T.prodMarking T' k).1.1 :=
    show Continuous fun k : T.K × T'.K ↦ reindex _ _ (fromBlocks k.fst.1.1 0 0 k.snd.1.1) by
      fun_prop
  exact continuous_induced_rng.2 <| Units.continuous_iff.2
    ⟨blocks, by simpa only [Function.comp_def, map_inv] using! blocks.comp continuous_inv⟩

def prod : (D.prod D').CongruenceTower where
  baseModel := T.baseModel.prod T'.baseModel
  boundary := Set.image2 (· ×ˢ ·) T.boundary T'.boundary
  M := T.M.gcd T'.M
  ζ := T.prodζ T'
  Marking σ p q w :=
    ∃ u, T.Marking σ (p ∘ Fin.castAdd n') (q ∘ Fin.castAdd n') u ∧
      ∃ u', T'.Marking σ (p ∘ Fin.natAdd n) (q ∘ Fin.natAdd n) u' ∧
        T.prodMarking T' (u, u') = w
  isBoundary := isBoundary_segreMap T.isBoundary T'.isBoundary
  isFaithful := isFaithful_prod T.isFaithful T'.isFaithful
  four_dvd := Nat.dvd_gcd T.four_dvd T'.four_dvd
  le_congruenceSubgroup_M := map_prodAut_le_congruenceSubgroup
    (T.le_congruenceSubgroup_M.trans (D.congruenceSubgroup_anti (Nat.gcd_dvd_left ..)))
    (T'.le_congruenceSubgroup_M.trans (D'.congruenceSubgroup_anti (Nat.gcd_dvd_right ..)))
  isIntegral_ζ := isIntegral_prodζ
  mem_of_marking := fun ⟨_, hu, _, hu', _⟩ => by
    simpa only [mem_domain_prod, and_and_and_comm] using
      And.intro (T.mem_of_marking hu) (T'.mem_of_marking hu')
  map_ζ_of_marking := fun ⟨_, hu, _, hu', _⟩ =>
    map_prodζ_iff.2 ⟨T.map_ζ_of_marking hu, T'.map_ζ_of_marking hu'⟩
  proportional_of_marking := fun ⟨_, hu, _, hu', _⟩ => by
    simpa only [← comp_segreProduct] using!
      (T.proportional_of_marking hu).segreProduct (T'.proportional_of_marking hu')
  marking_refl := by
    rintro p hp _ ⟨⟨γ, γ'⟩, ⟨hγ, hγ'⟩, rfl⟩ w eq
    obtain ⟨y, hy, y', hy', rfl⟩ := domain_prod.subset hp
    simp only [prodAut_smul_append, Function.comp_def, Fin.append_left, Fin.append_right]
    exact ⟨_, marking_refl_act hy ⟨γ, hγ⟩, _, marking_refl_act hy' ⟨γ', hγ'⟩,
      Subtype.ext (Units.ext (eq.trans (map_directSum Int.cast_zero)).symm)⟩
  eq_one_of_marking := by
    rintro _ _ ⟨u, hu, u', hu', rfl⟩
    rw [T.eq_one_of_marking hu, T'.eq_one_of_marking hu', Prod.mk_one_one, map_one]
  marking_trans := by
    rintro _ _ _ _ _ _ _ ⟨u, hu, u', hu', rfl⟩ ⟨v, hv, v', hv', rfl⟩
    exact ⟨v * u, T.marking_trans hu hv, v' * u', T'.marking_trans hu' hv',
      map_mul _ (v, v') (u, u')⟩
  exists_model σ fixes N _ := by
    -- Take the Segre product of the conjugate models `Q` and `Q'` of the factors.
    obtain ⟨fixes, fixes'⟩ := map_prodζ_iff.1 fixes
    obtain ⟨Q, f, a, le, holomorphic, marking⟩ := T.exists_model σ fixes N
    obtain ⟨Q', f', a', le', holomorphic', marking'⟩ := T'.exists_model σ fixes' N
    refine ⟨Q.prod Q', segreMap f f', T.prodMarking T' (a, a'), map_prodAut_le_inf le le',
      isHolomorphic_segreMap holomorphic holomorphic', fun p hp => ?_⟩
    -- The pair `(y, y')` goes to `(x, x')`, with the block sum of `v` and `v'` as marking.
    obtain ⟨y, hy, y', hy', rfl⟩ := domain_prod.subset hp
    obtain ⟨x, v, hv, near, same⟩ := marking y hy
    obtain ⟨x', v', hv', near', same'⟩ := marking' y' hy'
    refine ⟨Fin.append x x', T.prodMarking T' (v, v'), ⟨v, ?_, v', ?_, rfl⟩, ?_, ?_⟩
    · simpa [Function.comp_def] using hv
    · simpa [Function.comp_def] using hv'
    · exact map_div (T.prodMarking T') (v, v') (a, a') ▸
        directSum_mem_congruenceSubgroup near near'
    · simpa only [← comp_segreProduct, ← segreMap_append] using! same.segreProduct same'

variable {T T'}

theorem marking_prod {σ : ℂ ≃+* ℂ} {y x : Fin n → ℝ} {y' x' : Fin n' → ℝ} {u u'}
    (marking : T.Marking σ y x u) (marking' : T'.Marking σ y' x' u') :
    (T.prod T').Marking σ (Fin.append y y') (Fin.append x x') (T.prodMarking T' (u, u')) :=
  ⟨u, by simpa [Function.comp_def], u', by simpa [Function.comp_def], rfl⟩

theorem IsEffectivelyProper.prod {b : ℕ} (h : T.IsEffectivelyProper b)
    (h' : T'.IsEffectivelyProper b) : (T.prod T').IsEffectivelyProper b := by
  -- A point far from the boundary of the product is far from the boundary in both factors.
  intro p hp Y hY far
  obtain ⟨left, right⟩ := far.of_segreProduct T.isBoundary.nonempty T'.isBoundary.nonempty
  obtain ⟨y, hy, y', hy', rfl⟩ := domain_prod.subset hp
  simp only [Function.comp_def, Fin.append_left, Fin.append_right] at left right
  obtain ⟨⟨γ, le⟩, γ', le'⟩ := h y hy Y hY left, h' y' hy' Y hY right
  use prodAut (γ, γ')
  simpa [prodAut_smul_append, Fin.norm_append] using And.intro le le'

end CongruenceTower

end HermitianDatum
end
end

-- Lib.Hermitian.SliceConjugation.Graph
section
open Matrix

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
  {U : Submodule ℚ (Fin n → ℚ)} {α : Matrix (Fin n') (Fin n) ℚ} {y : Fin n → ℝ}

section Ring

variable {R : Type} [CommRing R] {U : Submodule R (Fin n → R)} {α : Matrix (Fin n') (Fin n) R}

def graphMatrix (A : Matrix (Fin n') (Fin n) R) : Matrix (Fin (n + n')) (Fin n) R :=
  .of (Fin.append (1 : Matrix (Fin n) (Fin n) R) A)

def graphOn (U : Submodule R (Fin n → R)) (α : Matrix (Fin n') (Fin n) R) :
    Submodule R (Fin (n + n') → R) :=
  U.map (graphMatrix α).mulVecLin

theorem graphMatrix_mulVec (A : Matrix (Fin n') (Fin n) R) (a : Fin n → R) :
    graphMatrix A *ᵥ a = Fin.append a (A *ᵥ a) :=
  (Fin.comp_append (· ⬝ᵥ a) _ A).trans (congrArg (fun v ↦ Fin.append v (A *ᵥ a)) (one_mulVec a))

theorem append_mem_graphOn {a : Fin n → R} {b : Fin n' → R} :
    Fin.append a b ∈ graphOn U α ↔ a ∈ U ∧ b = α *ᵥ a := by
  simp [graphOn, graphMatrix_mulVec, Fin.append_inj, eq_comm]

theorem forall_mem_graphOn {Q : (Fin (n + n') → R) → Prop} :
    (∀ p ∈ graphOn U α, Q p) ↔ ∀ a ∈ U, Q (Fin.append a (α *ᵥ a)) := by
  simp [graphOn, graphMatrix_mulVec]

open Pointwise in

theorem directSum_smul_graphOn_eq_iff {g : GL (Fin n) R} {g' : GL (Fin n') R} {β} :
    GeneralLinearGroup.directSum (g, g') • graphOn ⊤ α = graphOn ⊤ β ↔ g'.1 * α = β * g.1 := by
  -- The image consists of the pairs `(g a, g' α a)`, and the graph of `β` of the pairs
  -- `(g a, β g a)`.
  have mem_iff (a b) :
      Fin.append (g.1 *ᵥ a) b ∈ GeneralLinearGroup.directSum (g, g') • graphOn ⊤ α ↔
        b = (g'.1 * α) *ᵥ a := Submodule.mem_map.trans <| by
    simp [graphOn, graphMatrix_mulVec, directSum_mulVec_append, Fin.append_inj, eq_comm,
      (mulVec_injective_of_isUnit g.isUnit).eq_iff]
  rw [Submodule.ext_iff, Fin.forall_append, (mulVec_surjective_iff_isUnit.2 g.isUnit).forall]
  simp [mem_iff, append_mem_graphOn, ext_iff_mulVec]

theorem normalizer_graphOn (hom : ∀ a ∈ U.normalizer, ∀ b ∈ U, α *ᵥ ⁅a, b⁆ = ⁅α *ᵥ a, α *ᵥ b⁆)
    (free : (U.map α.mulVecLin).centralizer = ⊥) :
    (graphOn U α).normalizer = graphOn U.normalizer α := by
  refine Submodule.ext (Fin.forall_append.2 fun z z' ↦ ?_)
  have normalizes : Fin.append z z' ∈ (graphOn U α).normalizer ↔
      ∀ b ∈ U, ⁅z, b⁆ ∈ U ∧ ⁅z', α *ᵥ b⁆ = α *ᵥ ⁅z, b⁆ := forall_mem_graphOn.trans <| by
    simp only [LieLattice.append_lie_append, append_mem_graphOn]
  rw [normalizes, append_mem_graphOn]
  refine ⟨fun moves ↦ ?_, fun ⟨mem, eq⟩ b hb ↦ ⟨mem b hb, by rw [eq, hom z mem b hb]⟩⟩
  -- If `(z, z')` normalises the graph, then `z` normalises `U`, and `z' - α z` centralises `α U`.
  have mem : z ∈ U.normalizer := fun b hb ↦ (moves b hb).1
  have central : z' - α *ᵥ z ∈ (U.map α.mulVecLin).centralizer :=
    Set.forall_mem_image.2 fun b hb ↦ by simp [(moves b hb).2, hom z mem b hb]
  exact ⟨mem, sub_eq_zero.1 (free.le central)⟩

end Ring

theorem map_graphMatrix {K : Type} [CommRing K] (f : ℚ →+* K) :
    (graphMatrix α).map f = graphMatrix (α.map f) := by
  rw [graphMatrix, graphMatrix, ← Matrix.map_one f f.map_zero f.map_one]
  exact Fin.comp_append (f ∘ ·) (1 : Matrix (Fin n) (Fin n) ℚ) α

theorem piBaseChange_graphOn {K : Type} [CommRing K] [Algebra ℚ K] :
    (graphOn U α).piBaseChange K = graphOn (U.piBaseChange K) (α.map (algebraMap ℚ K)) := by
  rw [graphOn, Submodule.piBaseChange_map, map_graphMatrix, graphOn]

theorem append_mem_realSpan_graphOn {a : Fin n → ℝ} {b : Fin n' → ℝ} :
    Fin.append a b ∈ (graphOn U α).realSpan ↔ a ∈ U.realSpan ∧ b = α.map (↑) *ᵥ a :=
  (Submodule.ext_iff.1 piBaseChange_graphOn _).trans append_mem_graphOn

theorem exists_eq_graphOn {K : Type} [CommRing K] [Algebra ℚ K] [Nontrivial K]
    {E : Submodule ℚ (Fin (n + n') → ℚ)} {η : Matrix (Fin n') (Fin n) K}
    (graph : E.piBaseChange K = graphOn ⊤ η) :
    ∃ α, E = graphOn ⊤ α ∧ η = α.map (algebraMap ℚ K) := by
  -- Take a `ℚ`-linear map `φ : K → ℚ` that fixes `1`. It maps `E_K` to `E`, so `(a, η a)` to a
  -- rational point of the graph above `a`. Thus `η` takes rational vectors to rational vectors.
  let j := algebraMap ℚ K
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' K)
  have rational (a) : j ∘ φ ∘ (η *ᵥ j ∘ a) = η *ᵥ j ∘ a := by
    have mem : φ ∘ Fin.append (j ∘ a) (η *ᵥ j ∘ a) ∈ E :=
      Submodule.comp_mem_of_mem_piBaseChange (graph.ge (append_mem_graphOn.2 ⟨trivial, rfl⟩)) φ
    have fixes : φ ∘ j ∘ a = a :=
      funext (by simp [j, Algebra.algebraMap_eq_smul_one, one, -eq_ratCast])
    simpa [Fin.comp_append, append_mem_graphOn, fixes] using
      graph.le (Submodule.algebraMap_comp_mem_piBaseChange_iff.2 mem)
  obtain ⟨α, rfl⟩ := exists_map_eq_of_mulVec_comp j fun a ↦ ⟨_, rational a⟩
  -- The two rational subspaces have the same span.
  have same : E.piBaseChange K = (graphOn ⊤ α).piBaseChange K := by
    simp [graph, piBaseChange_graphOn, j]
  refine ⟨α, ?_, rfl⟩
  simpa only [le_antisymm_iff, Submodule.piBaseChange_le_piBaseChange_iff] using same

theorem IsMorphism.isMorphism_graphMatrix (hα : D.IsMorphism D' (α.map (↑))) :
    D.IsMorphism (D.prod D') ((graphMatrix α).map (↑)) where
  isHom := by
    refine .map (LieLattice.isHom_iff_mulVec.2 fun a b ↦ ?_) (Rat.castHom ℝ)
    simp only [graphMatrix_mulVec, hα.isHom_rat.mulVec_lie, LieLattice.append_lie_append]
  mapsTo y hy := by
    rw [← Rat.coe_castHom, map_graphMatrix, graphMatrix_mulVec]
    exact append_mem_domain_prod.2 ⟨hy, hα.mapsTo hy⟩

theorem IsMorphism.isNormalisedSubalgebra_graphOn (hα : D.IsMorphism D' (α.map (↑)))
    (hy : y ∈ D.domain) :
    (D.prod D').IsNormalisedSubalgebra (graphOn ⊤ α) (Fin.append y (α.map (↑) *ᵥ y)) := by
  simpa only [← Rat.coe_castHom, map_graphMatrix, graphMatrix_mulVec] using!
    hα.isMorphism_graphMatrix.isNormalisedSubalgebra_map (isNormalisedSubalgebra_top hy)

open Submodule

variable {V : Submodule ℚ (Fin n → ℚ)} {K : Type} [CommRing K] {a b : Fin n → K}

def pairAlgebra (U V : Submodule K (Fin n → K)) : Submodule K (Fin (n + n) → K) :=
  graphOn U 0 ⊔ graphOn V 1

theorem append_mem_pairAlgebra {U V} : Fin.append a b ∈ pairAlgebra U V ↔ a - b ∈ U ∧ b ∈ V := by
  -- The sum of `(u, 0)` and `(v, v)` is `(a, b)` if and only if `v = b` and `u = a - b`.
  have add (u v : Fin n → K) : Fin.append u 0 + Fin.append v v = Fin.append (u + v) v := by
    simp [funext_iff, Fin.forall_fin_add, -Fin.natAdd_eq_addNat]
  simp [pairAlgebra, mem_sup, graphOn, graphMatrix_mulVec, add, Fin.append_inj,
    ← eq_sub_iff_add_eq (G := Fin n → K), and_comm]

theorem append_mem_piBaseChange_pairAlgebra [Algebra ℚ K] :
    Fin.append a b ∈ (pairAlgebra U V).piBaseChange K ↔
      a - b ∈ U.piBaseChange K ∧ b ∈ V.piBaseChange K := by
  simp [← append_mem_pairAlgebra, pairAlgebra, piBaseChange_sup, piBaseChange_graphOn]

theorem isSubalgebra_pairAlgebra (hU : U.IsSubalgebra) (hV : V.IsSubalgebra)
    (le : V ≤ U.normalizer) : (pairAlgebra U V).IsSubalgebra := by
  simp only [Submodule.IsSubalgebra, Fin.forall_append, LieLattice.append_lie_append,
    append_mem_pairAlgebra]
  rintro a b ⟨hab, hb⟩ a' b' ⟨hab', hb'⟩
  -- Both `a` and `b'` normalise `U`, and `[a, a'] - [b, b'] = [a, a' - b'] + [a - b, b']`.
  have ha : a ∈ U.normalizer := by simpa using add_mem (hU.le_normalizer hab) (le hb)
  refine ⟨?_, hV b hb b' hb'⟩
  simpa [sub_lie] using add_mem (ha _ hab') (mem_transporter.1 (le hb') _ hab)

theorem IsNormalisedSubalgebra.pairAlgebra (hU : D.IsNormalisedSubalgebra U y) {x}
    (hx : x ∈ D.slice U y) (hV : V.IsSubalgebra) (le : V ≤ U.normalizer) (mem : x ∈ V.realSpan) :
    (D.prod D).IsNormalisedSubalgebra (pairAlgebra U V) (Fin.append y x) :=
  isNormalisedSubalgebra_of_mem_realSpan (append_mem_domain_prod.2 ⟨hU.mem, hx.1⟩)
    (isSubalgebra_pairAlgebra hU.isSubalgebra hV le)
    (append_mem_piBaseChange_pairAlgebra.2 ⟨sub_mem_comm_iff.1 hx.2, mem⟩)

end HermitianDatum
end

-- New.Shimura.GaloisOrbit.Isolated
section
open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U V R F : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℝ}
  {σ : GrowthScale} {s B : ℕ}

theorem spanSizeLE_pairAlgebra (hU : U.SpanSizeLE B) (hV : V.SpanSizeLE B) :
    (pairAlgebra U V).SpanSizeLE B := by
  -- It is spanned by the pairs `(u, 0)` and `(v, v)`.
  refine .sup (hU.map_of_forall _ fun a ha ↦ ⟨Fin.append a 0, ?_⟩)
    (hV.map_of_forall _ fun a ha ↦ ⟨Fin.append a a, ?_⟩)
  all_goals
    simp [graphMatrix_mulVec, Fin.comp_append, Fin.forall_fin_add, ha, -Fin.natAdd_eq_addNat]

variable (D R F) in

structure IsIsolatedBySubalgebra (x : Fin n → ℝ) : Prop extends D.IsNormalisedSubalgebra R x where
  
  le_stabilizer : R.normalizer ⊓ F ≤ D.stabilizer x

theorem IsIsolatedBySubalgebra.eq_of_sub_mem (hx : D.IsIsolatedBySubalgebra R F x)
    (hy : D.IsNormalisedSubalgebra R y) (mem : y - x ∈ F.realSpan) : y = x := by
  -- Both points normalise `R`, so `y` lies on the slice of `N(R) ∩ F`, which is a point.
  have normal : y - x ∈ R.normalizer.realSpan :=
    sub_mem hy.mem_realSpan_normalizer hx.mem_realSpan_normalizer
  exact eq_of_mem_slice_of_le_stabilizer hx.mem hx.le_stabilizer
    ⟨hy.mem, Submodule.piBaseChange_inf.ge ⟨normal, mem⟩⟩

variable (D F y) in

theorem encard_isIsolatedBySubalgebra_le (dim_le : n ≤ σ.dim s) :
    {x ∈ D.siegelSet 1 (σ s) | x - y ∈ F.realSpan ∧
      ∃ R, D.IsIsolatedBySubalgebra R F x ∧ D.den R ≤ σ s}.encard ≤ σ (s + 34) := by
  -- The subalgebra `R x` is spanned by small vectors, and it determines `x`.
  choose! R isolated den using
    fun x (hx : ∃ R, D.IsIsolatedBySubalgebra R F x ∧ D.den R ≤ σ s) => hx
  have few : {U : Submodule ℚ (Fin n → ℚ) | U.SpanSizeLE (σ (s + 30))}.encard ≤ σ (s + 34) :=
    Submodule.encard_spanSizeLE_le (by rw [Fintype.card_fin]; exact σ.le_dim_of_level_le dim_le (by omega))
  refine (Set.encard_le_encard_of_injOn (f := R) ?spanned ?injective).trans few
  case spanned =>
    exact fun x ⟨reduced, _, hx⟩ =>
      (isolated x hx).spanSizeLE_of_mem_siegelSet_one dim_le reduced (den x hx)
  case injective =>
    rintro x' ⟨-, mem', hx'⟩ x ⟨-, mem, hx⟩ (eq : R x' = R x)
    have difference : x' - x ∈ F.realSpan := by simpa using sub_mem mem' mem
    exact (isolated x hx).eq_of_sub_mem (eq ▸ (isolated x' hx').toIsNormalisedSubalgebra) difference

theorem IsSmallWithSpecialBasePoint.isIsolatedBySubalgebra_top {hx : x ∈ D.domain}
    (pointed : (D.recenter x hx).IsSmallWithSpecialBasePoint (σ s))
    (size : D.toLieLattice.SizeLE (σ.dim s)) :
    ∃ R, D.IsIsolatedBySubalgebra R ⊤ x ∧ D.den R ≤ σ (s + 10) := by
  obtain ⟨U, small, commutative : U ≤ U.centralizer, mem : x ∈ U.realSpan⟩ := pointed.exists_torus
  have stable : D.IsNormalisedSubalgebra U x := isNormalisedSubalgebra_of_mem_realSpan hx
    (commutative.trans Submodule.centralizer_le_normalizer) mem
  -- The normaliser of the torus is its centraliser, which commutes with `x`.
  have central : U.normalizer = U.centralizer :=
    stable.normalizer_eq_sup_centralizer.trans (sup_of_le_right commutative)
  refine ⟨U, ⟨stable, ?_⟩, D.den_le_of_spanSizeLE size small⟩
  exact inf_le_of_left_le (central.trans_le (centralizer_le_stabilizer mem))

variable (n) in

def sndFactor (n' : ℕ) : Submodule ℚ (Fin (n + n') → ℚ) :=
  ((1 : Matrix _ _ ℚ).submatrix (Fin.castAdd n' (n := n)) id).mulVecLin.ker

theorem mem_piBaseChange_sndFactor {n' : ℕ} {K : Type} [CommRing K] [Algebra ℚ K]
    {p : Fin (n + n') → K} :
    p ∈ (sndFactor n n').piBaseChange K ↔ p ∘ Fin.castAdd n' = 0 := by
  simp [sndFactor, Submodule.piBaseChange_ker, ← submatrix_map, one_submatrix_mulVec]

section Graph

variable {n' : ℕ} {D' : HermitianDatum n'} {x : Fin n' → ℝ} {R : Submodule ℚ (Fin (n + n') → ℚ)}

variable (D D' R) in

abbrev IsIsolatedInFiber (y : Fin n → ℝ) (x : Fin n' → ℝ) : Prop :=
  (D.prod D').IsIsolatedBySubalgebra R (sndFactor n n') (Fin.append y x)

theorem encard_isIsolatedInFiber_le (dim_le : n + n' ≤ σ.dim s)
    (reduced : y ∈ D.siegelSet 1 (σ s)) :
    {x ∈ D'.siegelSet 1 (σ s) |
      ∃ R, D.IsIsolatedInFiber D' R y x ∧ (D.prod D').den R ≤ σ s}.encard ≤ σ (s + 34) := by
  -- The map `x ↦ (y, x)` is injective, with values in the set `Z` of isolated points of `X × X'`.
  let F := sndFactor n n'
  let Z := {z ∈ (D.prod D').siegelSet 1 (σ s) | z - Fin.append y 0 ∈ F.realSpan ∧
    ∃ R, (D.prod D').IsIsolatedBySubalgebra R F z ∧ (D.prod D').den R ≤ σ s}
  have few : Z.encard ≤ σ (s + 34) := encard_isIsolatedBySubalgebra_le _ F _ dim_le
  refine (Set.encard_le_encard_of_injOn (f := Fin.append y) ?_ ?_).trans few
  · exact fun x ⟨reduced', isolated⟩ => ⟨append_mem_siegelSet_one reduced reduced',
      mem_piBaseChange_sndFactor.2 (funext (by simp)), isolated⟩
  · simp [Set.InjOn, Fin.append_inj]

theorem IsNormalisedSubalgebra.isIsolatedInFiber
    (hR : (D.prod D').IsNormalisedSubalgebra R (Fin.append y x))
    (alone : ∀ m, Fin.append 0 m ∈ R.normalizer → m ∈ D'.stabilizer x) :
    D.IsIsolatedInFiber D' R y x := by
  -- Let `(a, m)` normalise `R` and lie in the second factor, so `a = 0`.
  refine ⟨hR, Fin.forall_append.2 fun a m ⟨normal, in_factor⟩ => ?_⟩
  obtain rfl : a = 0 := by
    simpa [sndFactor, one_submatrix_mulVec, Function.comp_def] using in_factor
  -- Then `[(y, x), (0, m)] = (0, [x, m])` vanishes.
  letI := D'.toLieLattice
  have commutes : ⁅x, (Rat.cast : ℚ → ℝ) ∘ m⁆ = 0 := mem_stabilizer_iff.1 (alone m normal)
  simp [mem_stabilizer_iff, Fin.comp_append, LieLattice.append_lie_append,
    Fin.append_eq_zero_iff, commutes]

end Graph

theorem IsTorusAt.isIsolatedInFiber {C} (torus : D.IsTorusAt C x)
    (hU : D.IsNormalisedSubalgebra U y) (hx : x ∈ D.slice U y) (maximal : D.IsCartanIn U C) :
    D.IsIsolatedInFiber D (pairAlgebra U (U.normalizer ⊓ C.centralizer)) y x := by
  let V := U.normalizer ⊓ C.centralizer
  -- The point `x` normalises `U` and commutes with `C`.
  have mem : x ∈ V.realSpan := Submodule.piBaseChange_inf.ge
    ⟨(hU.of_mem_slice hx).mem_realSpan_normalizer, le_stabilizer_iff.1 torus.le_stabilizer⟩
  have stable : (D.prod D).IsNormalisedSubalgebra (pairAlgebra U V) (Fin.append y x) :=
    hU.pairAlgebra hx (Submodule.isSubalgebra_normalizer.inf Submodule.isSubalgebra_centralizer)
      inf_le_left mem
  -- Let `(0, m)` normalise the pairs. For `v ∈ V` its bracket `(0, [m, v])` with `(v, v)` is a
  -- pair, so `[m, v]` lies in `U` and centralises `C`, so lies in `C`.
  refine stable.isIsolatedInFiber fun m hm ↦ ?_
  have into : m ∈ V.transporter C := fun v hv ↦ by
    obtain ⟨in_U, -, commutes⟩ : ⁅m, v⁆ ∈ U ∧ ⁅m, v⁆ ∈ V := by
      simpa [LieLattice.append_lie_append, append_mem_pairAlgebra, -lie_skew] using
        hm (Fin.append v v) (append_mem_pairAlgebra.2 ⟨by simp, hv⟩)
    exact maximal.inf_centralizer.le ⟨in_U, commutes⟩
  -- Thus `m` is the sum of an element of `C` and one that commutes with `x`.
  exact sup_le torus.le_stabilizer le_rfl
    (torus.isNormalisedSubalgebra.transporter_le_sup_stabilizer mem into)

theorem den_pairAlgebra_le {C : Submodule ℚ (Fin n → ℚ)}
    (size : D.toLieLattice.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s))
    (C_small : C.SpanSizeLE (σ s)) :
    (D.prod D).den (pairAlgebra U (U.normalizer ⊓ C.centralizer)) ≤ σ (s + 40) := by
  have dim_le := size.dim_le
  have spanned : (U.normalizer ⊓ C.centralizer).SpanSizeLE (σ (s + 16)) :=
    (D.spanSizeLE_normalizer size small).inf
      (D.spanSizeLE_centralizer size C_small) (by rw [Fintype.card_fin]; exact σ.le_dim_of_level_le dim_le (by omega))
  exact (D.prod D).den_le_of_spanSizeLE
    ((size.prod size).mono ((σ.two_mul_dim_le s).trans (σ.dim_mono (by omega))))
    (spanSizeLE_pairAlgebra (small.mono (σ.mono (by omega))) (spanned.mono (σ.mono (by omega))))

end HermitianDatum
end
