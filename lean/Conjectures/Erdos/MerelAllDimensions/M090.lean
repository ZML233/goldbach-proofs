import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M089

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Chevalley.Group.Component
section
open Matrix IsLocalRing
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R S k : Type} [CommRing R] [CommRing S] [Field k]
  {ν μ : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)} {g : GL (Fin n) R}
  {w : (Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)}
theorem MapsFiltration.eq_of_isUnit_principalMinor [Nontrivial R] (hg : H.MapsFiltration ν μ g) {v}
    (hv : v ∈ H.parabolic R (-ν)) (unit : ∀ S, IsUnit ((v * g).1.principalMinor S)) : ν = μ := by
  suffices le : ∀ i, H.degree ν i ≤ H.degree μ i from
    H.degree_injective (funext fun i ↦ (le i).antisymm (by
      have h := le (H.oppositeRoot i)
      simpa only [degree_oppositeRoot, neg_le_neg_iff] using h))
  refine fun i ↦ le_of_not_gt fun lt ↦ ?_
  let S : Finset (Fin n) := {j | H.degree ν i ≤ H.degree ν j}
  have singular : g.1.principalMinor S = 0 :=
    det_eq_zero_of_row_eq_zero ⟨i, by simp [S]⟩ fun j ↦ hg i j (by grind)
  have product : (v * g).1.principalMinor S = v.1.principalMinor S * g.1.principalMinor S :=
    principalMinor_mul fun a _ _ _ c _ ↦ mul_eq_zero_of_left (hv.2 a c (by grind [degree_neg])) _
  exact (unit S).ne_zero (by rw [product, singular, mul_zero])
theorem MapsFiltration.eq_of_sameSide [Nontrivial R] (hg : H.MapsFiltration ν μ g)
    (hR : H.IsLargeCharacteristic R) (mem : g ∈ H.identityComponent R) (side : H.SameSide ν μ) :
    ν = μ := by
  obtain ⟨ρ, hρ, hν : H.SameSide ρ (-ν), hμ : H.SameSide ρ (-μ)⟩ := side.neg.exists_isRegular
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal R
  let K := AlgebraicClosure 𝔪.ResidueField
  let f := algebraMap R K
  obtain ⟨e, elementary, t, ht, eq : e * t = g.map f⟩ := exists_mul_eq_of_mem_sup (mem.2 K f)
  have he : H.MapsFiltration ν μ e :=
    eq_mul_inv_of_mul_eq eq ▸ (hg.map f).mul (torus_le_parabolic (inv_mem ht)).2
  have : Infinite (ResidueField K) := .of_injective _ (residue K).injective
  obtain ⟨x, hx, units : ∀ S, IsUnit (x.1.principalMinor S) ∧
      IsUnit ((x * e).1.principalMinor S)⟩ :=
    exists_isUnit_principalMinor (Λ := ⊤) (by simpa using elementary)
  obtain ⟨v, hv, c, η, rfl, maps : H.MapsFiltration μ η c⟩ :=
    (hR.map f).exists_mapsFiltration (π := .id K) Function.surjective_id hρ μ hx
  calc ν = η := (maps.mul he).eq_of_isUnit_principalMinor (unipotentRadical_le_parabolic hν hv)
        fun S ↦ mul_assoc v c e ▸ (units S).2
    _ = μ := .symm <| maps.eq_of_isUnit_principalMinor (unipotentRadical_le_parabolic hμ hv)
        fun S ↦ (units S).1
theorem MapsFiltration.exists_mem_weylGroup [Nontrivial R] (hg : H.MapsFiltration ν μ g)
    (hR : H.IsLargeCharacteristic R) (mem : g ∈ H.identityComponent R) :
    ∃ w : H.weylGroup, w ν = μ := by
  obtain ⟨w, -, side : H.SameSide μ (w ν)⟩ := H.exists_mem_reflectionGroup_sameSide ν μ
  obtain ⟨r, hr, induces⟩ := hR.exists_induces_weylGroup w⁻¹
  have back : H.MapsFiltration (w ν) ν r := by simpa using induces.mapsFiltration (w ν)
  exact ⟨w, (hg.mul back).eq_of_sameSide hR
    (mul_mem mem (H.elementaryGroup_le_identityComponent hr)) side.symm⟩
theorem Induces.mem_weylGroup [Nontrivial R] (hg : H.Induces g w) (hR : H.IsLargeCharacteristic R)
    (mem : g ∈ H.identityComponent R) : w ∈ H.weylGroup := by
  by_contra notMem
  have differ (z : H.weylGroup) : ∃ a η, (z η - w η) a ≠ 0 := by
    by_contra! same
    obtain rfl : z = w := LinearEquiv.ext fun η ↦ sub_eq_zero.1 (funext (same · η))
    exact notMem z.2
  choose a differ using differ
  obtain ⟨ν, generic : ∀ z : H.weylGroup, (z ν - w ν) (a z) ≠ 0⟩ :=
    Module.Dual.exists_forall_apply_ne_zero
      (fun z ↦ .proj (a z) ∘ₗ (z.1.toLinearMap - w.toLinearMap)) differ
  obtain ⟨z, same : z ν = w ν⟩ := (hg.mapsFiltration ν).exists_mem_weylGroup hR mem
  simpa [same] using generic z
theorem IsLargeCharacteristic.exists_mul_eq_of_mem_levi [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (mem : g ∈ H.identityComponent R)
    (levi : g ∈ H.levi R ν) :
    ∃ e ∈ H.elementaryGroup (H.weightSpace R (AddSubgroup.perp ν)), ∃ t ∈ H.torus R, e * t = g := by
  obtain ⟨e, he, w, induces : H.Induces (e * g) w⟩ := hR.exists_mul_normalizes_torus levi
  have weyl : w ∈ H.weylGroup :=
    induces.mem_weylGroup hR (mul_mem (H.elementaryGroup_le_identityComponent he) mem)
  have fixes : w ν = ν :=
    induces.mem_gradedAut_iff_apply_eq.1 (mul_mem (elementaryGroup_le_gradedAut he) levi)
  obtain ⟨r, hr, lift : H.Induces r w⟩ := hR.exists_induces_of_mem_reflectionGroup
    (mem_reflectionGroup_of_apply_eq (w := ⟨w, weyl⟩) fixes)
  exact ⟨e⁻¹ * r, mul_mem (inv_mem he) hr, _, lift.inv_mul_mem_torus induces, by simp [mul_assoc]⟩
theorem Induces.mem_gradedAut_of_induces [Nontrivial S] (hg : H.Induces g w) {s : GL (Fin n) S}
    (hs : H.Induces s w) (graded : s ∈ H.gradedAut S Λ) : g ∈ H.gradedAut R Λ := by
  refine ⟨hg.mem, fun i j ↦ not_imp_comm.1 fun ne ↦ ?_⟩
  obtain ⟨σ, perm⟩ := hs.exists_perm graded
  have same : H.wt j = H.wt (σ i) := dotProduct_eq _ _ fun τ ↦
    (hg.degree_eq_of_apply_ne_zero ne τ).symm.trans ((perm i).2 τ)
  exact same ▸ (perm i).1
theorem unipotentRadical_le_inf :
    H.unipotentRadical R ν Λ ≤ H.identityComponent R ⊓ H.gradedAut R Λ :=
  le_inf H.elementaryGroup_le_identityComponent unipotentRadical_le_gradedAut
theorem torus_le_inf : H.torus R ≤ H.identityComponent R ⊓ H.gradedAut R Λ :=
  le_inf torus_le_identityComponent (gradedAut_mono bot_le)
theorem SameSide.eq_of_apply_eq {w : H.weylGroup} (side : H.SameSide ν μ) (eq : w ν = μ) :
    ν = μ := by
  subst eq
  obtain ⟨s, hs, induces⟩ :=
    H.isLargeCharacteristic_of_charZero.exists_induces_weylGroup (R := ℚ) w
  exact (induces.mapsFiltration ν).eq_of_sameSide H.isLargeCharacteristic_of_charZero
    (H.elementaryGroup_le_identityComponent hs) side
theorem IsLargeCharacteristic.mem_elementaryGroup_sup_gradedAut [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (π : R →+* k) (hg : g ∈ H.autGroup R)
    (mem : g.map π ∈ H.elementaryGroup ⊤ ⊔ H.gradedAut k Λ) :
    g ∈ H.elementaryGroup ⊤ ⊔ H.gradedAut R Λ := by
  obtain ⟨e₀, he₀, t, ht, eq : e₀ * t = g.map π⟩ := exists_mul_eq_of_mem_sup mem
  obtain ⟨a, ha, w, induces : H.Induces (a * g) w⟩ :=
    hR.exists_mul_normalizes_torus (mem_gradedAut_top hg)
  obtain ⟨e, he, z, induces' : H.Induces (e * t) z⟩ := (hR.map π).exists_mul_normalizes_torus ht
  have inner : e * t * ((a * g).map π)⁻¹ ∈ H.elementaryGroup ⊤ := by
    simpa [← eq, mul_assoc] using mul_mem (H.elementaryGroup_mono le_top he)
      (inv_mem (mul_mem (H.map_mem_elementaryGroup π (by simp) ha) he₀))
  obtain ⟨r, hr, lift : H.Induces r (z * w⁻¹)⟩ := hR.exists_induces_weylGroup
    ⟨_, (induces'.mul (induces.map π).inv).mem_weylGroup (hR.map π)
      (H.elementaryGroup_le_identityComponent inner)⟩
  have graded : r * (a * g) ∈ H.gradedAut R Λ := (lift.mul induces).mem_gradedAut_of_induces
    (by simpa) (mul_mem (elementaryGroup_le_gradedAut he) ht)
  have elementary : r * a ∈ H.elementaryGroup ⊤ := mul_mem hr (H.elementaryGroup_mono le_top ha)
  simpa [mul_assoc] using Subgroup.mul_mem_sup (inv_mem elementary) graded
theorem IsLargeCharacteristic.map_mem_classStabilizer_iff [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) [Nontrivial S] (f : R →+* S) (hg : g ∈ H.autGroup R) :
    GeneralLinearGroup.map f g ∈ H.classStabilizer S Λ ↔ g ∈ H.classStabilizer R Λ := by
  refine ⟨fun mem ↦ ?_, map_mem_classStabilizer f⟩
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal S
  let π := algebraMap S 𝔪.ResidueField
  exact sup_le (H.elementaryGroup_le_identityComponent.trans identityComponent_le_classStabilizer)
    gradedAut_le_classStabilizer
    (hR.mem_elementaryGroup_sup_gradedAut (π.comp f) hg (mem.2 _ π))
theorem IsLargeCharacteristic.mem_classStabilizer_of_map (hR : H.IsLargeCharacteristic R)
    {j : R →+* S} (injective : Function.Injective j) (mem : g.map j ∈ H.classStabilizer S Λ) :
    g ∈ H.classStabilizer R Λ := by
  have hg : g ∈ H.autGroup R := .of_map mem.1 injective
  refine ⟨hg, fun k _ f ↦ ?_⟩
  have := RingHom.ker_isPrime f
  let M := (RingHom.ker f).primeCompl
  let e := algebraMap R (Localization M)
  let J : Localization M →+* Localization (M.map j) := IsLocalization.map _ j M.le_comap_map
  have embeds : Function.Injective J := IsLocalization.map_injective_of_injective M _ _ injective
  have := embeds.nontrivial
  have value : (g.map e).map J = (g.map j).map (algebraMap ..) :=
    (have eqStep1 := IsLocalization.map_comp M.le_comap_map; congr(g.map ($eqStep1)))
  have keeps : g.map e ∈ H.classStabilizer _ Λ := by
    rw [← (hR.map e).map_mem_classStabilizer_iff J (hg.map e), value]
    exact map_mem_classStabilizer _ mem
  obtain ⟨s, factors⟩ : ∃ s : _ →+* k, s.comp e = f :=
    ⟨_, IsLocalization.lift_comp fun a : M ↦ IsUnit.mk0 (f a) a.2⟩
  rw [← factors]
  exact keeps.2 k s
theorem IsLargeCharacteristic.mem_map_classStabilizer_iff (hR : H.IsLargeCharacteristic R)
    {j : R →+* S} (injective : Function.Injective j) {u} (hu : u ∈ H.classStabilizer S Λ) :
    u ∈ (H.classStabilizer R Λ).map (GeneralLinearGroup.map j) ↔ ∀ a b, u.1 a b ∈ j.range := by
  refine ⟨fun ⟨g, _, eq⟩ a b ↦ ⟨g.1 a b, congr(($eq).1 a b)⟩, fun mem ↦ ?_⟩
  obtain ⟨g, -, rfl⟩ := hR.exists_mem_autGroup_map_eq injective hu.1 mem
  exact ⟨g, hR.mem_classStabilizer_of_map injective hu, rfl⟩
theorem IsLargeCharacteristic.map_mem_identityComponent_iff_of_injective
    (hR : H.IsLargeCharacteristic R) {f : R →+* S} (injective : Function.Injective f) :
    GeneralLinearGroup.map f g ∈ H.identityComponent S ↔ g ∈ H.identityComponent R :=
  ⟨hR.mem_classStabilizer_of_map injective, map_mem_identityComponent f⟩
theorem IsLargeCharacteristic.mul_mul_map_inv_mem_identityComponent
    (hk : H.IsLargeCharacteristic k) (φ : k →+* k) {g b : GL (Fin n) k} (hg : g ∈ H.autGroup k)
    (hb : b ∈ H.identityComponent k) : g * b * (g.map φ)⁻¹ ∈ H.identityComponent k := by
  obtain ⟨e₀, he₀, t, ht, rfl : e₀ * t = b⟩ := exists_mul_eq_of_mem_sup (hb.2 k (.id k))
  obtain ⟨e, he, w, hs : H.Induces (e * g) w⟩ :=
    hk.exists_mul_normalizes_torus (mem_gradedAut_top hg)
  replace he := H.elementaryGroup_le_identityComponent he
  have elementary : g * e₀ * g⁻¹ ∈ H.elementaryGroup ⊤ :=
    H.conj_mem_elementaryGroup hg (by simp) he₀
  have torus : e * g * t * ((e * g).map φ)⁻¹ ∈ H.torus k :=
    induces_one_iff.1 (by simpa using (hs.mul (induces_one_iff.2 ht)).mul (hs.map φ).inv)
  simpa [mul_assoc] using
    mul_mem (mul_mem (H.elementaryGroup_le_identityComponent elementary) (inv_mem he))
      (mul_mem (torus_le_identityComponent torus) (map_mem_identityComponent φ he))
theorem IsLargeCharacteristic.exists_map_eq [IsLocalRing R] (hR : H.IsLargeCharacteristic R)
    {π : R →+* k} (surjective : Function.Surjective π) {c : GL (Fin n) k}
    (hc : c ∈ H.identityComponent k ⊓ H.gradedAut k Λ) :
    ∃ g ∈ H.identityComponent R ⊓ H.gradedAut R Λ, g.map π = c := by
  let L := (H.identityComponent R ⊓ H.gradedAut R Λ).map (GeneralLinearGroup.map π)
  have good := hR.map π
  have radical : H.unipotentRadical k 1 Λ ≤ L :=
    (hR.unipotentRadical_le_map surjective).trans (Subgroup.map_mono unipotentRadical_le_inf)
  have torus : H.torus k ≤ L := fun t ht ↦ by
    obtain ⟨a, rfl⟩ := good.mem_torus_iff.1 ht
    choose b lifts using fun i ↦
      surjective_units_map_of_local_ringHom π surjective surjective.isLocalHom (a i)
    exact ⟨H.torusPoint b, torus_le_inf torusPoint_mem, by simp only [map_torusPoint, lifts]⟩
  obtain ⟨u, hu, s, w, hs, u', hu', rfl⟩ := good.exists_bruhat isRegular_one isRegular_one hc.2
  have middle : s ∈ H.identityComponent k ⊓ H.gradedAut k Λ := by
    rwa [mul_mem_cancel_right (unipotentRadical_le_inf hu'),
      mul_mem_cancel_left (unipotentRadical_le_inf hu)] at hc
  obtain ⟨r, elementary, hr : H.Induces r w⟩ :=
    hR.exists_induces_weylGroup ⟨w, hs.mem_weylGroup good middle.1⟩
  have weyl : r.map π ∈ L := ⟨r, ⟨H.elementaryGroup_le_identityComponent elementary,
    hr.mem_gradedAut_of_induces hs middle.2⟩, rfl⟩
  have lifts : s ∈ L :=
    (mul_mem_cancel_left (inv_mem weyl)).1 (torus ((hr.map π).inv_mul_mem_torus hs))
  exact mul_mem (mul_mem (radical hu) lifts) (radical hu')
end ChevalleyLattice
end

-- Lib.Chevalley.Building.Apartment
section
open Matrix IsLocalRing Polynomial
theorem Matrix.mulVec_apply_mem {ι R S : Type*} [Fintype ι] [Ring R] [SetLike S R]
    [SubringClass S R] {A : S} {M : Matrix ι ι R} {x : ι → R} (hM : ∀ i j, M i j ∈ A)
    (hx : ∀ j, x j ∈ A) (i : ι) : (M *ᵥ x) i ∈ A :=
  sum_mem fun j _ ↦ mul_mem (hM i j) (hx j)
variable {n : ℕ} {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {g a : GL (Fin n) Ω}
variable (V) in
def ValuationSubring.preimageLattice {ι : Type} (φ : Matrix ι (Fin n) Ω) :
    Submodule V (Fin n → Ω) where
  carrier := {y | ∀ i, (φ *ᵥ y) i ∈ V}; add_mem' hx hy i := by simpa [mulVec_add] using V.add_mem _ _ (hx i) (hy i)
  zero_mem' := by simp
  smul_mem' c _ hx i := by simpa [mulVec_smul] using! V.mul_mem _ _ c.2 (hx i)
namespace LieLattice
variable {L : LieLattice n} {x y : Fin n → Ω}
variable (L V g) in
def HasSelfDualLattice : Prop :=
  ∃ c : StructureConstants n V, IsUnit c.killing ∧ g • L.table Ω = c.map V.subtype
namespace HasSelfDualLattice
variable (perfect : L.HasSelfDualLattice V g)
include perfect
theorem mul (ha : a ∈ L.autGroup Ω) : L.HasSelfDualLattice V (g * a) := by
  rwa [HasSelfDualLattice, mul_smul, smul_table_eq_iff.2 ha]
theorem exists_mul_ad_eq (hx : x ∈ V.preimageLattice g.1) :
    ∃ A : Matrix (Fin n) (Fin n) V, g.1 * L.ad Ω x = A.map V.subtype * g.1 := by
  obtain ⟨c, -, lie⟩ := perfect
  refine ⟨c.adjoint fun i ↦ ⟨_, hx i⟩, ?_⟩
  rw [c.map_adjoint]
  exact (L.table Ω).mul_adjoint x lie
theorem lie_mem (x) (hx : x ∈ V.preimageLattice g.1) (y) (hy : y ∈ V.preimageLattice g.1) :
    ⁅x, y⁆ ∈ V.preimageLattice g.1 := by
  obtain ⟨A, eq⟩ := perfect.exists_mul_ad_eq hx
  intro i
  rw [← ad_mulVec, mulVec_mulVec, eq, ← mulVec_mulVec]
  exact mulVec_apply_mem (fun i j ↦ (A i j).2) hy i
theorem mem_of_isRoot_charpoly (hy : y ∈ V.preimageLattice g.1) {a : Ω}
    (root : (L.ad Ω y).charpoly.IsRoot a) : a ∈ V := by
  obtain ⟨A, conj⟩ := perfect.exists_mul_ad_eq hy
  have eq : A.charpoly.map V.subtype = (L.ad Ω y).charpoly := by
    rw [← charpoly_map, g.eq_inv_mul_iff_mul_eq.2 conj, charpoly_mul_comm,
      Units.mul_inv_cancel_right]
  have integral : IsIntegral V a := ⟨_, A.charpoly_monic, by rwa [← eq, IsRoot, eval_map] at root⟩
  exact V.isIntegral_iff_mem.1 integral
theorem exists_sub_mem (U : Submodule Ω (Fin n → Ω)) {h}
    (integral : ∀ y ∈ V.preimageLattice g.1, y ∈ L.killingPerp U → h ⬝ᵥ L.killing Ω *ᵥ y ∈ V) :
    ∃ y ∈ V.preimageLattice g.1, y - h ∈ U := by
  obtain ⟨c, unit, lie⟩ := perfect
  obtain ⟨Q, entries, along, kills⟩ := V.exists_integral_projection_along (U.map g.1.mulVecLin)
  obtain ⟨u, hu, eq : g.1 *ᵥ u = g.1 *ᵥ h - Q *ᵥ g.1 *ᵥ h⟩ := along (g.1 *ᵥ h)
  refine ⟨h - u, fun j ↦ ?_, by simpa⟩
  rw [mulVec_sub, eq, sub_sub_cancel]
  obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 unit fun i ↦ ⟨Q j i, entries j i⟩
  obtain ⟨y, hy : g.1 *ᵥ y = V.subtype ∘ z⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit _
  have gram : L.killing Ω = g.1ᵀ * c.killing.map V.subtype * g.1 := by
    rw [← c.killing_map, ← lie, (L.table Ω).transpose_mul_killing_smul_mul, killing_table]
  have coordinate (w) : w ⬝ᵥ L.killing Ω *ᵥ y = (Q *ᵥ g.1 *ᵥ w) j := by
    rw [gram, dotProduct_transpose_mul_mul_mulVec, hy, ← V.subtype.comp_mulVec, hz]
    exact dotProduct_comm ..
  have mem : y ∈ V.preimageLattice g.1 := fun i ↦ by simp [hy]
  rw [← coordinate]
  refine integral y mem (L.mem_killingPerp.2 fun w hw ↦ ?_)
  rw [coordinate, kills (g.1 *ᵥ w) ⟨w, hw, rfl⟩, Pi.zero_apply]
theorem mul_mem_generalLinear (unit : IsUnit (L.killing V)) (ha : a ∈ L.autGroup Ω)
    (mem : ∀ j, a.1.col j ∈ V.preimageLattice g.1) : g * a ∈ V.generalLinear (Fin n) := by
  obtain ⟨c, -, lie⟩ : L.HasSelfDualLattice V (g * a) := perfect.mul ha
  have iso : (g * a) • (L.table V).map V.subtype = c.map V.subtype := by rwa [map_table]
  have entries : (g * a).1 ∈ V.subtype.range.matrix := fun i j ↦ ⟨⟨_, mem j i⟩, rfl⟩
  exact Subring.mem_generalLinear_iff_exists_map.2 <|
    (L.table V).exists_map_eq V.subtype_injective iso (by rwa [killing_table]) entries
end HasSelfDualLattice
end LieLattice
namespace ChevalleyLattice
variable {H : ChevalleyLattice n} {ρ : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)}
theorem IsLargeCharacteristic.exists_single_mem (hV : H.IsLargeCharacteristic V) {m}
    {φ : Matrix (Fin m) (Fin n) Ω} {β : Matrix (Fin n) (Fin n) Ω}
    (stable : ∀ ν, ∀ y ∈ V.preimageLattice φ, ⁅H.coweight Ω ν, y⁆ ∈ V.preimageLattice φ)
    (dual : ∀ x, (∀ y ∈ V.preimageLattice φ, x ⬝ᵥ β *ᵥ y ∈ V) → x ∈ V.preimageLattice φ)
    (orthogonal : ∀ i j, H.wt i + H.wt j ≠ 0 → β i j = 0) {i} (root : H.wt i ≠ 0)
    (ne_zero : φ.col i ≠ 0) (integral : β (H.oppositeRoot i) i ∈ V) :
    ∃ u : Ωˣ, Pi.single i u.1 ∈ V.preimageLattice φ ∧
      Pi.single (H.oppositeRoot i) u.1⁻¹ ∈ V.preimageLattice φ := by
  obtain ⟨b, ne : φ b i ≠ 0, largest : ∀ a, V.valuation (φ a i) ≤ V.valuation (φ b i)⟩ :=
    exists_ne_zero_forall_map_le V.valuation ne_zero
  refine ⟨.mk0 _ (inv_ne_zero ne), fun a ↦ ?_, dual _ fun y hy ↦ ?_⟩
  · simpa [← V.valuation_le_one_iff, mul_inv_le_iff₀, V.valuation.pos_iff, ne] using largest a
  have line : {j | H.wt j = H.wt i} = {i} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun j eq ↦ (H.eq_of_wt_eq i j eq.symm root).symm⟩
  have component : Pi.single i (y i) ∈ V.preimageLattice φ := by
    rw [← Set.indicator_singleton, ← line]
    refine indicator_mem .univ _ (fun ν _ ↦ stable ν) (fun j ne ↦ ?_) hy
    simpa using! hV.exists_isUnit_degree_sub ne
  have coordinate : φ b i * y i ∈ V := by simpa using component b
  set k := H.oppositeRoot i
  have other (j) (ne : j ≠ i) : β k j = 0 :=
    orthogonal k j fun eq ↦ ne (line.le (by simpa [k, neg_add_eq_zero, eq_comm] using eq))
  have pairing : (β *ᵥ y) k = β k i * y i :=
    Fintype.sum_eq_single i fun j ne ↦ mul_eq_zero_of_left (other j ne) _
  simpa [pairing, mul_left_comm] using mul_mem integral coordinate
theorem IsLargeCharacteristic.exists_mem_torus_col_mem (hV : H.IsLargeCharacteristic V)
    {M : Submodule V (Fin n → Ω)} (bracket : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ M)
    (pair : ∀ i, H.wt i ≠ 0 →
      ∃ u : Ωˣ, Pi.single i u.1 ∈ M ∧ Pi.single (H.oppositeRoot i) u.1⁻¹ ∈ M) :
    ∃ t ∈ H.torus Ω, ∀ i, t.1.col i ∈ M := by
  choose u simple using fun a ↦ pair (H.simpleRoot a) (by simp)
  let t := H.torusPoint u
  let f := Fintype.linearCombination V t.1.col
  have apply_f (z) : f z = t.1 *ᵥ V.subtype ∘ z := by
    simp only [mulVec_eq_sum, op_smul_eq_smul]
    rfl
  have top : M.comap f = ⊤ := by
    refine hV.eq_top_of_simple_mem (fun x hx z hz ↦ ?_) fun a ↦ ?_
    · rw [Submodule.mem_comap, apply_f] at hx hz ⊢
      rw [H.comp_lie, torusPoint_mem.1.mulVec_lie]
      exact bracket _ hx _ hz
    ·
      simpa [f, t, val_torusPoint, Pi.single_apply, -Units.coe_prod] using simple a
  exact ⟨t, torusPoint_mem, fun i ↦
    by simpa [f] using (top.ge trivial : Pi.single i 1 ∈ M.comap f)⟩
theorem IsLargeCharacteristic.hasSelfDualLattice (hV : H.IsLargeCharacteristic V)
    (hg : g ∈ H.autGroup Ω) : H.HasSelfDualLattice V g :=
  ⟨H.table V, by simpa using hV.isUnit_killing, by simpa [LieLattice.smul_table_eq_iff]⟩
variable (hV : H.IsLargeCharacteristic V) (perfect : H.HasSelfDualLattice V g)
  (graded : ∀ i j, H.wt i - H.wt j ∉ Λ → g.1 i j = 0) (regular : H.IsRegular ρ)
include hV perfect graded regular
theorem IsLargeCharacteristic.exists_coweight_add_mem_preimageLattice (ν) :
    ∃ x ∈ H.nilradical Ω ρ Λ, H.coweight Ω ν + x ∈ V.preimageLattice g.1 := by
  obtain ⟨z, hz, meets⟩ :
      ∃ z ∈ V.preimageLattice g.1, z - H.coweight Ω ν ∈ H.nilradical Ω ρ ⊤ := by
    refine perfect.exists_sub_mem _ fun y hy perp ↦ ?_
    exact (hV.map V.subtype).killing_coweight_mem regular perp (I := V.toAddSubgroup)
      fun _ ↦ perfect.mem_of_isRoot_charpoly hy
  refine ⟨_, indicator_sub_mem_nilradical meets, fun i ↦ ?_⟩
  rw [add_sub_cancel, mulVec_indicator_of_graded graded]
  by_cases mem : H.wt i ∈ Λ <;> simp [mem, hz i]
omit graded regular in
theorem IsLargeCharacteristic.exists_mem_torus_mul_mem
    (contains : H.coweight Ω 1 ∈ V.preimageLattice g.1) :
    ∃ t ∈ H.torus Ω, g * t ∈ V.generalLinear (Fin n) := by
  set M := V.preimageLattice g.1
  have coweight_mem (ν) : H.coweight Ω ν ∈ M := by
    obtain ⟨x, hx, mem : H.coweight Ω ν + x ∈ M⟩ :=
      hV.exists_coweight_add_mem_preimageLattice (Λ := ⊤) perfect (by simp) isRegular_one ν
    have component : {i | H.wt i = 0}.indicator (H.coweight Ω ν + x) = H.coweight Ω ν :=
      eq_of_apply_ω_eq (fun i (root : _ ≠ _) ↦ by simp [root]) (coweight_mem_weightSpace_zero ν)
        fun a ↦ by simpa using hx (H.ω a)
    rw [← component]
    exact indicator_mem {1} 0 (by simpa using perfect.lie_mem _ contains)
      (by simpa using fun _ ↦ hV.isUnit_degree_one) mem
  have dual (x) (integral : ∀ y ∈ M, x ⬝ᵥ H.killing Ω *ᵥ y ∈ V) : x ∈ M := by
    simpa [sub_eq_zero] using perfect.exists_sub_mem ⊥ fun y hy _ ↦ integral y hy
  have integral (i j) : H.killing Ω i j ∈ V := by
    rw [← H.map_killing V.subtype]
    exact (H.killing V i j).2
  obtain ⟨t, ht, col_mem⟩ := hV.exists_mem_torus_col_mem perfect.lie_mem fun i root ↦
    hV.exists_single_mem (fun ν ↦ perfect.lie_mem _ (coweight_mem ν)) dual
      (fun _ _ ↦ killing_eq_zero) root
      ((linearIndependent_col_iff_isUnit.2 g.isUnit).ne_zero i) (integral ..)
  exact ⟨t, ht, perfect.mul_mem_generalLinear hV.isUnit_killing ht.1 col_mem⟩
theorem IsLargeCharacteristic.iwasawa_decomposition : ∃ u ∈ H.unipotentRadical Ω ρ Λ,
    ∃ t ∈ H.torus Ω, g * u * t ∈ V.generalLinear (Fin n) := by
  let h := H.coweight Ω 1
  obtain ⟨x, hx, meets : h + x ∈ V.preimageLattice g.1⟩ :=
    hV.exists_coweight_add_mem_preimageLattice perfect graded regular 1
  obtain ⟨u, hu, moves : u.1 *ᵥ h = h + x⟩ :=
    (hV.map V.subtype).exists_mulVec_coweight_one_eq hx
  have contains : h ∈ V.preimageLattice (g * u).1 := fun i ↦ by
    simpa only [Units.val_mul, ← mulVec_mulVec, moves] using meets i
  exact ⟨u, hu, hV.exists_mem_torus_mul_mem
    (perfect.mul (unipotentRadical_le_gradedAut hu).1) contains⟩
omit regular in
theorem IsLargeCharacteristic.exists_mem_parabolic_mul_mem (ν) : ∃ q ∈ H.parabolic Ω ν,
    q ∈ H.identityComponent Ω ⊓ H.gradedAut Ω Λ ∧ g * q ∈ V.generalLinear (Fin n) := by
  obtain ⟨ρ, regular, side : H.SameSide ρ ν⟩ := H.exists_isRegular_sameSide ν
  obtain ⟨u, hu, t, ht, integral⟩ := hV.iwasawa_decomposition perfect graded regular
  exact ⟨u * t, mul_mem (unipotentRadical_le_parabolic side hu) (torus_le_parabolic ht),
    mul_mem (unipotentRadical_le_inf hu) (torus_le_inf ht), by rwa [← mul_assoc]⟩
end ChevalleyLattice
end

-- Lib.Chevalley.Building.Valued
alias Up0107_zpow_sub := zpow_sub
alias Up0107_inv_zpow := inv_zpow
section
open Matrix IsLocalRing
namespace ValuationSubring
variable {F : Type} [Field F] {O : ValuationSubring F} {ϖ : O}
theorem valuation_lt_one_of_irreducible (hϖ : Irreducible ϖ) : O.valuation ϖ < 1 :=
  (O.valuation_lt_one_iff _).1 hϖ.not_isUnit
theorem exists_valuation_eq_zpow [IsDiscreteValuationRing O] (hϖ : Irreducible ϖ) {a : F}
    (ha : a ≠ 0) : ∃ r : ℤ, O.valuation a = O.valuation ϖ ^ r := by
  obtain ⟨r, ε, rfl⟩ : ∃ (r : ℤ) (ε : Oˣ), a = (ε : O) * (ϖ : F) ^ r :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ ha
  exact ⟨r, by simp⟩
end ValuationSubring
section Prime
variable {n p : ℕ} [Fact p.Prime] {F E : Type} [CommRing F] [Algebra ℚ F] [CommRing E]
  [Algebra ℚ E]
namespace ChevalleyLattice
variable {H : ChevalleyLattice n} {ν : Fin H.rank → ℤ}
variable (H p ν) in
noncomputable abbrev cocharacterAtPrime : GL (Fin n) F :=
  H.cocharacter ν (IsUnit.natCast p).unit
@[simp] theorem map_cocharacterAtPrime (f : F →+* E) :
    (H.cocharacterAtPrime p ν).map f = H.cocharacterAtPrime p ν :=
  (map_cocharacter ..).trans (congrArg _ (Units.ext (by simp)))
end ChevalleyLattice
end Prime
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {ν μ ρ τ : Fin H.rank → ℤ}
section Ring
variable {R : Type} [CommRing R] {g : GL (Fin n) R}
theorem cocharacter_zero (u : Rˣ) : H.cocharacter 0 u = 1 :=
  Units.ext (by simp [val_cocharacter, degree])
theorem cocharacter_mem_classStabilizer {Λ} {u : Rˣ} : H.cocharacter ν u ∈ H.classStabilizer R Λ :=
  gradedAut_le_classStabilizer cocharacter_mem_gradedAut
theorem cocharacter_mul_mul_inv_apply (u : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    (H.cocharacter μ u * g * (H.cocharacter ν u)⁻¹).1 i j =
      ↑(u ^ (H.degree μ i - H.degree ν j)) * g.1 i j := by
  rw [← map_inv, mul_cocharacter_apply, cocharacter_mul_apply, mul_right_comm, ← Units.val_mul,
    Up0107_inv_zpow, Up0107_zpow_sub]
variable {S : Type} [CommRing S] {f : R →+* S} {a : R} {c : Sˣ}
theorem cocharacter_conj_mem_range_iff_pow_dvd (injective : Function.Injective f) (eq : f a = c) :
    (∀ i j, (H.cocharacter μ c * g.map f * (H.cocharacter ν c)⁻¹).1 i j ∈ f.range) ↔ ∀ i j,
      H.degree μ i < H.degree ν j → a ^ (H.degree ν j - H.degree μ i).toNat ∣ g.1 i j := by
  refine forall₂_congr fun i j ↦ ?_
  rw [cocharacter_mul_mul_inv_apply]
  obtain lt | le := lt_or_ge (H.degree μ i) (H.degree ν j)
  ·
    obtain ⟨r, d_eq⟩ := Int.le.dest lt.le
    have clear (b) : f b = (c ^ r)⁻¹.1 * f (g.1 i j) ↔ g.1 i j = a ^ r * b := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← injective.eq_iff]
      simp [eq, eq_comm]
    have divisible : (c ^ r)⁻¹.1 * f (g.1 i j) ∈ f.range ↔ a ^ r ∣ g.1 i j := exists_congr clear
    rw [imp_iff_right lt]
    simpa [← d_eq] using divisible
  ·
    obtain ⟨r, d_eq⟩ := Int.le.dest le
    exact iff_of_true ⟨a ^ r * g.1 i j, by simp [eq, ← d_eq]⟩ (by omega)
theorem MapsFiltration.of_conj_mem_range (injective : Function.Injective f) (eq : f a = c)
    (mem : ∀ i j, (H.cocharacter μ c * g.map f * (H.cocharacter ν c)⁻¹).1 i j ∈ f.range) :
    H.MapsFiltration ν μ g (.span {a}) := fun i j lt ↦
  Ideal.mem_span_singleton.2 <| (dvd_pow_self _ (by omega)).trans
    ((cocharacter_conj_mem_range_iff_pow_dvd injective eq).1 mem i j lt)
theorem classStabilizer_top : H.classStabilizer R ⊤ = H.autGroup R :=
  le_antisymm (fun _ ↦ And.left) fun _ hg ↦ gradedAut_le_classStabilizer (mem_gradedAut_top hg)
theorem IsLargeCharacteristic.cocharacter_conj_mem_map_iff {Λ} (hR : H.IsLargeCharacteristic R)
    (hν : ν ∈ H.minuscule) (hμ : μ ∈ H.minuscule) (hg : g ∈ H.classStabilizer R Λ)
    (injective : Function.Injective f) (eq : f a = c) :
    H.cocharacter μ c * g.map f * (H.cocharacter ν c)⁻¹ ∈
        (H.classStabilizer R Λ).map (GeneralLinearGroup.map f) ↔
      H.MapsFiltration ν μ g (.span {a}) := by
  have torus (τ) : H.cocharacter τ c ∈ H.classStabilizer S Λ := cocharacter_mem_classStabilizer
  rw [hR.mem_map_classStabilizer_iff injective
    (mul_mem (mul_mem (torus μ) (map_mem_classStabilizer f hg)) (inv_mem (torus ν)))]
  refine ⟨.of_conj_mem_range injective eq, fun maps ↦ ?_⟩
  rw [cocharacter_conj_mem_range_iff_pow_dvd injective eq]
  exact fun i j _ ↦ hR.pow_dvd_of_minuscule hν hμ hg.1 maps i j
end Ring
variable {F : Type} [Field F] {O : ValuationSubring F} {g t : GL (Fin n) F} {ϖ : Fˣ}
variable (H O) in
noncomputable abbrev integralGroup : Subgroup (GL (Fin n) F) :=
  H.identityComponent F ⊓ O.toSubring.generalLinear (Fin n)
variable (H O) in
abbrev IsInPosition (ϖ : Fˣ) (g : GL (Fin n) F) (ν : Fin H.rank → ℤ) : Prop :=
  g * (H.cocharacter ν ϖ)⁻¹ ∈ H.integralGroup O
theorem IsInPosition.mem_identityComponent (position : H.IsInPosition O ϖ g ν) :
    g ∈ H.identityComponent F :=
  (mul_mem_cancel_right (inv_mem cocharacter_mem_classStabilizer)).1 position.1
theorem map_subtype_mem_integralGroup {g : GL (Fin n) O} (hg : g ∈ H.identityComponent O) :
    g.map O.subtype ∈ H.integralGroup O :=
  ⟨map_mem_identityComponent _ hg, O.toSubring.map_subtype_mem_generalLinear g⟩
theorem IsLargeCharacteristic.integralGroup_eq_map (hO : H.IsLargeCharacteristic O) :
    H.integralGroup O = (H.identityComponent O).map (GeneralLinearGroup.map O.subtype) := by
  refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 fun _ ↦ map_subtype_mem_integralGroup)
  rintro g ⟨hg, entries, -⟩
  exact (hO.mem_map_classStabilizer_iff O.subtype_injective hg).2 fun i j ↦ ⟨⟨_, entries i j⟩, rfl⟩
theorem IsLargeCharacteristic.exists_mem_integralGroup_induces (hO : H.IsLargeCharacteristic O)
    (w : H.weylGroup) : ∃ s ∈ H.integralGroup O, H.Induces s w := by
  obtain ⟨s, hs, induces⟩ := hO.exists_induces_weylGroup w
  exact ⟨_, map_subtype_mem_integralGroup (H.elementaryGroup_le_identityComponent hs),
    induces.map _⟩
theorem IsLargeCharacteristic.exists_mul_mem_integralGroup (hO : H.IsLargeCharacteristic O)
    (hg : g ∈ H.identityComponent F)
    (mem : ∀ i, (g.1 *ᵥ H.coweight F 1) i ∈ O) :
    ∃ t ∈ H.torus F, g * t ∈ H.integralGroup O := by
  obtain ⟨t, ht, integral⟩ := hO.exists_mem_torus_mul_mem (hO.hasSelfDualLattice hg.1) mem
  exact ⟨t, ht, mul_mem hg (torus_le_identityComponent ht), integral⟩
theorem IsLargeCharacteristic.mul_inv_mem_integralGroup_iff
    (hO : H.IsLargeCharacteristic O) (hg : g ∈ H.torus F) (ht : t ∈ H.torus F) :
    g * t⁻¹ ∈ H.integralGroup O ↔ ∀ i, O.valuation (g.1 i i) = O.valuation (t.1 i i) := by
  have entries {g t} (hg : g ∈ H.torus F) (ht : t ∈ H.torus F) :
      (g * t⁻¹).1 ∈ Set.matrix O ↔ ∀ i, O.valuation (g.1 i i) ≤ O.valuation (t.1 i i) := by
    obtain ⟨u, rfl⟩ := (hO.map O.subtype).mem_torus_iff.1 hg
    obtain ⟨w, rfl⟩ := (hO.map O.subtype).mem_torus_iff.1 ht
    simp [← map_inv, val_torusPoint, ← O.valuation_le_one_iff, mul_inv_le_iff₀, pos_iff_ne_zero,
      diagonal_mem_matrix_iff, -Units.coe_prod]
  simp only [le_antisymm_iff, forall_and, ← entries hg ht, ← entries ht hg]
  exact and_iff_right (torus_le_identityComponent (mul_mem hg (inv_mem ht)))
theorem IsLargeCharacteristic.exists_inv_cocharacter_mul_mem (hO : H.IsLargeCharacteristic O)
    (ht : t ∈ H.torus F)
    (discrete : ∀ i, t.1 i i ≠ 0 → ∃ r : ℤ, O.valuation (t.1 i i) = O.valuation ϖ ^ r) :
    ∃ ν, (H.cocharacter ν ϖ)⁻¹ * t ∈ H.integralGroup O := by
  obtain ⟨u, rfl⟩ := (hO.map O.subtype).mem_torus_iff.1 ht
  have simple (a : Fin H.rank) : ∃ r : ℤ, O.valuation (u a) = O.valuation ϖ ^ r := by
    simpa [val_torusPoint, Pi.single_apply, -Units.coe_prod] using discrete (H.simpleRoot a)
  choose ν hν using simple
  use ν
  rw [← (commute_cocharacter_of_mem_torus ht ν ϖ).inv_right.eq,
    hO.mul_inv_mem_integralGroup_iff ht (cocharacter_mem_torus ϖ)]
  simp [cocharacter, val_torusPoint, hν]
theorem IsLargeCharacteristic.exists_mulVec_coweight_add_mem {Λ} (hO : H.IsLargeCharacteristic O)
    (hg : g ∈ H.gradedAut F Λ) :
    ∃ x ∈ H.nilradical F 1 Λ, ∀ i, (g.1 *ᵥ (H.coweight F 1 + x)) i ∈ O :=
  hO.exists_coweight_add_mem_preimageLattice (hO.hasSelfDualLattice hg.1) hg.2 isRegular_one 1
theorem IsLargeCharacteristic.exists_cocharacter_mul_mem_integralGroup
    (hO : H.IsLargeCharacteristic O) (hρ : H.IsRegular ρ) (hg : g ∈ H.autGroup F) {c : Fˣ}
    (hc : ↑c ∈ O) (mem : ∀ i, c * (g.1 *ᵥ H.coweight F 1) i ∈ O) :
    ∃ k ∈ O.toSubring.generalLinear (Fin n), ∃ t ∈ H.torus F,
      H.cocharacter ρ c * (k * g) * t ∈ H.integralGroup O := by
  obtain ⟨u, hu, s, hs, integral⟩ :=
    hO.iwasawa_decomposition (Λ := ⊤) (hO.hasSelfDualLattice hg) (by simp) hρ
  let k := (g * u * s)⁻¹
  have hk : k ∈ O.toSubring.generalLinear (Fin n) := inv_mem integral
  set h := H.coweight F 1
  have cartan : h ∈ H.weightSpace F {0} := coweight_mem_weightSpace_zero _
  let τ := H.cocharacter ρ c * s⁻¹
  have torus : τ ∈ H.torus F := mul_mem (cocharacter_mem_torus c) (inv_mem hs)
  have borel : H.cocharacter ρ c * (k * g) = τ * u⁻¹ := by simp [k, τ, mul_assoc]
  have inner : H.cocharacter ρ c * (k * g) ∈ H.identityComponent F := borel ▸
    mul_mem (torus_le_identityComponent torus) (H.elementaryGroup_le_identityComponent (inv_mem hu))
  refine ⟨k, hk, hO.exists_mul_mem_integralGroup inner fun i ↦ ?_⟩
  obtain le | pos := le_or_gt (H.degree ρ i) 0
  ·
    have moved : τ.1 *ᵥ (u⁻¹.1 *ᵥ h - h) ∈ H.nilradical F ρ ⊤ :=
      mulVec_mem_weightSpace_of_apply_eq_zero
        (fun _ _ hi hj ↦ apply_eq_zero_of_mem_torus torus (ne_of_mem_of_not_mem hj hi).symm)
        (mulVec_sub_mem_nilradical (inv_mem hu) cartan)
    rw [mulVec_sub, (hO.map O.subtype).mulVec_eq_self_of_mem_torus torus cartan] at moved
    rw [borel, Units.val_mul, ← mulVec_mulVec, sub_eq_zero.1 (moved i (by simpa [degree] using le))]
    exact coweight_apply_mem O _ i
  obtain ⟨d, eq⟩ : ∃ d : ℕ, H.degree ρ i = d + 1 := Int.eq_succ_of_zero_lt pos
  have entry : ((H.cocharacter ρ c * (k * g)).1 *ᵥ h) i = c ^ d * (k.1 *ᵥ c.1 • g.1 *ᵥ h) i := by
    simp [← mulVec_mulVec, val_cocharacter, mulVec_diagonal, eq, mulVec_smul, zpow_add_one₀,
      mul_assoc]
  exact entry ▸ mul_mem (pow_mem hc d) (mulVec_apply_mem hk.1 mem i)
theorem IsLargeCharacteristic.exists_inv_mul_mem_parabolic {Λ} (hO : H.IsLargeCharacteristic O) (ν)
    (hg : g ∈ H.identityComponent F ⊓ H.gradedAut F Λ) :
    ∃ k ∈ H.identityComponent O ⊓ H.gradedAut O Λ, (k.map O.subtype)⁻¹ * g ∈ H.parabolic F ν := by
  obtain ⟨q, parabolic, hq, integral : g * q ∈ O.generalLinear _⟩ :=
    hO.exists_mem_parabolic_mul_mem (hO.hasSelfDualLattice hg.1.1) hg.2.2 ν
  obtain ⟨inner, graded⟩ := mul_mem hg hq
  obtain ⟨k, hk, eq : k.map O.subtype = g * q⟩ := hO.integralGroup_eq_map.le ⟨inner, integral⟩
  refine ⟨k, ⟨hk, ?_⟩, by simpa [eq] using parabolic⟩
  exact (map_mem_gradedAut_iff O.subtype_injective).1 (eq.symm.subst graded)
theorem map_mem_integralGroup_of_forall {σ : F →+* F} (integral : ∀ a ∈ O, σ a ∈ O)
    (hg : g ∈ H.integralGroup O) : g.map σ ∈ H.integralGroup O :=
  ⟨map_mem_identityComponent σ hg.1, Subring.map_mem_generalLinear hg.2 σ integral⟩
variable [Algebra ℚ F] {p : ℕ} [Fact p.Prime]
theorem IsLargeCharacteristic.conj_mem_integralGroup (hO : H.IsLargeCharacteristic O) {k}
    (hk : k ∈ H.identityComponent O) (keeps : H.MapsFiltration ν ν k) :
    H.cocharacterAtPrime p ν * k.map O.subtype * (H.cocharacterAtPrime p ν)⁻¹ ∈
      H.integralGroup O := by
  rw [hO.integralGroup_eq_map, hO.mem_map_classStabilizer_iff O.subtype_injective]
  ·
    exact (cocharacter_conj_mem_range_iff_pow_dvd (a := (p : O)) O.subtype_injective rfl).2
      fun i j lt ↦ by simp [show k.1 i j = 0 from keeps i j lt]
  · apply_rules [mul_mem, inv_mem, cocharacter_mem_classStabilizer, map_mem_identityComponent]
theorem smul_cocharacter_mem_iff (hp : Irreducible (p : O)) :
    (p : F) • (H.cocharacterAtPrime p ν).1 ∈ O.matrix ↔ ν ∈ H.minuscule := by
  have pos : 0 < O.valuation p := O.valuation.pos_iff.2 (IsUnit.natCast p).ne_zero
  have powers :
      (p : F) • (H.cocharacterAtPrime p ν).1 ∈ (O : Set F).matrix ↔ ∀ i, 0 ≤ 1 + H.degree ν i := by
    simp [val_cocharacter, ← diagonal_smul, diagonal_mem_matrix_iff, ← O.valuation_le_one_iff,
      ← zpow_one_add₀ pos.ne',
      zpow_le_one_iff_right_of_lt_one₀ pos (O.valuation_lt_one_of_irreducible hp)]
  refine powers.trans ⟨fun lower ↦ ?_, fun minuscule i ↦ by grind [minuscule i]⟩
  have upper (i) : H.degree ν i ≤ 1 := by simpa using lower (H.oppositeRoot i)
  exact mem_minuscule_of_degree_le_one upper
variable [IsDiscreteValuationRing O] (hO : H.IsLargeCharacteristic O) (hp : Irreducible (p : O))
include hO hp
theorem IsLargeCharacteristic.exists_weylGroup_apply_eq (hg : g ∈ H.integralGroup O)
    (moves : (H.cocharacterAtPrime p μ)⁻¹ * g * H.cocharacterAtPrime p ν ∈
      O.generalLinear (Fin n)) :
    ∃ w : H.weylGroup, w ν = μ := by
  obtain ⟨c, hc, rfl⟩ := hO.integralGroup_eq_map.le hg
  have modulo : H.MapsFiltration (-ν) (-μ) c (.span {↑p}) :=
    .of_conj_mem_range O.subtype_injective rfl <| by
      simpa [cocharacter_neg, -Units.val_mul] using moves.1
  have maps : H.MapsFiltration (-ν) (-μ) (c.map (residue O)) :=
    (mapsFiltration_map_iff (ker_residue.trans hp.maximalIdeal_eq)).2 modulo
  simpa using maps.exists_mem_weylGroup (hO.map (residue O)) (map_mem_identityComponent _ hc)
theorem IsLargeCharacteristic.exists_iwasawa_of_minuscule (hμ : μ ∈ H.minuscule)
    (side : H.SameSide ν τ) (hg : g ∈ H.integralGroup O) :
    ∃ u ∈ H.identityComponent O ⊓ (H.parabolic O ν ⊓ H.parabolic O τ), ∃ w : H.weylGroup,
      (u.map O.subtype * H.cocharacterAtPrime p (w μ))⁻¹ * (g * H.cocharacterAtPrime p μ) ∈
        H.integralGroup O := by
  obtain ⟨ρ, hρ, hν, hτ⟩ := side.exists_isRegular
  obtain ⟨k, hk, rfl⟩ := hO.integralGroup_eq_map.le hg
  obtain ⟨u, hu, c, η, rfl, maps⟩ :=
    hO.exists_mapsFiltration residue_surjective hρ (-μ) (mem_gradedAut_top hk.1)
  have inner := H.elementaryGroup_le_identityComponent hu
  have hc : c ∈ H.identityComponent O := (mul_mem_cancel_left inner).1 hk
  obtain ⟨w, rfl⟩ : ∃ w : H.weylGroup, w (-μ) = η :=
    maps.exists_mem_weylGroup (hO.map (residue O)) (map_mem_identityComponent _ hc)
  have minuscule : -μ ∈ H.minuscule := neg_mem_minuscule hμ
  have modulo : H.MapsFiltration (-μ) (w (-μ)) c (.span {↑p}) :=
    (mapsFiltration_map_iff (ker_residue.trans hp.maximalIdeal_eq)).1 maps
  have carries : H.cocharacterAtPrime p (w (-μ)) * c.map O.subtype *
      (H.cocharacterAtPrime p (-μ))⁻¹ ∈ H.integralGroup O := by
    rwa [hO.integralGroup_eq_map, hO.cocharacter_conj_mem_map_iff minuscule
      (apply_mem_minuscule w minuscule) hc O.subtype_injective (a := (p : O)) rfl]
  refine ⟨u, ⟨inner, unipotentRadical_le_parabolic hν hu, unipotentRadical_le_parabolic hτ hu⟩,
    w, ?_⟩
  simpa [cocharacter_neg, mul_assoc] using carries
end ChevalleyLattice
end

-- Lib.Chevalley.Hodge.Parabolic
section
open Matrix ChevalleyLattice
noncomputable section
variable {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] {g g' q : GL (Fin n) A}
  {Y Z : Fin d → A} {v : Fin n → A} {J : Ideal A} {i : Fin n}
theorem LieLattice.map_mem_autGroup {L : LieLattice n} (f : A →+* B) (hg : g ∈ L.autGroup A) :
    g.map f ∈ L.autGroup B :=
  IsHom.map hg f
class MinusculeChevalleyLattice (n : ℕ) (d : outParam ℕ) extends ChevalleyLattice n where
  μ : Fin rank → ℤ
  mem_minuscule : μ ∈ toChevalleyLattice.minuscule
  card_eq : (Finset.univ.filter fun i ↦ toChevalleyLattice.degree μ i = -1).card = d
namespace MinusculeChevalleyLattice
instance [H : MinusculeChevalleyLattice n d] : ChevalleyLattice n :=
  H.toChevalleyLattice
variable (H : MinusculeChevalleyLattice n d)
theorem degree_cases (i : Fin n) :
    H.degree H.μ i = -1 ∨ H.degree H.μ i = 0 ∨ H.degree H.μ i = 1 := by
  grind [H.mem_minuscule i]
abbrev opposite : MinusculeChevalleyLattice n d where
  toChevalleyLattice := H.toChevalleyLattice
  μ := -H.μ
  mem_minuscule := neg_mem_minuscule H.mem_minuscule
  card_eq := (Finset.card_equiv (H.oppositeRoot_involutive.toPerm _) (by simp)).trans H.card_eq
def IsFilteredBracket (c : StructureConstants n A) : Prop :=
  ∀ ⦃k i j⦄, H.degree H.μ i < H.degree H.μ k + H.degree H.μ j → c k i j = 0
def IsSplitBracket (c : StructureConstants n A) : Prop :=
  ∃ Q ∈ H.triangularMod H.μ (⊥ : Ideal A), Q • c = H.table A
abbrev Flag (A : Type) [CommRing A] : Type := GL (Fin n) A ⧸ H.triangularMod H.μ (⊥ : Ideal A)
abbrev tangent (A : Type) [CommRing A] : Submodule A (Fin n → A) :=
  H.weightSpace A {w | w ⬝ᵥ H.μ = -1}
def tangentRoot : Fin d ↪o Fin n := Finset.orderEmbOfFin _ H.card_eq
def tangentVector :
    (Fin d → A) →ₗ[A] (Fin n → A) := Function.ExtendByZero.linearMap A A H.tangentRoot
def translation (Z : Fin d → A) : GL (Fin n) A := H.expAdUnit (H.tangentVector Z)
abbrev tangentBlock (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin d) (Fin d) A :=
  M.submatrix H.tangentRoot H.tangentRoot
abbrev flagCell (c : GL (Fin n) A) : Set (H.Flag A) :=
  .range fun Y : Fin d → A ↦ ↑(c * H.translation Y)
def translationPart (g : GL (Fin n) A) : Fin d → A := (g.1 *ᵥ H.coweight A H.μ) ∘ H.tangentRoot
def hasseInvariant (M : Matrix (Fin n) (Fin n) A) : A := (H.tangentBlock M).det
variable {H}
theorem mem_range_tangentRoot : i ∈ Set.range H.tangentRoot ↔ H.degree H.μ i = -1 := by
  rw [tangentRoot, Finset.range_orderEmbOfFin]
  simp
@[simp] theorem degree_tangentRoot (a : Fin d) :
    H.degree H.μ (H.tangentRoot a) = -1 := mem_range_tangentRoot.1 ⟨a, rfl⟩
@[simp] theorem degree_opposite_tangentRoot (a : Fin d) :
    H.degree H.μ (H.opposite.tangentRoot a) = 1 :=
  neg_injective (degree_neg.symm.trans (H.opposite.degree_tangentRoot a))
theorem two_mul_dim_tangent_le_dim (H : MinusculeChevalleyLattice n d) : 2 * d ≤ n := by
  have injective : (Sum.elim H.tangentRoot H.opposite.tangentRoot).Injective :=
    H.tangentRoot.injective.sumElim H.opposite.tangentRoot.injective fun _ _ ↦ ne_of_apply_ne
      (H.degree H.μ) (by simp)
  simpa [two_mul] using Fintype.card_le_of_injective _ injective
theorem sum_tangentRoot {f : Fin n → A} (zero : ∀ i, 0 ≤ H.degree H.μ i → f i = 0) :
    ∑ a, f (H.tangentRoot a) = ∑ i, f i :=
  Fintype.sum_of_injective _ H.tangentRoot.injective _ _
    (fun i hi ↦ zero i (by grind [mem_range_tangentRoot, H.degree_cases i])) fun _ ↦ rfl
theorem IsSplitBracket.pi {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)]
    {c : StructureConstants n (∀ i, R i)}
    (split : ∀ i, H.IsSplitBracket (c.map (Pi.evalRingHom R i))) : H.IsSplitBracket c := by
  choose Q upper lie using split
  obtain ⟨Q, rfl⟩ := (GeneralLinearGroup.piEquiv R).surjective Q
  replace lie (i) : (Q • c).map (Pi.evalRingHom R i) = (H.table _).map (Pi.evalRingHom R i) := by
    rw [StructureConstants.map_smul, LieLattice.map_table]
    exact lie i
  have triangular : Q ∈ H.triangularMod H.μ ⊥ := fun a b lt ↦ funext fun i ↦ upper i a b lt
  exact ⟨Q, triangular, funext fun k ↦ Matrix.ext fun a b ↦ funext fun i ↦ (have eqStep1 := lie i; congr(($eqStep1) k a b))⟩
theorem IsSplitBracket.isFilteredBracket {c : StructureConstants n A} (split : H.IsSplitBracket c) :
    H.IsFilteredBracket c := fun k i j lt ↦ by
  obtain ⟨Q, upper, lie⟩ := split
  obtain rfl := eq_inv_smul_iff.2 lie
  let F (r) := H.weightSpace A {w | r ≤ w ⬝ᵥ H.μ}
  have column (j) : Q.1.col j ∈ F (H.degree H.μ j) := fun i hi ↦ upper i j (not_le.1 hi)
  have bracket : ⁅Q.1.col k, Q.1.col j⁆ ∈ F (H.degree H.μ k + H.degree H.μ j) :=
    lie_mem_weightSpace (by grind [add_dotProduct]) (column k) (column j)
  have back : Q⁻¹.1 *ᵥ ⁅Q.1.col k, Q.1.col j⁆ ∈ F (H.degree H.μ k + H.degree H.μ j) :=
    mulVec_mem_weightSpace_of_apply_eq_zero
      (fun a b ha hb ↦ inv_mem upper a b ((not_le.1 ha).trans_le hb)) bracket
  calc (Q⁻¹ • H.table A) k i j
      = (Q⁻¹.1 *ᵥ ⁅Q.1.col k, Q.1.col j⁆) i := congrFun₂ (mul_assoc Q⁻¹.1 ..) i j
    _ = 0 := back i lt.not_ge
theorem IsFilteredBracket.mem_triangularMod (filtered : H.IsFilteredBracket (g • H.table A))
    (hA : H.IsLargeCharacteristic A)
    (zero : ∀ a j, -1 < H.degree H.μ j → g.1 (H.tangentRoot a) j = 0) :
    g ∈ H.triangularMod H.μ ⊥ := by
  set c := g • H.table A
  let B := c.killing
  have perp (i j) (pos : 0 < H.degree H.μ i + H.degree H.μ j) : B i j = 0 := by
    have diagonal (k) : (c i * c j) k k = 0 := mul_apply_eq_zero fun b ↦
      (lt_or_ge ..).imp (filtered ·) fun _ ↦ filtered (by omega)
    simp [B, StructureConstants.killing, LieLattice.traceForm, trace, diagonal]
  have stable (i j) (hi : H.degree H.μ i < 0) (hj : 0 ≤ H.degree H.μ j) : g.1 i j = 0 := by
    obtain ⟨a, rfl⟩ := mem_range_tangentRoot.2 (by grind [H.degree_cases i] : H.degree H.μ i = -1)
    exact zero a j hj
  have adjoint : H.killing A * g⁻¹.1 = g.1ᵀ * B := by
    rw [← H.killing_table, ← (H.table A).transpose_mul_killing_smul_mul g, g.mul_inv_cancel_right]
  have product (i j) (hi : 0 ≤ H.degree H.μ i) (hj : 0 < H.degree H.μ j) : (g.1ᵀ * B) i j = 0 :=
    mul_apply_eq_zero fun k ↦ (lt_or_ge (H.degree H.μ k) 0).imp (stable k i · hi)
      fun _ ↦ perp k j (by omega)
  have column (j) (hj : 0 < H.degree H.μ j) : g⁻¹.1.col j ∈ H.weightSpace A {w | 0 < w ⬝ᵥ H.μ} :=
    hA.killing_mulVec_mem_weightSpace_iff.1 fun i hi ↦
      (congrFun₂ adjoint i j).trans (product i j (by simpa [degree] using hi) hj)
  have orthogonal : g ∈ GeneralLinearGroup.netSubgroup ⊥
      (¬0 < H.degree H.μ · ∧ 0 < H.degree H.μ ·) (by tauto) (by tauto) :=
    inv_mem_iff.1 fun i j h ↦ column j h.2 i h.1
  intro i j lt
  by_cases hj : 0 < H.degree H.μ j
  · exact orthogonal i j ⟨by grind [H.degree_cases j], hj⟩
  · exact stable i j (by omega) (by grind [H.degree_cases i])
theorem killing_eq_zero_of_pos {j} (pos : 0 < H.degree H.μ i + H.degree H.μ j) :
    H.killing A i j = 0 :=
  killing_eq_zero fun opposite ↦ by simp [degree, ← add_dotProduct, opposite] at pos
theorem map_mem_triangularMod {f : A →+* B} {J' : Ideal B} (le : J ≤ J'.comap f)
    (hg : g ∈ H.triangularMod H.μ J) : g.map f ∈ H.triangularMod H.μ J' :=
  MapsFiltration.map hg f J' le
theorem Flag.map_eq (f : A →+* B) (same : (g : H.Flag A) = g') :
    (g.map f : H.Flag B) = g'.map f :=
  QuotientGroup.eq.2
    (by simpa using map_mem_triangularMod (f := f) bot_le (QuotientGroup.eq.1 same))
theorem Flag.eq_of_mem_filtered (mem : g⁻¹ * g' ∈ H.parabolic A H.μ) : (g : H.Flag A) = g' :=
  QuotientGroup.eq.2 mem.2
theorem mem_triangularMod_of_sub_one_mem (near : ∀ i j, (g.1 - 1) i j ∈ J) :
    g ∈ H.triangularMod H.μ J :=
  fun i j lt ↦ by simpa [one_apply_ne (ne_of_apply_ne _ lt.ne)] using near i j
@[simp] theorem tangentVector_tangentRoot (a : Fin d) :
    H.tangentVector Z (H.tangentRoot a) = Z a := H.tangentRoot.injective.extend_apply ..
theorem tangentVector_mem_tangent : H.tangentVector Z ∈ H.tangent A :=
  fun _ hi ↦ Function.extend_apply' _ _ _ (mem_range_tangentRoot.not.2 hi)
theorem tangentVector_apply_mem {S : Type} [SetLike S A] [ZeroMemClass S A] {s : S}
    (mem : ∀ a, Z a ∈ s) (i) :
    H.tangentVector Z i ∈ s := by
  obtain ⟨a, rfl⟩ | other := em (i ∈ Set.range H.tangentRoot)
  · simp [mem]
  · simp [tangentVector, Function.extend_apply' _ _ _ other]
theorem tangentVector_comp_tangentRoot (hv : v ∈ H.tangent A) :
    H.tangentVector (v ∘ H.tangentRoot) = v := by
  ext i
  by_cases hi : H.degree H.μ i = -1
  · obtain ⟨a, rfl⟩ := mem_range_tangentRoot.2 hi
    exact tangentVector_tangentRoot a
  · rw [hv i hi, tangentVector_mem_tangent i hi]
theorem comp_tangentVector (f : A →+* B) : f ∘ H.tangentVector Z = H.tangentVector (f ∘ Z) :=
  funext fun i ↦ by simp [tangentVector, Function.apply_extend f]
theorem tangentVector_single (a : Fin d) (t : A) :
    H.tangentVector (Pi.single a t) = Pi.single (H.tangentRoot a) t :=
  H.tangentRoot.injective.extend_single a t
theorem mulVec_tangentVector_eq_submatrix_mulVec {m : Type} (M : Matrix m (Fin n) A) :
    M *ᵥ H.tangentVector Z = M.submatrix id H.tangentRoot *ᵥ Z := by
  induction Z using Pi.single_induction <;> simp [tangentVector_single, mulVec_add, funext_iff, *]
theorem tangentBlock_mulVec (M : Matrix (Fin n) (Fin n) A) :
    H.tangentBlock M *ᵥ Z = (M *ᵥ H.tangentVector Z) ∘ H.tangentRoot := by
  rw [mulVec_tangentVector_eq_submatrix_mulVec]
  rfl
theorem mulVec_tangentVector (hq : q ∈ H.parabolic A (-H.μ)) :
    q.1 *ᵥ H.tangentVector Z = H.tangentVector (H.tangentBlock q.1 *ᵥ Z) := by
  have mem : q.1 *ᵥ H.tangentVector Z ∈ H.tangent A := mulVec_mem_weightSpace_of_apply_eq_zero
    (fun i j (hi : H.degree H.μ i ≠ -1) (hj : H.degree H.μ j = -1) ↦
      hq.2 i j (by grind [degree_neg, H.degree_cases i])) tangentVector_mem_tangent
  rw [tangentBlock_mulVec, tangentVector_comp_tangentRoot mem]
@[simp] theorem tangentVector_lie_tangentVector :
    ⁅H.tangentVector Y, H.tangentVector Z⁆ = 0 := by
  have mem : ⁅H.tangentVector Y, H.tangentVector Z⁆ ∈ H.weightSpace A {w | w ⬝ᵥ H.μ = -2} :=
    lie_mem_weightSpace
      (fun α hα β hβ ↦ by simp_all) tangentVector_mem_tangent tangentVector_mem_tangent
  exact funext fun i ↦ mem i fun (eq : H.degree H.μ i = -2) ↦ by grind [H.degree_cases i]
theorem lie_coweight_apply (v : Fin n → A) (a : Fin d) :
    ⁅v, H.coweight A H.μ⁆ (H.tangentRoot a) = v (H.tangentRoot a) := by
  simp [← lie_skew v, -lie_skew, coweight_lie_apply]
@[simp] theorem coweight_tangentRoot (a : Fin d) : H.coweight A H.μ (H.tangentRoot a) = 0 :=
  coweight_apply_eq_zero (wt_ne_zero_of_degree_ne_zero ((degree_tangentRoot a).trans_ne (by simp)))
theorem ad_tangentVector_pow : H.ad A (H.tangentVector Z) ^ n = 0 :=
  ad_pow_eq_zero_of_mem_nilradical (ν := -H.μ) (Λ := ⊤)
    (weightSpace_mono (by simp +contextual) tangentVector_mem_tangent)
theorem translation_mem_parabolic_neg : H.translation Z ∈ H.parabolic A (-H.μ) :=
  elementaryGroup_le_parabolic <| H.expAdUnit_mem_elementaryGroup
    (H.weightSpace_mono (by simp +contextual) H.tangentVector_mem_tangent)
theorem translation_mem_classStabilizer {Λ} : H.translation Z ∈ H.classStabilizer A Λ :=
  identityComponent_le_classStabilizer <|
    H.elementaryGroup_le_identityComponent (H.expAdUnit_mem_elementaryGroup Submodule.mem_top)
theorem opposite_translation_mem : H.opposite.translation Z ∈ H.parabolic A H.μ := by
  have h := H.opposite.translation_mem_parabolic_neg (A := A) (Z := Z)
  rw [show H.opposite.μ = -H.μ from rfl, neg_neg] at h
  exact h
@[simp] theorem translation_zero : H.translation (0 : Fin d → A) = 1 := by simp [translation]
theorem translation_neg : H.translation (-Z) = (H.translation Z)⁻¹ := by
  rw [translation, map_neg, H.expAdUnit_neg, translation]
theorem mul_translation_eq_translation_mul (hq : q ∈ H.parabolic A (-H.μ)) :
    q * H.translation Z = H.translation (H.tangentBlock q.1 *ᵥ Z) * q := by
  rw [← mul_inv_eq_iff_eq_mul, translation, H.conj_expAdUnit hq.1, mulVec_tangentVector hq,
    translation]
section Translation
variable (hA : H.IsLargeCharacteristic A)
include hA
theorem translation_add : H.translation (Z + Y) = H.translation Z * H.translation Y := by
  simp only [translation, map_add]
  exact H.expAdUnit_add hA.isUnit_factorial_two_mul ad_tangentVector_pow ad_tangentVector_pow
    (by rw [← map_add, ad_tangentVector_pow]) tangentVector_lie_tangentVector
theorem inv_translation_mul_translation :
    (H.translation Y)⁻¹ * H.translation Z = H.translation (Z - Y) := by
  rw [← translation_neg, ← translation_add hA, neg_add_eq_sub]
theorem map_translation (f : A →+* B) : (H.translation Z).map f = H.translation (f ∘ Z) := by
  rw [translation, H.map_expAdUnit_of_pow_eq_zero hA.isUnit_factorial_two_mul ad_tangentVector_pow,
    comp_tangentVector, translation]
theorem translation_mulVec_coweight :
    (H.translation Z).1 *ᵥ H.coweight A H.μ = H.coweight A H.μ + H.tangentVector Z := by
  have mem : ⁅H.tangentVector Z, H.coweight A H.μ⁆ ∈ H.tangent A := lie_mem_weightSpace
    (by simp +contextual) tangentVector_mem_tangent (coweight_mem_weightSpace_zero _)
  have bracket : ⁅H.tangentVector Z, H.coweight A H.μ⁆ = H.tangentVector Z := by
    rw [← tangentVector_comp_tangentRoot mem]
    simp [Function.comp_def, lie_coweight_apply]
  simp [translation, H.expAdUnit_mulVec_of_cube hA.isUnit_factorial_two_mul ad_tangentVector_pow,
    bracket]
theorem translationPart_translation : H.translationPart (H.translation Z) = Z := by
  simp [translationPart, translation_mulVec_coweight hA, Function.comp_def]
theorem translationPart_mul_translation :
    H.translationPart (g * H.translation Z) = H.translationPart g + H.tangentBlock g.1 *ᵥ Z := by
  rw [translationPart, Units.val_mul, ← mulVec_mulVec, translation_mulVec_coweight hA, mulVec_add,
    tangentBlock_mulVec]
  rfl
end Translation
theorem map_hasseInvariant (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    H.hasseInvariant (M.map f) = f (H.hasseInvariant M) :=
  (f.map_det _).symm
@[simp] theorem tangentBlock_one :
    H.tangentBlock (1 : Matrix (Fin n) (Fin n) A) = 1 := submatrix_one _ H.tangentRoot.injective
@[simp] theorem hasseInvariant_one : H.hasseInvariant (1 : Matrix (Fin n) (Fin n) A) = 1 := by
    simp [hasseInvariant]
theorem tangentBlock_cocharacter (t : Aˣ) : H.tangentBlock (H.cocharacter H.μ t).1 = t⁻¹.1 • 1 := by
  simp [val_cocharacter, submatrix_diagonal _ _ H.tangentRoot.injective, smul_one_eq_diagonal]
theorem tangentBlock_mul_left (hq : q ∈ H.triangularMod H.μ ⊥) (M : Matrix (Fin n) (Fin n) A) :
    H.tangentBlock (q.1 * M) = H.tangentBlock q.1 * H.tangentBlock M := Matrix.ext fun a _ ↦
  (H.sum_tangentRoot fun k nonneg ↦ mul_eq_zero_of_left (hq (H.tangentRoot a) k (by simpa)) _).symm
theorem tangentBlock_mul_right (hq : q ∈ H.parabolic A (-H.μ)) (M : Matrix (Fin n) (Fin n) A) :
    H.tangentBlock (M * q.1) = H.tangentBlock M * H.tangentBlock q.1 :=
  ext_iff_mulVec.2 fun Z ↦ by
    rw [← mulVec_mulVec, tangentBlock_mulVec M, ← mulVec_tangentVector hq, tangentBlock_mulVec,
      mulVec_mulVec]
theorem hasseInvariant_mul_left (hq : q ∈ H.triangularMod H.μ ⊥) (M : Matrix (Fin n) (Fin n) A) :
    H.hasseInvariant (q.1 * M) = H.hasseInvariant q.1 * H.hasseInvariant M := by
  simp only [hasseInvariant, tangentBlock_mul_left hq, det_mul]
theorem hasseInvariant_mul_right (hq : q ∈ H.parabolic A (-H.μ)) (M : Matrix (Fin n) (Fin n) A) :
    H.hasseInvariant (M * q.1) = H.hasseInvariant M * H.hasseInvariant q.1 := by
  simp only [hasseInvariant, tangentBlock_mul_right hq, det_mul]
theorem isUnit_hasseInvariant_of_mem_opposite (hq : q ∈ H.parabolic A (-H.μ)) :
    IsUnit (H.hasseInvariant q.1) :=
  .of_mul_eq_one_right (H.hasseInvariant q⁻¹.1) (by simp [← hasseInvariant_mul_right hq])
theorem isUnit_hasseInvariant_mul_iff (hq : q ∈ H.parabolic A (-H.μ))
    {M : Matrix (Fin n) (Fin n) A} :
    IsUnit (H.hasseInvariant (M * q.1)) ↔ IsUnit (H.hasseInvariant M) := by
  rw [hasseInvariant_mul_right hq, IsUnit.mul_iff,
    and_iff_left (isUnit_hasseInvariant_of_mem_opposite hq)]
theorem isUnit_hasseInvariant_of_mem_triangularMod (le : J ≤ Ring.jacobson A)
    (hq : q ∈ H.triangularMod H.μ J) : IsUnit (H.hasseInvariant q.1) := by
  have := isLocalHom_of_le_jacobson le
  let π := Ideal.Quotient.mk J
  have reduced : q.map π ∈ H.triangularMod H.μ ⊥ := map_mem_triangularMod J.mk_ker.ge hq
  refine .of_map π _ (.of_mul_eq_one (H.hasseInvariant (q.map π)⁻¹.1) ?_)
  rw [← map_hasseInvariant, ← GeneralLinearGroup.val_map_apply, ← hasseInvariant_mul_left reduced,
    Units.mul_inv, hasseInvariant_one]
theorem translationPart_map (f : A →+* B) :
    H.translationPart (g.map f) = f ∘ H.translationPart g := by
  rw [translationPart, ← comp_mulVec_coweight]
  rfl
theorem dotProduct_mem {w : Fin n → A} (hw : ∀ k, -1 < H.degree H.μ k → w k ∈ J)
    (hv : ∀ a, v (H.tangentRoot a) ∈ J) : w ⬝ᵥ v ∈ J := J.sum_mem (t := .univ) fun k _ ↦ by
  obtain ⟨a, rfl⟩ | other := em (k ∈ Set.range H.tangentRoot)
  · exact J.mul_mem_left _ (hv a)
  · exact J.mul_mem_right _ (hw k (by grind [mem_range_tangentRoot, H.degree_cases k]))
theorem translationPart_mem (hq : q ∈ H.triangularMod H.μ J) (a) : H.translationPart q a ∈ J :=
  dotProduct_mem (w := q.1 _) (by simpa using hq (H.tangentRoot a)) (by simp)
variable (hA : H.IsLargeCharacteristic A)
include hA
theorem IsFilteredBracket.mem_triangularMod_of_translationPart_eq_zero
    (filtered : H.IsFilteredBracket (g • H.table A)) (unit : IsUnit (H.hasseInvariant g.1))
    (zero : H.translationPart g = 0) : g ∈ H.triangularMod H.μ ⊥ := by
  refine filtered.mem_triangularMod hA fun a j hj ↦ ?_
  let v := g.1 *ᵥ H.coweight A H.μ
  let M := (g • H.table A).adjoint v
  have eq : g.1 * H.ad A (H.coweight A H.μ) = M * g.1 := (H.table A).mul_adjoint _ rfl
  have keeps (a k) (nonneg : 0 ≤ H.degree H.μ k) : M (H.tangentRoot a) k = 0 :=
    calc _ = ((g • H.table A) · (H.tangentRoot a) k) ⬝ᵥ v := by
          simp [M, StructureConstants.adjoint_apply, Matrix.sum_apply, dotProduct, mul_comm]
      _ = 0 := dotProduct_mem (J := ⊥) (fun _ _ ↦ filtered (by grind [degree_tangentRoot]))
          (congrFun zero)
  let X := H.tangentBlock M
  have eigen (a j) : (X * g.1.submatrix H.tangentRoot id) a j =
      g.1 (H.tangentRoot a) j * H.degree H.μ j :=
    calc _ = (M * g.1) (H.tangentRoot a) j :=
          H.sum_tangentRoot fun k hk ↦ mul_eq_zero_of_left (keeps a k hk) (g.1 k j)
      _ = _ := by simp [← eq, ad_coweight]
  have X_eq : X = -1 := ((isUnit_iff_isUnit_det _).2 unit).mul_right_cancel <|
    Matrix.ext fun a b ↦ (eigen a (H.tangentRoot b)).trans (by simp)
  have entry : g.1 (H.tangentRoot a) j * (H.degree H.μ j + 1) = 0 := by
    simp [mul_add, ← eigen, X_eq]
  obtain zero | one := (H.degree_cases j).resolve_left hj.ne'
  · simpa [zero] using entry
  · simpa [one, one_add_one_eq_two, hA.isUnit_two.mul_left_eq_zero] using entry
theorem IsFilteredBracket.exists_mul_translation_mem
    (filtered : H.IsFilteredBracket (g • H.table A)) (unit : IsUnit (H.hasseInvariant g.1)) :
    ∃ Z, g * H.translation Z ∈ H.triangularMod H.μ ⊥ := by
  obtain ⟨Z, solves : H.tangentBlock g.1 *ᵥ Z = -H.translationPart g⟩ :=
    mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 unit) _
  have opposite : H.translation Z ∈ H.parabolic A (-H.μ) := translation_mem_parabolic_neg
  refine ⟨Z, mem_triangularMod_of_translationPart_eq_zero hA ?_
    ((isUnit_hasseInvariant_mul_iff opposite).2 unit) ?_⟩
  · rwa [mul_smul, LieLattice.smul_table_eq_iff.2 opposite.1]
  · rw [translationPart_mul_translation hA, solves, add_neg_cancel]
theorem exists_mul_translation_mem_filtered_iff (hg : g ∈ H.autGroup A) :
    (∃ Z, g * H.translation Z ∈ H.parabolic A H.μ) ↔ IsUnit (H.hasseInvariant g.1) := by
  constructor
  ·
    rintro ⟨Z, -, upper : g * H.translation Z ∈ H.triangularMod H.μ ⊥⟩
    have unit : IsUnit (H.hasseInvariant (g * H.translation Z).1) :=
      isUnit_hasseInvariant_of_mem_triangularMod bot_le upper
    exact (isUnit_hasseInvariant_mul_iff translation_mem_parabolic_neg).1 unit
  ·
    intro unit
    have filtered : H.IsFilteredBracket (g • H.table A) := IsSplitBracket.isFilteredBracket
      ⟨1, one_mem _, by simpa using LieLattice.smul_table_eq_iff.2 hg⟩
    obtain ⟨Z, upper⟩ := filtered.exists_mul_translation_mem hA unit
    exact ⟨Z, mul_mem hg translation_mem_parabolic_neg.1, upper⟩
open IsLocalRing in
theorem exists_mul_translation_mem_filtered_and [IsLocalRing A] [Infinite (ResidueField A)]
    {Λ : AddSubgroup (Fin H.rank → ℤ)} (hg : g ∈ H.elementaryGroup (H.weightSpace A Λ)) :
    ∃ x ∈ H.gradedAut A Λ, (∃ Z, x * H.translation Z ∈ H.parabolic A H.μ) ∧
      ∃ Z, x * g * H.translation Z ∈ H.parabolic A H.μ := by
  let S : Finset (Fin n) := {i | H.degree H.μ i = -1}
  have minor (M : Matrix _ _ A) : H.hasseInvariant M = M.principalMinor S :=
    det_submatrix_equiv_self (S.orderIsoOfFin H.card_eq).toEquiv (M.submatrix (↑) (↑))
  have cell {y} (aut : y ∈ H.autGroup A) (unit : IsUnit (y.1.principalMinor S)) :
      ∃ Z, y * H.translation Z ∈ H.parabolic A H.μ :=
    (exists_mul_translation_mem_filtered_iff hA aut).2 (by rwa [minor])
  obtain ⟨x, hx, units⟩ := exists_isUnit_principalMinor hg
  exact ⟨x, hx, cell hx.1 (units S).1,
    cell (mul_mem hx (elementaryGroup_le_gradedAut hg)).1 (units S).2⟩
theorem expAdUnit_mem_filtered {y} (nilpotent : H.ad A y ^ n = 0) (hy : ∀ i, y i ∈ J) :
    H.expAdUnit y ∈ H.parabolic A H.μ J := by
  have zero : Ideal.Quotient.mk J ∘ y = 0 := funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hy i)
  refine (map_mem_parabolic_iff J.mk_ker H.expAdUnit_mem_autGroup).1 ?_
  simp [H.map_expAdUnit_of_pow_eq_zero hA.isUnit_factorial_two_mul nilpotent, zero]
theorem translation_mem_filtered_iff : H.translation Z ∈ H.parabolic A H.μ J ↔ ∀ a, Z a ∈ J :=
  ⟨fun mem ↦ translationPart_translation hA (Z := Z) ▸ translationPart_mem mem.2,
    fun mem ↦ expAdUnit_mem_filtered hA ad_tangentVector_pow (tangentVector_apply_mem mem)⟩
theorem exists_translation_mul_eq (hq : q ∈ H.parabolic A (-H.μ)) :
    ∃ Z, ∃ m ∈ H.levi A H.μ, H.translation Z * m = q := by
  have inverse : q⁻¹ ∈ H.parabolic A (-H.μ) := inv_mem hq
  obtain ⟨Z, filtered⟩ := (exists_mul_translation_mem_filtered_iff hA inverse.1).2
    (isUnit_hasseInvariant_of_mem_opposite inverse)
  have levi : q⁻¹ * H.translation Z ∈ H.levi A H.μ :=
    parabolic_inf_parabolic_neg.le ⟨filtered, mul_mem inverse translation_mem_parabolic_neg⟩
  exact ⟨Z, _, inv_mem levi, by simp⟩
theorem exists_mul_translation_mem_of_mem_filtered (le : J ≤ Ring.jacobson A)
    (hg : g ∈ H.parabolic A H.μ J) :
    ∃ Z, (∀ a, Z a ∈ J) ∧ g * H.translation Z ∈ H.parabolic A H.μ := by
  obtain ⟨Z, moved⟩ := (exists_mul_translation_mem_filtered_iff hA hg.1).2
    (isUnit_hasseInvariant_of_mem_triangularMod le hg.2)
  exact ⟨Z, (translation_mem_filtered_iff hA).1
    ((mul_mem_cancel_left hg).1 (parabolic_bot_le moved)), moved⟩
theorem mk_mul_translation_injective (c : GL (Fin n) A) :
    Function.Injective fun Y : Fin d → A ↦ (↑(c * H.translation Y) : H.Flag A) := by
  intro Y Z same
  have triangular : H.translation (Z - Y) ∈ H.triangularMod H.μ ⊥ := by
    simpa [← inv_translation_mul_translation hA, mul_assoc] using QuotientGroup.eq.1 same
  simpa [translationPart_translation hA, sub_eq_zero, funext_iff, eq_comm] using
    translationPart_mem triangular
theorem comp_eq_of_map_eq {f : A →+* B} (same : g.map f = g'.map f)
    (left : g * H.translation Y ∈ H.parabolic A H.μ)
    (right : g' * H.translation Z ∈ H.parabolic A H.μ) : f ∘ Y = f ∘ Z :=
  mk_mul_translation_injective (hA.map f) (g.map f) <| Flag.eq_of_mem_filtered <| by
    simpa [same, map_translation hA] using map_mem_parabolic f (mul_mem (inv_mem left) right)
theorem mulVec_tangentVector_eq_of_flag_eq (f : A →+* B) {r} (hr : r ∈ H.levi B H.μ)
    (same : ((H.translation Y).map f : H.Flag B) = ↑(r * (H.translation Z).map f)) :
    r.1 *ᵥ f ∘ H.tangentVector Z = f ∘ H.tangentVector Y := by
  rw [map_translation hA, map_translation hA,
    mul_translation_eq_translation_mul (levi_le_parabolic_neg hr),
    QuotientGroup.mk_mul_of_mem _ (levi_le_parabolic hr).2] at same
  have eq : f ∘ Y = H.tangentBlock r.1 *ᵥ f ∘ Z :=
    mk_mul_translation_injective (hA.map f) 1 (by simpa)
  simp only [comp_tangentVector, mulVec_tangentVector (levi_le_parabolic_neg hr), eq]
end MinusculeChevalleyLattice
end
end

-- Lib.LFunction.Artin.Frobenius
section
open ArithmeticFunction IsDedekindDomain Module
namespace NumberField
variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]
section ActsAsPow
variable {L} {φ σ τ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)}
variable (G) in
theorem actsAsPow_arithFrobAt (R : Type*) [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Algebra R (𝓞 L)] [Finite G] [IsGaloisGroup G R (𝓞 L)]
    (norm_eq : Ideal.absNorm (Q.asIdeal.under R) = n) :
    ActsAsPow (arithFrobAt R G Q.asIdeal) n Q := by
  rw [← norm_eq, Ideal.absNorm_eq_natCard]
  exact IsArithFrobAt.arithFrobAt R G Q.asIdeal
variable (G) in
theorem exists_actsAsPow [Finite G] [IsGaloisGroup G K L] {v} (under : Q.under (𝓞 K) = v) :
    ∃ φ : G, ActsAsPow φ (Ideal.absNorm v.asIdeal) Q :=
  ⟨_, actsAsPow_arithFrobAt G (𝓞 K) congr(Ideal.absNorm ($under).asIdeal)⟩
omit [NumberField L] in
theorem ActsAsPow.mul_iff_mem_inertia (hφ : ActsAsPow φ n Q) :
    ActsAsPow (τ * φ) n Q ↔ τ ∈ Q.asIdeal.inertia G := by
  rw [Ideal.mem_inertia, (MulAction.surjective φ).forall]
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at hφ ⊢
  simp only [mul_smul, hφ]
theorem actsAsPow_conj_iff : ActsAsPow (τ * σ * τ⁻¹) n (τ • Q) ↔ ActsAsPow σ n Q := by
  rw [ActsAsPow, (MulAction.surjective τ).forall]
  simp [ActsAsPow, asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
variable (K) in
theorem inertia_eq_bot_of_not_dvd_discr [Finite G] [IsGaloisGroup G K L]
    (not_dvd : ¬(Q.p : ℤ) ∣ discr L) : Q.asIdeal.inertia G = ⊥ := by
  have unramified : Q.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr not_dvd
  rw [Ideal.ramificationIdx_tower (Q.asIdeal.under (𝓞 K)), mul_eq_one] at unramified
  rw [← Subgroup.card_eq_one, Q.card_inertia K G, unramified.2]
theorem ActsAsPow.dvd_of_pow_eq_absNorm [IsGaloisGroup G K L] {q f j : ℕ}
    (hσ : ActsAsPow σ (q ^ j) Q) (norm_eq : q ^ f = Ideal.absNorm (Q.under (𝓞 K)).asIdeal) :
    f ∣ j := by
  have hq : 1 < q := lt_of_pow_lt_pow_left₀ f q.zero_le <| by
    rw [one_pow, norm_eq]
    exact HeightOneSpectrum.one_lt_absNorm _
  set P := (Q.under (𝓞 K)).asIdeal
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 K ⧸ P)
  have pow_eq (x : 𝓞 K ⧸ P) : x ^ q ^ j = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    simpa [P, smul_algebraMap] using hσ (algebraMap (𝓞 K) (𝓞 L) x)
  have dvd := (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ P) (q ^ j - 1)).1 fun x => by
    rw [pow_sub x (Nat.one_le_pow _ _ hq.pos), pow_one, mul_inv_eq_one]
    exact Units.ext (pow_eq x)
  rwa [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, ← norm_eq,
    Nat.pow_sub_one_dvd_pow_sub_one_iff hq] at dvd
theorem ActsAsPow.exists_p_pow_eq_iff [IsGaloisGroup G K L] (hσ : ActsAsPow σ n Q) :
    (∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n := by
  obtain ⟨f, f_pos, norm_eq⟩ := exists_p_pow_eq (Q.under (𝓞 K))
  rw [HeightOneSpectrum.p_under] at norm_eq
  refine ⟨?_, fun ⟨j, eq⟩ => ⟨f * j, mul_pos f_pos j.pos, by rw [pow_mul, norm_eq, eq]⟩⟩
  rintro ⟨i, pos, rfl⟩
  obtain ⟨j, rfl⟩ : f ∣ i := hσ.dvd_of_pow_eq_absNorm norm_eq
  exact ⟨⟨j, Nat.pos_of_mul_pos_left pos⟩, by rw [pow_mul, norm_eq, PNat.mk_coe]⟩
end ActsAsPow
noncomputable def frobeniusVonMangoldt (σ : G) (n : ℕ) : ℝ :=
  ∑ᶠ Q ∈ {Q : HeightOneSpectrum (𝓞 L) | (∃ i > 0, Q.p ^ i = n) ∧ ActsAsPow σ n Q},
    Q.logNorm
theorem frobeniusVonMangoldt_nonneg (σ : G) (n : ℕ) : 0 ≤ frobeniusVonMangoldt L σ n :=
  finsum_nonneg fun Q => finsum_nonneg fun _ => Q.logNorm_pos.le
theorem frobeniusVonMangoldt_le (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n ≤ finrank ℚ L * Λ n :=
  finsum_logNorm_le fun _ => And.left
theorem frobeniusVonMangoldt_conj (σ τ : G) (n : ℕ) :
    frobeniusVonMangoldt L (τ * σ * τ⁻¹) n = frobeniusVonMangoldt L σ n := by
  rw [frobeniusVonMangoldt, frobeniusVonMangoldt, ← finsum_comp_equiv (MulAction.toPerm τ)]
  simp [actsAsPow_conj_iff]
variable (K) [IsGaloisGroup G K L]
open Classical in
theorem frobeniusVonMangoldt_eq_sum (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n =
    ∑ x ∈ primePowersOfNorm K n,
      ∑ Q ∈ (x.1.finite_setOf_under_eq L).toFinset with ActsAsPow σ n Q, Q.logNorm := by
  rw [frobeniusVonMangoldt, ← Finset.sum_biUnion ?disjoint]
  case disjoint =>
    refine fun x hx y hy ne => Finset.disjoint_left.2 fun Q hQx hQy => ?_
    have same_prime : x.1 = y.1 := by grind [Set.Finite.mem_toFinset]
    exact ne (injOn_fst_primePowersOfNorm n hx hy same_prime)
  refine finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ => ?_
  suffices ActsAsPow σ n Q → ((∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n) by simpa
  exact ActsAsPow.exists_p_pow_eq_iff
section Restriction
omit [NumberField K]
variable (G) [Finite G] (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L]
  [IsScalarTower K E L] (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ E]
  [IsGaloisGroup Γ K E]
omit [NumberField L] [NumberField E] in
theorem RingOfIntegers.algebraMap_restrictHom_smul (σ : G) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 L) (IsGaloisGroup.restrictHom G Γ K E L σ • x) =
      σ • algebraMap (𝓞 E) (𝓞 L) x :=
  RingOfIntegers.ext (IsGaloisGroup.algebraMap_restrictHom_smul G Γ K E L σ x)
omit [NumberField L] [NumberField E] in
theorem fixingSubgroup_le_ker_restrictHom :
    fixingSubgroup G (Set.range (algebraMap E L)) ≤ (IsGaloisGroup.restrictHom G Γ K E L).ker :=
  fun σ hσ => (IsGaloisGroup.faithful (G := Γ) (B := E) K).eq_of_smul_eq_smul fun x =>
    (algebraMap E L).injective (by simpa using hσ ⟨_, x, rfl⟩)
theorem map_restrictHom_inertia (Q : HeightOneSpectrum (𝓞 L)) :
    (Q.asIdeal.inertia G).map (IsGaloisGroup.restrictHom G Γ K E L) =
      (Q.under (𝓞 E)).asIdeal.inertia Γ := by
  let H := fixingSubgroup G (Set.range (algebraMap E L))
  have : IsGaloisGroup H E L := .of_isScalarTower G K L E
  have : Algebra.IsInvariant (𝓞 E) (𝓞 L) H :=
    (IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L).isInvariant
  apply Ideal.map_inertia_of_surjective _ H
  · exact IsGaloisGroup.restrictHom_surjective G Γ K E L
  · exact fixingSubgroup_le_ker_restrictHom K L G E Γ
  · exact RingOfIntegers.algebraMap_restrictHom_smul K L G E Γ
variable {L G} in
omit [NumberField L] [NumberField E] in
theorem ActsAsPow.restrictHom {σ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)} (hσ : ActsAsPow σ n Q) :
    ActsAsPow (IsGaloisGroup.restrictHom G Γ K E L σ) n (Q.under (𝓞 E)) := by
  intro x
  simpa [RingOfIntegers.algebraMap_restrictHom_smul] using hσ (algebraMap (𝓞 E) (𝓞 L) x)
end Restriction
end NumberField
end

-- Lib.Lie.Subalgebra.Simple
section
open Matrix MulAction Submodule
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
structure IsSimpleSubalgebra (𝔥 : Submodule K (Fin n → K)) :
    Prop extends L.IsSemisimpleSubalgebra 𝔥 where
  ne_bot : 𝔥 ≠ ⊥
  eq_bot_or_eq : ∀ V : Submodule K _, V.IsIdeal 𝔥 → V = ⊥ ∨ V = 𝔥
structure IsSimpleIdeal (𝔩 𝔥 : Submodule K (Fin n → K)) :
    Prop extends L.IsSimpleSubalgebra 𝔥, 𝔥.IsIdeal 𝔩
variable {L} {𝔥 𝔨 𝔩 V : Submodule K (Fin n → K)} {μ a : Fin n → K} {g : GL (Fin n) K}
theorem IsHom.map_centralizer_le {m : ℕ} {L' : LieLattice m} {φ} (hom : L.IsHom L' φ) :
    V.centralizer.map φ.mulVecLin ≤ (V.map φ.mulVecLin).centralizer := by
  grw [le_transporter, hom.bracket_map, le_transporter.1 le_rfl, Submodule.map_bot]
theorem mulVec_sub_mem_centralizer {ν} (hg : g ∈ L.elementaryGroup 𝔥)
    (acts : ν - μ ∈ 𝔥.centralizer) : g.1 *ᵥ ν - g.1 *ᵥ μ ∈ 𝔥.centralizer := by
  rwa [← mulVec_sub, mulVec_eq_self_of_mem_centralizer hg acts]
theorem conj_proj {L' : LieLattice n} (hg : L.IsHom L' g.1) (V : Submodule K (Fin n → K)) :
    ConjAct.toConjAct g • L.proj V = L'.proj (V.map g.1.mulVecLin) :=
  (Units.mul_inv_eq_iff_eq_mul g).2 <| semiconjBy_orthogonalProj one_ne_zero
    ((hg.transpose_mul_killing_mul g.isUnit).trans (one_smul ..).symm) rfl
theorem commute_proj (hg : g ∈ L.autGroup K) (keeps : V ≤ V.comap g.1.mulVecLin) :
    Commute g.1 (L.proj V) :=
  (Units.mul_inv_eq_iff_eq_mul g).1 <|
    (conj_proj hg V).trans (by rw [map_mulVecLin_eq_self_of_mapsTo keeps])
theorem commute_expAdUnit_proj (ha : a ∈ V.normalizer) : Commute (L.expAdUnit a).1 (L.proj V) :=
  commute_proj expAdUnit_mem_autGroup
    (mulVec_mem_of_mem_elementaryGroup le_rfl (expAdUnit_mem_elementaryGroup ha))
namespace IsSemisimpleSubalgebra
variable (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
include h𝔥
theorem eq_zero_of_mem_centralizer (mem : μ ∈ 𝔥) (central : μ ∈ 𝔥.centralizer) : μ = 0 :=
  h𝔥.disjoint_centralizer.le_bot ⟨mem, central⟩
theorem orthogonalProj_eq_of_sub_mem_centralizer {ν} (mem : ν ∈ 𝔥)
    (central : μ - ν ∈ 𝔥.centralizer) : L.proj 𝔥 *ᵥ μ = ν :=
  h𝔥.nondegenerate.orthogonalProj_eq_iff.2 ⟨mem, h𝔥.centralizer_le_killingPerp central⟩
theorem proj_eq_zero (central : μ ∈ 𝔥.centralizer) : L.proj 𝔥 *ᵥ μ = 0 :=
  h𝔥.nondegenerate.orthogonalProj_eq_zero_iff.2 (h𝔥.centralizer_le_killingPerp central)
variable (normalizes : μ ∈ 𝔥.normalizer)
include normalizes
theorem sub_proj_mem_centralizer : μ - L.proj 𝔥 *ᵥ μ ∈ 𝔥.centralizer :=
  L.sub_proj_mem_centralizer h𝔥.nondegenerate normalizes h𝔥.ad_mem
theorem exists_sub_mem_centralizer : ∃ ν ∈ 𝔥, μ - ν ∈ 𝔥.centralizer :=
  ⟨_, orthogonalProj_mem μ, h𝔥.sub_proj_mem_centralizer normalizes⟩
theorem mem_centralizer_of_proj_eq_zero (zero : L.proj 𝔥 *ᵥ μ = 0) : μ ∈ 𝔥.centralizer := by
  simpa [zero] using h𝔥.sub_proj_mem_centralizer normalizes
theorem proj_mulVec_lie (x : Fin n → K) : L.proj 𝔥 *ᵥ ⁅μ, x⁆ = ⁅L.proj 𝔥 *ᵥ μ, L.proj 𝔥 *ᵥ x⁆ :=
  (orthogonalProj_ad_comm normalizes x).trans <|
    lie_eq_of_sub_mem_centralizer (h𝔥.sub_proj_mem_centralizer normalizes) (orthogonalProj_mem x)
theorem mem_centralizer_of_lie_mem (keeps : V ≤ 𝔥.normalizer) (free : Disjoint 𝔥 V.centralizer)
    (brackets : ∀ a ∈ V, ⁅a, μ⁆ ∈ 𝔥.centralizer) : μ ∈ 𝔥.centralizer := by
  have commutes : L.proj 𝔥 *ᵥ μ ∈ V.centralizer := mem_centralizer_iff.2 fun a ha ↦ by
    rw [← orthogonalProj_ad_comm (keeps ha)]
    exact h𝔥.proj_eq_zero (brackets a ha)
  exact h𝔥.mem_centralizer_of_proj_eq_zero normalizes
    (free.le_bot ⟨orthogonalProj_mem μ, commutes⟩)
omit normalizes
theorem le_sup_inf_centralizer (ideal : 𝔥.IsIdeal V) : V ≤ 𝔥 ⊔ V ⊓ 𝔥.centralizer := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ ideal.le,
    ← normalizer_eq_sup_centralizer h𝔥.nondegenerate h𝔥.ad_mem]
  exact le_inf ideal.normalizes le_rfl
theorem normalizer_le_of_isIdeal (hV : V.IsIdeal 𝔥) : 𝔥.normalizer ≤ V.normalizer :=
  (normalizer_eq_sup_centralizer h𝔥.nondegenerate h𝔥.ad_mem).trans_le
    (sup_centralizer_le_normalizer hV.normalizes hV.le)
theorem isIdeal_trans {U} (hV : V.IsIdeal 𝔥) (ideal : 𝔥.IsIdeal U) : V.IsIdeal U :=
  ⟨hV.le.trans ideal.le, ideal.normalizes.trans (h𝔥.normalizer_le_of_isIdeal hV)⟩
end IsSemisimpleSubalgebra
theorem IsSimpleSubalgebra.le_of_not_disjoint (h𝔥 : L.IsSimpleSubalgebra 𝔥)
    (stable : 𝔥 ≤ V.normalizer)
    (meets : ¬ Disjoint 𝔥 V) : 𝔥 ≤ V :=
  inf_eq_left.1 <|
    (h𝔥.eq_bot_or_eq _ (h𝔥.ad_mem.isIdeal_inf stable)).resolve_left (mt disjoint_iff.2 meets)
theorem IsSimpleSubalgebra.not_le_centralizer (h𝔥 : L.IsSimpleSubalgebra 𝔥) : ¬ 𝔥 ≤ 𝔥.centralizer :=
  mt h𝔥.disjoint_centralizer.eq_bot_of_le h𝔥.ne_bot
theorem IsSimpleIdeal.le_of_not_le_centralizer (h𝔥 : L.IsSimpleIdeal 𝔩 𝔥) (hV : V.IsIdeal 𝔩)
    (moves : ¬ V ≤ 𝔥.centralizer) : 𝔥 ≤ V :=
  h𝔥.le_of_not_disjoint (h𝔥.le.trans hV.normalizes) fun disjoint ↦ moves fun a ha ↦
    mem_centralizer_iff'.2 fun b hb ↦ disjoint.le_bot
      ⟨h𝔥.normalizes (hV.le ha) b hb, lie_mem_comm.1 (hV.normalizes (h𝔥.le hb) a ha)⟩
theorem IsSimpleIdeal.trans (h𝔥 : L.IsSimpleIdeal V 𝔥) (hV : L.IsSemisimpleSubalgebra V)
    (ideal : V.IsIdeal 𝔩) : L.IsSimpleIdeal 𝔩 𝔥 :=
  ⟨h𝔥.toIsSimpleSubalgebra, hV.isIdeal_trans h𝔥.toIsIdeal ideal⟩
theorem IsSimpleIdeal.le_centralizer (h𝔥 : L.IsSimpleIdeal 𝔩 𝔥) (h𝔨 : L.IsSimpleIdeal 𝔩 𝔨)
    (ne : 𝔨 ≠ 𝔥) : 𝔨 ≤ 𝔥.centralizer :=
  by_contra fun moves ↦ ne <| le_antisymm
    (h𝔨.le_of_not_le_centralizer h𝔥.toIsIdeal (mt le_transporter_comm.1 moves))
    (h𝔥.le_of_not_le_centralizer h𝔨.toIsIdeal moves)
variable [CharZero K]
namespace IsSemisimpleSubalgebra
variable (h𝔩 : L.IsSemisimpleSubalgebra 𝔩)
include h𝔩
theorem le_of_forall_isSimpleIdeal (le : ∀ 𝔥, L.IsSimpleIdeal 𝔩 𝔥 → 𝔥 ≤ V) : 𝔩 ≤ V := by
  induction 𝔩 using WellFoundedLT.induction with | _ 𝔩 ih => ?_
  have proper {U} (hU : IsIdeal U 𝔩) (ne : U ≠ 𝔩) : U ≤ V := ih U (hU.le.lt_of_ne ne)
    (h𝔩.of_isIdeal hU) fun 𝔥 h𝔥 ↦ le 𝔥 (h𝔥.trans (h𝔩.of_isIdeal hU) hU)
  by_contra not_le
  obtain ⟨U, hU, ne_bot, ne⟩ : ∃ U, IsIdeal U 𝔩 ∧ U ≠ ⊥ ∧ U ≠ 𝔩 := by
    contrapose! not_le with simple
    obtain rfl | ne := eq_or_ne 𝔩 ⊥
    · exact bot_le
    · exact le 𝔩 ⟨⟨h𝔩, ne, fun U hU ↦ or_iff_not_imp_left.2 (simple U hU)⟩, le_rfl, h𝔩.ad_mem⟩
  have ideal : (𝔩 ⊓ U.centralizer).IsIdeal 𝔩 :=
    h𝔩.ad_mem.isIdeal_inf (hU.normalizes.trans normalizer_le_normalizer_centralizer)
  have rest : 𝔩 ⊓ U.centralizer ≤ V := proper ideal fun eq ↦
    ne_bot (h𝔩.eq_bot_of_le_centralizer hU (hU.le.trans (inf_eq_left.1 eq)))
  exact not_le (((h𝔩.of_isIdeal hU).le_sup_inf_centralizer hU).trans (sup_le (proper hU ne) rest))
theorem finite_ideals : {V | IsIdeal V 𝔩}.Finite := by
  have simple : {𝔥 | L.IsSimpleIdeal 𝔩 𝔥}.Finite := WellFoundedGT.finite_of_sSupIndep fun 𝔥 h𝔥 ↦
    h𝔥.disjoint_centralizer.mono_right (sSup_le fun 𝔨 h𝔨 ↦ h𝔥.le_centralizer h𝔨.1 h𝔨.2)
  refine (simple.finite_subsets.image sSup).subset fun V ideal ↦ ?_
  have hV := h𝔩.of_isIdeal ideal
  let 𝒮 := {𝔥 | L.IsSimpleIdeal V 𝔥}
  exact ⟨𝒮, fun 𝔥 h𝔥 ↦ h𝔥.trans hV ideal, le_antisymm (sSup_le fun 𝔥 (h𝔥 : 𝔥 ∈ 𝒮) ↦ h𝔥.le)
    (hV.le_of_forall_isSimpleIdeal fun 𝔥 (h𝔥 : 𝔥 ∈ 𝒮) ↦ le_sSup h𝔥)⟩
theorem eq_zero_of_forall_isSimpleIdeal (mem : a ∈ 𝔩)
    (kills : ∀ 𝔥, L.IsSimpleIdeal 𝔩 𝔥 → a ∈ 𝔥.centralizer) : a = 0 :=
  h𝔩.eq_zero_of_mem_centralizer mem
    (h𝔩.le_of_forall_isSimpleIdeal (V := (L.ad K a).mulVecLin.ker) kills)
theorem map {m : ℕ} {L' : LieLattice m} {φ : Matrix (Fin m) (Fin n) K} (hom : L.IsHom L' φ) :
    L'.IsSemisimpleSubalgebra (𝔩.map φ.mulVecLin) := by
  let W := 𝔩.map φ.mulVecLin
  have perfect : ⁅W, W⁆ = W := by rw [hom.bracket_map, h𝔩.perfect]
  let I := 𝔩 ⊓ (L'.killingPerp W).comap φ.mulVecLin
  have ideal : I.IsIdeal 𝔩 := h𝔩.ad_mem.isIdeal_inf fun a ha ↦ comap_transporter_le hom.mulVec_lie
    fun _ ↦ lie_mem_killingPerp (lie_le_iff.1 perfect.le _ ⟨a, ha, rfl⟩)
  let R := W ⊓ L'.killingPerp W
  have radical : ⁅R, R⁆ = R := by
    rw [show R = I.map φ.mulVecLin from map_inf_eq_map_inf_comap, hom.bracket_map,
      (h𝔩.of_isIdeal ideal).perfect]
  have zero : R = ⊥ :=
    eq_bot_of_le_killingPerp radical (inf_le_right.trans (killingPerp_antitone inf_le_left))
  exact ⟨perfect, disjoint_iff.2 zero⟩
theorem exists_lie_eq_self (hL : L.IsKilling) (ha : a ∈ 𝔩) (nilpotent : IsNilpotent (L.ad K a)) :
    ∃ x ∈ 𝔩, ⁅x, a⁆ = a := by
  obtain ⟨c, eigen⟩ : ∃ c, ⁅a, c⁆ = a := exists_lie_eq_of_killing_eq_zero hL fun b hb ↦
    killing_eq_zero_of_isNilpotent nilpotent (lie_eq_zero_comm.1 hb)
  refine ⟨L.proj 𝔩 *ᵥ -c, orthogonalProj_mem _, ?_⟩
  rw [← lie_skew, ← orthogonalProj_ad_comm (h𝔩.ad_mem a ha), lie_neg, eigen, mulVec_neg, neg_neg,
    h𝔩.nondegenerate.orthogonalProj_eq_self_iff.2 ha]
end IsSemisimpleSubalgebra
variable {n' : ℕ} {L' : LieLattice n'} {φ : Matrix (Fin n') (Fin n) K} (hom : L.IsHom L' φ)
  (hL : L.IsKilling)
include hom hL
theorem IsHom.isNilpotent_ad {x : Fin n → K} (nilpotent : IsNilpotent (L.ad K x)) :
    IsNilpotent (L'.ad K (φ *ᵥ x)) := by
  obtain ⟨h, -, eq⟩ := hL.isSemisimpleSubalgebra_top.exists_lie_eq_self hL trivial nilpotent
  exact isNilpotent_ad_of_lie_eq_smul (h := φ *ᵥ h) one_ne_zero (by simp [← hom.mulVec_lie, eq])
theorem IsHom.exists_mem_elementaryGroup (hg : g ∈ L.elementaryGroup V) :
    ∃ g' ∈ L'.elementaryGroup (V.map φ.mulVecLin), g'.1 * φ = φ * g.1 := by
  refine elementaryGroup_induction (motive := fun g =>
    ∃ g' ∈ L'.elementaryGroup (V.map φ.mulVecLin), g'.1 * φ = φ * g.1)
    ?_ ⟨1, one_mem _, by simp⟩ ?_ hg
  · intro x hx nilpotent
    exact ⟨_, expAdUnit_mem_elementaryGroup ⟨x, hx, rfl⟩,
      expAdUnit_mul_eq_mul (hom.isNilpotent_ad hL nilpotent) nilpotent (hom x).symm⟩
  · rintro g k ⟨g', g_mem, g_eq⟩ ⟨k', k_mem, k_eq⟩
    exact ⟨_, mul_mem g_mem k_mem, by simp [← Matrix.mul_assoc φ, ← g_eq, Matrix.mul_assoc, k_eq]⟩
theorem IsHom.mulVec_mem_orbit {x x' : Fin n → K}
    (conj : x' ∈ orbit (L.elementaryGroup V) x) {U} (le : V.map φ.mulVecLin ≤ U) :
    φ *ᵥ x' ∈ orbit (L'.elementaryGroup U) (φ *ᵥ x) := by
  obtain ⟨⟨g, hg⟩, rfl : g.1 *ᵥ x = x'⟩ := conj
  obtain ⟨g', hg', eq⟩ := hom.exists_mem_elementaryGroup hL hg
  exact ⟨⟨g', elementaryGroup_mono le hg'⟩, show g'.1 *ᵥ _ = _ by simp [eq]⟩
end LieLattice
end
end

-- Lib.Lie.Semisimple.Jordan
section
abbrev sourceTypeUp0488.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix Module.End
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {a b x : Fin n → K}
variable (L) in
abbrev kerAd (a : Fin n → K) : Submodule K (Fin n → K) := LinearMap.ker (L.ad K a).mulVecLin
theorem mem_kerAd : x ∈ L.kerAd a ↔ ⁅a, x⁆ = 0 := Iff.rfl
theorem mem_kerAd_comm : x ∈ L.kerAd a ↔ a ∈ L.kerAd x := lie_eq_zero_comm
theorem kerAd_le_of_mem_adjoin (mem : L.ad K x ∈ Algebra.adjoin K {L.ad K a}) :
    L.kerAd a ≤ L.kerAd x := fun z hz ↦ by
  obtain ⟨c, eq : c • z = ⁅x, z⁆⟩ := Submodule.mem_span_singleton.1 <|
    mulVec_mem_of_mem_adjoin_singleton mem (by simp [Submodule.mem_span_singleton, mem_kerAd.1 hz])
      z (Submodule.mem_span_singleton_self z)
  have commute : Commute (L.ad K z) (L.ad K x) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute mem (commute_ad_of_lie_eq_zero hz).symm
  have twice : 0 = ⁅x, -⁅x, z⁆⁆ := by
    simpa only [← mulVec_mulVec, ad_mulVec, lie_skew, lie_self, lie_zero] using congr($commute *ᵥ x)
  simpa [mem_kerAd, ← eq] using twice
variable [CharZero K] (hL : L.IsKilling)
include hL
theorem IsKilling.commute_ad_iff : Commute (L.ad K a) (L.ad K b) ↔ ⁅a, b⁆ = 0 := by
  rw [← (hL.ad_injective K).eq_iff, ad_lie, map_zero, sub_eq_zero, commute_iff_eq]
theorem IsKilling.exists_isBoundedGrading [IsAlgClosed K]
    (semisimple : IsSemisimple (L.ad K a).mulVecLin) : ∃ h, L.IsBoundedGrading (8 ^ n) h ∧
      Algebra.adjoin K {L.ad K h} = Algebra.adjoin K {L.ad K a} ∧ L.kerAd h = L.kerAd a := by
  classical
  have split := semisimple.isDiagonalizable
  obtain ⟨P, d, a_eq : L.ad K a = conjDiagonal P d⟩ := split.exists_eq_conjDiagonal
  obtain ⟨k, le, injOn, additive⟩ := (Finset.univ.image d).freiman_rectification
  obtain ⟨h, h_eq⟩ : ∃ h, L.ad K h = conjDiagonal P (k <| d ·) := by
    simpa only [a_eq, applyFun_conjDiagonal] using! hL.exists_ad_eq_applyFun split (φ := (k ·))
      (by simpa [a_eq, ← Int.cast_add] using additive)
  have bounded (i) : |k (d i)| ≤ 8 ^ n := by
    grw [le _ (by simp), Finset.card_image_le, Finset.card_fin]
    simp
  have h_mem : L.ad K h ∈ Algebra.adjoin K {L.ad K a} := by
    rw [a_eq, h_eq]
    exact conjDiagonal_mem_adjoin P fun _ _ eq ↦ congr(k $eq)
  have a_mem : L.ad K a ∈ Algebra.adjoin K {L.ad K h} := by
    rw [a_eq, h_eq]
    exact conjDiagonal_mem_adjoin P fun _ _ eq ↦ injOn (by simp) (by simp) (Int.cast_injective eq)
  exact ⟨h, isGradingElement_of_ad_eq h_eq (by simpa [abs_le] using bounded),
    (Algebra.adjoin_singleton_le h_mem).antisymm (Algebra.adjoin_singleton_le a_mem),
    (kerAd_le_of_mem_adjoin a_mem).antisymm (kerAd_le_of_mem_adjoin h_mem)⟩
local instance (priority := 100) srcUp04881 : sourceTypeUp0488 (@LieRing.ofAssociativeRing) := @LieRing.ofAssociativeRing
open Polynomial in
theorem IsKilling.exists_eq_isSemisimple_add_isNilpotent (a : Fin n → K) : ∃ s x, a = s + x ∧
    IsSemisimple (L.ad K s).mulVecLin ∧ IsNilpotent (L.ad K x) ∧
    L.ad K x ∈ Algebra.adjoin K {L.ad K a} ∧ ⁅x, a⁆ = 0 := by
  let ρ := LieAlgebra.ad K (Fin n → K)
  have injective : Function.Injective ρ := toLinAlgEquiv'.injective.comp (hL.ad_injective K)
  obtain ⟨N, N_mem, S, S_mem, nilpotent, semisimple, sum⟩ := (ρ a).exists_isNilpotent_isSemisimple
  have commute : Commute N S := setLike_mul_comm N_mem S_mem
  let D := LieAlgebra.ad K (Module.End K (Fin n → K))
  have restricts (q : K[X]) (v) : ρ (aeval (L.ad K a) q *ᵥ v) = aeval (D (ρ a)) q (ρ v) := by
    simpa only [aeval_mulVecLin] using! apply_aeval (T := ρ.toLinearMap)
      (f := (L.ad K a).mulVecLin) (g := D (ρ a)) (ρ.map_lie a) q v
  obtain ⟨p, hp : aeval (D (ρ a)) p = D N⟩ := Algebra.adjoin_mem_exists_aeval K _
    (sum ▸ LieAlgebra.ad_mem_adjoin_of_isNilpotent commute nilpotent semisimple)
  have acts_N (v) : ρ (aeval (L.ad K a) p *ᵥ v) = ⁅N, ρ v⁆ := (restricts p v).trans congr($hp _)
  obtain ⟨x, ad_eq⟩ := exists_ad_eq (δ := aeval (L.ad K a) p) (hL.isUnit_killing K)
    Submodule.span_univ fun v _ w _ ↦ injective (by simp [acts_N])
  have polynomial : L.ad K x ∈ Algebra.adjoin K {L.ad K a} := ad_eq ▸ aeval_mem_adjoin_singleton K _
  obtain ⟨k, zero : D N ^ k = 0⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) nilpotent
  have nilpotent_x : L.ad K x ^ k = 0 := ext_iff_mulVec.2 fun v ↦ injective <| by
    simpa [ad_eq, hp, zero] using restricts (p ^ k) v
  have acts_S (v) : ρ ⁅a - x, v⁆ = ⁅S, ρ v⁆ := by
    rw [sub_lie, map_sub, ρ.map_lie, ← ad_mulVec, ad_eq, acts_N, sum, add_lie, add_sub_cancel_left]
  have semisimple_rest : IsSemisimple (ρ (a - x)) :=
    .of_injective (T := ρ.toLinearMap) (g := D S) injective acts_S
      (LieAlgebra.ad_isSemisimple_of_isSemisimple semisimple)
  exact ⟨a - x, x, (sub_add_cancel ..).symm, semisimple_rest, ⟨k, nilpotent_x⟩, polynomial,
    kerAd_le_of_mem_adjoin polynomial (lie_self a)⟩
end LieLattice
end

-- Lib.Hermitian.ArithmeticGroup.Reduction
section
open Matrix
noncomputable section
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
def siegelSet (P : GL (Fin n) ℤ) (C : ℝ) : Set (Fin n → ℝ) :=
  {y ∈ D.domain | ((D.hodgeForm y).gramCols P.1).IsWeaklyReduced C}
variable {D} {x y : Fin n → ℝ} {P P' : GL (Fin n) ℤ} {C : ℝ} {σ : GrowthScale} {s : ℕ}
theorem mem_siegelSet_one_iff :
    y ∈ D.siegelSet 1 C ↔ y ∈ D.domain ∧ (D.hodgeForm y).IsWeaklyReduced C := by
  simp [siegelSet, gramCols_one]
theorem siegelSet_mono {C' : ℝ} (le : C ≤ C') : D.siegelSet P C ⊆ D.siegelSet P C' :=
  fun _ ⟨mem, reduced⟩ ↦ ⟨mem, reduced.mono le⟩
variable (D) in
def SiegelSetCovers (Γ : Subgroup D.aut) (b : ℕ) : Prop :=
  ∀ ⦃y⦄, y ∈ D.domain → ∃ γ ∈ Γ, γ • y ∈ D.siegelSet 1 b
theorem SiegelSetCovers.mono {Γ b b'} (covers : D.SiegelSetCovers Γ b) (le : b ≤ b') :
    D.SiegelSetCovers Γ b' :=
  fun _ hy ↦ (covers hy).imp fun _ ↦ .imp_right (siegelSet_mono (mod_cast le) ·)
theorem smul_mem_siegelSet_iff {D' : HermitianDatum n} {Q : GL (Fin n) ℤ}
    (hQ : D'.IsMorphism D (Q.1.map (↑))) :
    Q • y ∈ D.siegelSet (Q * P) C ↔ y ∈ D'.siegelSet P C := by
  have hodge : (D.hodgeForm (Q • y)).gramCols Q.1 = D'.hodgeForm y :=
    hQ.isHom.transpose_mul_hodgeForm_mul (isUnit_map_intCast ..)
  simp [siegelSet, gramCols_mul, hodge, hQ.domain_eq]
theorem act_mem_siegelSet_iff (γ : D.aut) :
    γ • y ∈ D.siegelSet (γ * P) C ↔ y ∈ D.siegelSet P C :=
  smul_mem_siegelSet_iff (isRealAut_coe γ).toIsMorphism
theorem exists_eventually_mem_siegelSet (dim : n ≤ σ.dim s) (hy : y ∈ D.domain) :
    ∃ P, ∀ᶠ w in nhdsWithin y D.domain, w ∈ D.siegelSet P (σ (s + 5)) := by
  obtain ⟨P, reduced⟩ := (posDef_hodgeForm hy).exists_isWeaklyReduced
  have continuous : Continuous fun w => (D.hodgeForm w).gramCols P.1 :=
    (continuous_const.mul D.continuous_hodgeForm).mul continuous_const
  have near := (continuous.tendsto y).eventually reduced.eventually
  refine ⟨P, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds near] with w hw weak
  have posDef := (posDef_hodgeForm hw).gramCols P
  exact ⟨hw, (weak posDef).mono (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))⟩
theorem exists_mem_siegelSet (dim : n ≤ σ.dim s) (hy : y ∈ D.domain) :
    ∃ P, y ∈ D.siegelSet P (σ (s + 5)) :=
  (exists_eventually_mem_siegelSet dim hy).imp fun _ near => near.self_of_nhdsWithin hy
variable (dim : n ≤ σ.dim s) (hy : y ∈ D.siegelSet P (σ s))
include dim hy
theorem abs_le_of_adjoint (hx : x ∈ D.siegelSet P' C) {A B : Matrix (Fin n) (Fin n) ℤ}
    (adjoint : (A.map (↑))ᵀ * D.hodgeForm y = D.hodgeForm x * B.map (↑)) {T : ℝ}
    (trace_le : trace (R := ℝ) (A.map (↑) * B.map (↑)) ≤ T) (i j) :
    |((P⁻¹.1 * A * P'.1) i j : ℝ)| ≤ σ (s + 4) * C * T := by
  let A' := P⁻¹.1 * A * P'.1
  let B' := P'⁻¹.1 * B * P.1
  have adjoint' := calc (A'.map (↑))ᵀ * (D.hodgeForm y).gramCols P.1
    _ = (P'.1.map (↑))ᵀ * ((A.map (↑))ᵀ * D.hodgeForm y) * P.1.map (↑) := by
      simp only [A', gramCols, ← mul_assoc, ← transpose_mul, ← map_mul_intCast, P.mul_inv, one_mul]
    _ = (D.hodgeForm x).gramCols P'.1 * B'.map (↑) := by
      simp only [B', adjoint, gramCols, mul_assoc, ← map_mul_intCast, P'.mul_inv_cancel_left]
  have trace_le' : trace (R := ℝ) (A'.map (↑) * B'.map (↑)) ≤ T := by
    rw [map_mul_intCast _ P.1, ← mul_assoc, trace_mul_comm]
    simpa [A', ← map_mul_intCast, mul_assoc, -coe_units_inv] using trace_le
  exact hy.2.abs_le_of_adjoint (by simpa) hx.2 adjoint' trace_le' i j
theorem mem_siegelSet_mul (hx : x ∈ D.siegelSet P (σ s)) (reduced : y ∈ D.siegelSet P' C)
    (hC : 0 ≤ C) : x ∈ D.siegelSet P' (C * σ (s + 6)) := by
  have entry_le (i j) : |((P⁻¹.1 * P'.1) i j : ℝ)| ≤ σ (s + 4) * C * n := by
    simpa using abs_le_of_adjoint dim hy reduced (A := 1) (B := 1) (adjoint := by simp)
      (trace_le := by simp) i j
  have weak : ((D.hodgeForm x).gramCols P'.1).IsWeaklyReduced (n * (σ (s + 4) * C * n) * σ s) := by
    simpa [← gramCols_mul, -coe_units_inv] using hx.2.gramCols (P := P⁻¹ * P') entry_le
  refine ⟨hx.1, weak.mono ?_⟩
  calc (n * (σ (s + 4) * C * n) * σ s : ℝ)
    _ = C * (n * n * σ s * σ (s + 4)) := by ring
    _ ≤ C * σ (s + 6) := mul_le_mul_of_nonneg_left (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))) hC
omit dim hy
variable (D) in
theorem exists_finset_periodPoints_lie_eq_zero : ∃ Z : Finset (Fin n → ℝ),
    Z.card ≤ 3 ^ n ∧ ∀ z ∈ D.periodPoints, ⁅D.base, z⁆ = 0 → z ∈ Z := by
  let Z := {z ∈ D.periodPoints | ⁅D.base, z⁆ = 0}
  have commute (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) :
      ⁅hodgeCocharacter z, hodgeCocharacter w⁆ = 0 := by
    have real : ⁅z, w⁆ = 0 := D.eq_zero_of_lie_eq_zero_of_mem_tangent D.base_mem hz.1
      (by rw [leibniz_lie, hz.2, hw.2, zero_lie, lie_zero, add_zero]) lie_mem_tangent
    simp [hodgeCocharacter_apply, ← LieLattice.ofReal_comp_lie, real]
  obtain ⟨𝒮, card_le, mem_iff⟩ := D.isKilling.exists_finset_isBoundedGrading_card_le
    (S := hodgeCocharacter '' Z) (by simpa only [Set.forall_mem_image]) 1
  refine ⟨𝒮.image (-Complex.im ∘ ·), Finset.card_image_le.trans card_le, fun z hz zero ↦ ?_⟩
  have mem : hodgeCocharacter z ∈ 𝒮 := mem_iff.2
    ⟨⟨z, ⟨hz, zero⟩, rfl⟩, D.isBoundedGrading_one_iff.2 (D.ad_hodgeCocharacter_pow_three hz)⟩
  exact Finset.mem_image.2 ⟨_, mem, funext (by simp [hodgeCocharacter_apply])⟩
variable {R : Type} [CommRing R] (f : R →+* ℝ) {K : Subgroup (GL (Fin n) R)}
theorem relIndex_autGroup_mem_Icc (hK : ∀ g, g ∈ K ↔ D.IsRealAut (g.map f).1) :
    K.relIndex (D.autGroup R) ∈ Set.Icc 1 (3 ^ n) := by
  obtain ⟨Z, card_le, mem_Z⟩ := D.exists_finset_periodPoints_lie_eq_zero
  let ρ : D.autGroup R →* GL (Fin n) ℝ := (GeneralLinearGroup.map f).comp (D.autGroup R).subtype
  have aut (g) : D.IsAutomorphism (ρ g).1 := ⟨Units.isUnit _, LieLattice.IsHom.map g.2 f⟩
  have meets (g) : ∃ w ∈ D.domain, ρ g • w ∈ Z := by
    have period (g) {w} (hw : w ∈ D.domain) : ρ g • w ∈ D.periodPoints :=
      (aut g).isHom.mulVec_mem_periodPoints (mem_periodPoints hw) (aut g).isUnit
    have lie (u v : Fin n → ℝ) : ρ g • ⁅u, v⁆ = ⁅ρ g • u, ρ g • v⁆ :=
      (aut g).isHom.mulVec_lie u v
    obtain ⟨w, hw, commute⟩ := exists_lie_eq_zero (period g⁻¹ base_mem_domain)
    exact ⟨w, hw, mem_Z _ (period g hw) (by simpa [lie] using congr(ρ g • $commute))⟩
  choose w hw mem using meets
  refine Subgroup.index_mem_Icc_of_mem_finset card_le mem fun a b eq ↦ ?_
  have moved : ρ (b⁻¹ * a) • w a ∈ D.domain := by
    simpa [mul_smul, eq] using hw b
  exact (hK _).2 (isRealAut_of_mulVec_mem (aut (b⁻¹ * a)) (hw a) moved)
theorem exists_finset_small_bases (dim_le : n ≤ σ.dim s)
    (hK : ∀ g, g ∈ K ↔ D.IsRealAut (g.map f).1) (H : Subgroup K) [H.FiniteIndex] {α Ω : Type}
    {A : Set α} {P : α → GL (Fin n) R}
    (small : ∀ a ∈ A, ∃ L : LieLattice n, L.IsHom D.toLieLattice (P a).1 ∧ L.SizeLE (σ s))
    {mark : α → Ω} {T : Finset Ω} (mem : ∀ a ∈ A, mark a ∈ T) :
    ∃ S : Finset α, ↑S ⊆ A ∧ S.card ≤ σ (s + 6) * H.index * T.card ∧
      ∀ a ∈ A, ∃ b ∈ S, ∃ γ ∈ H, γ * P a = P b ∧ mark b = mark a := by
  have : Nonempty (LieLattice n) := ⟨D.toLieLattice⟩
  choose! L hom size using small
  obtain ⟨M, card_M, mem_M⟩ :=
    Matrix.exists_finset_card_le_forall_mem_of_natAbs_le (ι := Fin n) (σ := σ) (s := s) (by simpa)
  let types := (Fintype.piFinset fun _ : Fin n ↦ M) ×ˢ T
  have maps : A.MapsTo (fun a ↦ ((L a).c, mark a)) types := fun a ha ↦ by
    simpa [types] using ⟨fun i ↦ mem_M _ ((size a ha).natAbs_le i), mem a ha⟩
  have aut (a) (ha : a ∈ A) (b) (hb : b ∈ A) (constants : (L b).c = (L a).c) :
      P b * (P a)⁻¹ ∈ D.autGroup R := by
    have lattice : L b = L a := by
      revert constants
      cases L b
      cases L a
      intro h
      cases h
      rfl
    exact (lattice ▸ hom b hb).mul ((hom a ha).of_mul_eq_one (P a).mul_inv)
  have in_K : (H.map K.subtype).relIndex K ∈ Set.Icc 1 H.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      H.comap_map_eq_self_of_injective K.subtype_injective]
    exact ⟨H.index_pos, le_rfl⟩
  have index : (H.map K.subtype).relIndex (D.autGroup R) ∈ Set.Icc 1 (H.index * 3 ^ n) :=
    Subgroup.relIndex_mem_Icc_trans in_K (relIndex_autGroup_mem_Icc f hK)
  obtain ⟨S, subset, card_le, represents⟩ := Subgroup.exists_finset_smul_eq index P maps
    fun a ha b hb same ↦ ⟨⟨_, aut a ha b hb congr($same.1)⟩, inv_mul_cancel_right ..⟩
  refine ⟨S, subset, ?_, fun a ha ↦ ?_⟩
  · calc S.card ≤ types.card * (H.index * 3 ^ n) := card_le
      _ = M.card ^ n * 3 ^ n * H.index * T.card := by simp [types, mul_assoc, mul_comm]
      _ ≤ σ (s + 6) * H.index * T.card := by grw [show M.card ^ n * 3 ^ n ≤ σ (s + 6) by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)]
  obtain ⟨b, hb, same, g, ⟨γ, hγ, eq⟩, moves⟩ := represents a ha
  exact ⟨b, hb, γ, hγ, (congr($eq * P a)).trans moves, congr($same.2)⟩
end HermitianDatum
end
end

-- Lib.Hermitian.Slice.Projector
section
abbrev sourceTypeUp0430.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {U : Submodule ℚ (Fin n → ℚ)}
theorem map_intCast_killing (R : Type) [CommRing R] : (L.killing ℤ).map (↑) = L.killing R :=
  L.map_killing (Int.castRingHom R)
local instance (priority := 100) srcUp04301 : sourceTypeUp0430 (@LieRing.ofAssociativeRing) := @LieRing.ofAssociativeRing
variable {K : Type} [Field K] {g m m' : Matrix (Fin n) (Fin n) K} {a : Fin n → K}
theorem isSubalgebra_comap_ad (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    (A.toSubmodule.comap (L.ad K)).IsSubalgebra := fun a ha b hb ↦ by
  change L.ad K _ ∈ A
  rw [L.ad_lie]
  exact sub_mem (mul_mem ha hb) (mul_mem hb ha)
variable (L m) in
def commutant : Submodule K (Fin n → K) :=
  (Subalgebra.centralizer K {m}).toSubmodule.comap (L.ad K)
theorem mem_commutant : a ∈ L.commutant m ↔ Commute (L.ad K a) m := by
  simp [commutant, Subalgebra.mem_centralizer_iff, commute_iff_eq, eq_comm]
theorem commutant_eq_ker : L.commutant m =
    (of fun (p : Fin n × Fin n) k ↦ ⁅(L.c k).map ((↑) : ℤ → K), m⁆ p.1 p.2).mulVecLin.ker := by
  ext a
  simp [mem_commutant, commute_iff_lie_eq, ad_eq_sum, sum_lie, funext_iff, ← Matrix.ext_iff, mulVec,
    dotProduct, mul_comm, Matrix.sum_apply]
theorem mem_piBaseChange_commutant {E : Type} [Field E] [Algebra K E] {a : Fin n → E} :
    a ∈ (L.commutant m).piBaseChange E ↔ Commute (L.ad E a) (m.map (algebraMap K E)) := by
  rw [commutant_eq_ker, Submodule.piBaseChange_ker, ← mem_commutant, commutant_eq_ker]
  congr! 3
  ext
  simp [Ring.lie_def, Matrix.mul_apply]
theorem commutant_proj {V : Submodule K (Fin n → K)} (hV : (L.killing K).NondegenerateOn V) :
    L.commutant (L.proj V) = V.normalizer :=
  le_antisymm (fun _ ha _ ↦ hV.mulVec_mem_of_commute (mem_commutant.1 ha))
    fun _ ha ↦ mem_commutant.2 (commute_ad_proj ha)
theorem IsHom.mulVec_mem_commutant_iff {L' : LieLattice n} (hom : L.IsHom L' g) (unit : IsUnit g)
    (eq : SemiconjBy g m m') : g *ᵥ a ∈ L'.commutant m' ↔ a ∈ L.commutant m := by
  rw [mem_commutant, mem_commutant, commute_iff_eq, ← unit.mul_left_inj,
    ← (eq.mul_right (hom a)).eq, ← (SemiconjBy.mul_right (hom a) eq).eq, unit.mul_right_inj,
    commute_iff_eq]
end LieLattice
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
  {γ : GL (Fin n) ℤ}
theorem proj_top : D.proj (K := ℚ) ⊤ = 1 := ext_iff_mulVec.2 fun x => by
  have nondegenerate := (isNormalisedSubalgebra_top D.base_mem_domain).nondegenerateOn_killing
  simp [nondegenerate.orthogonalProj_eq_self_iff]
theorem den_top : D.den ⊤ = 1 := by rw [LieLattice.den, proj_top, den_one]
variable (U) in
theorem map_num_proj (K : Type) [Field K] [CharZero K] :
    (D.proj U).num.map (↑) = (D.den U : K) • D.proj (U.piBaseChange K) := by
  rw [map_num_eq_smul, ← D.map_proj]
  rfl
namespace IsNormalisedSubalgebra
variable (hU : D.IsNormalisedSubalgebra U y)
include hU
theorem le_commutant_proj : U ≤ D.commutant (D.proj U) :=
  hU.le_normalizer.trans (D.commutant_proj hU.nondegenerateOn_killing).ge
end IsNormalisedSubalgebra
theorem IsMorphism.den_smul {D' : HermitianDatum n} (hγ : D.IsMorphism D' (γ.1.map (↑))) :
    D'.den (γ • U) = D.den U :=
  den_orthogonalProj_eq (hγ.isHom_rat.transpose_mul_killing_mul (isUnit_map_intCast γ ℚ)) rfl
theorem finite_setOf_isNormalisedSubalgebra_den_eq (hy : y ∈ D.domain) (N : ℕ) :
    {V | D.IsNormalisedSubalgebra V y ∧ D.den V = N}.Finite := by
  have finite := (posDef_hodgeForm hy).finite_setOf_int_form_mulVec_le (D.hodgeForm y) (N ^ 2)
  refine (finite.image fun e ↦ (e.map (↑)).mulVecLin.range).subset ?_
  rintro V ⟨hV, rfl⟩
  exact ⟨_, hV.sharesOrthogonalComplement.form_num_le,
    hV.nondegenerateOn_killing.range_num_orthogonalProj⟩
end HermitianDatum
end
