import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M020

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Group.IndexBound
section
namespace Subgroup
variable {G X : Type*} [Group G] {H K : Subgroup G}
theorem index_mem_Icc_of_fibers [Finite X] (f : G → X)
    (mem : ∀ a b, f a = f b → b⁻¹ * a ∈ H) : H.index ∈ Set.Icc 1 (Nat.card X) := by
  have injective : Function.Injective fun q : G ⧸ H ↦ f q.out := fun p q eq ↦ by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (mem _ _ eq.symm)
  have := Finite.of_injective _ injective
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _ injective⟩
theorem index_mem_Icc_of_mem_finset {Y : Type*} {T : Finset Y} {c : ℕ} (card_le : T.card ≤ c)
    {f : G → Y} (values : ∀ a, f a ∈ T) (mem : ∀ a b, f a = f b → b⁻¹ * a ∈ H) :
    H.index ∈ Set.Icc 1 c :=
  Set.Icc_subset_Icc_right ((Nat.card_eq_finsetCard T).trans_le card_le) <|
    index_mem_Icc_of_fibers (fun a ↦ ⟨f a, values a⟩) fun a b same ↦ mem a b congr($same.1)
theorem relIndex_mem_Icc_trans {L : Subgroup G} {a b : ℕ}
    (inner : H.relIndex K ∈ Set.Icc 1 a) (outer : K.relIndex L ∈ Set.Icc 1 b) :
    H.relIndex L ∈ Set.Icc 1 (a * b) := by
  have ne : H.relIndex K ≠ 0 := Nat.one_le_iff_ne_zero.1 inner.1
  have ne' : K.relIndex L ≠ 0 := Nat.one_le_iff_ne_zero.1 outer.1
  have finite := relIndex_ne_zero_trans ne ne'
  refine ⟨Nat.pos_of_ne_zero finite, ?_⟩
  grw [relIndex_le_of_le_left (inf_le_left (b := K)) (relIndex_inf_ne_zero finite ne'),
    ← relIndex_inf_mul_relIndex, relIndex_le_of_le_right inf_le_left ne, inner.2, outer.2]
theorem index_mem_Icc_of_le {a : ℕ} (le : H ≤ K) (hH : H.index ∈ Set.Icc 1 a) :
    K.index ∈ Set.Icc 1 a :=
  ⟨Nat.pos_of_dvd_of_pos (index_dvd_of_le le) hH.1,
    (Nat.le_of_dvd hH.1 (index_dvd_of_le le)).trans hH.2⟩
theorem index_map_mem_Icc {G' : Type*} [Group G'] {f : G →* G'} {a b : ℕ}
    (hH : H.index ∈ Set.Icc 1 a)
    (hf : f.range.index ∈ Set.Icc 1 b) : (H.map f).index ∈ Set.Icc 1 (a * b) :=
  have ⟨pos, le⟩ := index_mem_Icc_of_le (le_sup_left (b := f.ker)) hH
  H.index_map f ▸ ⟨Nat.mul_pos pos hf.1, Nat.mul_le_mul le hf.2⟩
theorem index_comap_mem_Icc {G' : Type*} [Group G'] (f : G' →* G) {a : ℕ}
    (hH : H.index ∈ Set.Icc 1 a) :
    (H.comap f).index ∈ Set.Icc 1 a := by
  simpa [index_comap] using relIndex_mem_Icc_trans (K := ⊤) (L := f.range) (b := 1)
    (by simpa) (by simp)
theorem index_inf_mem_Icc {a b : ℕ} (hH : H.index ∈ Set.Icc 1 a) (hK : K.index ∈ Set.Icc 1 b) :
    (H ⊓ K).index ∈ Set.Icc 1 (a * b) :=
  ⟨Nat.pos_of_ne_zero (index_inf_ne_zero (Nat.ne_zero_of_lt hH.1) (Nat.ne_zero_of_lt hK.1)),
    index_inf_le.trans (Nat.mul_le_mul hH.2 hK.2)⟩
end Subgroup
theorem AddSubgroup.index_mem_Icc_of_fibers {G X : Type*} [AddGroup G]
    {H : AddSubgroup G} [Finite X] (f : G → X)
    (mem : ∀ a b, f a = f b → -b + a ∈ H) : H.index ∈ Set.Icc 1 (Nat.card X) := by
  exact Subgroup.index_mem_Icc_of_fibers (G := Multiplicative G) (H := H.toSubgroup) f mem
end

-- Lib.Group.AbelianIndex
section
namespace AddSubgroup
theorem index_range_nsmul_mem_Icc {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {r n : ℕ}
    (rank_le : Module.rank ℤ M ≤ r) (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := M) n).range.index ∈ Set.Icc 1 (n ^ r) := by
  set nM := (nsmulAddMonoidHom (α := M) n).range
  have card_le (s : Finset (M ⧸ nM)) : s.card ≤ n ^ r := by
    let L := Submodule.span ℤ (Quotient.out '' (s : Set (M ⧸ nM)))
    have : Module.Finite ℤ L := .span_of_finite ℤ (s.finite_toSet.image _)
    let nL := (nsmulAddMonoidHom (α := L) n).range
    have index_eq : nL.index = n ^ Module.finrank ℤ L := AddSubgroup.index_range_nsmul L n
    have : nL.FiniteIndex := ⟨index_eq ▸ pow_ne_zero _ hn⟩
    let φ := QuotientAddGroup.map nL nM L.subtype.toAddMonoidHom fun _ ⟨z, eq⟩ ↦ ⟨z, congr($eq.1)⟩
    have subset : ↑s ⊆ Set.range φ := fun x hx ↦
      ⟨(⟨x.out, Submodule.subset_span ⟨x, hx, rfl⟩⟩ : L), x.out_eq'⟩
    calc s.card ≤ (Set.range φ).ncard := by simpa using Set.ncard_le_ncard subset
      _ ≤ nL.index := Finite.card_range_le φ
      _ ≤ n ^ r := index_eq.trans_le <| Nat.pow_le_pow_right hn.bot_lt
        (Module.finrank_le_of_rank_le (L.rank_le.trans rank_le))
  have := fintypeOfFinsetCardLe (n ^ r) card_le
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le (card_le .univ)⟩
theorem index_range_nsmul_quotient {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (n : ℕ) :
    (nsmulAddMonoidHom (α := A ⧸ H) n).range.index = (H ⊔ (nsmulAddMonoidHom n).range).index := by
  have image : (nsmulAddMonoidHom (α := A ⧸ H) n).range =
      (nsmulAddMonoidHom n).range.map (QuotientAddGroup.mk' H) :=
    AddSubgroup.ext (by simp [QuotientAddGroup.mk_surjective.exists])
  rw [← index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective H), image,
    QuotientAddGroup.comap_map_mk']
section Saturated
variable {A : Type*} [AddCommGroup A] {T : AddSubgroup A} {n : ℕ}
  (saturated : T.comap (nsmulAddMonoidHom n) = T)
include saturated
theorem relIndex_range_nsmul_of_comap_eq :
    (nsmulAddMonoidHom n).range.relIndex T = (nsmulAddMonoidHom (α := T) n).range.index := by
  rw [← inf_relIndex_right, ← map_comap_eq, saturated, relIndex,
    addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
theorem card_ker_nsmul_of_comap_eq :
    Nat.card (nsmulAddMonoidHom (α := T) n).ker = Nat.card (nsmulAddMonoidHom (α := A) n).ker :=
  Nat.card_congr <| (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans
    (addSubgroupOfEquivOfLe ((T.ker_le_comap _).trans saturated.le)).toEquiv
end Saturated
theorem index_range_nsmul_eq_mul (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] {n : ℕ}
    (hn : n ≠ 0) : (nsmulAddMonoidHom (α := A) n).range.index =
      n ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) n).ker := by
  set ν := nsmulAddMonoidHom (α := A) n
  let T := (Submodule.torsion ℤ A).toAddSubgroup
  have : Finite T :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ A) Submodule.torsion_isTorsion
  have free : (T ⊔ ν.range).index = n ^ Module.finrank ℤ A := by
    rw [← index_range_nsmul_quotient, ← finrank_quotient_eq_of_le_torsion le_rfl]
    exact index_range_nsmul (A ⧸ Submodule.torsion ℤ A) n
  have saturated : T.comap ν = T := AddSubgroup.ext fun x => by
    simp [T, ν, Submodule.torsion_int, AddCommGroup.mem_torsion, hn]
  have finite : ν.range.relIndex T = Nat.card ν.ker := by
    rw [relIndex_range_nsmul_of_comap_eq saturated, index_range,
      card_ker_nsmul_of_comap_eq saturated]
  rw [← relIndex_mul_index (le_sup_right (a := T)), relIndex_sup_right, finite, free, mul_comm]
theorem index_sup_range_nsmul_eq_mul {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    [Module.Finite ℤ (A ⧸ H)] {n : ℕ} (hn : n ≠ 0) : (H ⊔ (nsmulAddMonoidHom n).range).index =
      n ^ Module.finrank ℤ (A ⧸ H) * H.relIndex (H.comap (nsmulAddMonoidHom n)) := by
  have roots : (nsmulAddMonoidHom n).ker.comap (QuotientAddGroup.mk' H) =
      H.comap (nsmulAddMonoidHom n) := AddSubgroup.ext fun x => QuotientAddGroup.eq_zero_iff (n • x)
  rw [← index_range_nsmul_quotient, index_range_nsmul_eq_mul _ hn,
    ← map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective H) (AddMonoidHom.ker _),
    roots, ← relIndex_ker, QuotientAddGroup.ker_mk']
end AddSubgroup
theorem LinearMap.finite_and_finrank_le_of_finite_ker {A D : Type*} [AddCommGroup A]
    [AddCommGroup D] [Module.Finite ℤ D] (f : A →ₗ[ℤ] D) [Finite f.ker] :
    Module.Finite ℤ A ∧ Module.finrank ℤ A ≤ Module.finrank ℤ D := by
  have : Module.Finite ℤ A := .of_exact (f := f.ker.subtype)
    (by rw [exact_iff, ker_rangeRestrict, Submodule.range_subtype]) f.surjective_rangeRestrict
  have zero : Module.finrank ℤ f.ker = 0 := Module.finrank_eq_zero_iff_isTorsion.2
    (isAddTorsion_iff_isTorsion_int.1 isAddTorsion_of_finite)
  refine ⟨this, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, zero]
  exact f.range.finrank_le
end

-- Lib.Group.Congruence
section
open Matrix
namespace Subgroup
instance {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] : H.IsFiniteRelIndex K :=
  isFiniteRelIndex_of_finiteIndex
theorem relIndex_le_index {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] :
    H.relIndex K ≤ H.index :=
  (relIndex_le_of_le_right le_top (by simpa using index_ne_zero)).trans_eq (relIndex_top_right H)
end Subgroup
theorem Matrix.map_intCast_eq_one_of_dvd {ι : Type} [DecidableEq ι] {g : Matrix ι ι ℤ} {N N' : ℕ}
    (dvd : N ∣ N') (level : g.map (Int.cast : ℤ → ZMod N') = 1) :
    g.map (Int.cast : ℤ → ZMod N) = 1 := by
  simpa [Function.comp_def, -ZMod.castHom_apply] using
    congr(($level).map (ZMod.castHom dvd (ZMod N)))
namespace MonoidHom
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℤ} {N N' : ℕ}
variable (ρ N) in
def congruenceSubgroup : Subgroup G :=
  ((Int.castRingHom (ZMod N)).mapMatrix.toMonoidHom.comp ρ).ker
instance : (ρ.congruenceSubgroup N).Normal := normal_ker _
theorem mem_congruenceSubgroup_iff {γ : G} :
    γ ∈ ρ.congruenceSubgroup N ↔ ∀ i j, (N : ℤ) ∣ (ρ γ - 1) i j := by
  simp [congruenceSubgroup, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Matrix.ext_iff, sub_eq_zero,
    Matrix.one_apply]
theorem congruenceSubgroup_anti (dvd : N ∣ N') : ρ.congruenceSubgroup N' ≤ ρ.congruenceSubgroup N :=
  fun _ ↦ map_intCast_eq_one_of_dvd dvd
theorem index_congruenceSubgroup_mem_Icc (pos : 0 < N) :
    (ρ.congruenceSubgroup N).index ∈ Set.Icc 1 (N ^ Fintype.card ι ^ 2) := by
  have : NeZero N := ⟨pos.ne'⟩
  have count : Nat.card (Matrix ι ι (ZMod N)) = N ^ Fintype.card ι ^ 2 := by
    simp [Matrix, ← pow_mul, sq]
  rw [← count]
  exact Subgroup.index_mem_Icc_of_fibers (fun γ ↦ (ρ γ).map (↑)) fun _ _ same ↦ (eq_iff _).1 same
instance [NeZero N] : (ρ.congruenceSubgroup N).FiniteIndex :=
  ⟨Nat.ne_zero_iff_zero_lt.2 (index_congruenceSubgroup_mem_Icc (NeZero.pos N)).1⟩
end MonoidHom
end

-- Lib.Group.Macbeath
section
theorem Subgroup.mem_of_isPreconnected {G X : Type*} [Group G] [PseudoMetricSpace X]
    {N : Subgroup G} {S : Set X} {r : ℝ} {g : G} (p : G → X) (hS : IsPreconnected S)
    (dense : ∀ x ∈ S, ∃ a, dist x (p a) < r) (near : ∀ a b, dist (p a) (p b) < 2 * r → a⁻¹ * b ∈ N)
    (one_mem : p 1 ∈ S) (mem : p g ∈ S) : g ∈ N := by
  by_contra notMem
  let U (A : Set G) := Metric.thickening r (p '' A)
  have cover : S ⊆ U N ∪ U Nᶜ := by grind [Metric.mem_thickening_iff]
  have pos : 0 < r := (dense _ mem).elim fun _ ↦ dist_nonneg.trans_lt
  obtain ⟨x, -, near_in, near_out⟩ : (S ∩ (U N ∩ U Nᶜ)).Nonempty :=
    hS _ _ Metric.isOpen_thickening Metric.isOpen_thickening cover
      ⟨_, one_mem, Metric.self_subset_thickening pos _ ⟨1, N.one_mem, rfl⟩⟩
      ⟨_, mem, Metric.self_subset_thickening pos _ ⟨g, notMem, rfl⟩⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, near_a⟩ := Metric.mem_thickening_iff.1 near_in
  obtain ⟨_, ⟨b, hb, rfl⟩, near_b⟩ := Metric.mem_thickening_iff.1 near_out
  exact hb ((N.mul_mem_cancel_left (inv_mem ha)).1
    (near a b (by linarith [dist_triangle_left (p a) (p b) x])))
theorem AddSubgroup.mem_of_isPreconnected {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    {N : AddSubgroup G} {S : Set X} {r : ℝ} {g : G} (p : G → X) (hS : IsPreconnected S)
    (dense : ∀ x ∈ S, ∃ a, dist x (p a) < r)
    (near : ∀ a b, dist (p a) (p b) < 2 * r → -a + b ∈ N)
    (zero_mem : p 0 ∈ S) (mem : p g ∈ S) : g ∈ N := by
  exact Subgroup.mem_of_isPreconnected (G := Multiplicative G) (N := N.toSubgroup)
    (g := g) p hS dense near zero_mem mem
end

-- Lib.Lie.Subspace
section
variable {R 𝔤 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] {U U' V V' W : Submodule R 𝔤}
  {a b c x : 𝔤}
theorem lie_eq_zero_comm : ⁅a, b⁆ = 0 ↔ ⁅b, a⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]
namespace Submodule
theorem lie_mem_comm : ⁅a, b⁆ ∈ W ↔ ⁅b, a⁆ ∈ W := by
  rw [← lie_skew, neg_mem_iff]
instance : Bracket (Submodule R 𝔤) (Submodule R 𝔤) := ⟨map₂ (LieAlgebra.ad R 𝔤)⟩
theorem lie_le_iff : ⁅U, V⁆ ≤ W ↔ ∀ a ∈ U, ∀ b ∈ V, ⁅a, b⁆ ∈ W := map₂_le
theorem lie_eq_span : ⁅U, V⁆ = span R (Set.image2 (⁅·, ·⁆) (U : Set 𝔤) V) :=
  map₂_eq_span_image2 ..
theorem lie_mem_lie (ha : a ∈ U) (hb : b ∈ V) : ⁅a, b⁆ ∈ ⁅U, V⁆ := apply_mem_map₂ _ ha hb
theorem lie_mem_of_mem_span {S T : Set 𝔤} (ha : a ∈ span R S) (hb : b ∈ span R T)
    (mem : ∀ a ∈ S, ∀ b ∈ T, ⁅a, b⁆ ∈ W) : ⁅a, b⁆ ∈ W :=
  LinearMap.BilinMap.apply_apply_mem_of_mem_span W S T (LieAlgebra.ad R 𝔤) mem a b ha hb
theorem lie_mono (hU : U ≤ U') (hV : V ≤ V') : ⁅U, V⁆ ≤ ⁅U', V'⁆ := map₂_le_map₂ hU hV
theorem lie_mem_of_mem_bracket (mem : ∀ b ∈ U, ∀ c ∈ U, ⁅⁅a, b⁆, c⁆ ∈ W) (hx : x ∈ ⁅U, U⁆) :
    ⁅a, x⁆ ∈ W := by
  refine (lie_le_iff (W := W.comap (LieAlgebra.ad R 𝔤 a))).2 (fun b hb c hc ↦ ?_) hx
  show ⁅a, ⁅b, c⁆⁆ ∈ W
  rw [leibniz_lie]
  exact add_mem (mem b hb c hc) (lie_mem_comm.1 (mem c hc b hb))
theorem map_bracket {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra R 𝔥] {f : 𝔤 →ₗ[R] 𝔥}
    (hom : ∀ a ∈ U, ∀ b ∈ V, f ⁅a, b⁆ = ⁅f a, f b⁆) : ⁅U, V⁆.map f = ⁅U.map f, V.map f⁆ := by
  simp only [lie_eq_span, map_span, map_coe, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr hom]
variable (U W) in
def transporter : Submodule R 𝔤 where
  carrier := {a | ∀ x ∈ U, ⁅a, x⁆ ∈ W}; add_mem' ha hb x hx := by simpa using add_mem (ha x hx) (hb x hx)
  zero_mem' := by simp
  smul_mem' t _ ha x hx := by simpa using smul_mem W t (ha x hx)
variable (U) in
abbrev centralizer : Submodule R 𝔤 := U.transporter ⊥
variable (U) in
abbrev normalizer : Submodule R 𝔤 := U.transporter U
variable (U) in
def IsSubalgebra : Prop := ∀ a ∈ U, ∀ b ∈ U, ⁅a, b⁆ ∈ U
structure IsIdeal (V : Submodule R 𝔤) (U : Submodule R 𝔤 := ⊤) : Prop where
  le : V ≤ U
  normalizes : U ≤ V.normalizer
theorem mem_transporter : a ∈ U.transporter W ↔ ∀ x ∈ U, ⁅x, a⁆ ∈ W :=
  forall₂_congr fun _ _ ↦ lie_mem_comm
theorem mem_transporter' : a ∈ U.transporter W ↔ ∀ x ∈ U, ⁅a, x⁆ ∈ W := .rfl
theorem mem_centralizer_iff : a ∈ U.centralizer ↔ ∀ x ∈ U, ⁅x, a⁆ = 0 := mem_transporter
theorem mem_centralizer_iff' : a ∈ U.centralizer ↔ ∀ x ∈ U, ⁅a, x⁆ = 0 := .rfl
theorem le_transporter : V ≤ U.transporter W ↔ ⁅V, U⁆ ≤ W := lie_le_iff.symm
theorem le_transporter_comm : V ≤ U.transporter W ↔ U ≤ V.transporter W :=
  ⟨fun le _ ha _ hb ↦ lie_mem_comm.1 (le hb _ ha), fun le _ ha _ hb ↦ lie_mem_comm.1 (le hb _ ha)⟩
theorem transporter_mono (hU : U' ≤ U) (hV : V ≤ V') :
    U.transporter V ≤ U'.transporter V' :=
  fun _ ha x hx ↦ hV (ha x (hU hx))
theorem comap_transporter_le {S 𝔥 : Type*} [CommRing S] [LieRing 𝔥] [LieAlgebra S 𝔥] {σ : R →+* S}
    {f : 𝔤 →ₛₗ[σ] 𝔥} (hom : ∀ a b, f ⁅a, b⁆ = ⁅f a, f b⁆) {U W : Submodule S 𝔥} :
    (U.transporter W).comap f ≤ (U.comap f).transporter (W.comap f) :=
  fun a ha x hx ↦ mem_comap.2 (hom a x ▸ ha _ hx)
open Pointwise in
theorem smul_transporter {G : Type*} [Group G] [DistribMulAction G 𝔤] [SMulCommClass G R 𝔤] {g : G}
    (hom : ∀ a b : 𝔤, g • ⁅a, b⁆ = ⁅g • a, g • b⁆) :
    g • U.transporter W = (g • U).transporter (g • W) := by
  ext a
  obtain ⟨a, rfl⟩ := MulAction.surjective g a
  simp [mem_transporter', mem_smul_pointwise_iff_exists, ← hom]
theorem centralizer_antitone : Antitone (centralizer : Submodule R 𝔤 → _) :=
  fun _ _ le ↦ transporter_mono le le_rfl
theorem centralizer_sup : (U ⊔ V).centralizer = U.centralizer ⊓ V.centralizer :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_inf_iff, le_transporter_comm (V := _), sup_le_iff]
theorem le_centralizer_centralizer : U ≤ U.centralizer.centralizer := le_transporter_comm.1 le_rfl
theorem centralizer_le_normalizer : U.centralizer ≤ U.normalizer := transporter_mono le_rfl bot_le
theorem mem_transporter_of_sub_mem_centralizer (acts : a - b ∈ V.centralizer) (le : U ≤ V)
    (hb : b ∈ U.transporter W) : a ∈ U.transporter W :=
  (sub_mem_iff_left _ hb).1 (transporter_mono le bot_le acts)
theorem mem_centralizer_iff_le_centralizer_span : a ∈ U.centralizer ↔ U ≤ (R ∙ a).centralizer := by
  rw [le_transporter_comm, span_singleton_le_iff_mem]
theorem mem_centralizer_span_singleton_iff : a ∈ (R ∙ c).centralizer ↔ ⁅a, c⁆ = 0 :=
  span_singleton_le_iff_mem c (LieAlgebra.ad R 𝔤 a).ker
theorem lie_eq_of_sub_mem_centralizer (central : a - b ∈ U.centralizer) (hx : x ∈ U) :
    ⁅a, x⁆ = ⁅b, x⁆ := by
  simpa [sub_eq_zero] using central x hx
theorem le_normalizer_transporter (hU : V ≤ U.normalizer) (hW : V ≤ W.normalizer) :
    V ≤ (U.transporter W).normalizer :=
  fun a ha b hb x hx ↦ lie_lie a b x ▸ sub_mem (hW ha _ (hb x hx)) (hb _ (hU ha x hx))
theorem normalizer_le_normalizer_centralizer : U.normalizer ≤ U.centralizer.normalizer :=
  le_normalizer_transporter le_rfl fun _ _ ↦ by simp [mem_transporter]
theorem lie_mem_centralizer (hU : a ∈ U.normalizer) (hb : b ∈ U.centralizer) :
    ⁅a, b⁆ ∈ U.centralizer :=
  normalizer_le_normalizer_centralizer hU b hb
theorem le_normalizer_inf (hU : W ≤ U.normalizer) (hV : W ≤ V.normalizer) :
    W ≤ (U ⊓ V).normalizer :=
  fun _ ha x hx ↦ ⟨hU ha x hx.1, hV ha x hx.2⟩
theorem mem_normalizer_sup (hU : a ∈ U.normalizer) (hV : a ∈ V.normalizer) :
    a ∈ (U ⊔ V).normalizer :=
  (forall_mem_sup ..).2 fun b hb c hc ↦ lie_add a b c ▸ add_mem_sup (hU b hb) (hV c hc)
theorem sup_centralizer_le_normalizer (normalizes : W ≤ V.normalizer) (le : V ≤ U) :
    W ⊔ U.centralizer ≤ V.normalizer :=
  sup_le normalizes (transporter_mono le bot_le)
theorem isSubalgebra_top : (⊤ : Submodule R 𝔤).IsSubalgebra := fun _ _ _ _ ↦ trivial
theorem IsSubalgebra.le_normalizer (hU : U.IsSubalgebra) : U ≤ U.normalizer := hU
theorem IsSubalgebra.inf (hU : U.IsSubalgebra) (hV : V.IsSubalgebra) : (U ⊓ V).IsSubalgebra :=
  fun a ha b hb ↦ ⟨hU a ha.1 b hb.1, hV a ha.2 b hb.2⟩
theorem isSubalgebra_sInf {𝒰 : Set (Submodule R 𝔤)} (h𝒰 : ∀ U ∈ 𝒰, U.IsSubalgebra) :
    (sInf 𝒰).IsSubalgebra :=
  fun a ha b hb ↦ mem_sInf.2 fun U hU ↦ h𝒰 U hU a (sInf_le hU ha) b (sInf_le hU hb)
theorem IsSubalgebra.sup_of_le_normalizer (hU : U.IsSubalgebra) (hV : V.IsSubalgebra)
    (le : V ≤ U.normalizer) : (U ⊔ V).IsSubalgebra :=
  have left : U ≤ (U ⊔ V).normalizer := le_transporter_comm.1 <|
    (sup_le hU.le_normalizer le).trans (transporter_mono le_rfl le_sup_left)
  sup_le left fun v hv ↦ mem_normalizer_sup (le hv) (hV v hv)
theorem isSubalgebra_centralizer : U.centralizer.IsSubalgebra :=
  centralizer_le_normalizer.trans normalizer_le_normalizer_centralizer
theorem isSubalgebra_normalizer : U.normalizer.IsSubalgebra :=
  le_normalizer_transporter le_rfl le_rfl
theorem isIdeal_top : (⊤ : Submodule R 𝔤).IsIdeal := ⟨le_rfl, isSubalgebra_top⟩
theorem IsIdeal.isSubalgebra (hV : V.IsIdeal U) : V.IsSubalgebra := hV.le.trans hV.normalizes
theorem IsIdeal.mem_normalizer (hV : V.IsIdeal) (a : 𝔤) : a ∈ V.normalizer := hV.normalizes trivial
theorem IsSubalgebra.isIdeal_inf (hU : U.IsSubalgebra) (stable : U ≤ W.normalizer) :
    (U ⊓ W).IsIdeal U :=
  ⟨inf_le_left, le_normalizer_inf hU stable⟩
theorem IsSubalgebra.isIdeal_lie (hU : U.IsSubalgebra) : IsIdeal ⁅U, U⁆ U :=
  ⟨lie_le_iff.2 hU, fun _ ha _ hb ↦ lie_mem_lie ha (lie_le_iff.2 hU hb)⟩
def IsSubalgebra.toLieSubalgebra (hU : U.IsSubalgebra) : LieSubalgebra R 𝔤 :=
  { U with lie_mem' ha hb := hU _ ha _ hb }
end Submodule
end

-- New.Seed.VertexModels.Defs
section
abbrev sourceTypeUp1027.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset
open Fintype (card)
section
namespace PlaneNet
end PlaneNet
open PlaneNet
section Paired
variable {E D : Type}
abbrev PlaneNet.flipLetter : Dart E × D → Dart E × D := Prod.map Dart.flip id
theorem PlaneNet.flipLetter_flipLetter :
    (flipLetter : Dart E × D → _).Involutive := fun l => Prod.ext l.1.flip_flip rfl
end Paired
theorem PlaneNet.excess_bind_map_eq {α β S T : Type} {σ : α → α} {τ : β → β} {shown : S → Multiset α}
    {shown' : T → Multiset β} {π : S → T} {m : Multiset S} {o : Multiset α} {o'} (f : α → β)
    (comm : f.Semiconj σ τ) (pieces : ∀ s, shown' (π s) = (shown s).map f) (boundary : o.map f = o')
    (h : excess σ (m.bind shown) = excess σ o) :
    excess τ ((m.map π).bind shown') = excess τ o' := by
  simpa only [Multiset.bind_map, pieces, Multiset.map_bind, boundary] using excess_map_eq comm h
theorem Set.BijOn.sum_filter_eq {S T M : Type} [Fintype S] [Fintype T] [AddCommMonoid M]
    {p : S → Prop} {q : T → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {i : S → T}
    {f : S → M} {g : T → M} (bij : Set.BijOn i {s | p s} {t | q t})
    (eq : ∀ s, p s → f s = g (i s)) : ∑ s with p s, f s = ∑ t with q t, g t := by
  simpa only [← finsum_mem_coe_finset, coe_filter_univ] using finsum_mem_eq_of_bijOn i bij eq
structure PlaneNet.VertexModel (E D : Type) where
  Site : Type
  [fintypeSite : Fintype Site]
  lettersAt : Site → List (Dart E × D)
instance PlaneNet.srcUp10271 : sourceTypeUp1027 (@VertexModel.fintypeSite) := @VertexModel.fintypeSite
section
variable {E D Λ A : Type} [Fintype Λ]
def PlaneNet.portLetters (port : Λ → Dart E) (δ : Λ → D) : Multiset (Dart E × D) :=
  univ.1.map fun i => (port i, δ i)
abbrev PlaneNet.legLetters (x : Λ → D) : Multiset (Dart (Λ ⊕ A) × D) := portLetters (.inl ·, false) x
abbrev PlaneNet.PairsUp (l o : Multiset (Dart E × D)) : Prop := excess flipLetter l = excess flipLetter o
end
namespace PlaneNet.VertexModel
variable {E D R : Type} [CommRing R] (𝒮 : VertexModel E D)
abbrev lettersOf (m : Multiset 𝒮.Site) : Multiset (Dart E × D) := m.bind (𝒮.lettersAt ·)
def darts (s : 𝒮.Site) : List (Dart E) := (𝒮.lettersAt s).map Prod.fst
def HasEdgeData {Λ : Type} (port : Λ → Dart E) (δ : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  ∃ η : E → D, (∀ s ∈ m, ∀ c ∈ 𝒮.lettersAt s, c.2 = η c.1.1) ∧ ∀ i, η (port i).1 = δ i
variable {𝒮} {m : Multiset 𝒮.Site}
theorem map_fst_lettersOf : (𝒮.lettersOf m).map Prod.fst = dartsOf (m.map 𝒮.darts) := by
  simp [darts, Multiset.map_bind, Multiset.bind_map]
theorem pairsUp_bind {T : Type} {φ : T → Multiset 𝒮.Site} {o}
    (h : ∀ q, PairsUp (𝒮.lettersOf (φ q)) (o q)) (L : Finset T) :
    PairsUp (𝒮.lettersOf (L.1.bind φ)) (L.1.bind o) := by
  rw [lettersOf, Multiset.bind_assoc]
  exact excess_bind_congr h
theorem HasEdgeData.hasBoundary {q} {port : Fin q → Dart E} {δ}
    (data : 𝒮.HasEdgeData port δ m) (map : IsCombinatorialMap (m.map 𝒮.darts) (.ofFn port)) :
    HasBoundary flipLetter (𝒮.lettersOf m) (portLetters port δ) := by
  obtain ⟨η, inside, outside⟩ := data
  let f (d : Dart E) := (d, η d.1)
  have injective : f.Injective := fun _ _ => congrArg Prod.fst
  have restores (c) (hc : c ∈ 𝒮.lettersOf m) : f c.1 = c := by
    obtain ⟨s, hs, mem⟩ := Multiset.mem_bind.1 hc
    simp [f, ← inside s hs c mem]
  have letters : 𝒮.lettersOf m = (dartsOf (m.map 𝒮.darts)).map f := by
    simp [← map_fst_lettersOf, Multiset.map_congr rfl restores]
  have ports : portLetters port δ = .map f (List.ofFn port) := by
    simp [portLetters, f, Function.comp_def, outside]
  rw [letters, ports]
  exact map.map (fun _ => rfl) injective
variable {Λ A : Type} [Fintype Λ] (𝒮 : VertexModel (Λ ⊕ A) D)
def IsConfiguration (x : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  PairsUp (𝒮.lettersOf m) (legLetters x)
open Classical in
noncomputable def partitionFunction (t : 𝒮.Site → R) (x : Λ → D) : R :=
  ∑ K : Finset 𝒮.Site with 𝒮.IsConfiguration x K.1, ∏ s ∈ K, t s
structure FormsMaps (γ : ℕ) : Prop where
  ne_nil (s) : 𝒮.darts s ≠ []
  isMap {x m} : 𝒮.IsConfiguration x m → ∃ out, IsMapOfGenus (m.map 𝒮.darts) out γ
variable {𝒮} {x : Λ → D} {m : Multiset 𝒮.Site} (hm : 𝒮.IsConfiguration x m)
include hm
theorem IsConfiguration.excess_dartsOf : excess Dart.flip (dartsOf (m.map 𝒮.darts)) =
    excess Dart.flip (univ.1.map (.inl ·, false)) :=
  excess_bind_map_eq Prod.fst (fun _ => rfl) (fun _ => rfl) (Multiset.map_map ..) hm
open Classical in
theorem IsConfiguration.excess_inr_and_inl :
    (∀ a b, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inr a, b) = 0) ∧
      ∀ l, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inl l, false) = 1 := by
  rw [hm.excess_dartsOf]
  simp [excess_flip, Dart.flip, Multiset.count_map, Multiset.filter_eq]
theorem IsConfiguration.exists_mem_lettersAt_leg (i) :
    ∃ s ∈ m, ((.inl i, false), x i) ∈ 𝒮.lettersAt s := by
  simpa [portLetters, Dart.flip] using
    mem_or_mem_of_excess_eq flipLetter_flipLetter hm.symm (a := ((.inl i, false), x i))
theorem IsConfiguration.exists_edge_data [Nonempty Λ] (once : (dartsOf (m.map 𝒮.darts)).Nodup) :
    𝒮.HasEdgeData (.inl ·, false) x m := by
  have := ‹Nonempty Λ›.map x
  let all := 𝒮.lettersOf m
  have first : ∀ c ∈ all, ((c.1.1, false), c.2) ∈ all
    | ((_, false), _), mem => mem
    | ((_, true), _), mem => (mem_or_mem_of_excess_eq flipLetter_flipLetter hm mem).resolve_right
        (by simp [portLetters])
  choose! η hη using fun e (h : ∃ a, ((e, false), a) ∈ all) => h
  have once : (all.map Prod.fst).Nodup := map_fst_lettersOf ▸ once
  have data (c) (mem : c ∈ all) : c.2 = η c.1.1 := by
    simpa using Multiset.inj_on_of_nodup_map once _ (first c mem) _ (hη _ ⟨_, first c mem⟩)
  exact ⟨η, fun s hs c mem => data c (Multiset.mem_bind.2 ⟨s, hs, mem⟩),
    fun i => (data _ (Multiset.mem_bind.2 (hm.exists_mem_lettersAt_leg i))).symm⟩
namespace FormsMaps
variable {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps
theorem nodup_dartsOf : (dartsOf (m.map 𝒮.darts)).Nodup :=
  (maps.isMap hm).elim fun _ map => map.nodup
theorem nodup : m.Nodup :=
  nodup_of_nodup_dartsOf maps.ne_nil (maps.nodup_dartsOf hm)
theorem eq_zero_of_pairsUp_zero {m'} (le : m' ≤ m) (closed : PairsUp (𝒮.lettersOf m') 0) :
    m' = 0 := by
  have double : 𝒮.IsConfiguration x (m' + m) := by
    rw [IsConfiguration, PairsUp, lettersOf, Multiset.add_bind, map_add, closed, hm, map_zero,
      zero_add]
  obtain ⟨-, -, apart : Disjoint m' m⟩ := Multiset.nodup_add.1 (maps.nodup double)
  exact apart.eq_bot_of_le le
theorem eq_of_mem_lettersAt_leg {s i a} (hs : s ∈ m) (mem : ((.inl i, false), a) ∈ 𝒮.lettersAt s) :
    a = x i := by
  have := Nonempty.intro i
  obtain ⟨η, inside, outside⟩ := hm.exists_edge_data (maps.nodup_dartsOf hm)
  exact (inside s hs _ mem).trans (outside i)
end FormsMaps
end PlaneNet.VertexModel
section
variable {A D : Type} {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D}
theorem PlaneNet.VertexModel.IsConfiguration.closesInside {x m} (hm : 𝒮.IsConfiguration x m) :
    ClosesInside (m.map 𝒮.darts) :=
  closesInside_of_eq_one hm.excess_inr_and_inl.1 (hm.excess_inr_and_inl.2 0)
theorem PlaneNet.FormsDiscs.formsMaps (discs : FormsDiscs 𝒮.darts) : 𝒮.FormsMaps 0 where
  ne_nil := discs.ne_nil
  isMap hm := ⟨_, discs _ hm.closesInside⟩
end
end
end

-- Lib.Topology.Monodromy
section
open Filter Topology
variable {X G : Type*} [TopologicalSpace X] [Group G]
theorem exists_isCoveringMap_of_mul_cocycle {κ : X → X → G}
    (cocycle : ∀ a, ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, κ a x * κ x y = κ a y) :
    ∃ _ : TopologicalSpace (X × G), IsCoveringMap (Prod.fst : X × G → X) ∧
      ∀ e : X × G, ∀ᶠ e' in 𝓝 e, e'.2 = e.2 * κ e.1 e'.1 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose V on_V isOpen mem using fun a ↦ eventually_nhds_iff.1 (cocycle a)
  have constant {a b x} (hx : x ∈ V a ∩ V b) (g) :
      ∀ᶠ y in 𝓝 x, g * κ a y / κ b y = g * κ a x / κ b x := by
    filter_upwards [on_V a x hx.1, on_V b x hx.2] with y via_a via_b
    rw [← via_a, ← via_b, ← mul_assoc, mul_div_mul_right_eq_div]
  let Z : FiberBundleCore X X G :=
    { baseSet := V, isOpen_baseSet := isOpen, indexAt := id, mem_baseSet_at := mem
      coordChange a b x g := g * κ a x / κ b x
      coordChange_self := by simp
      coordChange_comp := by simp
      continuousOn_coordChange a b := continuousOn_prod_of_discrete_right.2 fun g _ hx ↦
        (EventuallyEq.continuousAt (constant hx.1 g)).continuousWithinAt }
  let φ : X × G ≃ Z.TotalSpace := (Bundle.TotalSpace.toProd X G).symm
  let topology := TopologicalSpace.induced φ Z.toTopologicalSpace
  let h := φ.toHomeomorphOfIsInducing ⟨rfl⟩
  refine ⟨topology, (FiberBundle.isCoveringMap (E := Z.Fiber)).comp_homeomorph h, fun e ↦ ?_⟩
  have self (a) : κ a a = 1 := mul_eq_left.1 (cocycle a).self_of_nhds.self_of_nhds
  have continuous : ContinuousAt (fun e' : X × G ↦ e'.2 * κ e'.1 e'.1 / κ e.1 e'.1) e :=
    ((FiberBundle.continuousAt_totalSpace (E := Z.Fiber) G h).1 h.continuous.continuousAt).2
  simpa [ContinuousAt, self, div_eq_iff_eq_mul] using continuous
theorem exists_forall_eventuallyEq_smul [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {Y : Type*} [MulAction G Y] {r : X → X → Y}
    (free : ∀ a (g : G), g • r a =ᶠ[𝓝 a] r a → g = 1)
    (near : ∀ a, ∀ᶠ x in 𝓝 a, ∃ g : G, r a =ᶠ[𝓝 x] g • r x) :
    ∃ F : X → Y, ∀ a, ∃ g : G, F =ᶠ[𝓝 a] g • r a := by
  choose κ eq using fun a ↦ (near a).choice
  have cocycle (a) : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, κ a x * κ x y = κ a y := by
    filter_upwards [eq a, (eq a).eventually_nhds] with x at_x around
    filter_upwards [at_x.eventuallyEq_nhds, eq x, around] with y a_x x_y a_y
    suffices fixes : ((κ a y)⁻¹ * (κ a x * κ x y)) • r y =ᶠ[𝓝 y] r y from
      (inv_mul_eq_one.1 (free y _ fixes)).symm
    filter_upwards [a_x, x_y, a_y] with z (a_x : r a z = κ a x • r x z)
      (x_y : r x z = κ x y • r y z) (a_y : r a z = κ a y • r y z)
    simp [mul_smul, ← x_y, ← a_x, a_y]
  obtain ⟨_, covering, transport⟩ := exists_isCoveringMap_of_mul_cocycle cocycle
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨σ, ⟨-, lifts⟩, -⟩ := covering.existsUnique_continuousMap_lifts (.id X) x₀ ⟨x₀, 1⟩ rfl
  have proj_eq (x : X) : (σ x).1 = x := congrFun lifts x
  let k (x) : G := (σ x).2
  have flat (a) : ∀ᶠ x in 𝓝 a, k x = k a * κ a x := by
    simpa [proj_eq] using (σ.continuousAt a).eventually (transport (σ a))
  refine ⟨fun x ↦ k x • r x x, fun a ↦ ⟨k a, ?_⟩⟩
  filter_upwards [flat a, eq a] with x flat eq
  simp [flat, mul_smul, eq.eq_of_nhds]
theorem exists_forall_eventuallyEq_vadd {Γ₁ : Type*} [AddGroup Γ₁]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {Y : Type*} [AddAction Γ₁ Y] {r : X → X → Y}
    (free : ∀ a (g : Γ₁), g +ᵥ r a =ᶠ[𝓝 a] r a → g = 0)
    (near : ∀ a, ∀ᶠ x in 𝓝 a, ∃ g : Γ₁, r a =ᶠ[𝓝 x] g +ᵥ r x) :
    ∃ F : X → Y, ∀ a, ∃ g : Γ₁, F =ᶠ[𝓝 a] g +ᵥ r a := by
  exact exists_forall_eventuallyEq_smul (G := Multiplicative Γ₁) (r := r) free near
end
