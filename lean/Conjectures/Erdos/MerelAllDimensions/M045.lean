import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M024
import Conjectures.Erdos.MerelAllDimensions.M044

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Seed.Tensor.Hull
section
open Finset Filter Real NumberField
open Fintype (card)
open scoped NNReal
section
namespace Tensor
end Tensor
open Tensor
open TensorClass Partitions
variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {δ δ' e e' x : ℝ} {a : TensorClass K V} {p q u : TensorClass K V × ℝ}
      {B C : Set (TensorClass K V × ℝ)}
  {B' : Set (TensorClass K W × ℝ)} {κ : Partitions V Ω} [κ.HasFiniteSupport] {μ : Ω → K}
def Tensor.ImagesInHull (δ e : ℝ) (p : TensorClass K V × ℝ) (B : Set (TensorClass K V × ℝ)) : Prop :=
  ∀ ⦃W A : Type⦄ [Fintype A] (g : V → W) (τ : Partitions W A),
  ∀ S ∈ (TensorClass.push g p.1).images τ,
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass K V × ℝ) (R : J → A → K),
      card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (TensorClass.push g (q j).1).images τ) ∧
      ∀ (φ : A → K) (c : ℝ≥0), mass φ ≤ exp c → ∀ t : ℝ,
        (∀ j, abv K (φ ⬝ᵥ R j) < exp ((q j).2 + t)) →
          abv K (φ ⬝ᵥ S) < exp (p.2 + e + δ * c + t)
theorem Tensor.card_sigma_le_exp {J : Type} [Fintype J] {J' : J → Type} [∀ j, Fintype (J' j)]
    (few : card J ≤ exp e) (few' : ∀ j, card (J' j) ≤ exp e') :
    card (Σ j, J' j) ≤ exp (e + e') := by
  grw [Fintype.card_sigma, Nat.cast_sum, few', sum_const, card_univ, nsmul_eq_mul, few, exp_add]
section
namespace Tensor.ImagesInHull
end Tensor.ImagesInHull
open Tensor.ImagesInHull
theorem Tensor.ImagesInHull.of_le (le : p.1 ≤ u.1) (cheap : u.2 ≤ p.2) (mem : u ∈ B) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ImagesInHull δ e p B := by
  intro _ _ _ g τ S hS
  refine ⟨Unit, inferInstance, fun _ => u, fun _ => S, by simpa, fun _ => mem,
    fun _ => le g τ hS, fun φ c _ t small => ?_⟩
  calc abv K (φ ⬝ᵥ S) < exp (u.2 + t) := small ()
    _ ≤ exp (p.2 + e + δ * c + t) := by
      grw [cheap, ← hδ, ← he]
      simp
theorem Tensor.ImagesInHull.trans (h : ImagesInHull δ e p B) (h' : ∀ q ∈ B, ImagesInHull δ' e' q C) :
    ImagesInHull (δ + δ') (e + e') p C := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  choose J' _ q' R' few' mem' image' bound' using fun j => h' _ (mem j) g τ _ (image j)
  refine ⟨Σ j, J' j, inferInstance, (q' _ ·.2), (R' _ ·.2), card_sigma_le_exp few few',
    (mem' _ ·.2), (image' _ ·.2), fun φ c hφ t small => ?_⟩
  have middle (j) : abv K (φ ⬝ᵥ R j) < exp ((q j).2 + (e' + δ' * c + t)) := by
    simpa only [add_assoc] using bound' j φ c hφ t (small ⟨j, ·⟩)
  exact (bound φ c hφ _ middle).trans_eq (by ring_nf)
theorem Tensor.ImagesInHull.mono (h : ImagesInHull δ e p B) (hδ : δ ≤ δ') (he : e ≤ e') (subset : B ⊆ C) :
    ImagesInHull δ' e' p C := by
  simpa using h.trans fun q hq =>
    of_le le_rfl le_rfl (subset hq) (sub_nonneg.2 hδ) (sub_nonneg.2 he)
theorem Tensor.ImagesInHull.mono_left (h : ImagesInHull δ e p B) (le : a ≤ p.1) : ImagesInHull δ e (a, p.2) B :=
  fun _ _ _ g τ S hS => h g τ S (le g τ hS)
theorem Tensor.ImagesInHull.add_right (h : ImagesInHull δ e p B) (hδ : 0 ≤ δ) {m : ℕ}
    (hu : u.1.mass ≤ exp m) : ImagesInHull δ (e + δ * m) (p + u) ((· + u) '' B) := by
  obtain ⟨b, z⟩ := u
  obtain ⟨U, rfl⟩ := b.exists_classOf_eq
  intro W A _ g τ S hS
  let Φ (R : A × U.Ω → K) (x) := ∑ s, U.weight s * R (x, s)
  have pull (φ R) : φ ⬝ᵥ Φ R = ((Tensor.kron φ U.weight)) ⬝ᵥ R := by
    simp [Φ, dotProduct, Fintype.sum_prod_type, mul_sum, mul_assoc]
  have curry (b) : (TensorClass.push g (b + classOf U.partitions U.weight)).images τ =
      Φ '' (TensorClass.push g b).images (τ.prod (U.partitions.push g)) := by
    rw [map_add, push_classOf_eq, images_add]
  obtain ⟨S', hS', rfl⟩ := (curry _).le hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g _ S' hS'
  refine ⟨J, inferInstance, fun j => q j + (classOf U.partitions U.weight, z), fun j => Φ (R j),
    by grw [few, ← hδ, zero_mul, add_zero], fun j => ⟨q j, mem j, rfl⟩,
    fun j => (curry _).ge ⟨R j, image j, rfl⟩, fun φ c hφ t small => ?_⟩
  have mass_le : mass ((Tensor.kron φ U.weight)) ≤ exp (c + m) := mass_kron_le_exp hφ hu
  have small' (j) : abv K (((Tensor.kron φ U.weight)) ⬝ᵥ R j) < exp ((q j).2 + (z + t)) := by
    simpa only [pull, Prod.snd_add, add_assoc] using small j
  calc (abv K (φ ⬝ᵥ Φ S') : ℝ)
    _ = abv K (((Tensor.kron φ U.weight)) ⬝ᵥ S') := by rw [pull]
    _ < exp (p.2 + e + δ * (c + m) + (z + t)) := bound _ (c + m) mass_le _ small'
    _ = exp (p.2 + z + (e + δ * m) + δ * c + t) := by ring_nf
theorem Tensor.ImagesInHull.reposition {W' : Type} {f : V → W} {g : V → W'} {C : Set (TensorClass K W' × ℝ)}
    (h : ImagesInHull δ e (.push f a, x) B')
    (placed : ∀ q ∈ B', ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ C) :
    ImagesInHull δ e (.push g a, x) C := by
  intro U A _ k τ S hS
  let Maps := {r // r ∘ f = g}
  let all (w : W) (r : Maps) : U := k (r.1 w)
  let τ' : Partitions (Maps → U) A := τ.push (Function.const Maps)
  have embed :
      (TensorClass.push k (.push g a)).images τ ⊆ (TensorClass.push all (.push f a)).images τ' := by
    have constant : Function.const Maps ∘ k ∘ g = all ∘ f :=
      funext₂ fun v r => congrArg k (congrFun r.2 v).symm
    simpa only [TensorClass.push_push, ← constant] using
      images_subset (a := .push (k ∘ g) a) (Function.const Maps)
  have evaluate (b : TensorClass K W) (r : Maps) :
      (TensorClass.push all b).images τ' ⊆ (TensorClass.push k (.push r.1 b)).images τ := by
    have back : τ'.push (Function.eval r) = τ := (Partitions.push_push ..).trans Partitions.push_id
    simpa only [TensorClass.push_push, ← back] using!
      images_subset (a := .push all b) (τ := τ') (Function.eval r)
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h all τ' S (embed hS)
  choose r eq y cheap moved using fun j => placed (q j) (mem j)
  exact ⟨J, inferInstance, _, R, few, moved, fun j => evaluate _ ⟨r j, eq j⟩ (image j),
    fun φ c hφ t small => bound φ c hφ t fun j => by grw [small j, ← cheap j]⟩
theorem Tensor.ImagesInHull.sum_smul {J : Type} {s : Finset J} {c : J → K} {ν : J → Ω → K} (few : #s ≤ exp e)
    (below : ∀ j ∈ s, ∃ q ∈ B, classOf κ (ν j) ≤ q.1 ∧ abv K (c j) ≤ exp (x + e - q.2)) :
    ImagesInHull 0 e (classOf κ (∑ j ∈ s, c j • ν j), x) B := by
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  choose q mem le small using fun j : s => below j j.2
  let R (j) : A → K := fibreSum E (ν j)
  have image (j : s) : R j ∈ (TensorClass.push g (q j).1).images τ := le j g τ ⟨E, box, rfl⟩
  refine ⟨s, inferInstance, q, (R ·), by simpa, mem, image, fun φ _ _ t lt => ?_⟩
  have term (j : s) : abv K (c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    grw [map_mul, NNReal.coe_mul, small, lt, ← exp_add, ← add_assoc, sub_add_cancel]
  have sum : abv K (∑ j ∈ s, c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    simp only [← lt_toNNReal_iff_coe_lt] at term ⊢
    exact (abv K).map_sum_lt (by simp [exp_pos]) (term ⟨·, ·⟩)
  have linear : φ ⬝ᵥ fibreSum E (∑ j ∈ s, c j • ν j) = ∑ j ∈ s, c j * φ ⬝ᵥ R j := by
    simp only [R, map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simpa only [linear, zero_mul, add_zero] using sum
theorem Tensor.ImagesInHull.singleton_zero_of_card_le (few : card Ω ≤ exp e) (small : ∀ s, abv K (μ s) ≤ exp (x + e)) :
    ImagesInHull 0 e (classOf κ μ, x) {0} := by
  classical
  rw [pi_eq_sum_univ' μ]
  exact sum_smul few fun s _ => ⟨0, rfl, IsSimulatedBy.single .., by simpa using small s⟩
theorem Tensor.ImagesInHull.eventually_singleton_zero (p : TensorClass K V × ℝ) :
    ∀ᶠ e in atTop, ImagesInHull 0 e p {0} := by
  obtain ⟨_, x⟩ := p
  obtain ⟨T, rfl⟩ := TensorClass.exists_classOf_eq ‹_›
  have small (s) : ∀ᶠ e in atTop, abv K (T.weight s) ≤ exp (x + e) :=
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id)).eventually_ge_atTop _
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (card T.Ω), eventually_all.2 small]
    with e few small using singleton_zero_of_card_le few small
variable (K V) in
noncomputable abbrev Tensor.scaleLogBound (t : ℝ) :
    TensorClass K V × ℝ →+ TensorClass K V × ℝ :=
  (AddMonoidHom.id _).prodMap (.mulLeft t)
variable {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ}
  {B : Set (TensorClass (𝓞 K) V × ℝ)}
theorem Tensor.ImagesInHull.scale {t} (h : ImagesInHull δ e p B) (ht : 0 ≤ t) (he : e ≤ e') (he' : t * e ≤ e') :
    ImagesInHull (t * δ) e' (scaleLogBound (𝓞 K) V t p) (scaleLogBound (𝓞 K) V t '' B) := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  refine ⟨J, inferInstance, _, R, by grw [few, he], fun j => ⟨q j, mem j, rfl⟩, image,
    fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  refine forall_abv_lt_exp_iff.1 (bound φ c hφ) fun j (cheap : (q j).2 ≤ p.2 + e + δ * c) =>
    vanishes j (?_ : t * (q j).2 ≤ t * p.2 + e' + t * δ * c)
  linarith [mul_le_mul_of_nonneg_left cheap ht]
end
end
end

-- New.Seed.Tensor.AsymptoticRestriction
section
open Finset Filter Real NumberField
open scoped Pointwise
section Sumsets
variable {M : Type*} [AddCommMonoid M] {B U : Set M} {n : ℕ} {p : M}
theorem Set.Finite.nsmul (hB : B.Finite) (n : ℕ) : (n • B).Finite := by
  induction n <;> simp [succ_nsmul, Set.Finite.add, *]
theorem Set.exists_mem_add_of_mem_nsmul_union (hp : p ∈ n • (B ∪ U)) :
    ∃ k j, k + j = n ∧ p ∈ k • B + j • U := by
  classical
  obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 hp
  refine ⟨_, _, (card_filter_add_card_filter_not (f · ∈ B)).trans (card_fin n), ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (f · ∈ B), ← sum_const, ← sum_const]
  exact Set.add_mem_add (Set.finsetSum_mem_finsetSum _ _ _ (by simp))
    (Set.finsetSum_mem_finsetSum _ _ _ fun l hl => (mem l).resolve_left (mem_filter.1 hl).2)
theorem Set.nsmul_add_nsmul_subset {k j : ℕ} : k • B + j • U ⊆ (k + j) • (B ∪ U) := by
  grw [add_nsmul]
  gcongr <;> simp
end Sumsets
namespace Tensor
open TensorClass
variable {K : Type} [ValuedSeminormedRing K] {V W : Type} {δ δ' ε x : ℝ} {m : ℕ}
  {a : TensorClass K V} {p q : TensorClass K V × ℝ} {B C C' U U' : Set (TensorClass K V × ℝ)}
variable (δ B C) in
def IsAsympRestriction : Prop := ∃ C' ⊆ C, C'.Finite ∧
  ∀ ε > 0, ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C')
namespace IsAsympRestriction
theorem exists_forall_imagesInHull (h : IsAsympRestriction δ B C) (hε : 0 < ε) :
    ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C) :=
  h.elim fun _ ⟨subset, _, hull⟩ => (hull ε hε).imp fun _ hull k p hp =>
    (hull k p hp).mono le_rfl le_rfl (Set.nsmul_subset_nsmul_left subset)
theorem mono (h : IsAsympRestriction δ B C) (subset : C ⊆ C') : IsAsympRestriction δ B C' :=
  h.imp fun _ => .imp_left (·.trans subset)
theorem exists_finite (h : IsAsympRestriction δ B C) :
    ∃ C' ⊆ C, C'.Finite ∧ IsAsympRestriction δ B C' :=
  h.imp fun C' ⟨subset, finite, hull⟩ => ⟨subset, finite, C', le_rfl, finite, hull⟩
theorem of_forall_pos (finite : C.Finite) (h : ∀ δ > 0, IsAsympRestriction δ B C) :
    IsAsympRestriction 0 B C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := (h _ (half_pos hε)).exists_forall_imagesInHull (half_pos hε)
  exact ⟨D, fun k p hp => (hull k p hp).mono (by simp) (by grw [half_le_self hε.le]) le_rfl⟩
theorem trans_add (h : IsAsympRestriction δ B C) (h' : IsAsympRestriction δ' C C') :
    IsAsympRestriction (δ + δ') B C' := by
  obtain ⟨C₀, subset, finite, second⟩ := h'
  refine ⟨C₀, subset, finite, fun ε hε => ?_⟩
  obtain ⟨D, first⟩ := h.exists_forall_imagesInHull (half_pos hε)
  obtain ⟨D', second⟩ := second _ (half_pos hε)
  exact ⟨D + D', fun k p hp =>
    ((first k p hp).trans (second k)).mono (by linarith) (by linarith) le_rfl⟩
theorem reposition {W' : Type} {f : V → W} {g : V → W'} {B C}
    (h : IsAsympRestriction δ {(.push f a, x)} B) (finite : C.Finite)
    (placed : ∀ k : ℕ, ∀ q ∈ k • B, ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • C) :
    IsAsympRestriction δ {(.push g a, x)} C := by
  refine ⟨C, le_rfl, finite, fun ε hε => (h.exists_forall_imagesInHull hε).imp fun D => ?_⟩
  simp only [Set.nsmul_singleton, Set.mem_singleton_iff, forall_eq, Prod.smul_mk, ← map_nsmul]
  exact fun hull k => (hull k).reposition (placed k)
theorem of_nsmul_of_finite (h : IsAsympRestriction δ {m • p} (m • C)) (hm : 0 < m)
    (finite : C.Finite) : IsAsympRestriction δ {p} (insert 0 C) := by
  obtain ⟨d, dropped⟩ : ∃ d, ∀ r < m, ImagesInHull 0 d (r • p) {0} :=
    ((Set.finite_lt_nat m).eventually_all.2
      fun r _ => ImagesInHull.eventually_singleton_zero (r • p)).exists
  refine ⟨_, le_rfl, finite.insert 0, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := h.exists_forall_imagesInHull hε
  refine ⟨d + D, fun k => ?_⟩
  suffices ImagesInHull (0 + (δ + ε)) (d + (ε * k + D)) (k • p) (k • insert 0 C) by
    simpa [add_left_comm]
  let j := k / m
  obtain ⟨n, mass_le⟩ : ∃ n : ℕ, (j • m • p).1.mass ≤ exp n :=
    (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
  have rounded : ImagesInHull 0 d (k • p) {j • m • p} := by
    simpa [j, ← mul_nsmul, ← add_nsmul, Nat.mod_add_div] using
      (dropped (k % m) (k.mod_lt hm)).add_right le_rfl mass_le
  have filled : j • m • C ⊆ k • insert 0 C :=
    mul_nsmul C .. ▸ Set.nsmul_subset_nsmul (C.subset_insert 0) (.inl rfl) (k.mul_div_le m)
  have power : ImagesInHull (δ + ε) (ε * k + D) (j • m • p) (k • insert 0 C) :=
    (hull j _ (by simp)).mono le_rfl (by grw [← k.div_le_self m]) filled
  exact rounded.trans (by simpa)
theorem add_union (h : IsAsympRestriction 0 B C) (hU : U.Finite) (hU' : U'.Finite) :
    IsAsympRestriction 0 (B + U ∪ U') (C + U ∪ U') := by
  obtain ⟨C, subset, finite, h⟩ := h
  refine ⟨C + U ∪ U', by gcongr, (finite.add hU).union hU', fun ε hε => ?_⟩
  obtain ⟨m, mass_le⟩ := ((hU.union hU').eventually_all.2
    fun u _ => tendsto_exp_atTop.eventually_ge_atTop u.1.mass).natCast_atTop.exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (m + 1)
  refine (h η hη).imp fun D hull n _ mem => ?_
  obtain ⟨k, j, rfl, split⟩ := Set.exists_mem_add_of_mem_nsmul_union mem
  rw [nsmul_add, add_assoc] at split
  obtain ⟨p, hp, u, hu : u ∈ k • U + j • U', rfl⟩ := split
  have light : u.1.mass ≤ exp ↑((k + j) * m) := by
    obtain ⟨f, hf, rfl⟩ := Set.mem_nsmul_iff_sum.1 (Set.nsmul_add_nsmul_subset hu)
    simpa [Prod.fst_sum] using mass_sum_le_exp fun l => mass_le _ (hf l)
  have loss : η * k + D + η * ((k + j) * m) ≤ ε * (k + j) + D := by
    grw [← small]
    linarith [mul_nonneg hη.le j.cast_nonneg]
  have exponent : 0 + η ≤ 0 + ε := by nlinarith
  refine ((hull k p hp).add_right (by positivity) light).mono exponent (by simpa using loss) ?_
  calc (· + u) '' (k • C) ⊆ k • C + (k • U + j • U') := Set.image_subset_image2_left hu
    _ = k • (C + U) + j • U' := by rw [nsmul_add, add_assoc]
    _ ⊆ _ := Set.nsmul_add_nsmul_subset
theorem add_right (h : (Tensor.IsAsympRestriction 0 {p} B)) (u) : (Tensor.IsAsympRestriction 0 {(p + u)} ((· + u) '' B)) := by
  simpa using h.add_union (Set.finite_singleton u) Set.finite_empty
theorem union_right (h : IsAsympRestriction 0 B C) (hU : U.Finite) :
    IsAsympRestriction 0 (B ∪ U) (C ∪ U) := by simpa using h.add_union Set.finite_zero hU
theorem of_subset (hB : B.Finite) (subset : B ⊆ C) : IsAsympRestriction 0 B C :=
  ⟨B, subset, hB, fun ε hε =>
    ⟨0, fun k p mem => .of_le le_rfl le_rfl mem (by positivity) (by positivity)⟩⟩
theorem of_forall (hB : B.Finite) (h : ∀ q ∈ B, (Tensor.IsAsympRestriction 0 {q} C)) : IsAsympRestriction 0 B C := by
  induction B, hB using Set.Finite.induction_on with
  | empty => exact of_subset Set.finite_empty C.empty_subset
  | @insert q B _ hB ih =>
    obtain ⟨new, others⟩ := Set.forall_mem_insert.1 h
    obtain ⟨C₀, subset, finite, new⟩ := new.exists_finite
    have first : IsAsympRestriction 0 ({q} ∪ B) (B ∪ C₀) :=
      (new.union_right hB).mono (Set.union_comm ..).le
    have second : IsAsympRestriction 0 (B ∪ C₀) C :=
      ((ih others).union_right finite).mono (Set.union_subset le_rfl subset)
    simpa using first.trans_add second
theorem trans (h : IsAsympRestriction δ B C) (h' : ∀ q ∈ C, (Tensor.IsAsympRestriction 0 {q} C')) :
    IsAsympRestriction δ B C' := by
  obtain ⟨C₀, subset, finite, first⟩ := h.exists_finite
  simpa using first.trans_add (of_forall finite fun q hq => h' q (subset hq))
theorem of_polynomial (finite : C.Finite) (d : ℕ)
    (h : ∀ k : ℕ, ImagesInHull 0 (log ((k + 1) ^ d : ℕ)) (k • p) (k • C)) : (Tensor.IsAsympRestriction 0 {p} C) := by
  refine ⟨C, le_rfl, finite, fun ε hε => ⟨ε + ε⁻¹ * d ^ 2, fun k => ?_⟩⟩
  have loss : log ((k + 1) ^ d : ℕ) ≤ ε * k + (ε + ε⁻¹ * d ^ 2) := by
    simpa [add_mul, add_assoc, mul_comm ε] using
      mul_log_le_div_add k.cast_add_one_pos.le d.cast_nonneg (inv_pos.2 hε)
  simpa using (h k).mono hε.le loss le_rfl
theorem scale {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ} {B t}
    (h : IsAsympRestriction δ {p} B) (ht : 0 ≤ t) (le : t * δ ≤ δ') :
    IsAsympRestriction δ' {scaleLogBound (𝓞 K) V t p} (scaleLogBound (𝓞 K) V t '' B) := by
  obtain ⟨C, subset, finite, hull⟩ := h
  refine ⟨_, Set.image_mono subset, finite.image _, fun ε hε => ?_⟩
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + t)
  have ⟨η_le, mul_le⟩ : η ≤ ε ∧ t * η ≤ ε := by constructor <;> nlinarith
  obtain ⟨D, hull⟩ := hull η hη
  refine ⟨max D (t * D), fun k => ?_⟩
  have loss : η * k + D ≤ ε * k + max D (t * D) := by grw [η_le, ← le_max_left]
  have scaled : t * (η * k + D) ≤ ε * k + max D (t * D) := by
    grw [← mul_le, ← le_max_right, mul_add, mul_assoc]
  simp only [← Set.image_singleton, ← Set.image_nsmul, Set.forall_mem_image]
  exact fun q hq => ((hull k q hq).scale ht loss scaled).mono (by linarith) le_rfl le_rfl
end IsAsympRestriction
theorem isAsympRestriction_of_le (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : (Tensor.IsAsympRestriction 0 {p} ({q})) := by
  refine .of_polynomial (Set.finite_singleton q) 0 fun k => ?_
  exact .of_le (nsmul_le_nsmul_right le k) (nsmul_le_nsmul_right le' k) (u := k • q) (by simp)
    le_rfl (by simp)
theorem isAsympRestriction_of_mem (hp : p ∈ B) : (Tensor.IsAsympRestriction 0 {p} B) :=
  .of_subset (Set.finite_singleton p) (by simpa)
theorem isAsympRestriction_zero_nsmul (hm : 0 < m) : (Tensor.IsAsympRestriction 0 {p} ({0, m • p})) :=
  have power : m • p ∈ m • ({0, m • p} : Set _) := Set.subset_nsmul (by simp) hm.ne' (by simp)
  ((isAsympRestriction_of_mem power).of_nsmul_of_finite hm (by simp)).mono (by simp)
theorem isAsympRestriction_mono (h : (Tensor.IsAsympRestriction 0 {q} B)) (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : (Tensor.IsAsympRestriction 0 {p} B) :=
  (isAsympRestriction_of_le le le').trans (by simpa)
theorem IsAsympRestriction.add (hp : (Tensor.IsAsympRestriction 0 {p} B)) (hq : (Tensor.IsAsympRestriction 0 {q} C)) : (Tensor.IsAsympRestriction 0 {(p + q)} (B + C)) := by
  refine (hp.add_right q).trans (Set.forall_mem_image.2 fun u hu => ?_)
  rw [add_comm, add_comm B]
  exact (hq.add_right u).mono (Set.image_subset_image2_left hu)
theorem isAsympRestriction_push {ρ : V → W} {C} (h : (Tensor.IsAsympRestriction 0 {p} B))
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (Tensor.IsAsympRestriction 0 {(.push ρ p.1, p.2)} C) := by
  obtain ⟨B₀, subset, finite, h⟩ := h.exists_finite
  let move := (TensorClass.push ρ (K := K)).prodMap (.id ℝ)
  have unmoved : (Tensor.IsAsympRestriction 0 {(.push id p.1, p.2)} B₀) := by simpa
  have placed (k : ℕ) (q) (hq : q ∈ k • B₀) :
      ∃ r, r ∘ id = ρ ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • move '' B₀ :=
    ⟨ρ, rfl, q.2, le_rfl, (Set.image_nsmul ..).le ⟨q, hq, rfl⟩⟩
  have moved : (Tensor.IsAsympRestriction 0 {(.push ρ p.1, p.2)} (move '' B₀)) := unmoved.reposition (finite.image _) placed
  exact moved.mono (Set.image_subset_iff.2 (subset.trans maps))
end Tensor
end

-- New.Seed.Tensor.Sums
section
open Finset Real Discrete MulAction NumberField
open scoped Pointwise
namespace Tensor
open TensorClass Partitions
variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {κ : Partitions V Ω}
theorem scalar_isAsympRestriction {γ : K} {x} (small : abv K γ ≤ exp x) :
    (Tensor.IsAsympRestriction 0 {((scalar γ : TensorClass K V), x)} ({0})) := by
  refine .of_polynomial (by simp) 0 fun k => ?_
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, ← classOf_pow]
  refine .singleton_zero_of_card_le (by simp) fun _ => ?_
  simpa [exp_nat_mul] using pow_le_pow_left₀ (by simp) small k
section Words
variable {ι : Type} [Fintype ι] [Finite V] {μ : ι → Ω → K}
omit [Finite V] in
open Classical in
theorem isSimulatedBy_pow_ite_rearrangements {k} (v : Fin k → ι) :
    let ν (z : (Fin k → Ω) × rearrangements v) := ∏ l, μ (v l) (z.1 l)
    let ν' (s : Fin k → Ω × ι) :=
      if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
    IsSimulatedBy ((pi fun _ => κ).prod ⊥) ν (pi fun _ => κ.prod ⊥) ν' ∧
      IsSimulatedBy (pi fun _ => κ.prod ⊥) ν' ((pi fun _ => κ).prod ⊥) ν := by
  intro ν ν'
  choose σ (hσ : ∀ w, σ w • v = w.1) using fun w : rearrangements v => w.2
  let f : (Fin k → Ω) × rearrangements v → Fin k → Ω × ι := fun (x, w) l => ((σ w • x) l, w.1 l)
  have related (r : Ω → Ω → Prop) (x x' : Fin k → Ω) (w w' : rearrangements v) :
      (∀ l, r ((σ w • x) l) ((σ w' • x') l) ∧ w.1 l = w'.1 l) ↔ (∀ l, r (x l) (x' l)) ∧ w = w' := by
    rw [forall_and, ← funext_iff, Subtype.val_inj, and_congr_left_iff]
    rintro rfl
    exact (σ w)⁻¹.forall_congr_right (q := fun l => r (x l) (x' l))
  have injective : f.Injective := fun (x, w) (x', w') eq => by
    simpa [f, funext_iff, related Eq] using eq
  have support (s) (ne : ν' s ≠ 0) : s ∈ Set.range f := by
    let w : rearrangements v := ⟨Prod.snd ∘ s, orbit_eq_iff.1 (ite_ne_right_iff.1 ne).1⟩
    exact ⟨((σ w)⁻¹ • Prod.fst ∘ s, w), by simp [f, w]⟩
  have weight (x w) := calc ν (x, w)
    _ = ∏ l, μ ((σ w • v) l) ((σ w • x) l) :=
        (Equiv.prod_comp (σ w)⁻¹ fun l => μ (v l) (x l)).symm
    _ = ν' (f (x, w)) := by simp [ν', f, hσ, Function.comp_def, orbit_eq_iff.2 w.2]
  exact IsSimulatedBy.and_of_injective injective support (Prod.forall.2 weight)
    fun p (x, w) (x', w') _ _ => related (κ p) x x' w w'
theorem classOf_sum_isAsympRestriction [Nonempty V] (x : ℝ) :
    (Tensor.IsAsympRestriction 0 {(classOf κ (∑ i, μ i), x)} (Set.range fun i => (classOf κ (μ i) + ghz ι, x))) := by
  classical
  let ν (s : Ω × ι) := μ s.2 s.1
  set B := Set.range fun i => (classOf κ (μ i) + ghz ι, x)
  suffices rel : (Tensor.IsAsympRestriction 0 {(classOf (κ.prod ⊥) ν, x)} B) from
    isAsympRestriction_mono rel (IsSimulatedBy.sum μ ⊥) le_rfl
  refine .of_polynomial (Set.toFinite _) (Fintype.card ι) fun k => ?_
  let part (n) (s : Fin k → Ω × ι) := if rearrangements (Prod.snd ∘ s) = n then ∏ l, ν (s l) else 0
  let types := univ.image (rearrangements : (Fin k → ι) → _)
  have sum_eq : (fun s => ∏ l, ν (s l)) = ∑ n ∈ types, (1 : K) • part n :=
    funext fun s => by simp [part, types]
  have few : #(types) ≤ (k + 1) ^ Fintype.card ι := card_image_le_of_smul orbit_smul
  let b (ω : Fin k → ι) (l) := classOf κ (μ (ω l))
  have below (ω) := calc classOf (pi fun _ => κ.prod ⊥) (part (rearrangements ω))
    _ ≤ ∑ l, b ω l + ghz (rearrangements ω) := by
        rw [← classOf_pi, ghz, ← classOf_prod, kron_one]
        exact (isSimulatedBy_pow_ite_rearrangements ω).2.classOf_le
    _ ≤ ∑ l, b ω l + ghz (Fin k → ι) := by
        gcongr
        exact ghz_mono (set_fintype_card_le_univ _)
    _ = ∑ l, (b ω l + ghz ι) := by simp [sum_add_distrib, nsmul_ghz]
  have product (ω) : (∑ l, (b ω l + ghz ι), k • x) ∈ k • B :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨ω l, rfl⟩, by simp [b, ← prod_mk_sum]⟩
  rw [Prod.smul_mk, ← classOf_pow, sum_eq]
  exact .sum_smul (by grw [few, ← le_exp_log]) (forall_mem_image.2 fun ω _ =>
    ⟨_, product ω, below ω, by simpa using log_natCast_nonneg ((k + 1) ^ Fintype.card ι)⟩)
end Words
variable {μ : Ω → K}
theorem ghz_unit_le_two_pow {N : ℕ} (short : Fintype.card Ω < 2 ^ N) :
    ghz Ω ≤ classOf (⊥ : Partitions Unit (Fin N)) fun i => (2 ^ i.1 : K) := by
  rw [ghz]
  refine IsSimulatedBy.of_forall_exists_sum_eq fun F => ?_
  obtain ⟨digit, eq⟩ := finFunctionFinEquiv.surjective ⟨#F, (card_le_univ F).trans_lt short⟩
  have expansion : ∑ i, (digit i).1 * 2 ^ i.1 = #F := congrArg Fin.val eq
  refine ⟨univ.filter (digit · = 1), ?_⟩
  have term (d : Fin 2) (a : K) : (if d = 1 then a else 0) = d.1 * a := by fin_cases d <;> simp
  simp [sum_filter, term, ← expansion]
theorem ghz_unit_isAsympRestriction_scalar_one : (Tensor.IsAsympRestriction 0 {((ghz Ω : TensorClass K Unit), 0)} ({0})) := by
  let d := Fintype.card Ω
  refine .of_polynomial (by simp) d fun k => ?_
  set e := log ((k + 1) ^ d : ℕ)
  have short : Fintype.card (Fin k → Ω) < 2 ^ (d * k + 1) := by
    grw [← Nat.pow_lt_pow_succ one_lt_two, pow_mul, ← d.lt_two_pow_self, Fintype.card_pi_const]
  have few : Fintype.card (Fin (d * k + 1)) ≤ exp e := by
    grw [← le_exp_log]
    simpa [add_comm] using one_add_mul_le_pow (a := (k : ℝ)) (by linarith) d
  have integral (i : Fin (d * k + 1)) : abv K (2 ^ i.1) ≤ exp (0 + e) :=
    le_trans (mod_cast abv_intCast_le_one (K := K) (2 ^ i.1)) (one_le_exp (by positivity))
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, nsmul_ghz, nsmul_zero]
  exact (ImagesInHull.singleton_zero_of_card_le few integral).mono_left (ghz_unit_le_two_pow short)
theorem single_isAsympRestriction_scalar_one [κ.HasFiniteSupport] {ρ : ℝ}
    (small : ∀ s, abv K (μ s) ≤ exp ρ) (w : W) : (Tensor.IsAsympRestriction 0 {(classOf (κ.push fun _ => w) μ, ρ)} ({0})) := by
  classical
  let κ' := κ.push fun _ => ()
  let term (s) := classOf κ' (Pi.single s (μ s))
  have entry (s) : (Tensor.IsAsympRestriction 0 {(term s, ρ)} ({0})) :=
    isAsympRestriction_mono (scalar_isAsympRestriction (small s)) (IsSimulatedBy.single ..) le_rfl
  have labelled (s) : (Tensor.IsAsympRestriction 0 {(term s + ghz Ω, ρ)} ({0})) := by
    simpa using (entry s).add (ghz_unit_isAsympRestriction_scalar_one (Ω := Ω))
  have vector : (Tensor.IsAsympRestriction 0 {(classOf κ' μ, ρ)} ({0})) := by
    rw [← univ_sum_single μ]
    exact (classOf_sum_isAsympRestriction ρ).trans (Set.forall_mem_range.2 labelled)
  simpa [κ', push_classOf_eq] using! isAsympRestriction_push (ρ := fun _ => w)
    (C := {0}) vector (by simp)
theorem TensorClass.exists_push_const_rel_scalar_one (a : TensorClass K V) (w : W) :
    ∃ ρ, (Tensor.IsAsympRestriction 0 {(push (fun _ => w) a, ρ)} ({0})) := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨b, bound⟩ := Finite.exists_le fun s => (abv K (T.weight s) : ℝ)
  exact ⟨log b, single_isAsympRestriction_scalar_one (fun s => (bound s).trans (le_exp_log b)) w⟩
theorem TensorClass.push_const_isAsympRestriction_scalar_one {K : Type} [Field K] [NumberField K]
    (a : TensorClass (𝓞 K) V) (w : W) : (Tensor.IsAsympRestriction 0 {(push (fun _ => w) a, 0)} ({0})) := by
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  exact single_isAsympRestriction_scalar_one
    (fun _ => by simpa using! Valuation.one_apply_le_one _) w
end Tensor
end

-- New.Seed.Tensor.Functional
section
open Finset Real NumberField
namespace Tensor
section IsAsympMonotone
variable {K : Type} [ValuedSeminormedRing K] {P : Type} {g : TensorClass K P → ℝ}
variable (g) in
structure IsAsympMonotone : Prop where
  nonneg (a) : 0 ≤ g a
  le_exp : ∀ {p B}, (Tensor.IsAsympRestriction 0 {p} B) → (∀ q ∈ B, g q.1 ≤ exp q.2) → g p.1 ≤ exp p.2
theorem IsAsympMonotone.le_mul_exp (h : IsAsympMonotone g) {p B} (rel : (Tensor.IsAsympRestriction 0 {p} B)) {t} (ht : 0 ≤ t)
    (le : ∀ q ∈ B, g q.1 ≤ t * exp q.2) : g p.1 ≤ t * exp p.2 := by
  refine le_mul_exp_of_forall_lt_exp ht fun x lt => ?_
  have raised (q) (hq : q ∈ B) : g q.1 ≤ exp (q.2 + x) := by grw [le q hq, lt, exp_add, mul_comm]
  simpa using h.le_exp (rel.add_right (0, x)) (Set.forall_mem_image.2 (by simpa using raised))
theorem IsAsympMonotone.monotone (h : IsAsympMonotone g) : Monotone g := fun a b le => by
  simpa using h.le_mul_exp (isAsympRestriction_of_le (p := (a, 0)) (q := (b, 0)) le le_rfl)
    (h.nonneg b)
theorem IsAsympMonotone.of_lt (nonneg : ∀ a, 0 ≤ g a) (h : ∀ p B, B.Finite → (Tensor.IsAsympRestriction 0 {p} B) →
    (∀ q ∈ B, g q.1 < exp q.2) → g p.1 ≤ exp p.2) : IsAsympMonotone g := by
  refine ⟨nonneg, fun {p B} rel le => le_of_forall_lt_exp (exp_nonneg _) fun x lt => ?_⟩
  obtain ⟨B', subset, finite, rel⟩ := (rel.add_right (0, x - p.2)).exists_finite
  have strict : ∀ q ∈ (· + (0, x - p.2)) '' B, g q.1 < exp q.2 :=
    Set.forall_mem_image.2 fun q hq => by simpa using (le q hq).trans_lt (by simpa using lt)
  simpa using h _ B' finite rel fun q hq => strict q (subset hq)
theorem isClosed_setOf_isAsympMonotone :
    IsClosed {g : TensorClass K P → ℝ | IsAsympMonotone g} := by
  refine isClosed_iff_forall_filter.2 fun f l _ mem limit => ?_
  have obey : ∀ᶠ g in l, IsAsympMonotone g := Filter.le_principal_iff.1 mem
  have value (a) : Filter.Tendsto (· a) l (nhds (f a)) := tendsto_pi_nhds.1 limit a
  refine .of_lt (fun a => ge_of_tendsto (value a) (obey.mono (fun _ h => h.nonneg a)))
    fun p B finite rel lt => le_of_tendsto (value p.1) ?_
  filter_upwards [obey, finite.eventually_all.2 fun q hq =>
    (value q.1).eventually_le_const (lt q hq)] with g hg le using hg.le_exp rel le
end IsAsympMonotone
structure Functional (K P : Type) [ValuedSeminormedRing K]
    extends AddChar (TensorClass K P) ℝ where
  isAsympMonotone' : IsAsympMonotone toAddChar
namespace Functional
open TensorClass Partitions
variable {K : Type} [ValuedSeminormedRing K] {P Q V Ω : Type} [Fintype V]
  [Fintype Ω] (F : Functional K P)
instance : FunLike (Functional K P) (TensorClass K P) ℝ where
  coe F := F.toAddChar
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by simpa using h
@[simp] theorem apply_zero : F 0 = 1 := F.map_zero_eq_one
@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b
@[simp] theorem apply_nsmul (n : ℕ) (a) : F (n • a) = F a ^ n := F.map_nsmul_eq_pow n a
@[simp] theorem apply_sum {ι : Type} (s : Finset ι) (a : ι → TensorClass K P) :
    F (∑ i ∈ s, a i) = ∏ i ∈ s, F (a i) := map_prod F.toMonoidHom ..
theorem isAsympMonotone : IsAsympMonotone F := F.isAsympMonotone'
@[simp] theorem nonneg (a) : 0 ≤ F a := F.isAsympMonotone.nonneg a
theorem le_one_of_rel {a} (rel : (Tensor.IsAsympRestriction 0 {(a, 0)} ({0}))) : F a ≤ 1 := by
  simpa using F.isAsympMonotone.le_exp rel
def comap (f : Q → P) : Functional K Q where
  __ := F.compAddMonoidHom (push f)
  isAsympMonotone'.nonneg _ := F.nonneg _
  isAsympMonotone'.le_exp rel le :=
    (F.isAsympMonotone.le_exp
      (isAsympRestriction_push (C := {q | F q.1 ≤ exp q.2}) rel le) fun _ => id :)
@[simp] theorem apply_push_eq_comap (f : Q → P) (a) : F (push f a) = F.comap f a := rfl
@[simp] theorem comap_id : F.comap id = F := DFunLike.ext _ _ fun a => congrArg F (push_id a)
@[simp] theorem comap_id' : F.comap (fun p => p) = F := F.comap_id
@[simp] theorem comap_comap {V : Type} (f : Q → P) (y : V → Q) :
    (F.comap f).comap y = F.comap (f ∘ y) :=
  DFunLike.ext _ _ fun a => congrArg F (push_push y f a)
noncomputable def ghzRate (y : V → P) : ℝ := logb 2 (F.comap y (ghz Bool))
noncomputable def dist (p q : P) : ℝ := F.ghzRate ![p, q]
@[simp] theorem dist_comap (f : Q → P) (p q : Q) : (F.comap f).dist p q = F.dist (f p) (f q) :=
  congrArg (fun a => logb 2 (F a)) (push_wire f p q)
theorem apply_scalar_le (γ : K) : F (scalar γ) ≤ abv K γ :=
  le_of_forall_lt_exp
    (by simp) fun _ lt => (F.isAsympMonotone.le_exp (scalar_isAsympRestriction lt.le) (by simp) :)
theorem one_le_apply_ghz [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    1 ≤ F (ghz A) := by
  simpa [ghz] using F.isAsympMonotone.monotone (ghz_mono (A := Unit) (B := A) Fintype.card_pos)
theorem apply_ghz_pos [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    0 < F (ghz A) := one_pos.trans_le (F.one_le_apply_ghz A)
variable [Nonempty V]
theorem ghzRate_nonneg (y : V → P) : 0 ≤ F.ghzRate y :=
  logb_nonneg one_lt_two (one_le_apply_ghz ..)
theorem comap_ghz (A : Type) [Fintype A] [Nonempty A] (y : V → P) :
    F.comap y (ghz A) = exp (F.ghzRate y * log (Fintype.card A)) := by
  let f (A : Type) [Fintype A] := F.comap y (ghz A)
  have powers {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (k j : ℕ)
      (h : Fintype.card A ^ k ≤ Fintype.card B ^ j) : k * log (f A) ≤ j * log (f B) := by
    simpa [f, ← nsmul_ghz] using log_le_log (apply_ghz_pos ..)
      ((F.comap y).isAsympMonotone.monotone (ghz_mono (A := Fin k → A) (B := Fin j → B) (by simpa)))
  have ratio : log (f A) * log 2 = log (f Bool) * log (Fintype.card A) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos one_lt_two
      (powers (A := A) (B := Bool)) (powers (A := Bool) (B := A))
  calc f A = exp (log (f A)) := (exp_log (apply_ghz_pos _ A)).symm
    _ = exp (log (f Bool) / log 2 * log (Fintype.card A)) := by
      rw [div_mul_eq_mul_div, ← ratio, mul_div_cancel_right₀ _ (by positivity)]
theorem ghzRate_mono {V' : Type} [Fintype V'] {y : V → P} {y' : V' → P}
    (h : Set.range y ⊆ Set.range y') : F.ghzRate y ≤ F.ghzRate y' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  refine logb_le_logb_of_le one_lt_two (apply_ghz_pos ..) ?_
  simpa using (F.comap y').isAsympMonotone.monotone (push_ghz_le (A := Bool) f)
@[simp] theorem apply_wire (A : Type) [Fintype A] [Nonempty A] (p q : P) :
    F (wire K p q A) = exp (F.dist p q * log (Fintype.card A)) :=
  F.comap_ghz A ![p, q]
theorem dist_nonneg (p q : P) : 0 ≤ F.dist p q := F.ghzRate_nonneg _
@[simp] theorem dist_self (p : P) : F.dist p p = 0 := by
  have merged : ![p, p] = fun _ => p := by simp [funext_iff]
  have vector : F (wire K p p) ≤ 1 := by
    rw [wire, merged]
    exact F.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) p)
  exact (F.dist_nonneg p p).antisymm' (logb_nonpos one_lt_two (nonneg ..) vector)
theorem dist_comm (p q : P) : F.dist p q = F.dist q p :=
  congrArg (fun a => logb 2 (F a)) (wire_comm p q)
theorem dist_triangle (p q r : P) : F.dist p r ≤ F.dist p q + F.dist q r := by
  simpa [← exp_add, ← add_mul, log_pos] using F.isAsympMonotone.monotone (wire_le_add_wire K p q r)
noncomputable def gromovProduct (o a b : P) : ℝ := (F.dist o a + F.dist o b - F.dist a b) / 2
theorem gromovProduct_nonneg (o a b : P) : 0 ≤ F.gromovProduct o a b := by
  rw [gromovProduct]
  linarith [F.dist_triangle a o b, F.dist_comm o a]
variable (P) in
theorem exists_le_mul_exp_sum_dist {V : Type} (a : TensorClass K V) :
    ∃ Q : Finset V, ∃ c ≥ 0, ∀ (F : Functional K P) y y',
      F.comap y' a ≤ F.comap y a * exp (∑ v : Q, c * F.dist (y v) (y' v)) := by
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  refine ⟨Q, n * log 2, by positivity, fun F y y' => ?_⟩
  simpa [exp_sum, exp_nat_mul, mul_assoc, mul_comm (log 2)] using
    F.isAsympMonotone.monotone (moved y y')
structure IsBetween (r : ℝ) (p c q : P) : Prop where
  left : F.dist p c = r * F.dist p q
  right : F.dist c q = (1 - r) * F.dist p q
theorem isBetween_iff (r : ℝ) (p c q : P) :
    IsBetween F r p c q ↔
    (F.dist p c = r * F.dist p q) ∧
    (F.dist c q = (1 - r) * F.dist p q) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
theorem apply_sum_le {ι : Type} (y : V → P) (s : Finset ι) {κ : Partitions V Ω} {μ : ι → Ω → K}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, F.comap y (classOf κ (μ i)) ≤ b) :
    F.comap y (classOf κ (∑ i ∈ s, μ i)) ≤ b * exp (F.ghzRate y * log #s) := by
  set x := F.ghzRate y * log #s
  have rel : (Tensor.IsAsympRestriction 0 {(classOf κ (∑ i : s, μ i), x)} (Set.range fun i : s => (classOf κ (μ i) + ghz s, x))) :=
    classOf_sum_isAsympRestriction x
  have labelled (i : s) : F.comap y (classOf κ (μ i) + ghz s) ≤ b * exp x := by
    have : Nonempty s := ⟨i⟩
    simpa [x, comap_ghz, exp_pos] using h i i.2
  rw [← sum_coe_sort]
  exact ((F.comap y).isAsympMonotone.le_mul_exp rel hb (Set.forall_mem_range.2 labelled) :)
section Integers
variable {K : Type} [Field K] [NumberField K] (F : Functional (𝓞 K) P)
noncomputable def scale {c : ℝ} (hc : 0 < c) : Functional (𝓞 K) P where
  toFun a := F a ^ c
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [mul_rpow]
  isAsympMonotone'.nonneg a := rpow_nonneg (F.nonneg a) c
  isAsympMonotone'.le_exp rel := by
    have root (a x) : F a ≤ exp (c⁻¹ * x) ↔ F a ^ c ≤ exp x := by
      rw [mul_comm, exp_mul, le_rpow_inv_iff_of_pos (F.nonneg a) (exp_nonneg x) hc]
    simpa [root, -Prod.forall, -Prod.exists] using
      F.isAsympMonotone.le_exp (rel.scale (inv_pos.2 hc).le (by simp))
variable {c : ℝ} (hc : 0 < c)
@[simp] theorem scale_apply (a : TensorClass (𝓞 K) P) : F.scale hc a = F a ^ c := rfl
@[simp] theorem comap_scale (f : Q → P) : (F.scale hc).comap f = (F.comap f).scale hc := rfl
@[simp] theorem dist_scale (p q : P) : (F.scale hc).dist p q = c * F.dist p q := by
  simp [dist, ghzRate, logb_rpow_eq_mul_logb_of_pos, apply_ghz_pos]
end Integers
end Functional
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3
end Tensor
end

-- New.Seed.Tensor.Duality
section
open Finset Real Filter
namespace Tensor
open TensorClass
variable {K P V : Type} [ValuedSeminormedRing K]
  {U D : AddSubmonoid (TensorClass K P × ℝ)} {a : TensorClass K P} {p : TensorClass K P × ℝ}
def Functional.logBounds (F : Functional K P) : AddSubmonoid (TensorClass K P × ℝ) where
  carrier := {q | F q.1 ≤ exp q.2}
  zero_mem' := (by simp); add_mem' hp hq := by simpa [exp_add] using mul_le_mul hp hq (F.nonneg _) (exp_nonneg _)
@[simp] theorem Functional.mem_logBounds {F : Functional K P} {q} :
    q ∈ F.logBounds ↔ F q.1 ≤ exp q.2 := .rfl
theorem exists_rel_of_wire_le (o : P) (wired : ∀ p, ∃ q ∈ U, wire K o p ≤ q.1)
    (a : TensorClass K P) : ∃ x, (Tensor.IsAsympRestriction 0 {(a, x)} U) := by
  choose q given wired using wired
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  obtain ⟨ρ, gathered⟩ := a.exists_push_const_rel_scalar_one o
  let u := ∑ v : Q, n • q v
  have mem : u ∈ U := sum_mem fun v _ => nsmul_mem (given v) n
  have total : (Tensor.IsAsympRestriction 0 {((push (fun _ => o) a, ρ) + u)} U) := (gathered.add_right u).mono (by simpa)
  have le : a ≤ push (fun _ => o) a + u.1 := calc
    a ≤ push (fun _ => o) a + ∑ v : Q, n • wire K o v := by simpa using moved (fun _ => o) id
    _ ≤ push (fun _ => o) a + ∑ v : Q, n • (q v).1 := by grw [wired]
    _ = _ := by simp [u, Prod.fst_sum]
  exact ⟨_, isAsympRestriction_mono total le le_rfl⟩
open Topology
structure IsSubfunctional (c : TensorClass K P → ℝ) : Prop extends IsAsympMonotone c where
  apply_zero_le : c 0 ≤ 1
  /-- Products of values bound the value at a sum. -/ add_le (a b) : c (a + b) ≤ c a * c b
theorem isSubfunctional_iff (c : TensorClass K P → ℝ) :
    IsSubfunctional c ↔
    (IsAsympMonotone c) ∧
    (c 0 ≤ 1) ∧
    (∀ a b, c (a + b) ≤ c a * c b) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
theorem exists_isSubfunctional (finite : ∀ a : TensorClass K P, ∃ x, (Tensor.IsAsympRestriction 0 {(a, x)} U)) :
    ∃ c, IsSubfunctional c ∧ (∀ p ∈ U, c p.1 ≤ exp p.2) ∧ ∀ p, c p.1 < exp p.2 → (Tensor.IsAsympRestriction 0 {p} U) := by
  let c (a : TensorClass K P) := sInf (exp '' {x | (Tensor.IsAsympRestriction 0 {(a, x)} U)})
  have nonneg (a) : 0 ≤ c a := sInf_nonneg (by simp [exp_nonneg])
  have c_le (p) (hp : (Tensor.IsAsympRestriction 0 {p} U)) : c p.1 ≤ exp p.2 :=
    csInf_le ⟨0, by simp [lowerBounds, exp_nonneg]⟩ ⟨_, hp, rfl⟩
  have implied (p : TensorClass K P × ℝ) (lt : c p.1 < exp p.2) : (Tensor.IsAsympRestriction 0 {p} U) := by
    obtain ⟨_, ⟨x, cost, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (.image _ (by exact finite _)) lt
    exact isAsympRestriction_mono cost le_rfl (exp_le_exp.1 lt.le)
  have obeys : IsAsympMonotone c := .of_lt nonneg fun p B _ rel lt =>
    c_le p (rel.trans fun q hq => implied q (lt q hq))
  have add_le (a b) : c (a + b) ≤ c a * c b := le_mul_of_forall_lt₀ fun x hx y hy => by
    obtain ⟨x, rfl⟩ := range_exp.ge ((nonneg a).trans_lt hx)
    obtain ⟨y, rfl⟩ := range_exp.ge ((nonneg b).trans_lt hy)
    have sum : (Tensor.IsAsympRestriction 0 {((a, x) + (b, y))} U) :=
      ((implied (a, x) hx).add (implied (b, y) hy)).mono U.coe_add_self_eq.le
    simpa [exp_add] using c_le _ sum
  have below (p) (hp : p ∈ U) : c p.1 ≤ exp p.2 := c_le p (isAsympRestriction_of_mem hp)
  exact ⟨c, ⟨obeys, by simpa using below 0 (zero_mem U), add_le⟩, below, implied⟩
namespace IsSubfunctional
variable {c : TensorClass K P → ℝ} (h : IsSubfunctional c) {M : Type*} [AddCommMonoid M]
  {ι : M →+ TensorClass K P} {χ : AddChar M ℝ} {t : ℝ}
include h
theorem pow_succ_le (a) (n : ℕ) : c a ^ (n + 1) ≤ c ((n + 1) • a) := by
  refine le_of_forall_lt_exp (h.nonneg _) fun x lt => ?_
  obtain ⟨y, rfl⟩ := mul_left_surjective₀ n.cast_add_one_ne_zero x
  have rel : (Tensor.IsAsympRestriction 0 {(a, y)} ({0, (n + 1) • (a, y)})) := isAsympRestriction_zero_nsmul n.succ_pos
  have root : c a ≤ exp y := (h.le_exp rel (by simpa using ⟨h.apply_zero_le, lt.le⟩) :)
  grw [root, ← exp_nat_mul, n.cast_succ]
  exact h.nonneg a
theorem exists_isGLB_add_nsmul {d} (pos : 0 < t) (le : c d ≤ t) : ∃ ψ, IsSubfunctional ψ ∧
    ∀ a, IsGLB (Set.range fun n : ℕ => c (a + n • d) / t ^ n) (ψ a) := by
  let f (n : ℕ) (a) := c (a + n • d) / t ^ n
  have obeys (n) : IsAsympMonotone (f n) := by
    refine ⟨fun _ => div_nonneg (h.nonneg _) (by positivity), fun rel le => ?_⟩
    simp only [f, div_le_iff₀' (pow_pos pos n)] at le ⊢
    simpa using h.le_mul_exp (rel.add_right (n • d, 0)) (by positivity)
      (Set.forall_mem_image.2 (by simpa using le))
  have antitone (a) : Antitone (f · a) := antitone_nat_of_succ_le fun n => by
    unfold f
    grw [succ_nsmul, ← add_assoc, h.add_le, le, pow_succ, mul_div_mul_right _ _ pos.ne']
    exact h.nonneg _
  let ψ (a) := ⨅ n, f n a
  have glb (a) : IsGLB (Set.range (f · a)) (ψ a) :=
    isGLB_ciInf ⟨0, by simp [lowerBounds, (obeys _).nonneg]⟩
  have limit (a) : Tendsto (f · a) atTop (𝓝 (ψ a)) := tendsto_atTop_isGLB (antitone a) (glb a)
  have product (a b n) : ψ (a + b) ≤ f n a * f n b := by
    grw [(glb _).1 ⟨n + n, rfl⟩]
    simp only [f]
    grw [add_nsmul, add_add_add_comm, h.add_le, pow_add, mul_div_mul_comm]
  exact ⟨ψ, ⟨isClosed_setOf_isAsympMonotone.mem_of_tendsto (tendsto_pi_nhds.2 limit)
    (.of_forall obeys),
    ((glb 0).1 ⟨0, by simp [f]⟩).trans h.apply_zero_le,
    fun a b => ge_of_tendsto' ((limit a).mul (limit b)) (product a b)⟩, glb⟩
theorem exists_functional (pos : 0 < t) (upper : ∀ e, c (ι e) ≤ χ e)
    (lower : ∀ e, t * χ e ≤ c (a + ι e)) :
    ∃ F : Functional K P, (∀ b, F b ≤ c b) ∧ (∀ e, F (ι e) = χ e) ∧ t ≤ F a := by
  have closed : IsClosed {φ | IsSubfunctional φ ∧ ∀ e, t * χ e ≤ φ (a + ι e)} := by
    simp only [isSubfunctional_iff, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_setOf_isAsympMonotone.inter (.inter ?_ ?_)).inter ?_ <;>
      repeat refine isClosed_iInter fun _ => ?_
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨φ, le, minimal⟩ := ((isCompact_Icc (a := 0)).inter_right closed).exists_le_minimal
    (x := c) ⟨⟨h.nonneg, le_rfl⟩, h, lower⟩
  obtain ⟨-, sub, lower⟩ := minimal.prop
  have factor {d r} (small : φ d ≤ r)
      (keeps : ∀ e (n : ℕ), t * χ e * r ^ n ≤ φ (a + ι e + n • d)) (b) :
      φ b * r ≤ φ (b + d) := by
    obtain rfl | pos := ((sub.nonneg d).trans small).eq_or_lt
    · simp [sub.nonneg]
    obtain ⟨ψ, hψ, glb⟩ := sub.exists_isGLB_add_nsmul pos small
    have lowered : ψ ≤ φ := fun b => (glb b).1 ⟨0, by simp⟩
    have kept (e) : t * χ e ≤ ψ (a + ι e) :=
      (glb _).2 (by simpa [lowerBounds, le_div_iff₀, pos] using keeps e)
    have same : φ ≤ ψ := minimal.le_of_le ⟨⟨hψ.nonneg, lowered.trans le⟩, hψ, kept⟩ lowered
    simpa [le_div_iff₀ pos] using (same b).trans ((glb b).1 ⟨1, rfl⟩)
  have pins (e) : ∀ b, φ b * χ e ≤ φ (b + ι e) := factor ((le _).trans (upper e)) fun e' n =>
    calc _ = t * χ (e' + n • e) := by rw [χ.map_add_eq_mul, χ.map_nsmul_eq_pow, mul_assoc]
      _ ≤ _ := by simpa only [map_add, map_nsmul, add_assoc] using lower (e' + n • e)
  have large : t ≤ φ a := by simpa using lower 0
  have step (d) (powers : ∀ n : ℕ, φ d ^ n * φ a ≤ φ (n • d + a)) :
      ∀ b, φ b * φ d ≤ φ (b + d) := factor le_rfl fun e n =>
    have χ_nonneg : 0 ≤ χ e := (h.nonneg _).trans (upper e)
    calc _ = φ d ^ n * t * χ e := by ring
      _ ≤ φ d ^ n * φ a * χ e := by gcongr; exact pow_nonneg (sub.nonneg d) n
      _ ≤ φ (n • d + a + ι e) := by grw [powers, pins]
      _ = _ := by rw [add_rotate]
  have self : ∀ b, φ b * φ a ≤ φ (b + a) :=
    step a (by simpa only [succ_nsmul, pow_succ] using sub.pow_succ_le a)
  have all (d) : ∀ b, φ b * φ d ≤ φ (b + d) := step d fun
    | 0 => by simp
    | n + 1 => (mul_le_mul_of_nonneg_right (sub.pow_succ_le d n) (sub.nonneg a)).trans (self _)
  have one : φ 0 = 1 :=
    sub.apply_zero_le.antisymm (by simpa [pos.trans_le large] using sub.add_le a 0)
  have value (e) : φ (ι e) = χ e :=
    ((le _).trans (upper e)).antisymm (by simpa [one] using pins e 0)
  exact ⟨⟨⟨φ, one, fun b d => (sub.add_le b d).antisymm (all d b)⟩, sub.toIsAsympMonotone⟩, le,
    value, large⟩
end IsSubfunctional
variable (finite : ∀ a : TensorClass K P, ∃ x, (Tensor.IsAsympRestriction 0 {(a, x)} U))
include finite
theorem exists_add_rel_of_forall_lt (given : D ≤ U) (h : ∀ F : Functional K P,
    U ≤ F.logBounds → (∀ e ∈ D, F e.1 = exp e.2) → F p.1 < exp p.2) : ∃ e ∈ D, (Tensor.IsAsympRestriction 0 {(p + e)} U) := by
  obtain ⟨c, sub, below, implied⟩ := exists_isSubfunctional finite
  by_contra! none
  let χ : AddChar D ℝ := ⟨fun e => exp e.1.2, exp_zero, fun _ _ => exp_add ..⟩
  have lower (e : D) : exp p.2 * χ e ≤ c (p + e).1 :=
    calc _ = exp (p + e).2 := (exp_add ..).symm
      _ ≤ _ := le_of_not_gt fun lt => none e e.2 (implied _ lt)
  obtain ⟨F, le, eq, large : exp p.2 ≤ F p.1⟩ := sub.exists_functional
    (ι := .comp (.fst ..) D.subtype) (exp_pos _) (fun e => below e (given e.2)) lower
  have obeys : U ≤ F.logBounds := fun q hq => (le _).trans (below q hq)
  exact large.not_gt (h F obeys (eq ⟨·, ·⟩))
theorem rel_of_forall_lt (h : ∀ F : Functional K P, U ≤ F.logBounds → F p.1 < exp p.2) : (Tensor.IsAsympRestriction 0 {p} U) := by
  simpa using exists_add_rel_of_forall_lt finite bot_le fun F obeys _ => h F obeys
theorem Functional.exists_comp_eq {O : Type} [ValuedSeminormedRing O]
    (F : Functional O V) (ι : TensorClass O V →+ TensorClass K P)
    (given : ∀ q ∈ F.logBounds, (ι q.1, q.2) ∈ U) (least : ∀ b y, (Tensor.IsAsympRestriction 0 {(ι b, y)} U) → F b ≤ exp y) :
    ∃ G : Functional K P, U ≤ G.logBounds ∧ ∀ b, G (ι b) = F b := by
  obtain ⟨c, sub, below, implied⟩ := exists_isSubfunctional finite
  have upper (b) : c (ι b) ≤ F b :=
    le_of_forall_lt_exp (F.nonneg b) fun y lt => below (_, y) (given (b, y) lt.le)
  have lower (b) : F b ≤ c (ι b) :=
    le_of_forall_lt_exp (sub.nonneg _) fun y lt => least b y (implied (_, y) lt)
  obtain ⟨G, le, eq, -⟩ := sub.exists_functional (a := 0) one_pos upper (by simpa using! lower)
  exact ⟨G, fun q hq => (le _).trans (below q hq), eq⟩
end Tensor
end

-- New.Seed.VertexReduction.Patches
section
open Finset Circuit Classical
open Fintype (card)
namespace PlaneNet
variable {Λ A D N V : Type} [Fintype V] {g : ℕ}
section
variable {C : Type} {e : ℕ}
theorem FormsDiscs.contract {H : Type} {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M)
    {site : C → Multiset H} (ne : ∀ c, site c ≠ 0) {o}
    (contracts : ∀ c, ContractsTo ((site c).map M) (o c)) : FormsDiscs o := by
  intro S closes
  have same : excess Dart.flip (dartsOf ((S.bind site).map M)) =
      excess Dart.flip (dartsOf (S.map o)) := by
    rw [Multiset.map_bind, dartsOf, Multiset.bind_assoc, dartsOf, Multiset.bind_map]
    exact excess_bind_congr fun c => (contracts c).excess_eq Dart.flip_flip
  have empty {S : Multiset C} : S.bind site = 0 ↔ S = 0 := by
    induction S using Multiset.induction <;> simp [ne]
  have disc := h (S.bind site) <| by
    simpa only [closesInside_iff, InnerDartsPairUp, same, Ne, Multiset.map_eq_zero, empty]
      using closes
  rw [Multiset.map_bind] at disc
  exact disc.contract fun c => (contracts c).replaces
end
variable (g) in
def massBound : ℕ := 4 * (2 ^ g + 1) * 49 ^ (192 * g)
variable (N g) in
abbrev VertexLabel := ClusterLabel N (192 * g)
variable (N g) in
abbrev EndLabels := Bool → VertexLabel N g
variable (Λ A N g) in
abbrev LabelledVertex := VertexLabel N g × ShortList (Dart (Λ ⊕ A) × EndLabels N g)
abbrev LabelledVertex.darts (v : LabelledVertex Λ A N g) := v.2.val.map Prod.fst
def LabelledVertex.dartLabels (v : LabelledVertex Λ A N g) :=
  ((Multiset.ofList v.2.val).filter (·.1.1.isRight)).map fun (d, c) => (c d.2, c d.flip.2)
variable [LinearOrder N]
structure IsPatch (ν : Multiset (LabelledVertex Λ A N g)) : Prop where
  card_pos : 0 < ν.card
  valid : ∀ v ∈ ν, ∀ q ∈ v.dartLabels, q.1 = v.1
  obeys : ObeysClusterRules (2 ^ g) (ν.map Prod.fst) (ν.bind (·.dartLabels))
theorem isPatch_iff (ν : Multiset (LabelledVertex Λ A N g)) :
    IsPatch ν ↔
    (0 < ν.card) ∧
    (∀ v ∈ ν, ∀ q ∈ v.dartLabels, q.1 = v.1) ∧
    (ObeysClusterRules (2 ^ g) (ν.map Prod.fst) (ν.bind (·.dartLabels))) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
variable {γ : ℕ}
theorem mem_innerDarts_iff [Fintype Λ] [Nonempty V] {M : V → List (Dart (Λ ⊕ A))}
    (map : HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false))) {v d} :
    d ∈ innerDarts M ∧ vertexOf M d = v ↔ d ∈ M v ∧ d.1.isRight := by
  have unpaired (d) : (∃ u, d ∈ M u) ∧ (¬∃ u, d.flip ∈ M u) ↔ d.1.isLeft ∧ d.2 = false := by
    have legs := map.mem_out d
    obtain ⟨_ | _, _ | _⟩ := d <;> simpa using legs.symm
  have partner (hd : d ∈ M v) : (∃ u, d.flip ∈ M u) ↔ d.1.isRight := by
    grind [unpaired d, unpaired d.flip, d.flip_flip, Dart.flip]
  grind [mem_innerDarts, vertexOf_eq map.nodup]
namespace VertexModel
open LabelledSite Matrix
variable [Fintype N] {𝒮 : VertexModel (Λ ⊕ A) D} {x : Λ → D}
variable (𝒮 N g) in
noncomputable abbrev clusterLabelled := 𝒮.labelled (EndLabels N g) (Fin (192 * g) → N)
variable (name : 𝒮.Site → N)
def LabelledSite.vertex (u : (𝒮.clusterLabelled N g).Site) : LabelledVertex Λ A N g :=
  (vecCons (name u.site) u.siteLabel, u.letters.map (.map id Prod.snd))
omit [LinearOrder N] in
theorem dartLabels_vertex_labelling [Nonempty N] {K : Finset 𝒮.Site} (deg y w v) :
    (vertex (g := g) name (labelling (K := K) deg y w v)).dartLabels =
      ((Multiset.ofList (𝒮.darts v)).filter (·.1.isRight)).map fun d =>
        (label w d.1 d.2, label w d.1 d.flip.2) := by
  simp [LabelledVertex.dartLabels, vertex, labelling, ShortList.map, darts, List.filter_map,
    Function.comp_def]
omit [LinearOrder N] in
theorem LabelledSite.darts_vertex (u : (𝒮.clusterLabelled N g).Site) :
    (vertex name u).darts = darts _ u := by
  simp [darts, LabelledVertex.darts, vertex, ShortList.map]
variable (g) in
structure Patch where
  vertices : Finset (LabelledVertex Λ A N g)
  isPatch : IsPatch vertices.1
  four_mul_card_le : 4 * #(vertices) ≤ massBound g
  contracts : ∃ o, ContractsTo (vertices.1.map (·.darts)) o
  filled : ∃ S : Multiset _, S.map (vertex name) = vertices.1
variable {name} in
theorem Patch.ext  {x y : Patch g name}
    (hp0 : x.vertices = y.vertices) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
variable {name}
noncomputable instance [Fintype Λ] [Fintype A] : Fintype (Patch g name) :=
  .ofInjective (·.vertices) fun _ _ => Patch.ext
namespace Patch
variable (P : Patch g name)
noncomputable def ports : List (Dart (Λ ⊕ A)) := P.contracts.choose
theorem contractsTo : ContractsTo (P.vertices.1.map (·.darts)) P.ports := P.contracts.choose_spec
theorem card_le : #P.vertices ≤ massBound g := by grind [P.four_mul_card_le]
theorem length_le : P.ports.length ≤ massBound g := by
  grw [← Multiset.coe_card, P.contractsTo.le, card_dartsOf_le (by simp)]
  exact P.four_mul_card_le
end Patch
abbrev PatchConfiguration (P : Patch g name) (δ) := {S : Finset (𝒮.clusterLabelled N g).Site //
  S.1.map (vertex name) = P.vertices.1 ∧ HasEdgeData _ P.ports.get δ S.1}
noncomputable instance (P : Patch g name) (δ) : Fintype (PatchConfiguration P δ) := inferInstance
theorem PatchConfiguration.hasBoundary {P : Patch g name} {δ} (S : PatchConfiguration P δ) :
    HasBoundary flipLetter (lettersOf _ S.val.1) (portLetters P.ports.get δ) := by
  obtain ⟨S, fills, data⟩ := S
  refine data.hasBoundary ?_
  simpa only [← fills, Multiset.map_map, Function.comp_def, darts_vertex, List.ofFn_get] using!
    P.contractsTo.toIsCombinatorialMap
variable (name) in
structure IsPatchFamily {T : Type} (part : T → Finset (𝒮.clusterLabelled N g).Site)
    (shown : T → Multiset (Dart (Λ ⊕ A) × D × EndLabels N g)) : Prop where
  injective : part.Injective
  isPatch (q) : IsPatch ((part q).1.map (vertex name))
  hasBoundary (q) : HasBoundary flipLetter (lettersOf _ (part q).1) (shown q)
  mem_range (P : Patch g name) (δ) (S : PatchConfiguration P δ) : S.1 ∈ Set.range part
section
variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown) (q : T)
include parts
theorem IsPatchFamily.pairsUp : PairsUp (lettersOf _ (part q).1) (shown q) :=
  (parts.hasBoundary q).excess_eq flipLetter_flipLetter
theorem IsPatchFamily.nonempty : (part q).Nonempty :=
  card_pos.1 ((parts.isPatch q).card_pos.trans_eq (Multiset.card_map ..))
theorem IsPatchFamily.card_pos [Fintype Λ] (maps : 𝒮.FormsMaps γ) {L : Finset T} {y}
    (paired : PairsUp (L.1.bind shown) (legLetters y)) (hq : q ∈ L) : 0 < (shown q).card := by
  refine Multiset.card_pos.2 fun portless => (parts.nonempty q).ne_empty (val_eq_zero.1 ?_)
  have union : IsConfiguration _ y (L.1.bind (part · |>.1)) :=
    (pairsUp_bind parts.pairsUp L).trans paired
  exact maps.labelled.eq_zero_of_pairsUp_zero union (Multiset.le_bind _ hq)
    (by simpa only [portless] using parts.pairsUp q)
end
variable (g name) in
theorem isPatchFamily_patchConfiguration [Fintype Λ] [Fintype A] [Fintype D] :
    let 𝒯 := ofShapes (D × EndLabels N g) fun P : Patch g name => P.ports
    IsPatchFamily name (fun q : Σ r : 𝒯.Site, PatchConfiguration r.1 r.2 => q.2.val)
      (𝒯.lettersAt ·.1) where
  injective := by
    rintro ⟨⟨P, δ⟩, S, hS⟩ ⟨⟨P', δ'⟩, S', vertices, η, inside, outside⟩ (rfl : S = S')
    obtain rfl : P = P' := Patch.ext (val_injective (hS.1.symm.trans vertices))
    obtain rfl : δ = δ' := funext fun i => by
      obtain ⟨u, hu, mem⟩ : ∃ u ∈ S, (P.ports.get i, δ i) ∈ u.letters.1 :=
        Multiset.mem_bind.1 <| Multiset.mem_of_le (PatchConfiguration.hasBoundary ⟨S, hS⟩).le
          (Multiset.mem_map_of_mem _ (mem_univ_val i))
      exact (inside u hu _ mem).trans (outside i)
    rfl
  isPatch := fun ⟨⟨P, _⟩, _, vertices, _⟩ => (congrArg IsPatch vertices).mpr P.isPatch
  hasBoundary q := by simpa only [portLetters, Fin.univ_val_map] using! q.2.hasBoundary
  mem_range P δ S := ⟨⟨⟨P, δ⟩, S⟩, rfl⟩
section Graph
variable [Fintype Λ] [Nonempty N] {K : Finset 𝒮.Site} [Nonempty K]
  (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)
noncomputable def labelledBy (ℓ : K → VertexLabel N g) : K ↪ (𝒮.clusterLabelled N g).Site :=
  labelling deg (vecTail ∘ ℓ) fun a b => ℓ ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) (.inr a, b))
variable (g name) in
noncomputable abbrev lastCluster (v : K) : Finset (𝒮.clusterLabelled N g).Site :=
  (univ.filter ((cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) · = (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) v)).map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))
variable (maps : 𝒮.FormsMaps γ) (hK : 𝒮.IsConfiguration x K.1)
include maps hK
omit [Nonempty K] in
theorem FormsMaps.hasBoundary :
    HasBoundary Dart.flip (dartsOf (univ.1.map (fun v : K => PlaneNet.VertexModel.darts 𝒮 v))) (univ.1.map (.inl ·, false)) :=
  K.1.attach_map_val' 𝒮.darts ▸ .of_excess_eq Dart.flip_flip (maps.nodup_dartsOf hK)
    hK.excess_dartsOf (by simp [Dart.flip])
theorem isPatch_labelledBy_iff {ℓ : K → VertexLabel N g} (start : ∀ v, ℓ v 0 = name v)
    {S : Finset K} {v} (hv : v ∈ S) : IsPatch (S.1.map (vertex name ∘ labelledBy deg ℓ)) ↔
      ObeysClusterRulesOn (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) ℓ S := by
  have map := maps.hasBoundary hK
  let m := vertex name ∘ labelledBy deg ℓ
  let inner (v) := {d ∈ innerDarts (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) | (vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) d = v}.1
  have own (v) : (m v).1 = ℓ v := (congrArg (vecCons · _) (start v).symm).trans (cons_head_tail _)
  have distinct (v) : (Multiset.ofList ((fun v : K => PlaneNet.VertexModel.darts 𝒮 v) v)).Nodup :=
    (Multiset.nodup_bind.1 map.nodup).1 _ (Multiset.mem_map_of_mem _ (mem_univ v))
  have darts (v) : inner v = (Multiset.ofList ((fun v : K => PlaneNet.VertexModel.darts 𝒮 v) v)).filter (·.1.isRight) :=
    ((nodup _).ext ((distinct v).filter _)).2 fun d => by
      simp [mem_innerDarts_iff map]
  have ends (v) : (m v).dartLabels = (inner v).map fun d => (ℓ ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) d), ℓ ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) d.flip)) := by
    rw [darts]
    refine (dartLabels_vertex_labelling name deg _ _ v).trans (Multiset.map_congr rfl ?_)
    rintro ⟨_ | a, b⟩ hd
    · simp at hd
    · rfl
  have nonempty : 0 < (S.1.map m).card := by simpa [card_pos] using ⟨v, hv⟩
  have valid : ∀ u ∈ S.1.map m, ∀ q ∈ u.dartLabels, q.1 = u.1 := by
    simp only [Multiset.forall_mem_map_iff, ends, own]
    exact fun v _ d hd => congrArg ℓ (mem_filter.1 hd).2
  have labels : (S.1.map m).map Prod.fst = S.1.map ℓ := by
    simp only [Multiset.map_map, ← own, Function.comp]
  have sorted : S.1.bind inner = {d ∈ innerDarts (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) | (vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) d ∈ S}.1 :=
    congrArg val (disjiUnion_filter_eq (innerDarts (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) S (vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)))
  have seen : (S.1.map m).bind (·.dartLabels) = dartLabels (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) ℓ S := by
    simp only [Multiset.bind_map, ends, ← Multiset.map_bind, sorted, dartLabels]
    congr!
  rw [isPatch_iff, and_iff_right nonempty, and_iff_right valid, labels, seen]
variable (names : Function.Injective fun v : K => name v)
include names
theorem isPatch_iff_eq_cluster {S v} (sub : S ⊆ univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))) (hv : (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) v ∈ S) :
    IsPatch (S.1.map (vertex name)) ↔ S = lastCluster g name deg v := by
  obtain ⟨S, -, rfl⟩ := subset_map_iff.1 sub
  have own : v ∈ S := by simpa using hv
  rw [map_inj, map_val, Multiset.map_map, isPatch_labelledBy_iff deg maps hK (fun _ => rfl) own,
    obeysClusterRules_clusterLabel_iff (maps.hasBoundary hK).nodup names own]
  simp [Finset.ext_iff]
variable (g) in
theorem exists_patch (v : K) :
    ∃ P : Patch g name, (lastCluster g name deg v).1.map (vertex name) = P.vertices.1 := by
  let m := vertex name ∘ (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))
  have injective : m.Injective := fun u u' eq => names congr(($eq).1 0)
  let P := (univ.filter ((cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) · = (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) v)).map ⟨m, injective⟩
  have contracts : ∃ o, ContractsTo (P.1.map (·.darts)) o := by
    simpa [P, m, darts_vertex, darts_labelled] using!
      (hasConnectedClusters_cluster names).exists_contractsTo (maps.hasBoundary hK).nodup ((cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) v)
  have vertices : (lastCluster g name deg v).1.map (vertex name) = P.1 := Multiset.map_map ..
  have patch : IsPatch P.1 := vertices ▸ (isPatch_iff_eq_cluster deg maps hK names
    (map_subset_map.2 (subset_univ _)) (v := v) (by simp)).2 rfl
  have small := calc 4 * #P
    _ ≤ clusterMass (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) ((cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) v) := le_add_right (by rw [card_map])
    _ ≤ massBound g := clusterMass_le names (by simp [VertexModel.darts, deg]) ..
  exact ⟨⟨P, patch, small, contracts, _, vertices⟩, vertices⟩
variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown)
include parts
theorem labelling_eq_labelledBy_clusterLabel {y w}
    (covered : IsCoveredBy part (univ.map (labelling deg y w))) : labelling deg y w = (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) := by
  have map := maps.hasBoundary hK
  have cover (v) : ∃ S : Finset K, v ∈ S ∧ IsPatch (S.1.map (vertex name ∘ labelling deg y w)) := by
    obtain ⟨q, sub, mem⟩ := covered _ (mem_map_of_mem _ (mem_univ v))
    obtain ⟨S, -, eq : part q = S.map (labelling deg y w)⟩ := subset_map_iff.1 sub
    exact ⟨S, by simpa [eq] using mem, by simpa [eq] using parts.isPatch q⟩
  let ℓ (v : K) : VertexLabel N g := vecCons (name v) (y v)
  have records (v a b) (dart : (.inr a, b) ∈ (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) v) : w a b = ℓ v := by
    obtain ⟨S, mem, passes⟩ := cover v
    have valid : ∀ p ∈ (vertex name (labelling deg y w v)).dartLabels, p.1 = ℓ v :=
      passes.valid _ (Multiset.mem_map_of_mem _ mem)
    rw [dartLabels_vertex_labelling, Multiset.forall_mem_map_iff] at valid
    exact valid (.inr a, b) (Multiset.mem_filter.2 ⟨dart, rfl⟩)
  have ends : labelling deg y w = labelledBy deg ℓ := labelling_congr deg y fun v a b dart => by
    obtain ⟨near, far⟩ := mem_innerDarts.1 ((mem_innerDarts_iff map).2 ⟨dart, rfl⟩).1
    ext1 b'
    obtain rfl | rfl := Bool.eq_or_eq_not b' b
    exacts [records _ _ _ near, records _ _ _ far]
  rw [ends] at cover ⊢
  have labels : ℓ = (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v) := eq_clusterLabel map.nodup names (fun _ => rfl) fun v => by
    obtain ⟨S, mem, passes⟩ := cover v
    exact ⟨S, mem, (isPatch_labelledBy_iff deg maps hK (fun _ => rfl) mem).1 passes⟩
  rw [labels]
theorem isPartitionedBy_clusterLabel [Nonempty Λ] : IsPartitionedBy part (univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))) := by
  refine forall_mem_map.2 fun v _ => ?_
  obtain ⟨P, vertices⟩ := exists_patch g deg maps hK names v
  have paired : IsConfiguration _ (labelledLegs x) (univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))).1 := hK.map_labelling deg ..
  obtain ⟨η, inside, -⟩ := paired.exists_edge_data (maps.labelled.nodup_dartsOf paired)
  let S := lastCluster g name deg v
  have fits : HasEdgeData _ P.ports.get (fun i => η (P.ports.get i).1) S.1 :=
    ⟨η, fun u hu => inside u (map_subset_map.2 (subset_univ _) hu), fun _ => rfl⟩
  obtain ⟨q, eq⟩ : S ∈ Set.range part := parts.mem_range P _ ⟨S, vertices, fits⟩
  refine ⟨q, by simp [eq, S], fun q' ⟨sub, mem⟩ => parts.injective ?_⟩
  rw [eq, (isPatch_iff_eq_cluster deg maps hK names sub mem).1 (parts.isPatch q')]
theorem mem_legs_or_cluster_ne {q z} (sub : part q ⊆ univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))) (hz : z ∈ shown q) :
    (∃ i, (.inl i, false) = z.1) ∨ z.1 ∈ innerDarts (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) ∧ (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) z.1) ≠ (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) z.1.flip) := by
  obtain ⟨⟨_, hv, near⟩, alone⟩ : (∃ u ∈ part q, z ∈ u.letters.1) ∧
      ∀ u ∈ part q, flipLetter z ∉ u.letters.1 := by
    simpa [(parts.hasBoundary q).mem_out] using hz
  obtain ⟨v, -, rfl⟩ := mem_map.1 (sub hv)
  have paired : IsConfiguration _ (labelledLegs x) (univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))).1 := hK.map_labelling deg ..
  obtain ⟨u, far⟩ | leg :
      (∃ u, flipLetter z ∈ ((labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) u).letters.1) ∨ z ∈ legLetters (labelledLegs x) := by
    simpa [-Subtype.exists, -univ_eq_attach] using mem_or_mem_of_excess_eq flipLetter_flipLetter
      paired (Multiset.mem_bind.2 ⟨(labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) v, sub hv, near⟩)
  case inr => exact .inl ((Multiset.mem_map.1 leg).imp fun _ h => congrArg Prod.fst h.2)
  have here : z.1 ∈ 𝒮.darts v := darts_labelled ((labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) v) ▸ List.mem_map_of_mem near
  have there : z.1.flip ∈ 𝒮.darts u := darts_labelled ((labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) u) ▸ List.mem_map_of_mem far
  have whole : part q = lastCluster g name deg v :=
    (isPatch_iff_eq_cluster deg maps hK names sub hv).1 (parts.isPatch q)
  have apart : (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) v ≠ (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) u := fun same => alone ((labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)) u) (by simp [whole, same]) far
  have once := (maps.hasBoundary hK).nodup
  rw [mem_innerDarts, vertexOf_eq once here, vertexOf_eq once there]
  exact .inr ⟨⟨here, there⟩, apart⟩
theorem mul_sum_card_ports_le [Nonempty Λ] [Fintype T] : 2 ^ g * ∑ q with part q ⊆ univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v)),
    (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  let L : Finset T := {q | part q ⊆ univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))}
  have among : L.1.bind shown ≤ lettersOf _ (univ.map (labelledBy deg (clusterLabel (2 ^ g) (192 * g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) fun v => name v))).1 := by
    rw [← bind_filter_subset (isPartitionedBy_clusterLabel deg maps hK names parts), lettersOf,
      Multiset.bind_assoc]
    exact sum_le_sum fun q _ => (parts.hasBoundary q).le
  let darts := (L.1.bind shown).map Prod.fst
  have distinct : darts.Nodup := Multiset.nodup_of_le (Multiset.map_le_map among) <| by
    rw [map_fst_lettersOf]
    exact maps.labelled.nodup_dartsOf (hK.map_labelling deg ..)
  let legs : Multiset (Dart (Λ ⊕ A)) := univ.1.map (.inl ·, false)
  let cut := {d ∈ innerDarts (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) | (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) d) ≠ (cluster (2 ^ g) (fun v : K => PlaneNet.VertexModel.darts 𝒮 v) (fun v => name v) (192 * g)) ((vertexOf (fun v : K => PlaneNet.VertexModel.darts 𝒮 v)) d.flip)}
  have le : darts ≤ legs + cut.1 := by
    refine (Multiset.le_iff_subset distinct).2 (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
    obtain ⟨q, hq, port⟩ := Multiset.mem_bind.1 hz
    simpa [legs, cut] using mem_legs_or_cluster_ne deg maps hK names parts (mem_filter.1 hq).2 port
  have few : 2 ^ g * #(cut) ≤ 8 * #K + γ * massBound g := by
    obtain ⟨out, hγ⟩ := maps.isMap hK
    rw [← K.1.attach_map_val' 𝒮.darts] at hγ
    rw [← Fintype.card_coe K]
    exact card_cut_le names (by simp [VertexModel.darts, deg]) hγ rfl
  calc _ = 2 ^ g * darts.card := by simp [darts, L]
    _ ≤ 2 ^ g * (legs + cut.1).card := by grw [le]
    _ = 2 ^ g * (card Λ + #(cut)) := by simp [legs]
    _ ≤ _ := by linear_combination few
end Graph
theorem exists_bijOn_patches [Fintype Λ] [Nonempty Λ] [Nonempty N]
    (maps : 𝒮.FormsMaps γ) (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)
    (named : 𝒮.darts.FactorsThrough name) (x) {T : Type}
    {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
    (parts : IsPatchFamily name part shown) {R : Type} [AddCommMonoid R] (τ : 𝒮.Site → R) :
    let 𝒦 := {K : Finset _ | 𝒮.IsConfiguration x K.1}
    ∃ patches, Set.BijOn patches 𝒦
        {L : Finset T | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} ∧
      ∀ K ∈ 𝒦, ∑ q ∈ patches K, ∑ u ∈ part q, τ u.site = ∑ s ∈ K, τ s ∧
        2 ^ g * ∑ q ∈ patches K, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  intro 𝒦
  have := Fintype.ofInjective part parts.injective
  have divided (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ (y : K → _) (w : _),
      let J := univ.map (labelling deg y w)
      (∀ y' w', IsCoveredBy part (univ.map (labelling deg y' w')) →
        labelling deg y' w' = labelling deg y w) ∧ IsPartitionedBy part J ∧
      2 ^ g * ∑ q with part q ⊆ J, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
    have : Nonempty K :=
      (hK.exists_mem_lettersAt_leg (Classical.arbitrary Λ)).elim fun s h => ⟨s, h.1⟩
    have names : Function.Injective fun v : K => name v := fun u v same => by
      obtain ⟨d, mem⟩ := List.exists_mem_of_ne_nil _ (maps.ne_nil u)
      exact eq_of_nodup_dartsOf (maps.hasBoundary hK).nodup u v d mem (by rwa [← named same])
    exact ⟨_, _, fun _ _ => labelling_eq_labelledBy_clusterLabel deg maps hK names parts,
      isPartitionedBy_clusterLabel deg maps hK names parts,
      mul_sum_card_ports_le deg maps hK names parts⟩
  choose! y w unique once few using divided
  let lift (K) := univ.map (labelling deg (y K) (w K))
  let 𝒥 := {J : Finset _ | IsConfiguration _ (labelledLegs x) J.1 ∧ IsCoveredBy part J}
  have labelled : Set.BijOn lift 𝒦 𝒥 :=
    maps.bijOn_labelling deg (fun K hK u hu => (once K hK u hu).exists) unique
  have grouped : Set.BijOn (fun J => univ.filter (part · ⊆ J)) 𝒥
      {L | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} :=
    maps.labelled.bijOn_parts parts.pairsUp parts.nonempty (labelled.forall.2 once)
  refine ⟨fun K => {q | part q ⊆ lift K}, grouped.comp labelled, fun K hK => ⟨?_, few K hK⟩⟩
  rw [sum_eq_multiset_sum K, ← map_site_labelling deg (y K) (w K), ← bind_filter_subset (once K hK)]
  simp [Multiset.map_bind, Multiset.sum_bind, lift]
variable {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} {name : 𝒮.Site → N}
theorem formsDiscs_ports (discs : FormsDiscs 𝒮.darts) :
    FormsDiscs fun P : Patch g name => P.ports := by
  choose S fills using Patch.filled (g := g) (name := name)
  let sites (P) : Multiset 𝒮.Site := (S P).map site
  have nonempty (P) : 0 < (sites P).card := by simpa [sites, ← fills] using P.isPatch.card_pos
  have same (P) : (sites P).map 𝒮.darts = P.vertices.1.map (·.darts) := by
    simp [sites, ← fills, darts_vertex, darts_labelled]
  exact discs.contract (fun P => Multiset.card_pos.1 (nonempty P)) fun P => same P ▸ P.contractsTo
end VertexModel
open Weight VertexModel LabelledSite
variable {e t c : ℕ} (𝒟 : DiscModel e t c)
abbrev DiscModel.VertexName :=
  ShortList (Dart (Fin (e + 1) ⊕ 𝒟.Name)) × Icc (-(2 ^ t : ℕ) : Exponent (c + 2)) (2 ^ t : ℕ)
noncomputable instance : LinearOrder 𝒟.VertexName := WellOrderingRel.isWellOrder.linearOrder
def DiscModel.vertexName (s : 𝒟.vertexModel.Site) : 𝒟.VertexName :=
  (⟨𝒟.vertexModel.darts s, by simp [darts, 𝒟.length_le]⟩,
    ⟨_, Exponent.mem_Icc.2 (𝒟.abs_le s)⟩)
variable (g) (h : ℕ)
noncomputable abbrev DiscModel.patchValue (x : Bits (e + 1)) : Weight (c + 3) :=
  (ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g)
      fun P : Patch g 𝒟.vertexName => P.ports).partitionFunction
    (fun ⟨P, δ⟩ => (card (PatchConfiguration P δ) : ℤ) •
      portTerm (h * P.ports.length) (∑ v ∈ P.vertices, (v.1 0).2))
    (labelledLegs (constantString ∘ x))
theorem DiscModel.exists_patchValue_eq (x : Bits (e + 1)) : ∃ cut : Finset 𝒟.vertexModel.Site → ℕ,
    (∀ K ∈ 𝒟.configurations x, 2 ^ g * cut K ≤ 8 * #K + 2 ^ g * (e + 1)) ∧
      𝒟.patchValue g h x =
        ∑ K ∈ 𝒟.configurations x, portTerm (h * cut K) (∑ s ∈ K, 𝒟.exponent s) := by
  let name := 𝒟.vertexName
  let 𝒯 := ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g) fun P : Patch g name => P.ports
  let 𝒬 : VertexModel _ _ :=
    { Site := Σ r : 𝒯.Site, PatchConfiguration r.1 r.2, lettersAt q := 𝒯.lettersAt q.1 }
  let ports (r : 𝒯.Site) := r.1.ports.length
  let data : _ → Bits (t ^ 4 + 1) := constantString ∘ x
  have named : 𝒟.vertexModel.darts.FactorsThrough name := fun _ _ same => congr($same.1)
  obtain ⟨patches, bij, facts⟩ := exists_bijOn_patches 𝒟.formsDiscs.formsMaps 𝒟.length_le named
    data (isPatchFamily_patchConfiguration g name) 𝒟.exponent
  choose exponents few using fun K (hK : K ∈ 𝒟.configurations x) => facts K (mem_filter.1 hK).2
  refine ⟨fun K => ∑ q ∈ patches K, ports q.1, by simpa [ports] using few, ?_⟩
  let entry (q : 𝒬.Site) := portTerm (h * ports q.1) (∑ u ∈ q.2.val, 𝒟.exponent u.site)
  have entry_eq (r s) : entry ⟨r, s⟩ = portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    rw [sum_eq_multiset_sum r.1.vertices, ← s.prop.1, Multiset.map_map]
    rfl
  have fibre (r) : ∑ q with q.1 = r, entry q = (card (PatchConfiguration r.1 r.2) : ℤ) •
      portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    simp [𝒬, sum_filter, Fintype.sum_sigma (ι := 𝒯.Site), entry_eq]
  have maps : 𝒯.FormsMaps 0 := (formsDiscs_ports 𝒟.formsDiscs).ofShapes.formsMaps
  calc _ = 𝒬.partitionFunction entry (labelledLegs data) := .symm <|
        maps.partitionFunction_eq_of_sum_fibre Sigma.fst Function.injective_id (fun _ => rfl)
          (legs := fun _ => rfl) (letters := by simp [𝒬]) fun _ _ r _ => fibre r
    _ = ∑ K ∈ 𝒟.configurations x, ∏ q ∈ patches K, entry q :=
        .symm (bij.sum_filter_eq fun _ _ => rfl)
    _ = _ := sum_congr rfl fun K hK => by rw [prod_portTerm, ← mul_sum, exponents K hK]
end PlaneNet
end

-- Lib.GeometryOfNumbers.Transference
section
open Finset Module Submodule Matrix
open scoped RealInnerProductSpace
universe u
theorem Real.inv_two_notMem_zmultiples_one : 2⁻¹ ∉ (AddSubgroup.zmultiples (1 : ℝ)) := fun ⟨k, eq⟩ ↦ by
  have double : 2 * k = 1 := Int.cast_injective (α := ℝ) (by simp_all)
  omega
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : AddSubgroup E)
variable [FiniteDimensional ℝ E] {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (hm : finrank ℝ E = m)
include hρ hm
theorem AddSubgroup.exists_inner_eq_one_mul_norm_le_one [NeZero m] [Nontrivial L]
    (long : ∀ z ∈ L, z ≠ 0 → 2 * m * ρ ≤ ‖z‖) :
    ∃ a, ∃ v ∈ L, ⟪a, v⟫ = 1 ∧ ρ * ‖a‖ ≤ 1 ∧ ∀ z ∈ L, ⟪a, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have : DiscreteTopology L.toIntSubmodule :=
    .of_forall_le_norm (by positivity) fun z ne ↦ long z z.2 (Subtype.coe_ne_coe.2 ne)
  let b : Basis _ ℤ L := finBasis ℤ L.toIntSubmodule
  have := b.index_nonempty
  let e := b.equivFun.symm
  let f := Fintype.linearCombination ℝ fun i ↦ (b i : E)
  let G := gram ℝ fun i ↦ (b i : E)
  have inner_eq (x y) : x ⬝ᵥ G *ᵥ y = ⟪f x, f y⟫ := star_dotProduct_gram_mulVec _ x y
  have f_eq (x) : f ((↑) ∘ x) = e x := by
    simp [e, f, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  have large (x : _ → ℤ) (ne : x ≠ 0) : 1 ≤ (2 * m * ρ)⁻¹ ^ 2 * ((↑) ∘ x ⬝ᵥ G *ᵥ (↑) ∘ x) := by
    have le := long _ (e x).2 (by simpa)
    grw [inner_eq, real_inner_self_eq_norm_sq, f_eq, ← le]
    simp [field]
  have posDef : G.PosDef := (posSemidef_gram ℝ _).posDef_of_one_le_mul (by positivity) large
  have rank_le := (linearIndependent_of_posDef_gram posDef).fintype_card_le_finrank.trans_eq hm
  obtain ⟨x, u, one, short : ρ ^ 2 * ((↑) ∘ x ⬝ᵥ G⁻¹ *ᵥ (↑) ∘ x) < 1⟩ :=
    posDef.exists_dotProduct_eq_one_inv_lt (c' := ρ ^ 2) (by positivity) (by positivity)
      (by grw [rank_le, rank_le]; simp [field]) large
  let a := f (G⁻¹ *ᵥ (↑) ∘ x)
  have product (y) : ⟪a, f y⟫ = (↑) ∘ x ⬝ᵥ y := by
    rw [real_inner_comm, ← inner_eq]
    simp [posDef.det_pos.ne', dotProduct_comm]
  have integer (y) : ⟪a, e y⟫ = (x ⬝ᵥ y : ℤ) := by simp [← f_eq, product, dotProduct]
  refine ⟨a, e u, (e u).2, by simp [integer, one], ?_, fun z hz ↦ ?_⟩
  · grw [← sq_le_one_iff₀ (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, product, short]
  · exact ⟨x ⬝ᵥ e.symm ⟨z, hz⟩, by simp [← integer]⟩
theorem AddSubgroup.exists_norm_sub_le {y : E}
    (hy : ∀ c, ρ * ‖c‖ ≤ m → (∀ z ∈ L, ⟪c, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ z ∈ L, ‖y - z‖ ≤ m ^ 2 * ρ := by
  induction m generalizing E with
  | zero => exact ⟨0, L.zero_mem, by simp [finrank_zero_iff_forall_zero.1 hm y]⟩
  | succ m ih =>
  have : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  rw [Nat.cast_succ] at hy ⊢
  obtain rfl | _ := L.bot_or_nontrivial
  ·
    suffices ‖y‖ ≤ ρ from ⟨0, zero_mem _, by grw [sub_zero, this, ← m.cast_nonneg]; simp⟩
    refine le_of_not_gt fun long ↦ Real.inv_two_notMem_zmultiples_one ?_
    have pos : 0 < ‖y‖ := hρ.trans long
    have half : ⟪(2 * ‖y‖ ^ 2)⁻¹ • y, y⟫ = 2⁻¹ := by simp [inner_smul_left, field]
    refine half ▸ hy _ ?_ (by simp)
    grw [long, ← m.cast_nonneg]
    simp [norm_smul, field]
  have project {a v} (one : ⟪a, v⟫ = 1)
      (dual : ∀ c, ⟪c, a⟫ = 0 → ρ * ‖c‖ ≤ m →
        (∀ z ∈ L, ⟪c - ⟪c, v⟫ • a, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c - ⟪c, v⟫ • a, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
      ∃ z ∈ L, ‖y - z - ⟪a, y - z⟫ • v‖ ≤ m ^ 2 * ρ := by
    let p : E →ₗ[ℝ] (ℝ ∙ a)ᗮ := (LinearMap.id - (innerₗ E a).smulRight v).codRestrict _ fun x ↦
      mem_orthogonal_singleton_iff_inner_right.2 (by simp [inner_sub_right, inner_smul_right, one])
    have adjoint (c : (ℝ ∙ a)ᗮ) (x) : ⟪c.1, p x⟫ = ⟪c - ⟪c.1, v⟫ • a, x⟫ := by
      simp [p, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mul_comm]
    obtain ⟨_, ⟨z, hz, rfl⟩, near⟩ := ih (L.map p.toAddMonoidHom)
      (finrank_orthogonal_span_singleton fun zero ↦ by simp [zero] at one) (y := p y) fun c le ↦ by
        simpa [adjoint] using dual c (mem_orthogonal_singleton_iff_inner_left.1 c.2) le
    exact ⟨z, hz, (congrArg norm (map_sub p y z)).trans_le near⟩
  by_cases! short : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < 2 * (m + 1) * ρ
  ·
    obtain ⟨v, hv, ne, short⟩ := short
    let a := (‖v‖ ^ 2)⁻¹ • v
    obtain ⟨z, hz, near⟩ := project (show ⟪a, v⟫ = 1 by simp [a, inner_smul_left, ne])
      fun c zero le ↦ by
        have orthogonal : ⟪c, v⟫ = 0 := by simpa [a, inner_smul_right, ne] using zero
        simpa [orthogonal] using hy c (le.trans (by simp))
    set t := ⟪a, y - z⟫
    refine ⟨z + round t • v, add_mem hz (zsmul_mem hv _), ?_⟩
    calc _ = ‖y - z - t • v + (t - round t) • v‖ := congrArg norm (by module)
      _ ≤ m ^ 2 * ρ + 1 / 2 * (2 * (m + 1) * ρ) := by
          grw [norm_add_le, near, norm_smul, Real.norm_eq_abs, abs_sub_round, short]
      _ ≤ _ := by linarith [show 0 ≤ m * ρ by positivity]
  obtain ⟨a, v, hv, one, a_le, integer⟩ :=
    L.exists_inner_eq_one_mul_norm_le_one hρ hm (mod_cast short)
  have at_y : ⟪a, y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := hy a (a_le.trans (by simp)) integer
  obtain ⟨z, hz, near⟩ := project one fun c _ le hc ↦ by
    set t := ⟪c, v⟫
    have short : ρ * ‖c - (t - round t) • a‖ ≤ m + 1 := by
      grw [norm_sub_le, norm_smul, Real.norm_eq_abs, abs_sub_round]
      linarith
    have shift {x} (hx : ⟪a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c - (t - round t) • a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) ↔ ⟪c - t • a, x⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
      rw [sub_smul, ← sub_add, inner_add_left, Int.cast_smul_eq_zsmul, inner_smul_left_eq_smul]
      exact AddSubgroup.add_mem_cancel_right _ (zsmul_mem hx _)
    rw [← shift at_y]
    exact hy _ short fun z hz ↦ (shift (integer z hz)).2 (hc z hz)
  obtain ⟨k, hk⟩ := sub_mem at_y (integer z hz)
  refine ⟨z + k • v, add_mem hz (zsmul_mem hv k), ?_⟩
  calc _ = ‖y - z - ⟪a, y - z⟫ • v‖ := by
        simp [inner_sub_right, ← hk, sub_sub, Int.cast_smul_eq_zsmul]
    _ ≤ m ^ 2 * ρ := near
    _ ≤ _ := by gcongr; simp
omit hρ hm in
theorem AddMonoidHom.mem_closure_of_dual {G : Type*} [AddCommGroup G] (f : G →+ E) {D R : ℝ}
    (hD : finrank ℝ E ≤ D) (D_pos : 0 < D) (hR : 0 < R) {g : G}
    (dual : ∀ c, ‖c‖ ≤ R → (∀ h, ⟪c, f h⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) → ⟪c, f g⟫ = 0) :
    g ∈ AddSubgroup.closure {h | ‖f h‖ ≤ 3 * (D ^ 3 / R)} := by
  have dense (t : ℝ) : ∃ h, dist (t • f g) (f h) < 3 / 2 * (D ^ 3 / R) := by
    obtain ⟨_, ⟨h, rfl⟩, near⟩ := f.range.exists_norm_sub_le (ρ := D / R) (by positivity) rfl
      (y := t • f g) fun c short integer ↦ by
        have le : ‖c‖ ≤ R := by simpa [field] using short.trans hD
        simp [inner_smul_right, dual c le fun h ↦ integer _ ⟨h, rfl⟩]
    refine ⟨h, ?_⟩
    grw [dist_eq_norm, near, hD]
    exact (lt_mul_left (by positivity) (by norm_num)).trans_eq' (by ring)
  refine AddSubgroup.mem_of_isPreconnected f
    (isPreconnected_range (f := fun t : ℝ ↦ t • f g) (by fun_prop)) (Set.forall_mem_range.2 dense)
    (fun a b lt ↦ AddSubgroup.subset_closure ?_) ⟨0, by simp⟩ ⟨1, by simp⟩
  show ‖f (-a + b)‖ ≤ _
  rw [map_add, map_neg, ← dist_eq_norm_neg_add]
  linarith
end
section
variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → ℝ)}
variable (H) in
theorem AddSubgroup.exists_pi_norm_sub_le {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ c : ι → ℝ, (∀ i, |c i| ≤ R) → (∀ x ∈ H, c ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → c ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, H.zero_mem, by simp [Subsingleton.elim y 0]⟩
  let L := H.comap (WithLp.addEquiv 2 _).toAddMonoidHom
  have dual (c) (short : ‖c‖ ≤ R) (integer : ∀ z ∈ L, ⟪c, z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c, .toLp 2 y⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
    have value (z) : ⟪c, z⟫ = c ⬝ᵥ z := by simp [PiLp.inner_apply, dotProduct, mul_comm]
    have entry_le (i) : |c i| ≤ ‖c‖ := PiLp.norm_apply_le c i
    simp only [value] at integer ⊢
    exact hy c (fun i ↦ (entry_le i).trans short) fun x ↦ integer (.toLp 2 x)
  obtain ⟨x, hx, near⟩ := L.exists_norm_sub_le (ρ := Fintype.card ι / R) (by positivity)
    finrank_euclideanSpace fun c short ↦ dual c (by simpa [field] using short)
  exact ⟨_, hx, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (PiLp.norm_apply_le _ i).trans (near.trans_eq (by ring))⟩
private abbrev transferenceClosure45 (T : Set (ι → ℝ)) := closure T
variable (lattice : ∀ a : ι → ℤ, (↑) ∘ a ∈ H)
include lattice
theorem AddSubgroup.exists_norm_sub_le_of_intCast_mem {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ i, |(l i : ℝ)| ≤ R) → (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → (↑) ∘ l ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  classical
  refine H.exists_pi_norm_sub_le hR fun c short integer ↦ ?_
  choose l hl using fun i ↦ integer _ (lattice (Pi.single i 1))
  obtain rfl : (↑) ∘ l = c := funext fun i ↦ by simpa [dotProduct, Pi.single_apply] using hl i
  exact hy l short integer
theorem AddSubgroup.mem_closure_of_intCast_mem {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) → (↑) ∘ l ⬝ᵥ y ∈ (AddSubgroup.zmultiples (1 : ℝ))) :
    y ∈ transferenceClosure45 (H : Set (ι → ℝ)) := by
  refine Metric.mem_closure_iff.2 fun ε pos ↦ ?_
  obtain ⟨ρ, hρ, small⟩ := exists_pos_mul_lt pos (Fintype.card ι ^ 3)
  obtain ⟨x, hx, near⟩ := exists_norm_sub_le_of_intCast_mem lattice (inv_pos.2 hρ) fun l _ ↦ hy l
  rw [div_inv_eq_mul] at near
  exact ⟨x, hx, (dist_eq_norm ..).trans_lt (near.trans_lt small)⟩
end
open Fintype (card)
variable {X J : Type} [Fintype X] [Fintype J] {R : J → X → ℤ} {S : X → ℤ} {q : ℕ}
  (hq : 0 < q) (h : ∀ y : X → ℤ, (∀ x, |y x| ≤ q) → (∀ j, y ⬝ᵥ R j = 0) → y ⬝ᵥ S = 0)
include hq h
theorem exists_abs_sub_le_of_orthogonal : ∃ (k : J → ℤ) (Z : X → ℤ),
    ∀ x, |S x - (∑ j, k j * R j x + Z x * q)| ≤ card X ^ 3 + ∑ j, |R j x| := by
  classical
  let φ := Fintype.linearCombination ℝ fun j ↦ ((↑) ∘ R j : X → ℝ)
  let H := (φ.toAddMonoidHom.coprod ((Int.castAddHom ℝ).compLeft X)).range
  let s : X → ℝ := (q : ℝ)⁻¹ • (↑) ∘ S
  have value (y u : X → ℤ) : (↑) ∘ y ⬝ᵥ (↑) ∘ u = ((y ⬝ᵥ u : ℤ) : ℝ) := by simp [dotProduct]
  have relations (y : X → ℤ) (short : ∀ x, |(y x : ℝ)| ≤ q)
      (integer : ∀ x ∈ H, (↑) ∘ y ⬝ᵥ x ∈ (AddSubgroup.zmultiples (1 : ℝ))) : y ⬝ᵥ S = 0 := by
    refine h y (mod_cast short ·) fun j ↦ ?_
    have multiple (c : ℝ) : c * (y ⬝ᵥ R j : ℤ) ∈ (AddSubgroup.zmultiples (1 : ℝ)) := by
      simpa [φ, value] using integer _ ⟨(Pi.single j c, 0), rfl⟩
    by_contra ne
    exact Real.inv_two_notMem_zmultiples_one (by simpa [ne] using multiple (2⁻¹ / (y ⬝ᵥ R j : ℤ)))
  have lattice (Z : X → ℤ) : (↑) ∘ Z ∈ H := ⟨(0, Z), by simp [funext_iff]⟩
  obtain ⟨_, ⟨⟨g, Z⟩, rfl⟩, near⟩ : ∃ x ∈ H, ‖s - x‖ ≤ card X ^ 3 / q :=
    H.exists_norm_sub_le_of_intCast_mem lattice (by positivity) fun y short integer ↦ by
      have orthogonal : (↑) ∘ y ⬝ᵥ s = 0 := by simp [s, value, relations y short integer]
      exact orthogonal ▸ zero_mem _
  refine ⟨fun j ↦ round (q * g j), Z, fun x ↦ ?_⟩
  have le : |s x - (φ g x + Z x)| ≤ card X ^ 3 / q := (norm_le_pi_norm _ x).trans near
  rify
  calc _ = |q * (s x - (φ g x + Z x)) + ∑ j, (q * g j - round (q * g j)) * R j x| := by
        congr 1
        simp [s, φ, Fintype.linearCombination_apply, sub_mul, mul_assoc, ← mul_sum, field]
        ring
    _ ≤ q * |s x - (φ g x + Z x)| + ∑ j, |q * g j - round (q * g j)| * |(R j x : ℝ)| := by
      grw [abs_add_le, abs_sum_le_sum_abs]
      simp
    _ ≤ card X ^ 3 + ∑ j, |(R j x : ℝ)| := by
      grw [le, abs_sub_round, one_half_lt_one]
      simp [field]
end

-- Lib.NumberField.House.RowNorm
section
open NumberField Finset Tensor
open scoped House
noncomputable section
namespace Matrix
variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  (a : Matrix ρ κ (𝓞 K))
def hadamardSize : ℝ := ∑ j, Real.log (mass (a j) + 1)
theorem hadamardSize_nonneg : 0 ≤ a.hadamardSize :=
  sum_nonneg fun _ _ => Real.log_nonneg (le_add_of_nonneg_left mass_nonneg)
@[simp] theorem hadamardSize_fromRows (b : Matrix ι κ (𝓞 K)) :
    (a.fromRows b).hadamardSize = a.hadamardSize + b.hadamardSize := by
  simp [hadamardSize, mass]
omit [Fintype ρ]
@[simp] theorem mass_zero (j) : mass ((0 : Matrix ρ κ (𝓞 K)) j) = 0 := by simp [mass]
@[simp] theorem mass_one [DecidableEq κ] (j) : mass ((1 : Matrix κ κ (𝓞 K)) j) = 1 := by
  simp [mass, Matrix.one_apply, apply_ite]
@[simp] theorem hadamardSize_one [DecidableEq κ] :
    (1 : Matrix κ κ (𝓞 K)).hadamardSize = Fintype.card κ * Real.log 2 := by
  simp [hadamardSize, one_add_one_eq_two]
@[simp] theorem mass_fromCols (b : Matrix ρ ι (𝓞 K)) (j) :
    mass (a.fromCols b j) = mass (a j) + mass (b j) := by
  simp [mass]
@[simp] theorem mass_natCast_smul (q : ℕ) (j) : mass (((q : 𝓞 K) • a) j) = q * mass (a j) := by
  simp [mass, house_nat_mul, Finset.mul_sum]
theorem mass_mul_le {w : Matrix κ ι (𝓞 K)} {c : κ → ℝ} (le : ∀ k, mass (w k) ≤ c k) (j) :
    mass ((a * w) j) ≤ ∑ k, house (a j k : K) * c k :=
  calc _ ≤ ∑ i, ∑ k, ‖a j k‖ * ‖w k i‖ := sum_le_sum fun i _ => by
        grw [Matrix.mul_apply, norm_sum_le, norm_mul_le]
    _ = ∑ k, ‖a j k‖ * mass (w k) := by simpa only [mass, Finset.mul_sum] using sum_comm
    _ ≤ ∑ k, ‖a j k‖ * c k := by grw [le]
end Matrix
end
end
