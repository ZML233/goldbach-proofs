import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M000

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Combinatorics.CardBound
section
section
namespace Set
end Set
open Set
variable {α β : Type*} {s t : Set α} {x y : ℝ}
def Set.CardLE (s : Set α) (x : ℝ) : Prop := s.Finite ∧ (s.ncard : ℝ) ≤ x
theorem Set.cardLE_natCast_iff {n : ℕ} : s.CardLE n ↔ s.encard ≤ n := by
  rw [CardLE, Nat.cast_le, encard_le_coe_iff_finite_ncard_le]
theorem Set.CardLE.mono (h : t.CardLE x) (hst : s ⊆ t) (hxy : x ≤ y) : s.CardLE y :=
  ⟨h.1.subset hst, by grw [ncard_le_ncard hst h.1, h.2, hxy]⟩
theorem Set.CardLE.union (hs : s.CardLE x) (ht : t.CardLE y) : (s ∪ t).CardLE (x + y) :=
  ⟨hs.1.union ht.1, by grw [ncard_union_le, Nat.cast_add, hs.2, ht.2]⟩
theorem Set.CardLE.biUnion {ι : Type*} (I : Finset ι) {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i ∈ I, (s i).CardLE (x i)) : (⋃ i ∈ I, s i).CardLE (∑ i ∈ I, x i) := by
  refine ⟨I.finite_toSet.biUnion fun i hi ↦ (h i hi).1, ?_⟩
  grw [I.set_ncard_biUnion_le, Nat.cast_sum]
  exact Finset.sum_le_sum fun i hi ↦ (h i hi).2
theorem Set.CardLE.image (h : s.CardLE x) (f : α → β) : (f '' s).CardLE x :=
  ⟨h.1.image f, by grw [ncard_image_le h.1, h.2]⟩
theorem Set.CardLE.of_injOn {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (inj : InjOn f s) : s.CardLE x :=
  ⟨h.1.of_injOn maps inj, by grw [ncard_le_ncard_of_injOn f maps inj h.1, h.2]⟩
theorem Set.CardLE.of_cover {t : Set β} (h : t.CardLE x) {S : β → Set α} (hy : 0 ≤ y)
    (hS : ∀ b ∈ t, (S b).CardLE y) (cover : ∀ a ∈ s, ∃ b ∈ t, a ∈ S b) : s.CardLE (x * y) := by
  obtain ⟨T, rfl⟩ := h.1.exists_finset_coe
  exact (CardLE.biUnion T hS).mono (by simpa [subset_def]) (by grw [← h.2]; simp)
theorem Set.CardLE.of_fibers {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (hy : 0 ≤ y) (fiber : ∀ b ∈ t, {a ∈ s | f a = b}.CardLE y) : s.CardLE (x * y) :=
  h.of_cover hy fiber fun _ ha ↦ ⟨_, maps ha, ha, rfl⟩
theorem Set.CardLE.pi {ι : Type*} [Fintype ι] {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i, (s i).CardLE (x i)) : (univ.pi s).CardLE (∏ i, x i) := by
  refine ⟨Finite.pi fun i ↦ (h i).1, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), Nat.card_pi, Nat.cast_prod]
  gcongr with i
  exact (h i).2
theorem Set.MapsTo.exists_finset_representatives {f : α → β} {T : Finset β} (maps : MapsTo f s T) :
    ∃ S : Finset α, ↑S ⊆ s ∧ S.card ≤ T.card ∧ ∀ a ∈ s, ∃ b ∈ S, f b = f a := by
  obtain ⟨S, subset, bijective⟩ := s.exists_subset_bijOn f
  lift S to Finset α using T.finite_toSet.of_injOn (maps.mono_left subset) bijective.injOn
  exact ⟨S, subset, Finset.card_le_card_of_injOn f (maps.mono_left subset) bijective.injOn,
    fun a ha ↦ bijective.surjOn ⟨a, ha, rfl⟩⟩
theorem Set.Finite.exists_range_eq (finite : s.Finite) (nonempty : s.Nonempty) {n : ℕ}
    (le : s.ncard ≤ n) : ∃ t : Fin n → α, range t = s := by
  have := finite.fintype
  obtain ⟨t, onto⟩ : ∃ t : Fin n → s, t.Surjective := Function.exists_surjective_iff.2
    ⟨⟨fun _ ↦ nonempty.to_subtype.some⟩, Function.Embedding.nonempty_of_card_le (by simpa)⟩
  exact ⟨(↑) ∘ t, by simp [onto.range_comp]⟩
theorem Set.InjOn.exists_finset_card_le_of_abs_le {ι : Type*} [Fintype ι] {v : α → ι → ℤ} {B : ℕ}
    (inj : InjOn v s) (le : ∀ a ∈ s, ∀ i, |v a i| ≤ B) :
    ∃ S : Finset α, S = s ∧ S.card ≤ (2 * B + 1) ^ Fintype.card ι := by
  classical
  have box : MapsTo v s (Finset.Icc (-B : ι → ℤ) B) := by
    simpa [MapsTo, abs_le, Pi.le_def, forall_and] using le
  lift s to Finset α using (Finset.finite_toSet _).of_injOn box inj
  refine ⟨s, rfl, (Finset.card_le_card_of_injOn v box inj).trans_eq ?_⟩
  simp [Pi.card_Icc, show (B + 1 + B : ℤ).toNat = 2 * B + 1 by omega]
theorem Int.abs_card_Icc_ceil_floor_sub_le {a b : ℝ} (hab : a ≤ b) :
    |((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have ceil_le : ⌈a⌉ ≤ ⌊b⌋ + 1 := (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have card_eq : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ⌊b⌋ + 1 - ⌈a⌉ :=
    mod_cast Int.card_Icc_of_le _ _ ceil_le
  rw [card_eq, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · linarith [Int.floor_le b, Int.le_ceil a]
theorem Int.abs_ncard_triangle_sub_le {β r : ℝ} (pos : 0 < β + r) (n : ℕ) :
    |{(u, v) : ℤ × ℤ | (0 ≤ v ∧ β * v ≤ u) ∧ u + r * v ≤ (β + r) * n}.ncard -
      (β + r) / 2 * n * (n + 1)| ≤ n + 1 := by
  let row (v : ℕ) : Finset ℤ := Finset.Icc ⌈β * v⌉ ⌊(β + r) * n - r * v⌋
  have error (v) (hv : v ∈ Finset.range (n + 1)) : |(row v).card - (β + r) * (n - v)| ≤ 1 := by
    have v_le : (v : ℝ) ≤ n := mod_cast Finset.mem_range_succ_iff.1 hv
    convert Int.abs_card_Icc_ceil_floor_sub_le (a := β * v) (b := (β + r) * n - r * v)
      (by nlinarith) using 3
    ring
  have lengths : ∑ v ∈ Finset.range (n + 1), (β + r) * (n - v) = (β + r) / 2 * n * (n + 1) := by
    convert Finset.sum_range_sub' (fun v : ℕ ↦ (β + r) / 2 * (n - v) * (n + 1 - v)) (n + 1)
      using 2 <;> push_cast <;> ring
  have count : |((Finset.range (n + 1)).sigma row).card - (β + r) / 2 * n * (n + 1)| ≤ n + 1 := by
    grw [Finset.card_sigma, Nat.cast_sum, ← lengths, ← Finset.sum_sub_distrib,
      Finset.abs_sum_le_sum_abs, Finset.sum_le_sum error]
    simp
  convert count using 4
  rw [← ncard_coe_finset, eq_comm]
  refine ncard_congr (fun x _ ↦ (x.2, x.1)) ?maps (by grind) ?onto
  case maps => simp [row, Int.ceil_le, Int.le_floor, le_sub_iff_add_le]
  case onto =>
    rintro ⟨u, v⟩ ⟨⟨v_nonneg, left⟩, right⟩
    lift v to ℕ using v_nonneg
    have v_le : (v : ℤ) ≤ (n : ℝ) := by nlinarith
    exact ⟨⟨v, u⟩, by simp_all [row, Int.ceil_le, Int.le_floor, le_sub_iff_add_le], rfl⟩
end
theorem Real.exists_classes_mul_abs_sub_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    ∃ f : ℝ → SignType × ℤ, (f '' {r | |log r| ≤ L}).CardLE (18 * L * P) ∧
      ∀ r s, f r = f s → P * |r - s| ≤ |r| := by
  refine ⟨fun r ↦ (SignType.sign r, ⌊2 * P * log r⌋), ?few, fun r s same ↦ ?close⟩
  case few =>
    let x := 2 * P * L
    have large : 2 ≤ x := by nlinarith
    let box : Finset (SignType × ℤ) := .univ ×ˢ .Icc ⌊-x⌋ ⌊x⌋
    have card_eq : (box.card : ℤ) = 3 * (⌊x⌋ + 1 - ⌊-x⌋) := by
      rw [Finset.card_product, Nat.cast_mul,
        Int.card_Icc_of_le _ _ (Int.le_add_one (Int.floor_mono (by linarith)))]
      rfl
    refine Set.CardLE.mono ⟨box.finite_toSet, le_rfl⟩ (Set.image_subset_iff.2 fun r hr ↦ ?_) ?_
    · have le : |2 * P * log r| ≤ x := by grw [abs_mul, abs_of_pos (by positivity), hr.out]
      simpa [box] using ⟨Int.floor_mono (neg_le_of_abs_le le), Int.floor_mono (le_of_abs_le le)⟩
    · rify at card_eq
      rw [Set.ncard_coe_finset, card_eq]
      linarith [Int.floor_le x, Int.lt_floor_add_one (-x)]
  case close =>
    obtain ⟨sign_eq, floor_eq⟩ := Prod.mk.inj same
    let t := log s - log r
    have close : 2 * P * |t| < 1 := by
      simpa [← mul_sub, abs_mul, abs_of_pos (one_pos.trans_le hP)] using
        Int.abs_sub_lt_one_of_floor_eq_floor floor_eq.symm
    have polar (x : ℝ) : SignType.sign x * exp (log x) = x := by
      obtain rfl | ne := eq_or_ne x 0 <;> simp [*, exp_log_eq_abs]
    have s_eq := calc s = SignType.sign r * exp (log r + t) := by simp [t, sign_eq, polar]
      _ = r * exp t := by rw [exp_add, ← mul_assoc, polar]
    calc P * |r - s| = P * |exp t - 1| * |r| := by
          rw [s_eq, abs_sub_comm, ← mul_sub_one, abs_mul]
          ring
      _ ≤ P * (2 * |t|) * |r| := by grw [abs_exp_sub_one_le (by nlinarith [abs_nonneg t])]
      _ ≤ |r| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
theorem Set.Finite.exists_natCast_notMem {R : Type*} [AddMonoidWithOne R] [CharZero R] {B : Set R}
    (hB : B.Finite) : ∃ n ≤ B.ncard, (n : R) ∉ B := by
  by_contra! mem
  exact Nat.not_succ_le_self _ <| Set.le_ncard_of_inj_on_range Nat.cast
    (fun n hn ↦ mem n (Nat.le_of_lt_succ hn)) (fun _ _ _ _ eq ↦ Nat.cast_injective eq) hB
theorem Monotone.exists_gap {ι α : Type*} [Fintype ι] [Preorder α] {u : ℕ → α} (mono : Monotone u)
    (a : ι → α) : ∃ j ≤ Fintype.card ι, ∀ i, a i ≤ u (j + 1) → a i ≤ u j := by
  by_contra! crowded
  choose f new old using fun j : Fin (Fintype.card ι + 1) ↦ crowded j j.is_le
  have injective : f.Injective :=
    .of_lt_imp_ne fun j k lt eq ↦ old k (by grw [← eq, new j, mono lt])
  simpa using Fintype.card_le_of_injective f injective
theorem Module.Basis.exists_map_eq_zero_abs_repr_le {κ M G : Type*} [Fintype κ] [Nonempty κ]
    [AddCommGroup M] [AddGroup G] [Finite G] (b : Basis κ ℤ M) (f : M →+ G) {t : ℝ} (nonneg : 0 ≤ t)
    (le : Nat.card G ≤ t ^ Fintype.card κ) : ∃ a ≠ 0, f a = 0 ∧ ∀ k, |(b.repr a k : ℝ)| ≤ t := by
  choose point coord using fun u : κ → Fin (⌊t⌋₊ + 1) ↦ b.equivFun.surjective (u ·)
  replace coord (u k) : b.repr (point u) k = u k := congrFun (coord u) k
  have lt : Nat.card G < Nat.card (κ → Fin (⌊t⌋₊ + 1)) := by
    rify [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := κ)]
    grw [le, ← Nat.lt_floor_add_one]
  obtain ⟨u, u', same : f (point u) = f (point u'), ne⟩ :=
    Function.not_injective_iff.1 (mt (Nat.card_le_card_of_injective (f ∘ point)) lt.not_ge)
  have close (k) : |b.repr (point u - point u') k| ≤ ⌊t⌋₊ := by grind [Finsupp.sub_apply]
  refine ⟨point u - point u', ?_, by simp [same],
    fun k ↦ (Nat.floor_le nonneg).trans' (mod_cast close k)⟩
  simpa [sub_eq_zero, b.ext_elem_iff, coord, Fin.val_inj, funext_iff] using ne
end

-- Lib.Topology.MinkowskiSum
section
open Pointwise Filter Topology Metric
protected theorem IsCompact.convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  let ι := Fin (Module.finrank ℝ E + 1)
  let simplex : Set (ι → ℝ) := convexHull ℝ (.range (Pi.single · 1))
  have hull (z : ι → E) : (fun w => ∑ i, w i • z i) '' simplex = convexHull ℝ (.range z) := by
    simpa [← Set.range_comp'] using!
      (Fintype.linearCombination ℝ z).image_convexHull (.range (Pi.single · 1))
  have compact : IsCompact (⋃ z ∈ Set.univ.pi fun _ : ι => K, convexHull ℝ (.range z)) := by
    simp only [← hull, Set.iUnion_image_right, ← Set.image_prod]
    exact (((Set.finite_range _).isCompact_convexHull ℝ).prod
      (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  convert compact
  refine subset_antisymm (fun x hx => ?_)
    (by simp +contextual [convexHull_mono, Set.range_subset_iff])
  obtain ⟨t, independent, subset, mem⟩ : ∃ t : Finset E, AffineIndependent ℝ ((↑) : t → E) ∧
      ↑t ⊆ K ∧ x ∈ convexHull ℝ ↑t := by simpa using convexHull_eq_union.le hx
  have few : (t : Set E).ncard ≤ Module.finrank ℝ E + 1 := by
    grw [Set.ncard_coe_finset, ← Fintype.card_coe, independent.card_le_finrank_succ,
      Submodule.finrank_le]
  obtain ⟨z, eq⟩ := t.finite_toSet.exists_range_eq (convexHull_nonempty_iff.1 ⟨x, mem⟩) few
  exact Set.mem_iUnion₂.2 ⟨z, fun i _ => subset (eq.le ⟨i, rfl⟩), by rwa [eq]⟩
namespace TopologicalSpace.NonemptyCompacts
section Union
variable {E : Type*} [TopologicalSpace E]
instance : Insert E (NonemptyCompacts E) := ⟨({·} ⊔ ·)⟩
@[simp] theorem coe_insert (p : E) (S : NonemptyCompacts E) :
    (↑(insert p S) : Set E) = insert p ↑S := rfl
@[simp] theorem mem_sup {p : E} {S T : NonemptyCompacts E} : p ∈ S ⊔ T ↔ p ∈ S ∨ p ∈ T := .rfl
@[simp] theorem mem_insert {p q : E} {S : NonemptyCompacts E} : p ∈ insert q S ↔ p = q ∨ p ∈ S :=
  .rfl
theorem induction_of_isClosed {p : NonemptyCompacts E → Prop} (closed : IsClosed {S | p S})
    (point : ∀ x, p {x}) (union : ∀ S, p S → ∀ T, p T → p (S ⊔ T)) (S) : p S := by
  refine dense_setOfPred_finite.induction (fun S finite => ?_) closed S
  have points : S = finite.toFinset.sup' (by simpa using S.nonempty) ({·}) :=
    le_antisymm (fun x hx => singleton_le_iff.1 (Finset.le_sup' _ (by simpa))) (by simp)
  exact points ▸ Finset.sup'_induction _ _ union fun x _ => point x
instance [T1Space E] : CompactIccSpace (NonemptyCompacts E) :=
  ⟨fun {_ S} => (isCompact_subsets_of_isCompact S.isCompact).inter_left isClosed_Ici⟩
end Union
section Algebra
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]
instance : Zero (NonemptyCompacts E) := ⟨{0}⟩
@[simp] theorem mem_zero {p : E} : p ∈ (0 : NonemptyCompacts E) ↔ p = 0 := .rfl
variable [ContinuousAdd E]
instance : Add (NonemptyCompacts E) :=
  ⟨fun S T => ⟨⟨S + T, S.isCompact.add T.isCompact⟩, S.nonempty.add T.nonempty⟩⟩
@[simp] theorem coe_add (S T : NonemptyCompacts E) : (↑(S + T) : Set E) = ↑S + ↑T := rfl
theorem add_sup (S T U : NonemptyCompacts E) : S + (T ⊔ U) = (S + T) ⊔ (S + U) :=
  SetLike.coe_injective Set.add_union
instance : AddCommMonoid (NonemptyCompacts E) :=
  { add_assoc _ _ _ := SetLike.coe_injective (add_assoc ..)
    zero_add _ := SetLike.coe_injective (zero_add ..), add_zero _ := SetLike.coe_injective (add_zero ..), add_comm _ _ := SetLike.coe_injective (add_comm ..)
    nsmul := nsmulRec
  }
@[simp] theorem mem_singleton_add {S : NonemptyCompacts E} {p q : E} : p ∈ {q} + S ↔ p - q ∈ S :=
  show p ∈ ({q} : Set E) + (S : Set E) ↔ _ by simp [neg_add_eq_sub]
variable [Module ℝ E] [ContinuousSMul ℝ E]
instance : DistribMulAction ℝ (NonemptyCompacts E) where
  smul t S := ⟨⟨t • S, S.isCompact.smul t⟩, S.nonempty.smul_set⟩
  one_smul _ := SetLike.coe_injective (one_smul ..)
  mul_smul _ _ _ := SetLike.coe_injective (mul_smul ..)
  smul_zero _ := SetLike.coe_injective (smul_zero ..)
  smul_add _ _ _ := SetLike.coe_injective (smul_add ..)
instance : SMulWithZero ℝ (NonemptyCompacts E) where
  zero_smul S := SetLike.coe_injective (Set.zero_smul_set S.nonempty)
instance : ContinuousAdd (NonemptyCompacts E) where
  continuous_add := (continuous_add.nonemptyCompacts_map.comp continuous_prod).congr fun _ =>
    SetLike.coe_injective (Set.add_image_prod ..)
instance : ContinuousSMul ℝ (NonemptyCompacts E) where
  continuous_smul := continuous_snd.nonemptyCompacts_map' (g := fun p x => p.1 • x) (by fun_prop)
@[simp] theorem coe_smul (t : ℝ) (S : NonemptyCompacts E) :
    (↑(t • S) : Set E) = t • ↑S := rfl
instance : IsOrderedAddMonoid (NonemptyCompacts E) where add_le_add_left _ _ le _ := Set.add_subset_add_right le
theorem add_smul_le (a b : ℝ) (S : NonemptyCompacts E) : (a + b) • S ≤ a • S + b • S :=
  Set.add_smul_subset ..
theorem mem_smul_add_smul {S T : NonemptyCompacts E} {a b : ℝ} {p : E} :
    p ∈ a • S + b • T ↔ ∃ x ∈ S, ∃ y ∈ T, a • x + b • y = p :=
  show p ∈ a • (S : Set E) + b • (T : Set E) ↔ _ by simp [Set.mem_add, Set.mem_smul_set]
variable [T2Space E]
theorem isClosed_setOf_convex : IsClosed {S : NonemptyCompacts E | Convex ℝ (S : Set E)} := by
  have closed (a b : ℝ) : IsClosed {S : NonemptyCompacts E | a • S + b • S ≤ S} :=
    isClosed_le (by fun_prop) continuous_id
  simp only [convex_iff_pointwise_add_subset, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact closed ..
theorem exists_add_le_sup_add {R B : NonemptyCompacts E} (convex : Convex ℝ (R ∪ B : Set E)) :
    ∃ I ≤ R, I ≤ B ∧ R + B ≤ R ⊔ B + I := by
  have meet {r b} (hr : r ∈ R) (hb : b ∈ B) : (segment ℝ r b ∩ (R ∩ B)).Nonempty :=
    isPreconnected_closed_iff.1 (convex_segment r b).isPreconnected _ _ R.isCompact.isClosed
      B.isCompact.isClosed (convex.segment_subset (.inl hr) (.inr hb))
      ⟨r, left_mem_segment .., hr⟩ ⟨b, right_mem_segment .., hb⟩
  refine ⟨⟨⟨_, R.isCompact.inter B.isCompact⟩,
    (meet R.nonempty.some_mem B.nonempty.some_mem).right⟩,
    Set.inter_subset_left, Set.inter_subset_right, ?_⟩
  rintro _ ⟨r, hr, b, hb, rfl⟩
  obtain ⟨_, ⟨s, t, hs, ht, sum, rfl⟩, both⟩ := meet hr hb
  have mirror : s • b + t • r ∈ R ⊔ B := convex (.inr hb) (.inl hr) hs ht sum
  exact ⟨_, mirror, _, both, by linear_combination (norm := module) sum • (r + b)⟩
end Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem continuous_pi_of_convexOn {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {f : (ι → NonemptyCompacts E) → ℝ} (nonneg : ∀ k, 0 ≤ f k)
    (mono : ∀ k k', (∀ q ∈ J, k q ≤ k' q) → f k ≤ f k') (convex : ConvexOn ℝ .univ f) :
    Continuous f := by
  let B : NonemptyCompacts E := ⟨⟨_, isCompact_closedBall 0 1⟩, by simp⟩
  have thick {S T : NonemptyCompacts E} {r} (near : dist S T < r) : S ≤ T + r • B := fun p hp => by
    obtain ⟨q, hq, lt⟩ := exists_dist_lt_of_hausdorffDist_lt hp near (edist_ne_top S T)
    have short : p - q ∈ r • closedBall (0 : E) 1 := by
      simpa [smul_unitClosedBall_of_nonneg (dist_nonneg.trans lt.le), dist_eq_norm] using lt.le
    exact ⟨q, hq, p - q, short, add_sub_cancel q p⟩
  have mean {S T U : NonemptyCompacts E} {r} (near : dist S T < r) (le : T ≤ U) :
      S ≤ (1 - r) • T + r • (U + B) :=
    calc S ≤ (1 - r + r) • T + r • B := by simpa using thick near
      _ ≤ (1 - r) • T + r • (T + B) := by grw [add_smul_le, smul_add, add_assoc]
      _ ≤ _ := add_le_add_right (Set.smul_set_mono (add_le_add_left le B)) _
  refine continuous_iff_continuousAt.2 fun k => Metric.tendsto_nhds.2 fun ε hε => ?_
  let U (q) := k q + (1 : ℝ) • B + B
  obtain ⟨r, pos, small⟩ := exists_pos_mul_lt hε (f U + ε)
  obtain ⟨error, short⟩ : r * f U < ε ∧ r < 1 := by constructor <;> nlinarith [nonneg U]
  have close {k₁ k₂} (near : ∀ q ∈ J, dist (k₁ q) (k₂ q) < r ∧ dist (k₂ q) (k q) < 1) :
      f k₁ - f k₂ < ε := by
    have le := calc f k₁
      _ ≤ f ((1 - r) • k₂ + r • U) :=
          mono _ _ fun q hq => mean (near q hq).1 (thick (near q hq).2)
      _ ≤ (1 - r) * f k₂ + r * f U := convex.2 trivial trivial (by linarith) pos.le (by ring)
    linarith [mul_nonneg pos.le (nonneg k₂)]
  filter_upwards [hJ.eventually_all.2 fun q _ =>
    Metric.tendsto_nhds.1 (continuousAt_apply q k) r pos] with k' near
  exact abs_sub_lt_iff.2 ⟨close (by simpa), close (by grind [dist_comm])⟩
theorem continuous_of_convexOn {f : NonemptyCompacts E → ℝ} (nonneg : ∀ S, 0 ≤ f S)
    (mono : Monotone f) (convex : ConvexOn ℝ .univ f) : Continuous f :=
  have families : Continuous fun k : Unit → _ => f (k ()) :=
    continuous_pi_of_convexOn Set.finite_univ (fun _ => nonneg _)
      (fun _ _ le => mono (le () trivial)) ⟨convex_univ, fun _ _ _ _ => convex.2 trivial trivial⟩
  families.comp (continuous_pi fun _ => continuous_id)
theorem exists_small_cap {S D : NonemptyCompacts E} (outside : ¬↑S ⊆ convexHull ℝ (D : Set E))
    (convex : Convex ℝ (S : Set E)) (le : D ≤ S) :
    ∃ v ∉ D, {v} ∈ closure {B | ∃ R ∈ Set.Ico D S, Convex ℝ (R : Set E) ∧ R ⊔ B = S} := by
  obtain ⟨v, extreme, new⟩ : ∃ v ∈ Set.extremePoints ℝ (S : Set E), v ∉ D := by
    contrapose! outside
    rw [← closure_convexHull_extremePoints S.isCompact convex]
    exact closure_minimal (convexHull_mono outside) D.isCompact.convexHull.isClosed
  obtain ⟨hv, punctured⟩ := convex.mem_extremePoints_iff_convex_sdiff.1 extreme
  refine ⟨v, new, (mem_closure_iff_nhds_basis nhds_basis_closedBall).2 fun r pos => ?_⟩
  let K : Set E := D ∪ S \ ball v r
  have compact : IsCompact K := D.isCompact.union (S.isCompact.diff isOpen_ball)
  have holds : K ⊆ convexHull ℝ K := subset_convexHull ℝ K
  have misses : convexHull ℝ K ⊆ ↑S \ {v} := convexHull_min
    (Set.union_subset (Set.subset_sdiff_singleton le new) (by gcongr; simpa)) punctured
  have near : v ∈ ↑S ∩ closedBall v r := ⟨hv, mem_closedBall_self pos.le⟩
  let R : NonemptyCompacts E := ⟨⟨_, compact.convexHull⟩, D.nonempty.inl.mono holds⟩
  let B : NonemptyCompacts E := ⟨⟨_, S.isCompact.inter_right isClosed_closedBall⟩, _, near⟩
  have proper : R < S := misses.trans_ssubset (Set.sdiff_singleton_ssubset.2 hv)
  have cover : R ⊔ B = S := le_antisymm (sup_le proper.le Set.inter_subset_left) fun x hx =>
    (le_total r (dist x v)).imp (fun far => holds (.inr ⟨hx, far.not_gt⟩)) (⟨hx, ·⟩)
  have small : dist B {v} ≤ r :=
    hausdorffDist_le_of_mem_dist pos.le (fun x hx => ⟨v, rfl, hx.2⟩) (forall_eq.2 ⟨v, near, near.2⟩)
  exact ⟨B, ⟨R, ⟨Set.subset_union_left.trans holds, proper⟩, convex_convexHull ℝ K, cover⟩, small⟩
end TopologicalSpace.NonemptyCompacts
end

-- Lib.Probability.SampleSpace
section
open Function Filter
section
namespace Discrete
end Discrete
open Discrete
abbrev Discrete.Site : Type := ℕ+ × ℕ
abbrev Discrete.Symbol (n : Site) : Type := ZMod n.1
abbrev Discrete.SampleSpace : Type := ∀ n : Site, Symbol n
abbrev Discrete.Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n
def Discrete.pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n
variable {α β : Type*}
def Discrete.DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)
abbrev Discrete.pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)
variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}
theorem Discrete.pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w
theorem Discrete.pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩
theorem Function.FactorsThrough.pattern_mono (hX : X.FactorsThrough (pattern I))
    (le : I ⊆ J) : X.FactorsThrough (pattern J) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨n, le n.2⟩)
def Discrete.ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I
theorem Discrete.comp_ofPattern_comp_pattern (hX : X.FactorsThrough (pattern I)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX (pattern_updateFinset ..)
theorem Discrete.DependsOnFinite.eventually_factorsThrough (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, X.FactorsThrough (pattern I) :=
  hX.elim fun I hI => (eventually_ge_atTop I).mono fun _ => hI.pattern_mono
protected theorem Discrete.DependsOnFinite.exists_eq_comp_pattern (hX : DependsOnFinite X) :
    ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ h => ⟨_, (comp_ofPattern_comp_pattern h).symm⟩
theorem Discrete.DependsOnFinite.eventually_comp_pattern (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  hX.eventually_factorsThrough.mono fun _ => comp_ofPattern_comp_pattern
theorem Discrete.dependsOnFinite_pattern (I : Finset Site) : DependsOnFinite (pattern I) := ⟨I, .rfl⟩
theorem Discrete.dependsOnFinite_apply (n : Site) : DependsOnFinite (· n) :=
  ⟨{n}, fun _ _ agree => congrFun agree ⟨n, by simp⟩⟩
theorem Discrete.DependsOnFinite.const (a : α) : DependsOnFinite fun _ => a := ⟨∅, fun _ _ _ => rfl⟩
theorem Discrete.DependsOnFinite.of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    DependsOnFinite Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩
theorem Discrete.DependsOnFinite.comp (hX : DependsOnFinite X) (f : α → β) : DependsOnFinite (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f
theorem Discrete.DependsOnFinite.exists_eq_comp_pattern_and (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    ∃ I f g, X = f ∘ pattern I ∧ Y = g ∘ pattern I :=
  have ⟨I, left, right⟩ := (hX.eventually_comp_pattern.and hY.eventually_comp_pattern).exists
  ⟨I, _, _, left.symm, right.symm⟩
theorem Discrete.DependsOnFinite.prodMk (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    DependsOnFinite (pair X Y) := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  exact (dependsOnFinite_pattern I).comp (pair f g)
theorem Discrete.DependsOnFinite.add [Add α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2
theorem Discrete.DependsOnFinite.sub [Sub α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X - X') :=
  (hX.prodMk hX').comp fun p => p.1 - p.2
theorem Discrete.DependsOnFinite.finite_range (hX : DependsOnFinite X) : (Set.range X).Finite := by
  obtain ⟨I, f, rfl⟩ := hX.exists_eq_comp_pattern
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)
def Discrete.extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl
theorem Discrete.extendPerm_apply (e ω) : extendPerm I e ω = updateFinset ω I (e (pattern I ω)) := rfl
theorem Discrete.pattern_extendPerm (e ω) : pattern I (extendPerm I e ω) = e (pattern I ω) :=
  pattern_updateFinset ..
def Discrete.localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range
theorem Discrete.apply_eq_of_mem_localPermsOn {g} (hg : g ∈ localPermsOn I) (ω) : ∀ n ∉ I, g ω n = ω n := by
  obtain ⟨e, rfl⟩ := hg
  simp +contextual [extendPerm_apply, updateFinset]
theorem Discrete.exists_pattern_apply {g} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨e, pattern_extendPerm e⟩
def Discrete.localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := .of_forall fun _ => one_mem _
  mul_mem' hg hk := hg.mp (hk.mono fun _ hk hg => mul_mem hg hk)
  inv_mem' hg := hg.mono fun _ => inv_mem
theorem Discrete.mem_localPerms {g : Equiv.Perm SampleSpace} (outside : ∀ ω, ∀ n ∉ I, g ω n = ω n)
    (inside : ∀ n ∈ I, DependsOnFinite (g · n)) : g ∈ localPerms := by
  filter_upwards [eventually_ge_atTop I,
    (eventually_all_finset I).2 (inside · · |>.eventually_factorsThrough)] with J le known
  obtain ⟨e, he⟩ : ∃ e, pattern J ∘ g = e ∘ pattern J :=
    (factorsThrough_iff _).1 fun ω ω' agree => funext fun n => by
      by_cases hn : n.1 ∈ I
      · exact known n hn agree
      · simpa [pattern, outside _ n hn] using congrFun agree n
  have onto : Surjective (e ∘ pattern J) := he ▸ (pattern_surjective J).comp g.surjective
  have bijective : Bijective e := onto.of_comp.bijective_of_finite
  refine ⟨.ofBijective e bijective, Equiv.ext fun ω => funext fun n => ?_⟩
  have moved : e (pattern J ω) = pattern J (g ω) := (congrFun he ω).symm
  by_cases hn : n ∈ J
  · simp [extendPerm_apply, moved, updateFinset, pattern, hn]
  · simp [extendPerm_apply, updateFinset, hn, outside ω n (mt (le ·) hn)]
abbrev Discrete.LocalPerm : Type := localPerms
theorem Discrete.LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) :
    ∀ᶠ I in atTop, g.1 ∈ localPermsOn I := g.2
theorem Discrete.exists_localPerm_pattern_eq (e : Equiv.Perm (Pattern I)) :
    ∃ g : LocalPerm, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) :=
  have mem : extendPerm I e ∈ localPerms := mem_localPerms (apply_eq_of_mem_localPermsOn ⟨e, rfl⟩)
    fun n hn => ⟨I, fun _ _ agree => by simp [extendPerm_apply, updateFinset, hn, agree]⟩
  ⟨⟨_, mem⟩, pattern_extendPerm e⟩
instance (I : Finset Site) : Finite ((localPermsOn I).subgroupOf localPerms) :=
  (Set.finite_range (extendPerm I)).preimage Subtype.val_injective.injOn
variable {g : LocalPerm}
instance : MulAction LocalPerm (SampleSpace → α) := arrowAction
theorem Discrete.smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)
theorem Discrete.smul_eq_self_of_disjoint (hX : X.FactorsThrough (pattern J)) (hIJ : Disjoint I J)
    (hg : g.1 ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX <| funext fun n =>
    apply_eq_of_mem_localPermsOn (inv_mem hg) ω n (Finset.disjoint_right.1 hIJ n.2)
theorem Discrete.factorsThrough_smul (hg : g.1 ∈ localPermsOn I) (hX : X.FactorsThrough (pattern I)) :
    (g • X).FactorsThrough (pattern I) := by
  obtain ⟨e, he⟩ := exists_pattern_apply (inv_mem hg)
  intro ω ω' agree
  have same : pattern I (g.1⁻¹ ω) = pattern I (g.1⁻¹ ω') := by rw [he, he, agree]
  exact hX same
theorem Discrete.DependsOnFinite.smul (hX : DependsOnFinite X) (g : LocalPerm) :
    DependsOnFinite (g • X) := by
  obtain ⟨I, hI, hg⟩ := (hX.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  exact ⟨I, factorsThrough_smul hg hI⟩
end
end

-- Lib.Valuation.Discrete.Dedekind
section
open Module Function nonZeroDivisors
section
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)
noncomputable abbrev IsDedekindDomain.HeightOneSpectrum.ord (x : K) : ℤ := (v.valuation K).ord x
theorem IsDedekindDomain.HeightOneSpectrum.valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx
theorem IsDedekindDomain.HeightOneSpectrum.le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx
theorem IsDedekindDomain.HeightOneSpectrum.ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _
theorem IsDedekindDomain.HeightOneSpectrum.ord_eq_zero_iff {x : K} (hx : x ≠ 0) : v.ord x = 0 ↔ v.valuation K x = 1 :=
  Valuation.ord_eq_zero_iff _ hx
theorem IsDedekindDomain.HeightOneSpectrum.ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)
theorem IsDedekindDomain.HeightOneSpectrum.le_ord_iff_mem_pow {a : R} (ha : a ≠ 0) {e : ℕ} :
    e ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ e := by
  rw [v.le_ord_iff (by simpa), valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
variable (K) in
theorem IsDedekindDomain.HeightOneSpectrum.exists_ord_eq (n : ℤ) : ∃ x : K, x ≠ 0 ∧ v.ord x = n :=
  Valuation.exists_ord_eq (v.valuation_surjective K) n
theorem Ideal.induction_on_heightOneSpectrum {P : Ideal R → Prop} {I : Ideal R} (hI : I ≠ ⊥)
    (top : P ⊤) (mul : ∀ (v : HeightOneSpectrum R) I, I ≠ ⊥ → P I → P (v.asIdeal * I)) : P I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ I unit => rwa [Ideal.isUnit_iff.1 unit]
  | h₃ I _ ne prime ih => exact mul (.ofPrime prime) I ne (ih ne)
theorem IsDedekindDomain.HeightOneSpectrum.ord_eq_count (x : K) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]
open FractionalIdeal in
theorem FractionalIdeal.le_iff_forall_count_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : I ≤ J ↔ ∀ v : HeightOneSpectrum R, count K v J ≤ count K v I := by
  refine ⟨fun le v ↦ count_mono K v hI le, fun le ↦ (div_le_one₀ hJ.bot_lt).1 ?_⟩
  have nonneg (v) : 0 ≤ count K v (I / J) := by simp [div_eq_mul_inv, count_mul, count_inv, *]
  rw [← finprod_heightOneSpectrum_factorization' K (div_ne_zero hI hJ)]
  refine finprod_induction (· ≤ 1) le_rfl (fun _ _ ↦ mul_le_one') fun v ↦ ?_
  exact zpow_le_one₀ (coeIdeal_ne_zero.2 v.ne_bot).bot_lt coeIdeal_le_one (nonneg v)
theorem IsDedekindDomain.HeightOneSpectrum.count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count]
  exact FractionalIdeal.count_mono K v (by simpa) (by simpa)
theorem FractionalIdeal.mem_iff_forall_valuation_le {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {x : K} : x ∈ I ↔ ∀ v : HeightOneSpectrum R, v.valuation K x ≤ .exp (-I.count K v) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [I.zero_mem]
  rw [← I.spanSingleton_le_iff_mem, FractionalIdeal.le_iff_forall_count_le (by simpa) hI]
  simp only [← ord_eq_count, le_ord_iff _ hx]
variable (K) in
theorem FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩
open FractionalIdeal in
theorem IsDedekindDomain.HeightOneSpectrum.exists_mem_ord_eq_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ v.ord x = FractionalIdeal.count K v I := by
  classical
  by_contra! larger
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have le : I ≤ v.asIdeal * I := fun x mem ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · exact FractionalIdeal.zero_mem _
    refine (mem_iff_forall_valuation_le (mul_ne_zero hv hI)).2 fun w ↦ (w.le_ord_iff hx).1 ?_
    rw [count_mul K w hv hI, count_maximal]
    grind [w.count_le_ord mem hx]
  simpa [count_mul K v hv hI, count_self] using count_mono K v hI le
variable (K) in
theorem IsDedekindDomain.HeightOneSpectrum.exists_ord_eq_and_forall_le_ord {n : HeightOneSpectrum R → ℤ} (hn : HasFiniteSupport n) :
    ∃ x : K, x ≠ 0 ∧ v.ord x = n v ∧ ∀ w, n w ≤ w.ord x := by
  obtain ⟨I, hI, count_eq⟩ := FractionalIdeal.exists_count_eq K hn
  obtain ⟨x, mem, hx, ord_eq⟩ := v.exists_mem_ord_eq_count hI
  exact ⟨x, hx, ord_eq.trans (count_eq v), fun w ↦
    (count_eq w).ge.trans (w.count_le_ord mem hx)⟩
theorem IsDedekindDomain.HeightOneSpectrum.hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  simp only [ord_eq_count]
  exact FractionalIdeal.finite_factors _
theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_ord_neg (x : K) : {v : HeightOneSpectrum R | v.ord x < 0}.Finite :=
  (hasFiniteSupport_ord x).subset fun _ pole ↦ pole.out.ne
theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite :=
  Set.Finite.subset (hasFiniteSupport_ord x) fun v hv ↦ (v.ord_eq_zero_iff hx).not.mpr hv
theorem IsDedekindDomain.HeightOneSpectrum.eventually_notMem {a : R} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum R in .cofinite, a ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := .span {a}) (by simpa)
theorem IsDedekindDomain.HeightOneSpectrum.exists_forall_sub_mem_pow {e : HeightOneSpectrum R → ℕ} (he : e.HasFiniteSupport)
    (a : HeightOneSpectrum R → R) :
    ∃ y, ∀ v : HeightOneSpectrum R, y - a v ∈ v.asIdeal ^ e v := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ v ∈ he.toFinset, y - a v ∈ v.asIdeal ^ e v :=
    exists_forall_sub_mem_ideal _ _ (prime := fun v _ ↦ v.prime)
      (coprime := fun _ _ _ _ ↦ mt HeightOneSpectrum.ext) fun v ↦ a v
  refine ⟨y, fun v ↦ ?_⟩
  by_cases zero : e v = 0
  · simp [zero]
  · exact hy v (he.mem_toFinset.2 zero)
theorem IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_le {n : HeightOneSpectrum R → ℤ} (hn : n.HasFiniteSupport)
    {a : HeightOneSpectrum R → K} (integral : ∀ᶠ v in .cofinite, valuation K v (a v) ≤ 1) :
    ∃ y : K, ∀ v : HeightOneSpectrum R, v.valuation K (y - a v) ≤ .exp (n v) := by
  obtain ⟨S, small⟩ : ∃ S : Finset _, ∀ v ∉ S, valuation K v (a v) ≤ .exp (n v) :=
    ⟨(Set.Finite.union integral hn).toFinset, by simp +contextual⟩
  obtain ⟨⟨d, hd⟩, multiples⟩ := IsLocalization.exist_integer_multiples R⁰ S a
  have ne : algebraMap R K d ≠ 0 := by simpa using hd
  choose! b eq using multiples
  obtain ⟨c, congruent⟩ := exists_forall_sub_mem_pow
    (e := fun v ↦ (v.ord (algebraMap R K d) - n v).toNat) (.comp ((hasFiniteSupport_ord (algebraMap R K d)).fun_sub hn) Int.toNat_zero)
    (Set.indicator S b)
  have near (v) : valuation K v (algebraMap R K (c - Set.indicator S b v) / algebraMap R K d) ≤
      .exp (n v) := by
    grw [map_div₀, div_eq_mul_inv, valuation_of_algebraMap,
      (v.intValuation_le_pow_iff_mem ..).2 (congruent v), v.valuation_eq_exp_neg_ord ne,
      ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  refine ⟨algebraMap R K c / algebraMap R K d, fun v ↦ ?_⟩
  by_cases mem : v ∈ S
  ·
    simpa [mem, eq, sub_div, Algebra.smul_def, ne] using near v
  ·
    simpa [mem] using (v.valuation K).map_sub_le (near v) (small v mem)
end
end

-- Lib.Valuation.Ball
section
open Real
open scoped NNReal
namespace Valuation
variable (K : Type*) {S : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0)
  [v.IsTrivialOn K]
noncomputable def ball (c : ℝ) : Submodule K S where
  __ := v.leAddSubgroup ⟨exp c, exp_nonneg c⟩
  smul_mem' a y hy := by
    change v (a • y) ≤ exp c
    rw [Algebra.smul_def, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (v y).2 (IsTrivialOn.valuation_algebraMap_le_one v a)).trans hy
variable {K v} {c c' : ℝ} {a y : S}
theorem mem_ball : y ∈ v.ball K c ↔ v y ≤ exp c := Iff.rfl
theorem ball_mono : Monotone (v.ball K) := fun _ _ le _ hy ↦ hy.trans (exp_le_exp.2 le)
instance : SetLike.GradedMonoid (v.ball K) where
  one_mem := by simp [mem_ball]
  mul_mem c c' x y hx hy := by
    rw [mem_ball, map_mul, NNReal.coe_mul, exp_add]
    exact mul_le_mul hx hy (v y).2 (exp_nonneg c)
theorem mul_mem_ball (ha : a ∈ v.ball K c) (hy : y ∈ v.ball K c') : a * y ∈ v.ball K (c + c') :=
  SetLike.mul_mem_graded ha hy
theorem pow_mem_ball (hy : y ∈ v.ball K c) (m : ℕ) : y ^ m ∈ v.ball K (m * c) :=
  nsmul_eq_mul m c ▸ SetLike.pow_mem_graded m hy
theorem mem_ball_log (y : S) : y ∈ v.ball K (log (v y)) := le_exp_log _
theorem log_le_of_mem_ball (ha : v a ≠ 0) (mem : a ∈ v.ball K c) : log (v a) ≤ c :=
  (log_le_iff_le_exp (by positivity)).2 mem
theorem mul_mem_ball_iff : a * y ∈ v.ball K c ↔ (v a ≠ 0 → y ∈ v.ball K (c - log (v a))) := by
  obtain zero | ne := eq_or_ne (v a) 0
  · simp [mem_ball, zero, exp_nonneg]
  · rw [imp_iff_right ne, mem_ball, mem_ball, exp_sub, exp_log (by positivity),
      le_div_iff₀' (by positivity), ← NNReal.coe_mul, ← map_mul]
theorem pow_mem_ball_iff {m : ℕ} (hm : m ≠ 0) : y ^ m ∈ v.ball K (m * c) ↔ y ∈ v.ball K c := by
  rw [mem_ball, mem_ball, map_pow, NNReal.coe_pow, exp_nat_mul,
    pow_le_pow_iff_left₀ (NNReal.coe_nonneg _) (exp_nonneg c) hm]
theorem nonneg_of_mem_ball (ha : 1 ≤ v a) (mem : a ∈ v.ball K c) : 0 ≤ c :=
  one_le_exp_iff.1 (le_trans (mod_cast ha) mem)
theorem mem_ball_div_of_pow_mul_mem {m : ℕ} (hm : m ≠ 0) (ha : 1 ≤ v a)
    (mem : y ^ m * a ∈ v.ball K c) : y ∈ v.ball K (c / m) := by
  have le : v (y ^ m) ≤ v (y ^ m * a) := by simpa using le_mul_of_one_le_right' ha
  refine (pow_mem_ball_iff hm).1 ?_
  rw [mul_div_cancel₀ _ (mod_cast hm)]
  exact le_trans (mod_cast le) mem
theorem sum_pow_mul_mem_ball {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → S} {m : ℕ}
    (mem : ∀ i, a i ^ m * y ∈ v.ball K c) : (∑ i, a i) ^ m * y ∈ v.ball K c := by
  obtain ⟨i, largest⟩ := Finite.exists_max (v <| a ·)
  simp only [mem_ball, map_mul, map_pow] at mem ⊢
  grw [v.map_sum_le fun j _ ↦ largest j, mem]
open MvPolynomial in
theorem le_one_of_aeval_mem_ball {K : Type*} [Field K] [Algebra K S] [v.IsTrivialOn K]
    {σ : Type*} [Unique σ] {h : MvPolynomial σ K} (ne_zero : h ≠ 0) {u : S} (hu : u ∈ v.ball K c)
    (small : aeval (fun _ ↦ u) h ∈ v.ball K (-c)) : v u ≤ 1 := by
  by_contra! pole
  let P := uniqueAlgEquiv K σ h
  have value : v (P.aeval u) = v u ^ P.natDegree :=
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X u pole
      (EmbeddingLike.map_ne_zero_iff.2 ne_zero)
  rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← aeval_def] at value
  have product : aeval (fun _ ↦ u) h * u ∈ v.ball K (-c + c) := mul_mem_ball small hu
  rw [mem_ball, map_mul, value, ← pow_succ, neg_add_cancel, exp_zero] at product
  exact (one_lt_pow₀ pole P.natDegree.succ_ne_zero).not_ge product
end Valuation
end

-- Lib.Valuation.LinearAlgebra.MatrixNorm
section
open Function Matrix
noncomputable section
namespace AbsoluteValue
section Vector
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type}
def supNorm (x : ι → K) : ℝ := ⨆ i, v (x i)
variable {v} {x : ι → K} {r : ℝ}
theorem supNorm_nonneg : 0 ≤ v.supNorm x := Real.iSup_nonneg fun i => v.nonneg (x i)
theorem supNorm_smul (c : K) : v.supNorm (c • x) = v c * v.supNorm x := by
  simp [supNorm, Real.mul_iSup_of_nonneg (v.nonneg c)]
theorem supNorm_neg : v.supNorm (-x) = v.supNorm x := by simp [supNorm]
variable [Fintype ι]
theorem le_supNorm (i : ι) : v (x i) ≤ v.supNorm x := Finite.le_ciSup (fun i => v (x i)) i
theorem supNorm_le_iff (hr : 0 ≤ r) : v.supNorm x ≤ r ↔ ∀ i, v (x i) ≤ r :=
  ⟨fun le i => (le_supNorm i).trans le, fun le => Real.iSup_le le hr⟩
theorem supNorm_eq_zero : v.supNorm x = 0 ↔ x = 0 := by
  rw [← supNorm_nonneg.ge_iff_eq', supNorm_le_iff le_rfl]
  simp [funext_iff]
theorem supNorm_pos (ne : x ≠ 0) : 0 < v.supNorm x :=
  supNorm_nonneg.lt_of_ne' (supNorm_eq_zero.not.2 ne)
theorem exists_le_of_le_supNorm (pos : 0 < r) (le : r ≤ v.supNorm x) : ∃ i, r ≤ v (x i) := by
  cases isEmpty_or_nonempty ι
  · simp [supNorm, pos.not_ge] at le
  · exact exists_eq_ciSup_of_finite.imp fun _ ↦ le.trans_eq ∘ .symm
end Vector
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι κ μ : Type}
def matrixNorm (A : Matrix ι κ K) : ℝ := v.supNorm fun p : ι × κ => A p.1 p.2
structure IsBoundedWithInverse [Fintype ι] [DecidableEq ι] (b : ℝ) (g : GL ι K) : Prop where
  le : v.matrixNorm g.1 ≤ b
  inv_le : v.matrixNorm g⁻¹.1 ≤ b
variable {v} {x y : ι → K} {A B : Matrix ι κ K} {r b b' : ℝ}
theorem matrixNorm_nonneg : 0 ≤ v.matrixNorm A := supNorm_nonneg
theorem matrixNorm_smul (c : K) : v.matrixNorm (c • A) = v c * v.matrixNorm A :=
  supNorm_smul (x := uncurry A) c
theorem matrixNorm_neg : v.matrixNorm (-A) = v.matrixNorm A :=
  supNorm_neg (x := uncurry A)
variable [Fintype ι] [Fintype κ] [Fintype μ]
theorem le_matrixNorm (i : ι) (j : κ) : v (A i j) ≤ v.matrixNorm A :=
  le_supNorm (x := uncurry A) (i, j)
theorem matrixNorm_le_iff (hr : 0 ≤ r) : v.matrixNorm A ≤ r ↔ ∀ i j, v (A i j) ≤ r := by
  rw [matrixNorm, supNorm_le_iff hr, Prod.forall]
theorem matrixNorm_one_le [DecidableEq ι] : v.matrixNorm (1 : Matrix ι ι K) ≤ 1 :=
  (matrixNorm_le_iff zero_le_one).2 fun i j => by
    by_cases eq : i = j <;> simp [Matrix.one_apply, eq]
theorem supNorm_single [DecidableEq ι] (i : ι) (c : K) : v.supNorm (Pi.single i c) = v c := by
  refine le_antisymm ((supNorm_le_iff (v.nonneg c)).2 fun j => ?_) ?_
  · by_cases eq : j = i <;> simp [eq]
  · simpa using le_supNorm (v := v) (x := Pi.single i c) i
theorem matrixNorm_le_of_forall_supNorm_mulVec_le (hr : 0 ≤ r)
    (le : ∀ z, v.supNorm (A *ᵥ z) ≤ r * v.supNorm z) :
    v.matrixNorm A ≤ r := by
  classical
  refine (matrixNorm_le_iff hr).2 fun i j => ?_
  calc v (A i j) ≤ v.supNorm (A.col j) := le_supNorm (x := A.col j) i
    _ ≤ r := by simpa [supNorm_single] using le (Pi.single j 1)
section
variable [DecidableEq ι] {g : GL ι K}
theorem isBoundedWithInverse_iff (nonneg : 0 ≤ b) :
    v.IsBoundedWithInverse b g ↔ ∀ i j, v (g.1 i j) ≤ b ∧ v (g⁻¹.1 i j) ≤ b := by
  simp only [forall_and, ← matrixNorm_le_iff nonneg]
  exact ⟨fun h => ⟨h.le, h.inv_le⟩, fun h => ⟨h.1, h.2⟩⟩
theorem IsBoundedWithInverse.inv (hg : v.IsBoundedWithInverse b g) :
    v.IsBoundedWithInverse b g⁻¹ := ⟨hg.inv_le, hg.le⟩
theorem IsBoundedWithInverse.mono (hg : v.IsBoundedWithInverse b g) (le : b ≤ b') :
    v.IsBoundedWithInverse b' g := ⟨hg.le.trans le, hg.inv_le.trans le⟩
end
variable [Fact (IsNonarchimedean v)]
theorem apply_intCast_le_one (k : ℤ) : v k ≤ 1 := (v.toValuation Fact.out).map_intCast_le_one k
theorem matrixNorm_map_intCast_le_one (A : Matrix ι κ ℤ) : v.matrixNorm (A.map (↑)) ≤ 1 :=
  (matrixNorm_le_iff zero_le_one).2 fun _ _ ↦ apply_intCast_le_one _
theorem supNorm_add_le_max : v.supNorm (x + y) ≤ max (v.supNorm x) (v.supNorm y) :=
  (supNorm_le_iff (le_max_of_le_left supNorm_nonneg)).2 fun i =>
    ((Fact.out : IsNonarchimedean v) _ _).trans (max_le_max (le_supNorm i) (le_supNorm i))
theorem supNorm_sub_le_max : v.supNorm (x - y) ≤ max (v.supNorm x) (v.supNorm y) := by
  simpa only [sub_eq_add_neg, supNorm_neg] using v.supNorm_add_le_max (x := x) (y := -y)
theorem supNorm_sum_le_of_forall_le {α : Type*} {s : Finset α} {f : α → ι → K} (hr : 0 ≤ r)
    (le : ∀ a ∈ s, v.supNorm (f a) ≤ r) : v.supNorm (∑ a ∈ s, f a) ≤ r :=
  Finset.sum_induction f
    (v.supNorm · ≤ r) (fun _ _ hx hy => supNorm_add_le_max.trans (max_le hx hy))
    ((supNorm_eq_zero.2 rfl).trans_le hr) le
theorem supNorm_mulVec_le (z : κ → K) : v.supNorm (A *ᵥ z) ≤ v.matrixNorm A * v.supNorm z :=
  (Fact.out : IsNonarchimedean v).iSup_abv_linearMap_apply_le (uncurry A) z
theorem supNorm_mulVec_le_of_le (le : v.matrixNorm A ≤ b) (z : κ → K) :
    v.supNorm (A *ᵥ z) ≤ b * v.supNorm z :=
  (supNorm_mulVec_le z).trans (mul_le_mul_of_nonneg_right le supNorm_nonneg)
theorem matrixNorm_mul_le (C : Matrix κ μ K) :
    v.matrixNorm (A * C) ≤ v.matrixNorm A * v.matrixNorm C := by
  refine matrixNorm_le_of_forall_supNorm_mulVec_le
    (mul_nonneg matrixNorm_nonneg matrixNorm_nonneg) fun z => ?_
  grw [← mulVec_mulVec, supNorm_mulVec_le, supNorm_mulVec_le, mul_assoc]
  exact matrixNorm_nonneg
theorem matrixNorm_mul_le_mul {C : Matrix κ μ K} (hA : v.matrixNorm A ≤ b)
    (hC : v.matrixNorm C ≤ b') : v.matrixNorm (A * C) ≤ b * b' :=
  (matrixNorm_mul_le C).trans (mul_le_mul hA hC matrixNorm_nonneg (matrixNorm_nonneg.trans hA))
theorem matrixNorm_pow_le [DecidableEq ι] {A : Matrix ι ι K} (le : v.matrixNorm A ≤ b) (m : ℕ) :
    v.matrixNorm (A ^ m) ≤ b ^ m := by
  induction m with
  | zero => simpa using matrixNorm_one_le
  | succ m ih => simpa only [pow_succ] using matrixNorm_mul_le_mul ih le
theorem matrixNorm_add_le_max : v.matrixNorm (A + B) ≤ max (v.matrixNorm A) (v.matrixNorm B) :=
  supNorm_add_le_max (x := uncurry A) (y := uncurry B)
theorem matrixNorm_sub_le_max : v.matrixNorm (A - B) ≤ max (v.matrixNorm A) (v.matrixNorm B) :=
  supNorm_sub_le_max (x := uncurry A) (y := uncurry B)
theorem matrixNorm_sum_le_of_forall_le {α : Type*} {s : Finset α} {f : α → Matrix ι κ K}
    (hr : 0 ≤ r) (le : ∀ a ∈ s, v.matrixNorm (f a) ≤ r) : v.matrixNorm (∑ a ∈ s, f a) ≤ r := by
  simpa [matrixNorm, Matrix.sum_apply, Finset.sum_fn] using supNorm_sum_le_of_forall_le hr le
theorem apply_trace_le_matrixNorm (A : Matrix ι ι K) : v A.trace ≤ v.matrixNorm A :=
  IsNonarchimedean.abs_sum_le_of_forall_le Fact.out matrixNorm_nonneg fun i _ => le_matrixNorm i i
variable [DecidableEq ι] {g g' : GL ι K}
theorem matrixNorm_le_of_sub_one_le {A : Matrix ι ι K} (le : v.matrixNorm (A - 1) ≤ b)
    (one_le : 1 ≤ b) : v.matrixNorm A ≤ b := by
  simpa using v.matrixNorm_add_le_max.trans (max_le le (matrixNorm_one_le.trans one_le))
theorem abs_det_mul_supNorm_le (A : Matrix ι ι ℤ) (x : ι → K) :
    v A.det * v.supNorm x ≤ v.supNorm (A.map (↑) *ᵥ x) := by
  have cramer : A.adjugate.map (↑) *ᵥ A.map (↑) *ᵥ x = (A.det : K) • x := by
    simp [← map_mul_intCast, adjugate_mul, Matrix.map_intCast]
  simpa only [cramer, supNorm_smul, one_mul] using
    supNorm_mulVec_le_of_le (v.matrixNorm_map_intCast_le_one A.adjugate) (A.map (↑) *ᵥ x)
theorem IsBoundedWithInverse.supNorm_mulVec_le (hg : v.IsBoundedWithInverse b g) :
    v.supNorm (g.1 *ᵥ x) ≤ b * v.supNorm x :=
  supNorm_mulVec_le_of_le hg.le x
theorem IsBoundedWithInverse.matrixNorm_conj_le (hg : v.IsBoundedWithInverse b g)
    {A : Matrix ι ι K} (le : v.matrixNorm A ≤ b') : v.matrixNorm (g.1 * A * g⁻¹.1) ≤ b * b' * b :=
  matrixNorm_mul_le_mul (matrixNorm_mul_le_mul hg.le le) hg.inv_le
theorem IsBoundedWithInverse.supNorm_mulVec_eq (hg : v.IsBoundedWithInverse 1 g) :
    v.supNorm (g.1 *ᵥ x) = v.supNorm x :=
  le_antisymm (by simpa using hg.supNorm_mulVec_le)
    (by simpa using hg.inv.supNorm_mulVec_le (x := g.1 *ᵥ x))
theorem IsBoundedWithInverse.mul (hg : v.IsBoundedWithInverse b g)
    (hg' : v.IsBoundedWithInverse b' g') :
    v.IsBoundedWithInverse (b * b') (g * g') where
  le := matrixNorm_mul_le_mul hg.le hg'.le
  inv_le := mul_comm b' b ▸ matrixNorm_mul_le_mul hg'.inv_le hg.inv_le
end AbsoluteValue
end
end

-- New.Seed.VertexReduction.Weight
section
open Finset AddMonoidAlgebra
open Matrix (vecCons vecTail)
namespace PlaneNet
abbrev Exponent (c : ℕ) := Fin c → ℤ
abbrev Weight (c : ℕ) := AddMonoidAlgebra ℝ (Exponent c)
variable {c m X : ℕ} {q a : ℤ} {τ : Exponent c} {cap : Fin c → ℕ}
variable (q τ) in
noncomputable def dyadic : Weight c := single τ ((-2) ^ (-q))
noncomputable abbrev term (τ : Exponent (c + 1)) : Weight (c + 1) := dyadic (τ 0) τ
theorem dyadic_mul {q' τ'} : dyadic q τ * dyadic q' τ' = dyadic (q + q') (τ + τ') := by
  simp [dyadic, zpow_add₀, -neg_add_rev, neg_add]
theorem prod_term {J : Type} (s : Finset J) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, term (τ j) = term (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp only [prod_cons, sum_cons, term, dyadic_mul, Pi.add_apply, *]
theorem neg_two_pow_mul_smul_dyadic : ((-2) ^ m * a) • dyadic q τ = a • dyadic (q - m) τ := by
  simp [dyadic, zpow_sub₀, div_eq_mul_inv, mul_assoc, mul_left_comm]
theorem Exponent.mem_Icc : τ ∈ Icc (-X : Exponent c) X ↔ ∀ i, |τ i| ≤ X := by
  simp [Pi.le_def, abs_le, forall_and]
instance : Nonempty (Icc (-X : Exponent c) X) := ⟨0, by simp⟩
theorem Exponent.card_Icc : #(Icc (-X : Exponent c) X) = (2 * X + 1) ^ c := by
  simp [Pi.card_Icc]
  congr
  omega
namespace Weight
variable (cap) in
noncomputable def read : Weight c →+ UnitAddCircle :=
  .mk' (·.coeff.sum fun τ x => if ∀ i, τ i ≤ cap i then (x : UnitAddCircle) else 0)
    (by simp [Finsupp.sum_add_index', ite_add_zero])
noncomputable def forget : Weight (c + 1) →+* Weight c :=
  mapDomainRingHom ℝ (.mk' (· ∘ .succ) fun _ _ => rfl)
@[simp] theorem read_dyadic : read cap (dyadic q τ) =
    if ∀ i, τ i ≤ cap i then (((-2) ^ (-q) : ℝ) : UnitAddCircle) else 0 := by
  simp [read, dyadic]
@[simp] theorem forget_dyadic {τ : Exponent (c + 1)} :
    forget (dyadic q τ) = dyadic q (vecTail τ) :=
  mapDomain_single
theorem coe_neg_two_zpow_eq_zero (ha : 0 ≤ a) : (((-2) ^ a : ℝ) : UnitAddCircle) = 0 := by
  lift a to ℕ using ha
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨(-2) ^ a, by simp⟩
theorem read_cons_dyadic {τ : Exponent (c + 1)} (kept : (∀ i, vecTail τ i ≤ cap i) → τ 0 ≤ m) :
    read (vecCons m cap) (dyadic q τ) = read cap (dyadic q (vecTail τ)) := by
  have within : (∀ i, τ i ≤ vecCons m cap i) ↔ ∀ i, vecTail τ i ≤ cap i :=
    Fin.forall_fin_succ.trans (and_iff_right_of_imp kept)
  simp only [read_dyadic, within]
theorem read_prod_term {I V : ℕ} {a : Fin I → ℕ} (ha : ∀ j, a j ≤ m) (hV : I * m ≤ V) :
    read ![V, V] (∏ j, term ![a j, m]) = (∏ j, ((-2) ^ a j)⁻¹ : ℝ) := by
  have halves : ∑ j, a j ≤ V := by grw [ha, Fin.sum_const, smul_eq_mul, hV]
  zify at hV
  simp [prod_term, halves, hV, prod_pow_eq_pow_sum, ← Nat.cast_sum]
noncomputable abbrev portTerm (m : ℕ) (τ : Exponent (c + 1)) : Weight (c + 2) :=
  dyadic (τ 0) (vecCons m τ)
theorem prod_portTerm {J : Type} (s : Finset J) (m : J → ℕ) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, portTerm (m j) (τ j) = portTerm (∑ j ∈ s, m j) (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp [portTerm, dyadic_mul, *]
noncomputable def twoAdic : Subring (Weight (c + 2)) :=
  .closure (.range fun τ => dyadic (τ 1 - τ 0) τ)
theorem read_cons_of_mem_twoAdic {cap : Fin (c + 1) → ℕ} {w} (mem : w ∈ twoAdic) :
    read (vecCons (cap 0) cap) w = read cap (forget w) := by
  refine AddMonoidHom.eqOn_closure (g := (read _).comp forget.toAddMonoidHom)
    (fun x product => ?_) (Subring.mem_closure_iff.1 mem)
  obtain ⟨τ, rfl⟩ : ∃ τ : Exponent _, dyadic (τ 1 - τ 0) τ = x := by
    induction product using Submonoid.closure_induction with
    | mem _ generator => exact generator
    | one => exact ⟨0, by simp [dyadic, one_def]⟩
    | mul _ _ _ _ left right =>
      obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := left, right
      exact ⟨τ + τ', by simp [dyadic_mul, add_sub_add_comm]⟩
  change read _ (dyadic _ τ) = read _ (forget (dyadic _ τ))
  rw [forget_dyadic]
  obtain low | high := le_total (τ 0) (τ 1)
  ·
    exact read_cons_dyadic fun within => low.trans (within 0)
  ·
    simp [coe_neg_two_zpow_eq_zero (sub_nonneg.2 high)]
end Weight
end PlaneNet
end

-- Lib.Convex.Bounded
section
open Filter Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
theorem ConvexOn.le_of_eventually_le_on_ray {S : Set E} (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S)
    {M : ℝ} (far : ∀ᶠ t : ℝ in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) :
    f y ≤ f x := by
  have limit : Tendsto (fun s : ℝ ↦ (1 - s) * f x + s * M) (𝓝[>] 0) (𝓝 (f x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto limit ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually far, Ioo_mem_nhdsGT one_pos]
    with s ⟨mem, le⟩ hs
  calc f y = f ((1 - s) • x + s • (x + s⁻¹ • (y - x))) := by
        simp [hs.1.ne', sub_smul, ← add_assoc]
    _ ≤ (1 - s) * f x + s * f (x + s⁻¹ • (y - x)) :=
        hf.2 hx mem (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel ..)
    _ ≤ _ := by bound [hs.1]
theorem ConvexOn.eq_of_forall_le (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (le : ∀ x, f x ≤ M)
    (x y : E) : f x = f y :=
  have all (x y) : f y ≤ f x := hf.le_of_eventually_le_on_ray trivial (M := M) (by simp [le])
  (all y x).antisymm (all x y)
theorem ConvexOn.monotoneOn_of_eventually_le {m : ℝ → ℝ} {a C : ℝ}
    (hm : ConvexOn ℝ (Set.Iic a) m) (le : ∀ᶠ x in atBot, m x ≤ C) : MonotoneOn m (Set.Iic a) := by
  refine monotoneOn_iff_forall_lt.2 fun y _ x hx lt ↦ ?_
  have ray : Tendsto (fun t : ℝ ↦ x + t • (y - x)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 lt))
  exact hm.le_of_eventually_le_on_ray hx (ray.eventually ((eventually_le_atBot a).and le))
theorem ConvexOn.apply_add_eq_of_le_on_line (hf : ConvexOn ℝ Set.univ f) {v : E} {c : ℝ}
    (line : ∀ t : ℝ, f (t • v) ≤ t * c) (x : E) : f (x + v) = f x + c := by
  have convex : ConvexOn ℝ .univ fun t : ℝ => f (x + t • v) - t * c :=
    ((hf.translate_right x).comp_linearMap (.toSpanSingleton ℝ E v)).sub
      ((LinearMap.toSpanSingleton ℝ ℝ c).concaveOn convex_univ)
  have bounded (t : ℝ) : f (x + t • v) - t * c ≤ f ((2 : ℝ) • x) / 2 := by
    have midpoint : f (x + t • v) ≤ 2⁻¹ * f ((2 : ℝ) • x) + 2⁻¹ * f ((2 * t) • v) := by
      simpa [smul_smul] using hf.2 (Set.mem_univ ((2 : ℝ) • x)) (Set.mem_univ ((2 * t) • v))
        one_half_pos.le one_half_pos.le (add_halves 1)
    linarith [line (2 * t)]
  simpa [sub_eq_iff_eq_add] using convex.eq_of_forall_le bounded 1 0
end

-- Lib.Convex.Caratheodory
section
theorem PointedCone.exists_linearIndependent_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {A : E}
    (mem : A ∈ PointedCone.hull ℝ S) : ∃ (m : ℕ) (v : Fin m → E) (t : Fin m → ℝ),
      (∀ j, v j ∈ S) ∧ LinearIndependent ℝ v ∧ (∀ j, 0 ≤ t j) ∧ ∑ j, t j • v j = A := by
  obtain ⟨m, t, v, eq⟩ := Submodule.mem_span_set'.1 mem
  induction m with
  | zero => exact ⟨0, ![], ![], nofun, linearIndependent_empty_type, nofun, eq⟩
  | succ m ih =>
  by_cases independent : LinearIndependent ℝ fun j => (v j : E)
  · exact ⟨_, _, (t ·), fun j => (v j).2, independent, fun j => (t j).2, eq⟩
  obtain ⟨g, relation, nonzero⟩ := Fintype.not_linearIndependent_iff.1 independent
  obtain ⟨i, ne : g i ≠ 0, least⟩ :=
    Set.exists_min_image {j | g j ≠ 0} (fun j => t j / |g j|) (Set.toFinite _) nonzero
  let t' (j) := t j - t i / g i * g j
  have nonneg (j) : 0 ≤ t' j := sub_nonneg.2 <| by
    by_cases zero : g j = 0
    · simpa [zero] using (t j).2
    · grw [le_abs_self (_ * _), abs_mul, abs_div, abs_of_nonneg (t i).2, least j zero]
      simp [zero]
  refine ih (fun j => ⟨_, nonneg (i.succAbove j)⟩) (v ∘ i.succAbove) ?_
  calc _ = ∑ j, t' j • (v j : E) := by simp [i.sum_univ_succAbove, t', ne]
    _ = A := by simp [t', sub_smul, mul_smul, ← Finset.smul_sum, relation, ← eq]
end

-- Lib.Combinatorics.WeightedSimplex
section
open Finset in
theorem Finsupp.card_le_pow_mul_card_weight_le {σ : Type*} [Finite σ] {w : σ → ℕ} {e L : ℕ}
    (he : 0 < e) {S : Set σ} {s : Finset (σ →₀ ℕ)}
    (mem : ∀ β, β ∈ s ↔ weight w β ≤ e * L ∧ ∀ v ∈ S, β v = 0) :
    Finset.card s ≤ e ^ Sᶜ.ncard * #{β ∈ s | weight w β ≤ L} := by
  classical
  let remainders := Sᶜ.toFinite.toFinset.finsupp fun _ ↦ range e
  have subset : s ⊆ image₂ (· + e • ·) remainders {β ∈ s | weight w β ≤ L} := fun β hβ ↦ by
    obtain ⟨le, zero⟩ := (mem β).1 hβ
    let ρ : σ →₀ ℕ := β.mapRange (· % e) e.zero_mod
    have divide : ρ + e • (β ⌊/⌋ e) = β := Finsupp.ext fun _ ↦ Nat.mod_add_div ..
    have small : weight w (β ⌊/⌋ e) ≤ L := by
      rw [← divide, map_add, map_nsmul] at le
      exact Nat.le_of_mul_le_mul_left (le_of_add_le_right le) he
    refine mem_image₂.2 ⟨ρ, ?_, _, ?_, divide⟩
    · simp +contextual [remainders, ρ, mem_finsupp_iff, subset_iff, not_imp_not, zero,
        Nat.mod_lt _ he]
    · simp +contextual [mem, small, small.trans (Nat.le_mul_of_pos_left L he), zero]
  simpa [remainders, Set.ncard_eq_toFinset_card _ Sᶜ.toFinite] using
    (card_le_card subset).trans (card_image₂_le ..)
end

-- Lib.CommAlg.Submodule.Pow
section
open Set
theorem pow_mul_le_pow_mul_of_mul_le_mul {M : Type*} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {a b c : M} (h : a * c ≤ b * c) (n : ℕ) : a ^ n * c ≤ b ^ n * c := by
  induction n with
  | zero => simp
  | succ n ih => grw [pow_succ, mul_assoc, h, mul_left_comm, ih, pow_succ', mul_assoc]
namespace Submodule
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
theorem finrank_span_singleton_mul [IsDomain A] {a : A} (ha : a ≠ 0) (P : Submodule R A) :
    Module.finrank R ((R ∙ a) * P : Submodule R A) = Module.finrank R P := by
  rw [span_singleton_mul]
  exact (P.equivMapOfInjective (LinearMap.mulLeft R a) (mul_right_injective₀ ha)).finrank_eq.symm
theorem exists_sum_eq_of_mem_mul_span_range {ι : Type*} [Fintype ι] {V : Submodule R A} {g : ι → A}
    {x : A} (hx : x ∈ V * span R (range g)) : ∃ a : ι → V, ∑ i, a i * g i = x := by
  refine Submodule.mul_induction_on hx (fun v hv w hw ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := (mem_span_range_iff_exists_fun R).1 hw
    exact ⟨fun i ↦ u i • ⟨v, hv⟩, by simp [Finset.mul_sum]⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [add_mul, Finset.sum_add_distrib]⟩
theorem span_range_pow {ι : Type*} (x : ι → A) (n : ℕ) :
    span R (range x) ^ n = span R (range fun ν : Fin n → ι ↦ ∏ i, x (ν i)) := by
  rw [span_pow]
  congr 1
  ext a
  simp only [Set.mem_pow, List.prod_ofFn]
  exact Set.rangeFactorization_surjective.comp_left.exists
theorem map_homogeneousSubmodule_aeval {ι : Type*} (x : ι → A) (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap =
      span R (range x) ^ n := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
  simp [Function.comp_def]
theorem mem_span_range_pow_iff {ι : Type*} {x : ι → A} {n : ℕ} {y : A} :
    y ∈ span R (range x) ^ n ↔
      ∃ F : MvPolynomial ι R, F.IsHomogeneous n ∧ MvPolynomial.aeval x F = y := by
  simp [← map_homogeneousSubmodule_aeval]
instance {ι : Type*} [Finite ι] {x : ι → A} {n : ℕ} : Module.Finite R (span R (range x) ^ n :) :=
  .of_fg ((fg_span (finite_range x)).pow n)
end Submodule
theorem Ideal.span_range_pow_le {A ι : Type*} [CommSemiring A] [Fintype ι] (x : ι → A) {q t : ℕ}
    (lt : Fintype.card ι * q < t) : span (range x) ^ t ≤ span (range fun i ↦ x i ^ q) := by
  classical
  rw [← submodule_span_eq, Submodule.span_range_pow, Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  obtain ⟨i, often⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card ν (n := q) (by simpa)
  have dvd : x i ^ q ∣ ∏ j, x (ν j) := by
    rw [← Finset.prod_fiberwise' _ ν]
    exact (pow_dvd_pow _ often.le).trans
      (by simpa using Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact mem_of_dvd _ dvd mem_span_range_self
end

-- Lib.CommAlg.Augmentation
section
theorem TensorProduct.ker_mk_one {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (surjective : Function.Surjective (algebraMap R S)) :
    (mk R S M 1).ker = RingHom.ker (algebraMap R S) • ⊤ := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) surjective
  have factors : mk R S M 1 = (e.toLinearEquiv.rTensor M).toLinearMap ∘ₗ mk R _ M 1 :=
    LinearMap.ext (by simp)
  rw [factors, LinearEquiv.ker_comp, LinearMap.ker_tensorProductMk]
  rfl
namespace Ideal
theorem sup_pow_add_le_pow_sup_pow_succ {R : Type*} [CommSemiring R] {I J : Ideal R} {i m : ℕ} :
    (I ⊔ J) ^ (i + m) ≤ I ^ i ⊔ J ^ (m + 1) := by
  rw [← add_eq_sup, add_pow, sum_eq_sup]
  refine Finset.sup_le fun j _ ↦ mul_le_left.trans ?_
  obtain le | lt := le_or_gt i j
  · exact mul_le_left.trans ((pow_le_pow_right le).trans le_sup_left)
  · exact mul_le_right.trans ((pow_le_pow_right (by omega)).trans le_sup_right)
theorem comap_pow_le_map_sup_ker_pow {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ε : B →ₐ[A] A) (I : Ideal A) (i m : ℕ) :
    I.comap ε ^ (i + m) ≤ (I ^ i).map (algebraMap A B) ⊔ RingHom.ker ε ^ (m + 1) := by
  have le : I.comap ε ≤ I.map (algebraMap A B) ⊔ RingHom.ker ε := fun b hb ↦
    Submodule.mem_sup.2 ⟨_, mem_map_of_mem _ hb, b - algebraMap A B (ε b), by simp, by simp⟩
  grw [le, sup_pow_add_le_pow_sup_pow_succ, Ideal.map_pow]
end Ideal
open Ideal in
theorem Subring.mem_of_forall_exists_mul_mem {A B : Type*} [CommRing A] [CommRing B]
    {ε : B →+* A} {S : Subring B} (onto : Function.Surjective (ε.comp S.subtype)) {n : ℕ}
    (ker_le : ∀ c ∈ RingHom.ker ε ^ n, c ∈ S) {b : B}
    (locally : ∀ 𝔭 : Ideal A, 𝔭.IsMaximal → ∃ s ∈ S, ε s ∉ 𝔭 ∧ s * b ∈ S) : b ∈ S := by
  let 𝔠 : Ideal S := (1 : Submodule S B).colon {b}
  have mem_iff (s : S) : s ∈ 𝔠 ↔ s * b ∈ S := by
    simp [𝔠, Submodule.mem_one, Subring.smul_def, Algebra.algebraMap_ofSubring]
  by_contra notMem
  obtain ⟨𝔪, maximal, le⟩ := 𝔠.exists_le_maximal (by simpa [eq_top_iff_one, mem_iff])
  have kernel : RingHom.ker (ε.comp S.subtype) ≤ 𝔪 := fun c hc ↦
    maximal.isPrime.mem_of_pow_mem n <| le <| (mem_iff _).2 <|
      ker_le _ (mul_mem_right b _ (pow_mem_pow (x := c.1) hc n))
  obtain ⟨s, hs, off, mem⟩ := locally _ (IsMaximal.map_of_surjective_of_ker_le onto kernel)
  exact off <| mem_map_of_mem _ <| le ((mem_iff ⟨s, hs⟩).2 mem)
end

-- Lib.CommAlg.IntegralExtension.Ideal
section
namespace Submodule
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I I' J : Submodule R A}
def IsReduction (J I : Submodule R A) : Prop := J ≤ I ∧ ∃ n : ℕ, I ^ (n + 1) = J * I ^ n
theorem IsReduction.refl : J.IsReduction J := ⟨le_rfl, 0, by simp⟩
theorem IsReduction.exists_pow_add_eq (h : J.IsReduction I) :
    ∃ r : ℕ, ∀ l : ℕ, I ^ (l + r) = J ^ l * I ^ r := by
  obtain ⟨-, r, eq⟩ := h
  have step : I ^ r * I = J * I ^ r := (pow_succ I r).symm.trans eq
  exact ⟨r, fun l ↦ by rw [add_comm, pow_add, (SemiconjBy.pow_right step l).eq]⟩
theorem IsReduction.trans (h : J.IsReduction I) (h' : I.IsReduction I') : J.IsReduction I' := by
  obtain ⟨le, n, eq⟩ := h
  obtain ⟨r, power⟩ := h'.exists_pow_add_eq
  exact ⟨le.trans h'.1, n + r, by rw [add_right_comm, power, power, eq, mul_assoc]⟩
theorem isReduction_sup {n : ℕ} (le : I ^ (n + 1) ≤ J * (I ⊔ J) ^ n) : J.IsReduction (I ⊔ J) := by
  set S := I ⊔ J
  have binomial (m : ℕ) : S ^ (m + 1) = I ^ (m + 1) ⊔ J * S ^ m := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      calc S ^ (m + 2) = I * (I ^ (m + 1) ⊔ J * S ^ m) ⊔ J * S ^ (m + 1) := by
            rw [← ih, ← sup_mul, ← pow_succ']
        _ = I ^ (m + 2) ⊔ J * ((I ⊔ S) * S ^ m) := by
          simp only [← add_eq_sup]
          ring
        _ = _ := by rw [sup_left_idem, ← pow_succ']
  exact ⟨le_sup_right, n, (binomial n).trans (sup_eq_right.2 le)⟩
theorem IsReduction.sup (h : J.IsReduction I) (h' : J.IsReduction I') :
    J.IsReduction (I ⊔ I') := by
  obtain ⟨-, n, eq⟩ := h
  have le : I ^ (n + 1) ≤ I' * (I ⊔ I') ^ n := by grw [eq, h'.1, ← le_sup_left]
  exact h'.trans (isReduction_sup le)
end Submodule
namespace Ideal
variable {R : Type*} [CommRing R] {I J : Ideal R}
variable (J) in
def integralClosure : Ideal R := sSup {I | J.IsReduction I}
theorem le_integralClosure_of_isReduction (h : J.IsReduction I) : I ≤ J.integralClosure :=
  le_sSup h
theorem le_integralClosure : J ≤ J.integralClosure := le_integralClosure_of_isReduction .refl
theorem isReduction_integralClosure [IsNoetherianRing R] : J.IsReduction J.integralClosure :=
  WellFoundedGT.isSupClosedCompact inferInstance {I | J.IsReduction I} ⟨J, .refl⟩
    fun _ h _ h' ↦ h.sup h'
variable (J) in
theorem eventually_integralClosure_pow_le [IsNoetherianRing R] :
    ∀ᶠ r in .atTop, ∀ l : ℕ, J.integralClosure ^ (l + r) ≤ J ^ l := by
  obtain ⟨r, power⟩ := J.isReduction_integralClosure.exists_pow_add_eq
  filter_upwards [Filter.eventually_ge_atTop r] with r' le l
  calc _ ≤ J.integralClosure ^ (l + r) := pow_le_pow_right (by lia)
    _ ≤ J ^ l := (power l).trans_le mul_le_left
end Ideal
end

-- Lib.CommAlg.IntegralExtension.DualBases
section
open MulAction TensorProduct
variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E] {τ : E →ₗ[A] A} {u b : E}
variable (τ u) in
def LinearMap.HasDualBases : Prop :=
  ∃ (n : ℕ) (a c : Fin n → E), ∑ i, a i * c i = u ∧ ∀ b, ∑ i, τ (c i * b) • a i = u * b
theorem LinearMap.HasDualBases.D_apply_eq_zero (h : τ.HasDualBases u) {R : Type*} [CommRing R]
    [Algebra A R] (j : E →ₐ[A] R) (unit : IsUnit (j u)) (b : E) :
    KaehlerDifferential.D A R (j b) = 0 := by
  algebraize [j.toRingHom]
  let d := (KaehlerDifferential.D A R).compAlgebraMap E
  obtain ⟨n, a, c, sum, dual⟩ := h
  let σ (b) := ∑ l, a l • d (u * (c l * b))
  have expand (b) : σ b = ∑ i, (u * (c i * b)) • d (a i) := by
    simp only [σ, ← dual, map_sum, d.map_smul, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_left_comm, smul_assoc, smul_comm (a _)]
  have linear : σ b = b • σ 1 := by
    simp [expand, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm]
  have leibniz : σ b = b • σ 1 + u • (∑ l, a l * c l) • d b := by
    simp only [σ, ← mul_assoc, d.leibniz _ b, mul_one, Finset.smul_sum, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by module
  rw [sum] at leibniz
  have multiple : j u • j u • d b = 0 := left_eq_add.1 (linear.symm.trans leibniz)
  simpa [unit.smul_eq_zero] using! multiple
variable {C : Type*} [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] {j : E →ₐ[A] C}
  {S : Submonoid E}
open Algebra.TensorProduct in
theorem AlgHom.exists_sum_mul_eq_zero {ι : Type*} [Fintype ι] (χ : ι → E →ₐ[A] C)
    (apart : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, j u ∉ 𝔮) → ∀ y, ¬ ∀ b, χ y b - j b ∈ 𝔮) :
    ∃ (n : ℕ) (a c : Fin n → E),
      ∑ i, a i * c i ∈ S ∧ ∀ y, ∑ i, j (a i) * χ y (c i) = 0 := by
  let μ (y) := productMap j (χ y)
  let δ := lmul' (S := E) A
  let I := Finset.univ.inf fun y ↦ RingHom.ker (μ y)
  suffices ∃ e ∈ I, δ e ∈ S by
    obtain ⟨e, zero, mem⟩ := this
    obtain ⟨n, a, c, rfl⟩ := exists_sum_tmul_eq e
    exact ⟨n, a, c, by simpa [δ] using mem, by simpa [I, μ] using zero⟩
  by_contra! notMem
  have onto : Function.Surjective δ := fun u ↦ ⟨u ⊗ₜ 1, by simp [δ]⟩
  obtain ⟨𝔭, _, le, disjoint⟩ := (I.map δ).exists_le_prime_disjoint S
    (by simpa [Set.disjoint_left, I.mem_map_iff_of_surjective δ onto])
  obtain ⟨y, -, graph⟩ := (𝔭.comap_isPrime δ).inf_le'.1 (Ideal.map_le_iff_le_comap.1 le)
  algebraize [(μ y).toRingHom]
  have : Algebra.IsIntegral (E ⊗[A] E) C := .tower_top A
  obtain ⟨𝔮, -, _, above⟩ := (𝔭.comap δ).exists_ideal_over_prime_of_isIntegral (⊥ : Ideal C) graph
  replace above (e) : μ y e ∈ 𝔮 ↔ δ e ∈ 𝔭 := Ideal.ext_iff.1 above e
  have off (u) (hu : u ∈ S) : j u ∉ 𝔮 := fun mem ↦
    disjoint.notMem_of_mem_right hu (by simpa [μ, δ, mem] using above (u ⊗ₜ 1))
  have agree (b) : χ y b - j b ∈ 𝔮 := by
    have diagonal := above (1 ⊗ₜ b - b ⊗ₜ 1)
    rw [map_sub, map_sub] at diagonal
    simpa [μ, δ] using diagonal
  exact apart 𝔮 ‹_› off y agree
section
variable {G : Type*} [Group G] [MulSemiringAction G C] [SMulCommClass G A C]
  [Algebra.IsInvariant A C G] [FaithfulSMul A C]
  (injective : Function.Injective j) (finite : (orbit G ⇑j).Finite)
include injective finite
theorem MulSemiringAction.exists_hasDualBases
    (free : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, j u ∉ 𝔮) → ∀ g : G,
      (∀ b, g • j b - j b ∈ 𝔮) → g • ⇑j = j) :
    ∃ τ : E →ₗ[A] A, (∃ u ∈ S, τ.HasDualBases u) ∧
      ∀ b, algebraMap A C (τ b) = ∑ᶠ y : orbit G ⇑j, y.1 b := by
  classical
  have := finite.fintype
  choose g moves using fun y : orbit G ⇑j ↦ mem_orbit_iff.1 y.2
  let χ (y) := (toAlgHom A C (g y)).comp j
  have value (y b) : χ y b = y.1 b := congrFun (moves y) b
  have invariant (b) (h : G) : h • ∑ y, χ y b = ∑ y, χ y b := by
    simp only [Finset.smul_sum, value]
    exact Equiv.sum_comp (toPerm h) fun y : orbit G ⇑j ↦ y.1 b
  have mem (b) : ∃ r, Algebra.linearMap A C r = (∑ y, (χ y).toLinearMap) b := by
    simpa using Algebra.IsInvariant.isInvariant (A := A) _ (invariant b)
  let τ : E →ₗ[A] A := .codRestrictOfInjective _ _ (FaithfulSMul.algebraMap_injective A C) mem
  have trace (b) : algebraMap A C (τ b) = ∑ y, χ y b := by
    simpa using LinearMap.codRestrictOfInjective_comp_apply _ _ _ mem b
  let y₀ : orbit G ⇑j := ⟨j, mem_orbit_self _⟩
  obtain ⟨n, a, c, diagonal, graph⟩ := j.exists_sum_mul_eq_zero (fun y : {y // y ≠ y₀} ↦ χ y)
    fun 𝔮 prime off ⟨y, ne⟩ agree ↦
      ne (Subtype.ext ((moves y).symm.trans (free 𝔮 prime off (g y) agree)))
  have dual (b) : ∑ i, τ (c i * b) • a i = (∑ i, a i * c i) * b := injective <|
    calc j (∑ i, τ (c i * b) • a i) = ∑ y, (∑ i, j (a i) * χ y (c i)) * χ y b := by
          simp [Algebra.smul_def, trace, Finset.mul_sum, Finset.sum_comm (γ := Fin n), mul_comm,
            mul_left_comm]
      _ = (∑ i, j (a i) * χ y₀ (c i)) * χ y₀ b :=
          Fintype.sum_eq_single _ fun y ne ↦ by simp [graph ⟨y, ne⟩]
      _ = j ((∑ i, a i * c i) * b) := by simp [value, y₀]
  exact ⟨τ, ⟨∑ i, a i * c i, diagonal, n, a, c, rfl, dual⟩,
    by simp [trace, value, finsum_eq_sum_of_fintype]⟩
theorem MulSemiringAction.finite_and_etale
    (free : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → ∀ g : G, (∀ b, g • j b - j b ∈ 𝔮) → g • ⇑j = j) :
    Module.Finite A E ∧ Algebra.Etale A E := by
  obtain ⟨τ, ⟨_, rfl, dual : τ.HasDualBases 1⟩, -⟩ :=
    exists_hasDualBases (S := ⊥) injective finite fun 𝔮 prime _ ↦ free 𝔮 prime
  have : Algebra.FormallyUnramified A E :=
    .of_derivation_eq_zero (dual.D_apply_eq_zero (.id A E) isUnit_one)
  obtain ⟨n, a, c, -, dual⟩ := dual
  let i : E →ₗ[A] Fin n → A := .pi fun i ↦ τ ∘ₗ .mulLeft A (c i)
  let s := Fintype.linearCombination A a
  have retract (b) : s (i b) = b := by simpa [s, i, Fintype.linearCombination_apply] using dual b
  have : Module.Finite A E := .of_surjective s (Function.RightInverse.surjective retract)
  have : Module.Projective A E := .of_split i s (LinearMap.ext retract)
  have := Module.finitePresentation_of_projective A E
  exact ⟨‹_›, .of_formallyUnramified_of_flat⟩
end
theorem MulSemiringAction.etale_of_free {G : Type*} [Group G] [Finite G] [MulSemiringAction G C]
    (free : ∀ (P : Ideal C) [P.IsPrime], ∀ g ∈ P.inertia G, ∀ c : C, g • c = c) :
    Algebra.Etale (FixedPoints.subalgebra ℤ C G) C :=
  have := Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra ℤ C G) C G
  (finite_and_etale (j := .id _ C) Function.injective_id (Set.finite_range _)
    fun P _ g close ↦ funext (free P g close)).2
end

-- New.Model.Geodesic.ValuedPoints.Weave
section
open Finset Equiv
open Function hiding swap
open Sum (inl inr)
open Fintype (card)
namespace Weave
variable {A B P : Type} {M : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [AddCommMonoid M]
variable (A B) in
structure Arrangement where
  colour : A → B
  rank : A ⊕ B ≃ Fin (card (A ⊕ B))
namespace Arrangement
def dataEquiv (A B : Type) [Fintype A] [Fintype B] :
    ((A → B) × (A ⊕ B ≃ Fin (card (A ⊕ B)))) ≃ Arrangement A B where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.colour, x.rank)
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Arrangement A B) := .ofEquiv _ (dataEquiv A B)
instance [Nonempty B] : Nonempty (Arrangement A B) := ⟨Classical.arbitrary _, Fintype.equivFin _⟩
variable (ω : Arrangement A B) (p q : B → P)
def exchange (a : A) (b : B) : Arrangement A B :=
  ⟨update ω.colour a b, (swap (inl a) (inr b)).trans ω.rank⟩
def word (a : A) : P :=
  if ω.rank (inl a) < ω.rank (inr (ω.colour a)) then q (ω.colour a) else p (ω.colour a)
def pathEnd (b : B) (x : P) (a : A) : P := if ω.colour a = b then x else ω.word p q a
theorem card_nsmul_sum_eq_sum_exchange (f : Arrangement A B → A → M) :
    card B • ∑ ω, ∑ a, f ω a = ∑ ω : Arrangement A B, ∑ a, ∑ b, f (ω.exchange a b) a := by
  let Φ : Arrangement A B × A × B → Arrangement A B × A × B :=
    fun (ω, a, b) => (ω.exchange a b, a, ω.colour a)
  have undo : LeftInverse (fun (ω, a, old) =>
      (⟨update ω.colour a old, (ω.exchange a (ω.colour a)).rank⟩, a, ω.colour a)) Φ :=
    fun _ => by simp [Φ, exchange, ← Equiv.trans_assoc]
  simpa [Fintype.sum_prod_type, smul_sum] using
    (undo.injective.bijective_of_finite.sum_comp fun z => f z.1 z.2.1).symm
theorem card_nsmul_sum_colour (f : B → M) :
    card B • ∑ ω : Arrangement A B, ∑ a, f (ω.colour a) =
      ∑ _ω : Arrangement A B, ∑ _a : A, ∑ b, f b := by
  simp [card_nsmul_sum_eq_sum_exchange, exchange]
theorem card_nsmul_sum_le_sum_jumps_add_moves [Preorder M] [IsOrderedAddMonoid M]
    {ρ : (A → P) → (A → P) → M} (triangle : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (β γ : B → A → P) :
    card B • ∑ _ω : Arrangement A B, ∑ b, ρ (β b) (γ b) ≤
      card B • ∑ ω : Arrangement A B, ∑ b,
          (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) +
        ∑ ω : Arrangement A B, ∑ a, ∑ b,
          ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
  let line (ω : Arrangement A B) (b) (t : ℕ) (a) :=
    ω.pathEnd p q b (if ω.rank (inl a) < t then q b else p b) a
  let move (ω a) :=
    ρ (line ω (ω.colour a) (ω.rank (inl a))) (line ω (ω.colour a) (ω.rank (inl a) + 1))
  have step (ω b) (t : ℕ) : ρ (β b) (line ω b (t + 1)) ≤
      ρ (β b) (line ω b t) + ∑ a with ω.colour a = b ∧ ω.rank (inl a) = t, move ω a := by
    by_cases! passed : ∃ a, ω.colour a = b ∧ ω.rank (inl a) = t
    ·
      obtain ⟨a, rfl, rfl⟩ := passed
      grw [sum_eq_single_of_mem a (by simp) (by simp +contextual [Fin.val_inj]), ← triangle]
    ·
      have fixed : line ω b (t + 1) = line ω b t :=
        funext fun a => by simp +contextual [line, pathEnd, le_iff_lt_or_eq, passed]
      rw [fixed, sum_eq_zero (by grind), add_zero]
  have path (ω b) (t : ℕ) : ρ (β b) (line ω b t) ≤ ρ (β b) (ω.pathEnd p q b (p b)) +
      ∑ a with ω.colour a = b ∧ ω.rank (inl a) < t, move ω a := by
    induction t with
    | zero => simp [line]
    | succ t ih =>
      grw [step, ih, add_assoc, ← sum_union (by grind [disjoint_filter]), ← filter_or]
      simp [← and_or_left, ← le_iff_lt_or_eq]
  have paths (ω) : ∑ b, ρ (β b) (γ b) ≤ ∑ b,
      (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) + ∑ a, move ω a := by
    rw [← sum_fiberwise univ ω.colour, ← sum_add_distrib]
    gcongr with b
    grw [triangle _ (line ω b (card (A ⊕ B))), path, add_right_comm]
    simp [line, -Fintype.card_sum]
  have exchanged (ω : Arrangement A B) (a b) : move (ω.exchange a b) a =
      ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
    refine congrArg₂ ρ ?before ?after
    all_goals
      refine eq_update_iff.2 ⟨by simp [line, pathEnd, exchange], fun a' ne => ?_⟩
      by_cases ω.colour a' = b <;>
        simp [line, pathEnd, exchange, word, swap_apply_def, le_iff_lt_or_eq, Fin.val_inj, *]
  grw [sum_le_sum fun ω _ => paths ω, sum_add_distrib, nsmul_add,
    card_nsmul_sum_eq_sum_exchange move]
  simp only [exchanged, le_rfl]
end Arrangement
end Weave
end

-- Lib.Valuation.AbsoluteValue.Degree
section
open Real
structure PlaceSystem (Ω P : Type) [Field Ω] where
  IsPlace : P → Prop
  abs : P → AbsoluteValue Ω ℝ
  infinity : P → ℝ
  infinity_nonneg (w : P) : 0 ≤ infinity w
namespace PlaceSystem
variable {Ω P : Type} [Field Ω] (𝒱 : PlaceSystem Ω P) {F G : P → ℝ} {a b : ℝ}
def DegreeLE (F : P → ℝ) (a : ℝ) : Prop :=
  ∀ b > a, ∃ c ≠ (0 : Ω), ∀ w, 𝒱.IsPlace w → F w ≤ log (𝒱.abs w c) + b * 𝒱.infinity w
abbrev DegreeGE (F : P → ℝ) (a : ℝ) : Prop := 𝒱.DegreeLE (-F ·) (-a)
theorem degreeLE_log_add (c : Ω) (a : ℝ) :
    𝒱.DegreeLE (fun w ↦ log (𝒱.abs w c) + a * 𝒱.infinity w) a := by
  wlog ne : c ≠ 0
  · simpa [not_not.1 ne] using this 𝒱 1 a one_ne_zero
  exact fun _ lt ↦ ⟨c, ne, fun w _ ↦ add_le_add_right (mul_le_mul_of_nonneg_right lt.le (𝒱.infinity_nonneg w)) _⟩
variable {𝒱}
namespace DegreeLE
theorem of_le (hF : 𝒱.DegreeLE F a) (le : ∀ w, 𝒱.IsPlace w → G w ≤ F w) : 𝒱.DegreeLE G a :=
  fun _ lt ↦ (hF _ lt).imp fun _ ↦ .imp_right fun bound w hw ↦ (le w hw).trans (bound w hw)
theorem trans_le (hF : 𝒱.DegreeLE F a) (le : a ≤ b) : 𝒱.DegreeLE F b :=
  fun _ lt ↦ hF _ (le.trans_lt lt)
theorem mono (hF : 𝒱.DegreeLE F a) (le : ∀ w, G w ≤ F w) (le' : a ≤ b) : 𝒱.DegreeLE G b :=
  (hF.of_le fun w _ ↦ le w).trans_le le'
theorem of_forall_gt (hF : ∀ b > a, 𝒱.DegreeLE F b) : 𝒱.DegreeLE F a := fun _ lt ↦
  (exists_between lt).elim fun _ h ↦ hF _ h.1 _ h.2
theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hF : ∀ᶠ n in l, 𝒱.DegreeLE F (u n)) (limit : l.Tendsto u (nhds a)) : 𝒱.DegreeLE F a :=
  fun b lt ↦ (hF.and (limit.eventually_lt_const lt)).exists.elim fun _ h ↦ h.1 b h.2
theorem add (hF : 𝒱.DegreeLE F a) (hG : 𝒱.DegreeLE G b) :
    𝒱.DegreeLE (fun w ↦ F w + G w) (a + b) := by
  intro s lt
  obtain ⟨c, c_ne, left⟩ := hF (a + (s - (a + b)) / 2) (by linarith)
  obtain ⟨d, d_ne, right⟩ := hG (b + (s - (a + b)) / 2) (by linarith)
  refine ⟨c * d, mul_ne_zero c_ne d_ne, fun w hw ↦ ?_⟩
  rw [map_mul, log_mul (by simpa) (by simpa)]
  linarith [left w hw, right w hw]
theorem sub (hF : 𝒱.DegreeLE F a) (hG : 𝒱.DegreeGE G b) :
    𝒱.DegreeLE (fun w ↦ F w - G w) (a - b) := by
  simpa only [sub_eq_add_neg] using hF.add hG
theorem sum {α : Type*} {F : α → P → ℝ} {a : α → ℝ} (h : ∀ i, 𝒱.DegreeLE (F i) (a i))
    (s : Finset α) : 𝒱.DegreeLE (fun w ↦ ∑ i ∈ s, F i w) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using 𝒱.degreeLE_log_add 1 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih
theorem sub_log (hF : 𝒱.DegreeLE F a) (c : Ω) :
    𝒱.DegreeLE (fun w ↦ F w - log (𝒱.abs w c)) a := by
  simpa [sub_eq_add_neg] using hF.add (𝒱.degreeLE_log_add c⁻¹ 0)
variable [IsAlgClosed Ω]
theorem const_mul (hF : 𝒱.DegreeLE F a) (r : ℝ) (hr : 0 ≤ r := by positivity)
    (rational : r ∈ (⊥ : Subfield ℝ) := by
      simp +zetaDelta (maxDischargeDepth := 9) [add_mem, sub_mem, mul_mem, div_mem, pow_mem]) :
    𝒱.DegreeLE (fun w ↦ r * F w) (r * a) := by
  obtain ⟨r, rfl : (r : ℝ) = _⟩ := bot_le (a := (Rat.castHom ℝ).fieldRange) rational
  refine of_tendsto (l := nhdsWithin a (.Ioi a)) (eventually_nhdsWithin_of_forall fun b lt ↦ ?_)
    (continuous_const_mul _).continuousWithinAt
  obtain ⟨c, ne, le⟩ := hF b lt
  obtain ⟨d, root⟩ := IsAlgClosed.exists_apply_eq_rpow c r
  refine (𝒱.degreeLE_log_add d (r * b)).of_le fun w hw ↦ ?_
  calc r * F w ≤ r * (log (𝒱.abs w c) + b * 𝒱.infinity w) := by grw [le w hw]
    _ = log (𝒱.abs w d) + r * b * 𝒱.infinity w := by
      rw [root, log_rpow (by simpa), mul_add, mul_assoc]
theorem div_const (hF : 𝒱.DegreeLE F a) (r : ℝ) (hr : 0 ≤ r := by positivity)
    (rational : r ∈ (⊥ : Subfield ℝ) := by simp [mul_mem, pow_mem]) :
    𝒱.DegreeLE (F · / r) (a / r) := by
  simpa only [inv_mul_eq_div] using hF.const_mul r⁻¹ (inv_nonneg.2 hr) (inv_mem rational)
theorem of_forall_exists_log_le_mul (sections : ∀ b > a, ∃ n > (0 : ℕ), ∃ x : Ω,
    ∀ w, 𝒱.IsPlace w → log (𝒱.abs w x) ≤ n * (b * 𝒱.infinity w - F w)) : 𝒱.DegreeLE F a := by
  refine of_forall_gt fun b lt ↦ ?_
  obtain ⟨n, pos, x, le⟩ := sections b lt
  have multiple : 𝒱.DegreeLE (n * F ·) (n * b) :=
    (𝒱.degreeLE_log_add x⁻¹ _).of_le fun w hw ↦ by
      rw [map_inv₀, log_inv]
      linarith [le w hw]
  simpa [pos.ne'] using multiple.const_mul (n : ℝ)⁻¹
end DegreeLE
theorem DegreeGE.sub (hF : 𝒱.DegreeGE F a) (hG : 𝒱.DegreeLE G b) :
    𝒱.DegreeGE (fun w ↦ F w - G w) (a - b) := by
  simpa only [DegreeGE, neg_sub] using hG.sub hF
variable (𝒱 F a) in
structure HasDegree : Prop where
  upper : 𝒱.DegreeLE F a
  lower : 𝒱.DegreeGE F a
namespace HasDegree
variable (hF : 𝒱.HasDegree F a)
include hF
theorem congr (eq : ∀ w, G w = F w) (eq' : b = a) : 𝒱.HasDegree G b := by rwa [funext eq, eq']
theorem add (hG : 𝒱.HasDegree G b) : 𝒱.HasDegree (fun w ↦ F w + G w) (a + b) where
  upper := hF.upper.add hG.upper
  lower := by simpa only [DegreeGE, neg_add] using hF.lower.add hG.lower
theorem neg : 𝒱.HasDegree (-F ·) (-a) where
  upper := hF.lower
  lower := by simpa [DegreeGE] using hF.upper
theorem const_mul [IsAlgClosed Ω] (r : ℝ) (hr : 0 ≤ r := by positivity)
    (rational : r ∈ (⊥ : Subfield ℝ) := by simp [mul_mem, pow_mem]) :
    𝒱.HasDegree (r * F ·) (r * a) where
  upper := hF.upper.const_mul r hr rational
  lower := by simpa [DegreeGE] using hF.lower.const_mul r hr rational
end HasDegree
variable (𝒱) in
theorem hasDegree_log (c : Ω) : 𝒱.HasDegree (fun w ↦ log (𝒱.abs w c)) 0 where
  upper := by simpa using 𝒱.degreeLE_log_add c 0
  lower := by simpa [DegreeGE] using 𝒱.degreeLE_log_add c⁻¹ 0
variable (𝒱) in
class HasProductFormula : Prop where
  nonneg {a : ℝ} : 𝒱.DegreeLE 0 a → 0 ≤ a
variable [𝒱.HasProductFormula]
theorem DegreeLE.nonneg (hF : 𝒱.DegreeLE F a) (nonneg : ∀ w, 𝒱.IsPlace w → 0 ≤ F w) : 0 ≤ a :=
  HasProductFormula.nonneg (hF.of_le nonneg)
theorem DegreeGE.le (lower : 𝒱.DegreeGE F a) (upper : 𝒱.DegreeLE F b) : a ≤ b := by
  simpa using (upper.sub lower).nonneg (by simp)
variable (𝒱 F) in
noncomputable def degree : ℝ := sInf {a | 𝒱.DegreeLE F a}
theorem HasDegree.degree_eq (hF : 𝒱.HasDegree F a) : 𝒱.degree F = a :=
  IsLeast.csInf_eq ⟨hF.upper, fun _ ↦ hF.lower.le⟩
theorem hasDegree_degree (close : ∀ ε > 0, ∃ a, 𝒱.DegreeGE F a ∧ 𝒱.DegreeLE F (a + ε)) :
    𝒱.HasDegree F (𝒱.degree F) := by
  obtain ⟨a, lower, upper⟩ := close 1 one_pos
  have infimum : IsGLB {b | 𝒱.DegreeLE F b} (𝒱.degree F) :=
    isGLB_csInf ⟨_, upper⟩ ⟨a, fun _ ↦ lower.le⟩
  refine ⟨.of_forall_gt fun b lt ↦ ?_, .of_forall_gt fun b lt ↦ ?_⟩
  ·
    obtain ⟨c, upper, -, c_lt⟩ := infimum.exists_between lt
    exact upper.trans_le c_lt.le
  ·
    obtain ⟨c, lower, upper⟩ := close _ (sub_pos.2 lt)
    exact lower.trans_le (by linarith [infimum.1 upper])
end PlaceSystem
end

-- Definitions.AbelianVariety.Basic
section
abbrev sourceTypeUp0000.{u} {α : Sort u} (_ : α) : Sort u := α
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
universe u
noncomputable section
open Classical in
def AlgebraicGeometry.sectionValue {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0
structure AbelianVariety (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom
instance srcUp00001 : sourceTypeUp0000 (@AbelianVariety.grp) := @AbelianVariety.grp
instance srcUp00002 : sourceTypeUp0000 (@AbelianVariety.proper) := @AbelianVariety.proper
instance srcUp00003 : sourceTypeUp0000 (@AbelianVariety.integral) := @AbelianVariety.integral
namespace AbelianVariety
variable {F : Type} [Field F]
abbrev specOver {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))
instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver
def points (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (specOver i ⟶ A.toOver)
open MonObj in
instance (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.points i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver i ⟶ A.toOver)))
abbrev RationalPoint (A : AbelianVariety F) : Type := A.points (RingHom.id F)
def pointsMap (A : AbelianVariety F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.points i →+ A.points i' where
  toFun P := Additive.ofMul ((Over.homMk (U := specOver i') (V := specOver i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))
abbrev mapPoints (A : AbelianVariety F) {R S : Type} [CommRing R] [CommRing S] [Algebra F R]
    [Algebra F S] (f : R →ₐ[F] S) : A.points (algebraMap F R) →+ A.points (algebraMap F S) :=
  A.pointsMap (f : R →+* S) f.comp_algebraMap
def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat
instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom
abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField
instance (A : AbelianVariety F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩
instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra
section Values
variable {R : Type} [CommRing R] {A : AbelianVariety F} {i : F →+* R}
def PointMem (P : A.points i) (U : A.toOver.left.Opens) : Prop :=
  ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ U
def pointValue (P : A.points i) (U : A.toOver.left.Opens) (s : Γ(A.toOver.left, U)) : R :=
  sectionValue (R := R) (Additive.toMul P).left U s
end Values
structure Embedding (A : AbelianVariety F) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : F →+* R) (P : A.points e) i j k, PointMem P (U i) →
    PointMem P (U j) → pointValue P _ (s j k) = pointValue P _ (s j i) * pointValue P _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : F →+* R) (P Q : A.points e) j, PointMem P (U j) →
    PointMem Q (U j) → (∀ i, pointValue P _ (s j i) = pointValue Q _ (s j i)) → P = Q
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
abbrev geometricPoints (A : AbelianVariety K) : Type := A.points (algebraMap K (AlgebraicClosure ℚ))
def galoisAct (A : AbelianVariety K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.geometricPoints →+ A.geometricPoints :=
  A.pointsMap (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)
def IsInertiaAt (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1
def HasGoodReductionAt (A : AbelianVariety K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), IsInertiaAt w γ →
    ∀ (n : ℕ) (P : A.geometricPoints), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galoisAct γ hγ P = P
end AbelianVariety
end
end

-- Lib.PowerSeries.Adic
section
theorem IsHausdorff.eq_zero_of_mem_mul_span {B ι : Type*} [CommRing B] (I : Ideal B)
    [IsHausdorff I B] {a : ι → B} (mem : ∀ i, a i ∈ I * .span (.range a)) (i : ι) : a i = 0 := by
  refine haus' (I := I) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact Ideal.mul_mono_right (Ideal.span_le.2 (Set.range_subset_iff.2 ih)) (mem i)
namespace MvPowerSeries
variable {σ A : Type*} [CommRing A] {n : ℕ}
instance isDomain [IsDomain A] : IsDomain (MvPowerSeries σ A) := NoZeroDivisors.to_isDomain _
instance charZero [CharZero A] : CharZero (MvPowerSeries σ A) :=
  (constantCoeff (σ := σ) (R := A)).charZero
instance isLocalHom_constantCoeff : IsLocalHom (constantCoeff (σ := σ) (R := A)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.2⟩
theorem C_dvd_iff_forall_dvd_coeff {a : A} {f : MvPowerSeries σ A} :
    C a ∣ f ↔ ∀ α, a ∣ coeff α f := by
  simpa [Ideal.map_span, Ideal.mem_span_singleton] using
    mem_map_C_iff_of_fg (p := f) (Submodule.fg_span_singleton a)
variable (σ A) in
noncomputable abbrev idealOfVars : Ideal (MvPowerSeries σ A) := RingHom.ker constantCoeff
theorem exists_eq_C_add_sum_mul_X [Fintype σ] (f : MvPowerSeries σ A) :
    ∃ g : σ → MvPowerSeries σ A, f = C (constantCoeff f) + ∑ s, g s * X s ∧
      ∀ s β, coeff β (g s) = coeff (β + .single s 1) f ∨ coeff β (g s) = 0 := by
  classical
  choose v hv using fun (α : σ →₀ ℕ) (ne : α ≠ 0) ↦ Finsupp.ne_iff.1 ne
  obtain ⟨g, coeff_g⟩ : ∃ g : σ → MvPowerSeries σ A, ∀ s β, coeff β (g s) =
    if v (β + .single s 1) (by simp) = s then coeff (β + .single s 1) f else 0 := ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨g, ext fun α ↦ ?_, by grind⟩
  obtain rfl | ne := eq_or_ne α 0
  · simp
  have term (s) : coeff α (g s * X s) = if v α ne = s then coeff α f else 0 := by
    rw [X, coeff_mul_monomial]
    by_cases le : .single s 1 ≤ α
    · simp [le, coeff_g, tsub_add_cancel_of_le]
    · have other : v α ne ≠ s := fun eq ↦ hv α ne (by simpa [eq] using le)
      simp [le, other]
  simp [term, coeff_C, ne]
theorem mem_comap_constantCoeff_pow_iff [Finite σ] {P : Ideal A} {f : MvPowerSeries σ A} :
    f ∈ P.comap constantCoeff ^ n ↔ ∀ α : σ →₀ ℕ, coeff α f ∈ P ^ (n - α.degree) := by
  cases nonempty_fintype σ
  set Q := P.comap (constantCoeff (σ := σ))
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
  refine ⟨fun mem α ↦ ?_, fun small ↦ ?_⟩
  ·
    refine Submodule.mul_induction_on mem (fun g hg h hh ↦ ?_) fun _ _ ↦ by simpa using add_mem
    classical
    rw [coeff_mul]
    refine sum_mem fun (β, γ) sum_eq ↦ ?_
    obtain rfl : β + γ = α := by simpa using sum_eq
    obtain rfl | ne := eq_or_ne γ 0
    · have product : coeff β g * coeff 0 h ∈ P ^ (n - β.degree + 1) :=
        Ideal.mul_mem_mul (ih.1 hg β) hh
      exact Ideal.pow_le_pow_right (by grind) product
    · have le : n + 1 - (β + γ).degree ≤ n - β.degree := by grind [Finsupp.degree_eq_zero_iff]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right le (ih.1 hg β))
  ·
    obtain ⟨g, eq, shift⟩ := f.exists_eq_C_add_sum_mul_X
    have constant : C (constantCoeff f) ∈ Q ^ (n + 1) :=
      Q.le_comap_pow C _ (by simpa [Q, Ideal.comap_comap] using small 0)
    have quotient (s) : g s ∈ Q ^ n := ih.2 fun β ↦ by
      obtain same | zero := shift s β
      · simpa [same] using small (β + .single s 1)
      · simp [zero]
    rw [eq]
    exact add_mem constant (sum_mem fun s _ ↦ Ideal.mul_mem_mul (quotient s) (by simp [Q]))
theorem idealOfVars_le_iff [Finite σ] {J : Ideal (MvPowerSeries σ A)} :
    idealOfVars σ A ≤ J ↔ ∀ i, X i ∈ J := by
  cases nonempty_fintype σ
  refine ⟨fun le i ↦ le (by simp), fun mem f (zero : constantCoeff f = 0) ↦ ?_⟩
  obtain ⟨g, eq, -⟩ := f.exists_eq_C_add_sum_mul_X
  rw [eq, zero, map_zero, zero_add]
  exact sum_mem fun s _ ↦ J.mul_mem_left _ (mem s)
theorem mem_idealOfVars_pow_iff [Finite σ] {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ^ n ↔ ∀ α : σ →₀ ℕ, α.degree < n → coeff α f = 0 := by
  rw [idealOfVars, RingHom.ker, mem_comap_constantCoeff_pow_iff]
  refine forall_congr' fun α ↦ ?_
  obtain lt | ge := lt_or_ge α.degree n
  · simp [lt, Ideal.bot_pow (Nat.sub_ne_zero_of_lt lt)]
  · simp [ge]
theorem mem_idealOfVars_pow_iff_le_order [Finite σ] {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ^ n ↔ n ≤ f.order :=
  mem_idealOfVars_pow_iff.trans
    ⟨nat_le_order, fun le _ lt ↦ coeff_of_lt_order ((Nat.cast_lt.2 lt).trans_le le)⟩
theorem sub_truncTotal_mem_idealOfVars_pow [Finite σ] (f : MvPowerSeries σ A) (n : ℕ) :
    f - truncTotal n f ∈ idealOfVars σ A ^ n :=
  mem_idealOfVars_pow_iff.2 fun α lt ↦ by simp [coeff_truncTotal _ lt]
theorem addMonoidHom_eq_zero_of_map_C_of_map_mul_X [Finite σ] {B : Type*} [CommRing B] {I : Ideal B}
    [IsHausdorff I B]
    (E : MvPowerSeries σ A →+ B) {b : σ → B} (mem : ∀ s, b s ∈ I) (map_C : ∀ c, E (C c) = 0)
    (map_mul_X : ∀ g s, E (g * X s) = E g * b s) : ∀ f, E f = 0 := by
  cases nonempty_fintype σ
  refine IsHausdorff.eq_zero_of_mem_mul_span I fun f ↦ ?_
  obtain ⟨g, eq, -⟩ := f.exists_eq_C_add_sum_mul_X
  have expand : E f = ∑ s, E (g s) * b s := by simpa [map_C, map_mul_X] using congr(E $eq)
  rw [expand]
  exact sum_mem fun s _ ↦ Ideal.mul_mem_mul_rev (mem s) Ideal.mem_span_range_self
theorem ringHom_ext_of_isHausdorff [Finite σ] {B : Type*} [CommRing B] {I : Ideal B}
    [IsHausdorff I B] {f g : MvPowerSeries σ A →+* B} (map_C : f.comp C = g.comp C)
    (map_X : ∀ i, f (X i) = g (X i)) (mem : ∀ i, f (X i) ∈ I) : f = g :=
  RingHom.ext fun x ↦ sub_eq_zero.1 <|
    addMonoidHom_eq_zero_of_map_C_of_map_mul_X (f.toAddMonoidHom - g.toAddMonoidHom) mem
      (fun c ↦ sub_eq_zero.2 congr($map_C c)) (by simp [map_X, sub_mul]) x
theorem existsUnique_eval [Finite σ] {B : Type*} [CommRing B] {I : Ideal B} [IsAdicComplete I B]
    (j : A →+* B) {τ : σ → B} (hτ : ∀ i, τ i ∈ I) :
    ∃! f : MvPowerSeries σ A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i := by
  let : UniformSpace A := ⊥
  let : WithIdeal B := ⟨I⟩
  obtain ⟨_, _⟩ : CompleteSpace B ∧ T2Space B := (IsAdic.isAdicComplete_iff (I := I) rfl).1 ‹_›
  have hasEval : HasEval τ :=
    { hpow i := WithIdeal.isTopologicallyNilpotent_of_mem (hτ i)
      tendsto_zero := by simp }
  let f := eval₂Hom (continuous_of_discreteTopology (f := j)) hasEval
  have map_C : f.comp C = j := RingHom.ext fun a ↦ by simp [f, coe_eval₂Hom]
  have map_X (i : σ) : f (X i) = τ i := by simp [f, coe_eval₂Hom]
  refine ⟨f, ⟨map_C, map_X⟩, fun g ⟨g_C, g_X⟩ ↦ ?_⟩
  exact ringHom_ext_of_isHausdorff (I := I) (g_C.trans map_C.symm) (by simp [g_X, map_X])
    (by simpa only [g_X] using hτ)
theorem pderiv_map {B : Type*} [CommRing B] (f : A →+* B) (i : σ) (F : MvPowerSeries σ A) :
    pderiv i (map f F) = map f (pderiv i F) := by
  ext α
  simp [coeff_pderiv]
theorem derivation_map_eq_sum_pderiv [Fintype σ] {K B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] {I : Ideal B} [IsHausdorff I B] (ψ : MvPowerSeries σ A →+* B)
    (mem : ∀ s, ψ (X s) ∈ I) (d : Derivation K B B) (hd : ∀ c, d (ψ (C c)) = 0)
    (f : MvPowerSeries σ A) : d (ψ f) = ∑ s, d (ψ (X s)) * ψ (pderiv s f) := by
  classical
  let E : MvPowerSeries σ A →+ B :=
    .mk' (fun f ↦ d (ψ f) - ∑ s, d (ψ (X s)) * ψ (pderiv s f)) fun f g ↦ by
      simp [mul_add, Finset.sum_add_distrib, add_sub_add_comm]
  refine sub_eq_zero.1
    (addMonoidHom_eq_zero_of_map_C_of_map_mul_X E mem (fun c ↦ by simp [E, hd]) (fun g s ↦ ?_) f)
  simp [E, pderiv_X, Pi.single_apply, apply_ite ψ, mul_add, Finset.sum_add_distrib,
    mul_left_comm (d _), ← Finset.mul_sum]
  ring
theorem mem_idealOfVars_pow_succ_iff_pderiv_mem [Finite σ] [IsAddTorsionFree A]
    {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ^ (n + 1) ↔
      constantCoeff f = 0 ∧ ∀ i, pderiv i f ∈ idealOfVars σ A ^ n := by
  simp only [mem_idealOfVars_pow_iff]
  refine ⟨fun vanishes ↦ ⟨vanishes 0 (by simp), fun i β lt ↦ ?_⟩, fun ⟨zero, vanishes⟩ α lt ↦ ?_⟩
  · rw [coeff_pderiv, vanishes _ (by simpa using lt), zero_mul]
  obtain rfl | ne := eq_or_ne α 0
  · exact zero
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ne
  obtain ⟨β, rfl⟩ : ∃ β, β + .single i 1 = α := ⟨_, α.sub_add_single_one_cancel hi⟩
  have multiple : (β i + 1) • coeff (β + .single i 1) f = 0 := by
    simpa [coeff_pderiv, mul_comm] using vanishes i β (by simpa using lt)
  exact (nsmul_eq_zero_iff_right (β i).succ_ne_zero).1 multiple
instance isAdicComplete_comap_constantCoeff [Finite σ] (P : Ideal A) [IsAdicComplete P A] :
    IsAdicComplete (P.comap (constantCoeff (σ := σ))) (MvPowerSeries σ A) where
  haus' f small := by
    simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, mem_comap_constantCoeff_pow_iff] at small
    ext α
    exact IsHausdorff.haus' (I := P) _ fun n ↦ by simpa [SModEq.zero] using small (n + α.degree) α
  prec' f cauchy := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_comap_constantCoeff_pow_iff]
      at cauchy ⊢
    have limit (α : σ →₀ ℕ) : ∃ c : A, ∀ n : ℕ, coeff α (f (n + α.degree)) - c ∈ P ^ n := by
      simpa [SModEq.sub_mem] using IsPrecomplete.prec' (I := P) (fun n ↦ coeff α (f (n + α.degree)))
        fun le ↦ by simpa [SModEq.sub_mem] using cauchy (Nat.add_le_add_right le α.degree) α
    obtain ⟨c : MvPowerSeries σ A, hc⟩ := Classical.skolem.1 limit
    refine ⟨c, fun n α ↦ ?_⟩
    obtain le | ge := le_total n α.degree
    · simp [le]
    · simpa [ge] using! hc α (n - α.degree)
instance [Finite σ] : IsAdicComplete (idealOfVars σ A) (MvPowerSeries σ A) :=
  isAdicComplete_comap_constantCoeff ⊥
end MvPowerSeries
end

-- Lib.PowerSeries.Majorant
section
open Finset
open scoped NNReal
section
namespace PowerSeries
end PowerSeries
open PowerSeries
variable {R : Type*} [SeminormedCommRing R] (r : ℝ≥0)
noncomputable def PowerSeries.majorant (n : ℕ) : RingSeminorm R⟦X⟧ where
  toFun f := ∑ j ∈ range n, ‖coeff j f‖ * r ^ j
  map_zero' := by simp
  neg' := (by simp); add_le' f g := by
    simp only [← sum_add_distrib, map_add, ← add_mul]
    gcongr
    exact norm_add_le ..
  mul_le' f g := by
    let term (i j : ℕ) := ‖coeff i f‖ * r ^ i * (‖coeff j g‖ * r ^ j)
    calc _ ≤ ∑ m ∈ range n, ∑ p ∈ antidiagonal m, term p.1 p.2 := by
          gcongr with m
          grw [coeff_mul, norm_sum_le, norm_mul_le, sum_mul]
          refine (sum_congr rfl fun p hp ↦ ?_).le
          rw [← mem_antidiagonal.1 hp]
          ring
      _ = ∑ i ∈ range n, ∑ j ∈ range (n - i), term i j := by
          simp only [Nat.sum_antidiagonal_eq_sum_range_succ, sum_range_diag_flip]
      _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, term i j := by grw [Nat.sub_le]
      _ = _ := (sum_mul_sum ..).symm
theorem PowerSeries.majorant_apply (n) (f : R⟦X⟧) :
    majorant r n f = ∑ j ∈ range n, ‖coeff j f‖ * r ^ j := rfl
theorem PowerSeries.majorant_succ_X_mul (n) (f : R⟦X⟧) :
    majorant r (n + 1) (X * f) = r * majorant r n f := by
  simp [majorant_apply, sum_range_succ', coeff_succ_X_mul, mul_sum, pow_succ', mul_left_comm]
def PowerSeries.SizeLE (f : R⟦X⟧) (a : ℝ) : Prop := ∀ n, majorant r n f ≤ a
variable {r} {f g : R⟦X⟧} {a b : ℝ}
theorem PowerSeries.SizeLE.mono (hf : SizeLE r f a) (le : a ≤ b) : SizeLE r f b := fun n => (hf n).trans le
theorem PowerSeries.SizeLE.coeff_le (hf : SizeLE r f a) (j : ℕ) : ‖coeff j f‖ * r ^ j ≤ a :=
  (single_le_sum (f := fun j : ℕ => ‖coeff j f‖ * r ^ j) (fun _ _ => by positivity)
    (self_mem_range_succ j)).trans (hf _)
theorem PowerSeries.SizeLE.neg (hf : SizeLE r f a) : SizeLE r (-f) a := fun n => by simpa using hf n
theorem PowerSeries.SizeLE.add (hf : SizeLE r f a) (hg : SizeLE r g b) : SizeLE r (f + g) (a + b) :=
  fun n => by grw [map_add_le_add, hf n, hg n]
theorem PowerSeries.SizeLE.mul (hf : SizeLE r f a) (hg : SizeLE r g b) : SizeLE r (f * g) (a * b) :=
  fun n => by
    grw [map_mul_le_mul, hf n, hg n]
    exact hf 0
theorem PowerSeries.sizeLE_monomial (k : ℕ) (c : R) : SizeLE r (C c * X ^ k) (‖c‖ * r ^ k) := fun n => by
  simp only [majorant_apply, coeff_C_mul_X_pow, apply_ite norm, norm_zero, ite_mul, zero_mul,
    sum_ite_eq']
  split_ifs <;> bound
theorem PowerSeries.sizeLE_C (c : R) : SizeLE r (C c) ‖c‖ := by simpa using sizeLE_monomial 0 c
def PowerSeries.convergentAt (r : ℝ≥0) : Subalgebra R R⟦X⟧ where
  carrier := {f | ∃ a, SizeLE r f a}
  algebraMap_mem' c := ⟨_, sizeLE_C c⟩; add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.add hg⟩
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.mul hg⟩
theorem PowerSeries.mem_convergentAt_of_summable (summable : Summable fun n : ℕ ↦ ‖coeff n f‖ * r ^ n) :
    f ∈ convergentAt r :=
  ⟨_, fun n ↦ summable.sum_le_tsum (range n) fun _ _ ↦ by positivity⟩
theorem PowerSeries.SizeLE.exists_aeval (hf : SizeLE r f a) (p : Polynomial R) :
    ∃ b, SizeLE r (p.aeval f) b :=
  Algebra.adjoin_singleton_le (S := convergentAt r) ⟨a, hf⟩ (p.aeval_mem_adjoin_singleton R f)
theorem PowerSeries.SizeLE.exists_div_one_sub (hg : SizeLE r g b) (hf : SizeLE r f a)
    (zero : constantCoeff f = 0) (lt : a < 1) :
      ∃ h, SizeLE r h (b / (1 - a)) ∧ (1 - f) * h = g := by
  obtain ⟨h, eq⟩ : 1 - f ∣ g := IsUnit.dvd (by simp [isUnit_iff_constantCoeff, zero])
  refine ⟨h, fun n => ?_, eq.symm⟩
  have recursion := calc majorant r n h
    _ = majorant r n (g + f * h) := congrArg _ (by linear_combination -eq)
    _ ≤ b + a * majorant r n h := by grw [map_add_le_add, map_mul_le_mul, hg n, hf n]
  rw [le_div_iff₀ (sub_pos.2 lt)]
  linarith
variable [NormOneClass R]
theorem PowerSeries.sizeLE_one : SizeLE r (1 : R⟦X⟧) 1 := by simpa using sizeLE_C (1 : R)
theorem PowerSeries.sizeLE_X (r : ℝ≥0) : SizeLE r (X : R⟦X⟧) r := by simpa using sizeLE_monomial 1 (1 : R)
theorem PowerSeries.SizeLE.pow (hf : SizeLE r f a) (n : ℕ) : SizeLE r (f ^ n) (a ^ n) :=
  fun m => by grw [map_pow_le_pow' (sizeLE_one m), hf m]
theorem Polynomial.exists_norm_coeff_pow_mul_pow_le (f g : Polynomial R) :
    ∃ K : ℝ≥0, ∀ l m i : ℕ, l ≤ m → ‖(f ^ l * g ^ m).coeff i‖ ≤ K ^ m := by
  have finite (p : Polynomial R) : ∃ a : ℝ≥0, (1 : ℝ) ≤ a ∧ SizeLE 1 (p : R⟦X⟧) a := by
    obtain ⟨a, le⟩ := (sizeLE_X 1).exists_aeval p
    exact ⟨max 1 a.toNNReal, by simp, p.eval₂_C_X_eq_coe ▸ le.mono (by simp)⟩
  obtain ⟨a, one_le_a, hf⟩ := finite f
  obtain ⟨b, -, hg⟩ := finite g
  refine ⟨a * b, fun l m i le => ?_⟩
  calc _ ≤ (a ^ l * b ^ m : ℝ) := by
        simpa [← Polynomial.coeff_coe] using ((hf.pow l).mul (hg.pow m)).coeff_le i
    _ ≤ _ := by grw [NNReal.coe_mul, mul_pow, le]
end
end

-- Lib.Group.AddChar
section
namespace AddChar
theorem map_sum_eq_prod {ι G M : Type*} [AddCommMonoid G] [CommMonoid M] (ψ : AddChar G M)
    (s : Finset ι) (g : ι → G) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) :=
  map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (g i)) s
def laurentMonomial {ι K : Type*} [Fintype ι] [Field K] (x : ι → K) [∀ i, NeZero (x i)] :
    AddChar (ι → ℤ) K where
  toFun e := ∏ i, x i ^ e i
  map_zero_eq_one' := by simp
  map_add_eq_mul' e e' := by simp [zpow_add₀ (NeZero.ne (x _)), Finset.prod_mul_distrib]
end AddChar
end

-- Lib.LinearAlgebra.OrderedProduct
section
variable (K : Type*) {ι A : Type*} [CommRing K] [Fintype ι] [Ring A] [Algebra K A]
noncomputable def orderedProduct : (ι → A) →ₘₗ[K] A :=
  (MultilinearMap.mkPiAlgebraFin K _ A).domDomCongr (Fintype.equivFin ι).symm
@[simp] theorem orderedProduct_one : orderedProduct K (fun _ : ι => (1 : A)) = 1 := by
  simp [orderedProduct]
variable {K}
theorem orderedProduct_apply_mem {W : Type*} [AddCommGroup W] [Module K W] {f : ι → Module.End K W}
    {C D : Submodule K W} (i : ι) (keeps : ∀ j ≠ i, C ≤ C.comap (f j) ∧ D ≤ D.comap (f j))
    (maps : C ≤ D.comap (f i)) : C ≤ D.comap (orderedProduct K f) := by
  classical
  let target (l : List ι) := if i ∈ l then D else C
  have product {l : List ι} (nodup : l.Nodup) : C ≤ (target l).comap (l.map f).prod := by
    induction l with
    | nil => exact le_rfl
    | cons j l ih =>
      have step : target l ≤ (target (j :: l)).comap (f j) := by grind
      exact fun v hv ↦ step (ih nodup.of_cons hv)
  simpa [target, List.map_ofFn, Equiv.symm_apply_eq] using!
    product (List.nodup_ofFn.2 (Fintype.equivFin ι).symm.injective)
end
