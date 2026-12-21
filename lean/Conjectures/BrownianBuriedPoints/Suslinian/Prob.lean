import Conjectures.BrownianBuriedPoints.Intersection.Event
import Conjectures.BrownianBuriedPoints.Support

-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
Based on the strip separators from our BrownianBuriedPoints Intersection proof.
Uses Goldbach community BrownianBuriedPoints.Splice files (Apache-2.0).
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open IntersectionAux hiding piercing_set pierce_blocks

def Sus (T : Set ℂ) : Prop :=
  ∀ A : Set (Set ℂ), (∀ C ∈ A, C ⊆ T ∧ IsCompact C ∧ IsConnected C ∧ ¬ C.Subsingleton) →
    (∀ C ∈ A, ∀ B ∈ A, C ≠ B → Disjoint C B) → A.Countable

structure Region (U T : Set ℂ) (p q : ℂ) (D : Set ℂ) where
  carrier : Set ℂ
  op : IsOpen carrier
  good : Good U T p q D carrier

variable {U V T D : Set ℂ} {p q : ℂ}

lemma split_region (ht : IsCompact T) (ho : IsOpen U) (hp : p ∈ U \ T)
    (hq : q ∈ U \ T) (hf : Fresh U T p q D) (hv : IsClosed V) (hvu : V ⊆ U)
    (R : Region U T p q D) :
    ∃ L B : Region U T p q D, closure L.carrier ⊆ R.carrier ∧
      closure B.carrier ⊆ R.carrier ∧ Disjoint (closure L.carrier ∩ V) (closure B.carrier) := by
  obtain ⟨A, ha, hat, har, had, hb, hsep⟩ := split_sides ht ho hp hq hf R.op R.good
  let P := A ∩ closure (connectedComponentIn (U \ A) p)
  let Q := A ∩ closure (connectedComponentIn (U \ A) q)
  have hpc : IsClosed P := ha.inter isClosed_closure
  have hqc : IsClosed Q := ha.inter isClosed_closure
  have hpl : P ⊆ R.carrier \ (Q ∩ V) :=
    fun x hx => ⟨har hx.1, fun e => hsep x (hvu e.2) hx.2 e.1.2⟩
  obtain ⟨O, hop, hpo, hor⟩ := normal_exists_closure_subset hpc
    (R.op.sdiff (hqc.inter hv)) hpl
  have hql : Q ⊆ R.carrier \ (closure O ∩ V) :=
    fun _ hx => ⟨har hx.1, fun e => (hor e.1).2 ⟨hx, e.2⟩⟩
  obtain ⟨W, hwo, hqw, hwr⟩ := normal_exists_closure_subset hqc
    (R.op.sdiff (isClosed_closure.inter hv)) hql
  have hpb : Blocks U p q P := hb.trim ho ha ⟨hp.1, fun h => hp.2 (hat h)⟩
  have hqb : Blocks U p q Q := (hb.symm.trim ho ha ⟨hq.1, fun h => hq.2 (hat h)⟩).symm
  refine ⟨⟨O, hop, P, hpc, inter_subset_left.trans hat, hpo,
      had.mono_left inter_subset_left, hpb⟩,
    ⟨W, hwo, Q, hqc, inter_subset_left.trans hat, hqw,
      had.mono_left inter_subset_left, hqb⟩,
    hor.trans sdiff_subset, hwr.trans sdiff_subset, ?_⟩
  exact disjoint_left.mpr fun _ hx hy => (hwr hy).2 hx

/-- Each branch gives a closed separator. Distinct branches give disjoint
separators in the prescribed smaller closed neighborhood. -/
lemma tree_obstacles (ht : IsCompact T) (ho : IsOpen U) (hp : p ∈ U \ T)
    (hq : q ∈ U \ T) (hf : Fresh U T p q D) (hv : IsClosed V) (hvu : V ⊆ U)
    (hg : Good U T p q D univ) :
    ∃ A : Set ℕ → Set ℂ, (∀ s, IsClosed (A s) ∧ A s ⊆ T ∧ Blocks U p q (A s)) ∧
      ∀ s t, s ≠ t → Disjoint (A s ∩ V) (A t ∩ V) := by
  classical
  choose L B hL hB hd using split_region ht ho hp hq hf hv hvu
  let R (s : Set ℕ) : ℕ → Region U T p q D :=
    Nat.rec ⟨univ, isOpen_univ, hg⟩ (fun n r => if n ∈ s then L r else B r)
  have step (s : Set ℕ) (n : ℕ) :
      R s (n+1) = if n ∈ s then L (R s n) else B (R s n) := rfl
  let F (s : Set ℕ) (n : ℕ) := T ∩ closure (R s n).carrier
  have hm (s : Set ℕ) : Antitone (F s) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    have he : closure (R s (n+1)).carrier ⊆ (R s n).carrier := by
      rw [step]
      split
      · exact hL _
      · exact hB _
    exact ⟨hx.1, subset_closure (he hx.2)⟩
  refine ⟨fun s => ⋂ n, F s n, ?_, ?_⟩
  · intro s
    have hc (n : ℕ) : IsClosed (F s n) := ht.isClosed.inter isClosed_closure
    refine ⟨isClosed_iInter hc, fun _ hx => (mem_iInter.mp hx 0).1,
      blocks_iInter ho _ hc (fun i j => ⟨max i j, hm _ (le_max_left _ _), hm _ (le_max_right _ _)⟩) ?_⟩
    intro n
    obtain ⟨A, _, hat, har, _, hb⟩ := (R s n).good
    exact hb.mono fun _ h => ⟨hat h, subset_closure (har h)⟩
  · intro s t hst
    have h : ∃ n, ¬(n ∈ s ↔ n ∈ t) := by
      by_contra! he
      exact hst (Set.ext he)
    let k := Nat.find h
    have hEq : ∀ n ≤ k, R s n = R t n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        have he : n ∈ s ↔ n ∈ t := not_not.mp (Nat.find_min h hn)
        rw [step, step t, ih (Nat.le_of_succ_le hn), he]
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx' : x ∈ closure (R s (k+1)).carrier := (mem_iInter.mp hx.1 (k+1)).2
    have hy' : x ∈ closure (R t (k+1)).carrier := (mem_iInter.mp hy.1 (k+1)).2
    rw [step, hEq k le_rfl] at hx'
    rw [step] at hy'
    have hne : ¬(k ∈ s ↔ k ∈ t) := Nat.find_spec h
    by_cases hks : k ∈ s
    · rw [ite_eq_left hks] at hx'
      rw [ite_eq_right (show k ∉ t from fun e => hne (iff_of_true hks e))] at hy'
      exact disjoint_left.mp (hd _) ⟨hx', hx.2⟩ hy'
    · rw [ite_eq_right hks] at hx'
      rw [ite_eq_left (show k ∈ t from Classical.byContradiction fun e => hne (iff_of_false hks e))] at hy'
      exact disjoint_left.mp (hd _) ⟨hy', hy.2⟩ hx'

end Conjectures.BrownianBuriedPoints.SuslinianAux

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints.Splice files (Apache-2.0).
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open IntersectionAux hiding piercing_set pierce_blocks

open Metric

variable {U A T : Set ℂ} {p q : ℂ}

/-- One nondegenerate subcontinuum can be taken from each closed obstacle. -/
lemma extract (ho : IsOpen U) (hc : Convex ℝ U) (hp : p ∈ U \ A) (hq : q ∈ U \ A)
    (ha : IsCompact A) (hb : Blocks U p q A) : ContainsContinuum A := by
  obtain ⟨C, hca, hk, hblock⟩ := connected_obstacle ho hc hp ha.isClosed hb
  have hns : ¬ C.Subsingleton := by
    intro hsing
    have hpc : IsPreconnected (U \ C) := by
      rcases C.eq_empty_or_nonempty with he | ⟨x,hx⟩
      · simpa [he] using hc.isPreconnected
      · rw [hsing.eq_singleton_of_mem hx]
        exact puncture ho hc x
    exact hblock (hpc.subset_connectedComponentIn ⟨hp.1, fun e => hp.2 (hca e)⟩
      Subset.rfl ⟨hq.1, fun e => hq.2 (hca e)⟩)
  have hsub := closure_minimal hca ha.isClosed
  obtain ⟨x,hx,_,_,_⟩ := not_subsingleton_iff.mp hns
  exact ⟨closure C, hsub, ha.of_isClosed_subset isClosed_closure hsub,
    ⟨⟨x, subset_closure hx⟩, hk.closure⟩, fun h => hns (fun _ hz _ hw =>
      h (subset_closure hz) (subset_closure hw))⟩

lemma no_tree (hs : Sus T) (A : Set ℕ → Set ℂ) (ha : ∀ s, A s ⊆ T)
    (hb : ∀ s, ContainsContinuum (A s)) (hd : ∀ s t, s ≠ t → Disjoint (A s) (A t)) :
    False := by
  classical
  unfold ContainsContinuum at hb
  choose C hca hc hk hn using hb
  have hcd (s t : Set ℕ) (h : s ≠ t) : Disjoint (C s) (C t) :=
    (hd s t h).mono (hca s) (hca t)
  have hinj : Function.Injective C := by
    intro s t he
    by_contra h
    obtain ⟨x, hx⟩ := (hk s).nonempty
    exact disjoint_left.mp (hcd s t h) hx (he ▸ hx)
  have hcount : (range C).Countable := by
    apply hs
    · rintro _ ⟨s, rfl⟩
      exact ⟨(hca s).trans (ha s), hc s, hk s, hn s⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
      exact hcd s t (fun e => h (congrArg C e))
  have hu : (univ : Set (Set ℕ)).Countable :=
    (hcount.preimage hinj).mono (fun s _ => show C s ∈ range C from ⟨s, rfl⟩)
  obtain ⟨f, hf⟩ := hu.exists_eq_range univ_nonempty
  exact Function.cantor_surjective f (fun s => show s ∈ range f from hf ▸ mem_univ _)

/-- Work inside a smaller convex open neighborhood so the side boundaries do
not affect pairwise disjointness. -/
lemma fresh_blocks {D : Set ℂ} (hf : Fresh U T p q D) (ht : IsCompact T) (hs : Sus T)
    (ho : IsOpen U) (hc : Convex ℝ U) (hp : p ∈ U \ T) (hq : q ∈ U \ T) :
    ∀ A : Set ℂ, IsClosed A → A ⊆ T →
      Disjoint A D → ¬Blocks U p q A := by
  intro A ha hat had hb
  let S := segment ℝ p q
  have hsc : IsCompact S := by
    unfold S
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr, hrU⟩ := hsc.exists_cthickening_subset_open ho (hc.segment_subset hp.1 hq.1)
  let V := thickening r S
  have hvc : Convex ℝ V := (convex_segment p q).thickening r
  have hvo : IsOpen V := isOpen_thickening
  have hvu : closure V ⊆ U := (closure_thickening_subset_cthickening r S).trans hrU
  have hpv : p ∈ V := self_subset_thickening hr S (left_mem_segment ℝ p q)
  have hqv : q ∈ V := self_subset_thickening hr S (right_mem_segment ℝ p q)
  obtain ⟨B, hB, hdis⟩ := tree_obstacles ht ho hp hq hf isClosed_closure hvu
    ⟨A, ha, hat, subset_univ _, had, hb⟩
  apply no_tree hs (fun s => B s ∩ closure V) (fun s => inter_subset_left.trans (hB s).2.1) _ hdis
  intro s
  obtain ⟨hbc, hbt, hbb⟩ := hB s
  refine extract hvo hvc ⟨hpv, fun e => hp.2 (hbt e.1)⟩ ⟨hqv, fun e => hq.2 (hbt e.1)⟩
    (ht.of_isClosed_subset (hbc.inter isClosed_closure) (inter_subset_left.trans hbt)) ?_
  intro hm
  apply hbb
  refine connectedComponentIn_mono p ?_ hm
  exact fun _ h => ⟨hvu (subset_closure h.1), fun e => h.2 ⟨e, subset_closure h.1⟩⟩

end Conjectures.BrownianBuriedPoints.SuslinianAux

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints.Splice.MeasureZero and
Excursions.BrownianBase. The affine normalization is adapted from the
community BrownianBuriedPoints.Exposed proof (Apache-2.0).
-/

open Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Conjectures.BrownianBuriedPoints.SuslinianAux

open ExcursionsBrownianBase
open SpliceAux (K)

def Occupied (f : Ω) (J : Set ℝ) : Prop :=
  let S := K (X f '' J)
  ∀ x ∈ S, ¬(connectedComponentIn S x).Subsingleton →
    0 < (volume : Measure ℝ) {s | s ∈ J ∧ X f s ∈ connectedComponentIn S x}

lemma image_K_subset (φ : ℂ ≃ₜ ℂ) (S : Set ℂ) : φ '' K S ⊆ K (φ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨mem_image_of_mem _ hx.1, ?_⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨z, rfl⟩ := φ.surjective y
  have hz : z ∈ Sᶜ := fun e => hy (mem_image_of_mem _ e)
  apply hx.2
  refine ⟨z, hz, ?_⟩
  have he : (φ '' S)ᶜ = φ '' Sᶜ := (φ.toEquiv.image_compl S).symm
  rw [he, ← φ.image_connectedComponentIn hz, ← φ.image_frontier] at h
  exact φ.injective.mem_set_image.mp h

lemma image_K (φ : ℂ ≃ₜ ℂ) (S : Set ℂ) : φ '' K S = K (φ '' S) := by
  apply Subset.antisymm (image_K_subset φ S)
  intro x hx
  have hm := image_K_subset φ.symm (φ '' S) (mem_image_of_mem _ hx)
  have he : φ.symm '' (φ '' S) = S := by
    rw [image_image]
    simp
  rw [he] at hm
  exact ⟨φ.symm x, hm, φ.apply_symm_apply _⟩

lemma occupied_of_affine {f g : Ω} {a c : ℝ} (hc : 0 < c)
    (φ : ℂ ≃ₜ ℂ) (hX : ∀ t : ℝ, 0 ≤ t → X g t = φ (X f (a + c * t)))
    (hg : Occupied g (Icc 0 1)) : Occupied f (Icc a (a+c)) := by
  let S := X f '' Icc a (a+c)
  have he : X g '' Icc 0 1 = φ '' S := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hX _ ht.1]
      exact mem_image_of_mem _ (mem_image_of_mem _ (show a+c*t ∈ Icc a (a+c) from
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩))
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have ht' : (t-a)/c ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hc.le, (div_le_one hc).mpr (by linarith [ht.2])⟩
      refine ⟨_, ht', ?_⟩
      rw [hX _ ht'.1, mul_div_cancel₀ _ hc.ne', add_sub_cancel]
  intro x hx hn
  unfold Occupied at hg
  rw [he, ← image_K] at hg
  have hng : ¬(connectedComponentIn (φ '' K S) (φ x)).Subsingleton := by
    rw [← φ.image_connectedComponentIn (show x ∈ K S from hx)]
    intro h
    exact hn fun _ hu _ hv => φ.injective (h (mem_image_of_mem _ hu) (mem_image_of_mem _ hv))
  have hg' := hg (φ x) (mem_image_of_mem _ hx) hng
  rw [← φ.image_connectedComponentIn (show x ∈ K S from hx)] at hg'
  let E := {s | s ∈ Icc a (a+c) ∧ X f s ∈ connectedComponentIn (K S) x}
  have hsub : {t | t ∈ Icc (0 : ℝ) 1 ∧ X g t ∈ φ '' connectedComponentIn (K S) x} ⊆
      (fun t => c*t) ⁻¹' ((fun u => a+u) ⁻¹' E) := by
    rintro t ⟨ht, hm⟩
    rw [hX _ ht.1] at hm
    exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, φ.injective.mem_set_image.mp hm⟩
  have hh := hg'.trans_le (measure_mono hsub)
  rw [Real.volume_preimage_mul_left hc.ne', measure_preimage_add] at hh
  exact pos_of_mul_pos_right hh (by positivity)

private noncomputable def affineHomeo (c : ℝ) (hc : 0 < c) (w : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (c : ℂ) * (z - w)
  invFun u := ((c⁻¹ : ℝ) : ℂ) * u + w
  left_inv z := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.ofReal_inv]
    field_simp [hc0]; ring
  right_inv u := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.ofReal_inv]
    field_simp [hc0]; ring
  continuous_toFun := continuous_const.mul (continuous_id.sub continuous_const)
  continuous_invFun := (continuous_const.mul continuous_id).add continuous_const

lemma ae_window {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hg : ∀ᵐ f ∂P.prod P, Occupied f (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ f ∂P.prod P, Occupied f (Icc a b) := by
  let c := b - a
  have hc : 0 < c := sub_pos.mpr hab
  let p := a.toNNReal
  let s := c.toNNReal
  have hp : (p : ℝ) = a := Real.coe_toNNReal _ ha
  have hs : (s : ℝ) = c := Real.coe_toNNReal _ hc.le
  have hs' : s ≠ 0 := fun e => hc.ne' (by rw [← hs, e]; rfl)
  have hmp := (measurePreserving_scaleMap2 hb hs').comp (measurePreserving_shiftMap2 hb p)
  filter_upwards [hmp.quasiMeasurePreserving.ae hg] with f hf
  have hpos := inv_pos.mpr (Real.sqrt_pos.mpr hc)
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      X (scaleMap2 s (shiftMap2 p f)) t =
        affineHomeo _ hpos (X f a) (X f (a + c*t)) := by
    rw [X_scaleMap2 _ _ ht, hs, X_shiftMap2 _ _ (mul_nonneg hc.le ht), hp]
    change _ = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (X f (a + c * t) - X f a)
    rw [Complex.ofReal_inv]
  have h := occupied_of_affine hc _ hnorm hf
  rwa [show a + c = b by unfold c; ring] at h

lemma ae_windows {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hg : ∀ᵐ f ∂P.prod P, Occupied f (Icc 0 1))
    (a b : ℕ → ℝ) (hab : ∀ n, 0 ≤ a n ∧ a n < b n) :
    ∀ᵐ f ∂P.prod P, ∀ n : ℕ, Occupied f (Icc (a n) (b n)) :=
  ae_all_iff.mpr fun n => ae_window hb hg (hab n).1 (hab n).2

end Conjectures.BrownianBuriedPoints.SuslinianAux
end

section
-- SPDX-License-Identifier: Apache-2.0
-- Uses the barrier tests from Intersection and the open codes from MarkedClosure.
open Set Topology Filter TopologicalSpace MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open IntersectionAux hiding piercing_set pierce_blocks
open MarkedClosureAux.Panel
noncomputable section

variable {Z : Type} [MeasurableSpace Z] {A : Z → Set ℂ}

private lemma least_coordinate (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    {f : ℂ → ℝ} (hf : Continuous f) :
    ∃ u : Z → ℝ, Measurable u ∧ ∀ z, (A z).Nonempty → u z ∈ f '' A z := by
  classical
  have h (z) : ∃ v : ℝ, ((A z).Nonempty → IsLeast (f '' A z) v) ∧
      (¬ (A z).Nonempty → v = 0) := by
    by_cases hn : (A z).Nonempty
    · obtain ⟨v,hv⟩ := ((hc z).image hf).exists_isLeast (hn.image f)
      exact ⟨v,fun _ => hv,fun h' => (h' hn).elim⟩
    exact ⟨0,fun h' => (hn h').elim,fun _ => rfl⟩
  choose u hu he using h
  refine ⟨u,measurable_of_Iio fun b => ?_,fun z hn => (hu z hn).1⟩
  have hm : MeasurableSet {z | (A z).Nonempty} := by
    simpa only [Hit,inter_univ] using ha _ isOpen_univ
  have eq : u ⁻¹' Iio b = Hit A (f ⁻¹' Iio b) ∪ {z | (A z).Nonempty}ᶜ ∩
      {z : Z | (0:ℝ) < b} := by
    ext z
    change u z < b ↔ (A z ∩ f ⁻¹' Iio b).Nonempty ∨ ¬ (A z).Nonempty ∧ (0:ℝ) < b
    constructor
    · intro hz
      by_cases hn : (A z).Nonempty
      · obtain ⟨x,hx,e⟩ := (hu z hn).1
        exact Or.inl ⟨x,hx,show f x < b from e.trans_lt hz⟩
      exact Or.inr ⟨hn,(he z hn).symm.trans_lt hz⟩
    · rintro (⟨x,hx,hb⟩|⟨hn,hb⟩)
      · exact lt_of_le_of_lt ((hu z ⟨x,hx⟩).2 (mem_image_of_mem f hx)) hb
      exact (he z hn).trans_lt hb
  rw [eq]
  exact (ha _ (isOpen_Iio.preimage hf)).union (hm.compl.inter (MeasurableSet.const _))

lemma select_compact (ha : Effros A) (hc : ∀ z, IsCompact (A z)) :
    ∃ u : Z → ℂ, Measurable u ∧ ∀ z, (A z).Nonempty → u z ∈ A z := by
  obtain ⟨r,hr,hr'⟩ := least_coordinate ha hc Complex.continuous_re
  let V (z : Z) := {w : ℂ | w.re = r z}
  have he : Effros V := by
    intro U ho
    have hw : Hit V U = r ⁻¹' (Complex.re '' U) := by
      ext z
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨x,h,hx⟩
      rintro ⟨x,h,hx⟩
      exact ⟨x,hx,h⟩
    rw [hw]
    exact (Complex.isOpenMap_re U ho).measurableSet.preimage hr
  have hv (z : Z) : IsClosed (V z) := isClosed_eq Complex.continuous_re continuous_const
  obtain ⟨s,hs,hs'⟩ := least_coordinate
    (ha.inter_closed he (fun z => (hc z).isClosed) hv)
    (fun z => (hc z).inter_right (hv z)) Complex.continuous_im
  refine ⟨fun z => (r z : ℂ) + (s z : ℂ) * Complex.I,by fun_prop,?_⟩
  intro z hn
  obtain ⟨x,hx,hx'⟩ := hr' z hn
  obtain ⟨y,⟨hy,hy'⟩,hey⟩ := hs' z ⟨x,hx,hx'⟩
  change (r z : ℂ) + (s z : ℂ) * Complex.I ∈ A z
  rw [← hey,← show y.re = r z from hy',Complex.re_add_im]
  exact hy

private lemma measurable_blocks (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    {U : Set ℂ} (ho : IsOpen U) (p q : ℂ) : MeasurableSet {z | Blocks U p q (A z)} := by
  classical
  let I := {s : Finset Base // region s ⊆ U ∧ q ∈ connectedComponentIn (region s) p}
  have e : {z | Blocks U p q (A z)}ᶜ = ⋃ s : I, {z | Disjoint (A z) (region s.val)} := by
    ext z
    constructor
    · intro h
      have hq : q ∈ connectedComponentIn (U \ A z) p := not_not.mp h
      obtain ⟨C,hk,hw,hp,hq',hs⟩ := link_of_mem (ho.sdiff (hc z).isClosed) hq
      obtain ⟨s,hcs,hsu⟩ := refine_region hk (ho.sdiff (hc z).isClosed) hs
      exact mem_iUnion.mpr ⟨⟨s,hsu.trans sdiff_subset,
        hw.subset_connectedComponentIn hp hcs hq'⟩,disjoint_left.mpr fun _ hz hx => (hsu hx).2 hz⟩
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      have hsub : region s.val ⊆ U \ A z := fun _ hx =>
        ⟨s.property.1 hx,fun e => disjoint_left.mp hs e hx⟩
      exact fun hn => hn (connectedComponentIn_mono p hsub s.property.2)
  apply MeasurableSet.of_compl
  rw [e]
  exact MeasurableSet.iUnion fun s => ha.misses (region_open _)

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z] (μ : Measure Z) [IsFiniteMeasure μ]

def Free (A : Z → Set ℂ) (D : ℕ → Z → ℂ) (i : Test) (O : Set ℂ) :=
  {z | Good (window i) (A z) (lo i) (hi i) (range fun n => D n z) O}

lemma free_nullMeas (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    {D : ℕ → Z → ℂ} (hd : ∀ n, Measurable (D n)) (i : Test)
    {O : Set ℂ} (ho : IsOpen O) : NullMeasurableSet (Free A D i O) μ := by
  let B : Z × Code → Set ℂ := gap (A ∘ Prod.fst) Prod.snd Prod.snd
  have hB : Effros B := effros_gap (ha.pull measurable_fst)
    (fun z => (hc z.1).isClosed) measurable_snd measurable_snd
  have hk (z : Z × Code) : IsCompact (B z) :=
    (hc z.1).diff ((open_show z.2).union (open_show z.2))
  let S := {z : Z × Code | B z ⊆ O ∧
    (∀ n, D n z.1 ∉ B z) ∧ Blocks (window i) (lo i) (hi i) (B z)}
  have hm : MeasurableSet S := by
    refine (hB.in_open hk ho).inter (MeasurableSet.inter (s₁ := {z | ∀ n, D n z.1 ∉ B z}) ?_
      (measurable_blocks hB hk (window_open i) (lo i) (hi i)))
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => ((hB.graph (fun z => (hk z).isClosed)).preimage
      (measurable_id.prodMk ((hd n).comp measurable_fst))).compl
  have e : Free A D i O = {z | ∃ c, (z,c) ∈ S} := by
    ext z
    constructor
    · rintro ⟨K,hk',hka,hko,hkd,hb⟩
      obtain ⟨c,hc'⟩ := code_exists hk'.isOpen_compl
      have hbk : B (z,c) = K := by
        simp only [B,gap,Function.comp_apply,hc',union_self,Set.sdiff_compl,
          inter_eq_self_of_subset_right hka]
      refine ⟨c,?_⟩
      unfold S
      simp only [mem_ofPred_eq,hbk]
      exact ⟨hko,fun n hx => disjoint_left.mp hkd hx (mem_range_self n),hb⟩
    · rintro ⟨c,hco,hcd,hb⟩
      refine ⟨B (z,c),(hk _).isClosed,sdiff_subset,hco,?_,hb⟩
      apply disjoint_left.mpr
      rintro _ hx ⟨n,rfl⟩
      exact hcd n hx
  rw [e]
  exact null_projection μ hm


abbrev Sequence (Z : Type) [MeasurableSpace Z] := {f : ℕ → Z → ℂ // ∀ n, Measurable (f n)}

def marks (D : ℕ → Z → ℂ) (z : Z) := range (fun n => D n z)

omit [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z] [IsFiniteMeasure μ] in
private lemma concentrate (A : Z → Set ℂ) :
    ∃ D : Sequence Z, ∀ (i : Test) (s : Finset Base) (B : Sequence Z),
      μ (Free A D.val i (region s)) ≤ μ (Free A B.val i (region s)) := by
  classical
  have : Nonempty (Sequence Z) := ⟨⟨fun _ _ => 0,fun _ => measurable_const⟩⟩
  let w (i : Test) (s : Finset Base) (B : Sequence Z) := μ (Free A B.val i (region s))
  have seq (i : Test) (s : Finset Base) := exists_seq_tendsto_sInf
    (S := range (w i s)) (range_nonempty _) (OrderBot.bddBelow _)
  choose v _ hv hw using seq
  have rep (i : Test) (s : Finset Base) (n : ℕ) :
      ∃ D : Sequence Z, w i s D = v i s n := hw i s n
  choose B hb using rep
  obtain ⟨e,he⟩ := exists_surjective_nat (Test × Finset Base × ℕ × ℕ)
  let D : Sequence Z := ⟨fun n => (B (e n).1 (e n).2.1 (e n).2.2.1).val (e n).2.2.2,
    fun n => (B _ _ _).property _⟩
  refine ⟨D,fun i s J => le_trans ?_ (sInf_le (mem_range_self (f := w i s) J))⟩
  apply ge_of_tendsto' (hv i s)
  intro n
  rw [← hb i s n]
  apply measure_mono
  rintro z ⟨F,h1,h2,h3,h4,h5⟩
  refine ⟨F,h1,h2,h3,h4.mono_right ?_,h5⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨m,hm⟩ := he (i,s,n,k)
  exact ⟨m,by simp only [D,hm]⟩

private lemma stable (ha : Effros A) (hc : ∀ z, IsCompact (A z)) :
    ∃ D : Sequence Z, ∀ (i : Test) (s : Finset Base) (x : Z → ℂ), Measurable x →
      ∀ᵐ z ∂μ, z ∈ Free A D.val i (region s) →
        Good (window i) (A z) (lo i) (hi i) (insert (x z) (marks D.val z)) (region s) := by
  classical
  obtain ⟨D,hd⟩ := concentrate μ A
  refine ⟨D,fun i s x hx => ?_⟩
  let B : Sequence Z := ⟨fun n => if n = 0 then x else D.val (n-1),
    fun n => by dsimp only; split <;> first | exact hx | exact D.property _⟩
  have hsub (z) : insert (x z) (marks D.val z) ⊆ marks B.val z := by
    rintro _ (rfl|⟨k,rfl⟩)
    · exact ⟨0,by simp [B]⟩
    exact ⟨k+1,by simp [B]⟩
  have hr : Free A B.val i (region s) ⊆ Free A D.val i (region s) := by
    rintro z ⟨F,h1,h2,h3,h4,h5⟩
    exact ⟨F,h1,h2,h3,h4.mono_right ((subset_insert _ _).trans (hsub z)),h5⟩
  have he := ae_eq_of_subset_of_measure_ge hr (hd i s B)
    (free_nullMeas μ ha hc B.property i (region_open _)) (measure_ne_top _ _)
  filter_upwards [he] with z hz hu
  obtain ⟨F,h1,h2,h3,h4,h5⟩ := (show z ∈ Free A B.val i (region s) from hz.mpr hu)
  exact ⟨F,h1,h2,h3,h4.mono_right (hsub z),h5⟩

/-- If a surviving family of closed obstacles has a common point, a measurable
choice of one of these points will contradict minimality. -/
private lemma selector (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    (D : Sequence Z) (i : Test) (s : Finset Base) :
    ∃ x : Z → ℂ, Measurable x ∧ ∀ᵐ z ∂μ,
      Good (window i) (A z) (lo i) (hi i) (insert (x z) (marks D.val z)) (region s) →
      ∀ y, Good (window i) (A z) (lo i) (hi i) (insert y (marks D.val z)) (region s) := by
  let R (j : Base) := Free A D.val i (region s \ closure (cell j))
  let Q (j : Base) := (toMeasurable μ (R j))ᶜ
  have hQ : Effros (outside Q) :=
    effros_outside fun j => (measurableSet_toMeasurable _ _).compl
  have hB := ha.inter_closed hQ (fun z => (hc z).isClosed) (closed_outside _)
  obtain ⟨x,hx,hx'⟩ := select_compact hB (fun z => (hc z).inter_right (closed_outside Q z))
  refine ⟨x,hx,?_⟩
  have hm (j : Base) : NullMeasurableSet (R j) μ :=
    free_nullMeas μ ha hc D.property _ ((region_open _).sdiff isClosed_closure)
  filter_upwards [ae_all_iff.mpr fun j => (hm j).toMeasurable_ae_eq] with z hz
  rintro ⟨F,hcF,hA,hO,hD,hb⟩ y
  by_contra hn
  have hy : y ∈ A z := by
    by_contra he
    exact hn ⟨F,hcF,hA,hO,disjoint_left.mpr fun _ hf h => h.elim
      (fun e => he (e ▸ hA hf)) (fun h' => disjoint_left.mp hD hf (mem_insert_of_mem _ h')),hb⟩
  have hy' : y ∈ outside Q z := by
    intro j hj h
    obtain ⟨M,hm',hmA,hms,hmd,hmb⟩ := (show z ∈ R j from (hz j).mp h)
    refine hn ⟨M,hm',hmA,hms.trans sdiff_subset,?_,hmb⟩
    apply disjoint_left.mpr
    rintro _ hf (rfl|h')
    · exact (hms hf).2 (subset_closure hj)
    exact disjoint_left.mp hmd hf h'
  have hnot : x z ∉ F := fun h => disjoint_left.mp hD h (mem_insert _ _)
  obtain ⟨j,hj,_,hj'⟩ := compact_cell hcF.isOpen_compl hnot
  apply (hx' z ⟨y,hy,hy'⟩).2 j hj
  apply (hz j).mpr
  exact ⟨F,hcF,hA,fun _ he => ⟨hO he,fun h => hj' h he⟩,
    hD.mono_right (subset_insert _ _),hb⟩


theorem fresh_sequence (ha : Effros A) (hc : ∀ z, IsCompact (A z)) :
    ∃ D : Sequence Z, ∀ᵐ z ∂μ, ∀ i : Test,
      Fresh (window i) (A z) (lo i) (hi i) (marks D.val z) := by
  obtain ⟨D,hd⟩ := stable μ ha hc
  refine ⟨D,?_⟩
  have aux (i : Test) (s : Finset Base) :
      ∀ᵐ z ∂μ, z ∈ Free A D.val i (region s) → ∀ y,
      Good (window i) (A z) (lo i) (hi i) (insert y (marks D.val z)) (region s) := by
    obtain ⟨x,hx,he⟩ := selector μ ha hc D i s
    filter_upwards [he,hd i s x hx] with _ h h' using h ∘ h'
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (aux i)] with z hz
  rintro i O ho ⟨K,hk,ha',hko,hD,hb⟩ x
  obtain ⟨s,hks,hso⟩ := refine_region ((hc z).of_isClosed_subset hk ha') ho hko
  obtain ⟨J,hj,ha'',hjs,hD',hb'⟩ := hz i s ⟨K,hk,ha',hks,hD,hb⟩ x
  exact ⟨J,hj,ha'',hjs.trans hso,hD',hb'⟩

def Pierces (T D : Set ℂ) : Prop :=
  ∀ C ⊆ T, IsCompact C → IsPreconnected C → Disjoint C D → C.Subsingleton

/-- The same measurable marks work simultaneously for all subcontinua. -/
theorem measurable_piercing (ha : Effros A) (hc : ∀ z, IsCompact (A z)) :
    ∃ D : ℕ → Z → ℂ, (∀ n, Measurable (D n)) ∧
      ∀ᵐ z ∂μ, Sus (A z) → Pierces (A z) (marks D z) := by
  obtain ⟨D,hd⟩ := fresh_sequence μ ha hc
  refine ⟨D.val,D.property,?_⟩
  filter_upwards [hd] with z hz
  intro hs C hct hck hcp hcd
  by_contra hn
  obtain ⟨i,hl,hh,hb⟩ := exists_test (hc z) hct hck hcp hn
  exact fresh_blocks (hz i) (hc z) hs (window_open i) (window_convex i)
    hl hh C hck.isClosed hct hcd hb

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
end

section
-- SPDX-License-Identifier: Apache-2.0
-- Uses the community Support, FiniteContact, RootDichotomy and MarkedClosure results.
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
open SupportAux MarkedClosureAux MarkedClosureAux.Panel
noncomputable section

abbrev World := Env × Ω

def law (μ : Measure Ω) := (envLaw μ).prod μ

instance {μ : Measure Ω} [IsFiniteMeasure μ] : IsFiniteMeasure (law μ) := by
  unfold law envLaw
  infer_instance

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {a b v w c : ℝ}

theorem stop_eq (t : ℝ≥0) {f g : Ω} (he : EqOn (X f) (X g) (Icc 0 t)) :
    stopMap2 t f = stopMap2 t g := by
  have h (u : ℝ≥0) : X f (min u t) = X g (min u t) :=
    he ⟨(min u t).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right u t)⟩
  apply Prod.ext
  · ext u
    change f.1 (min u t) = g.1 (min u t)
    simpa [X, ← NNReal.coe_min] using congrArg Complex.re (h u)
  · ext u
    change f.2 (min u t) = g.2 (min u t)
    simpa [X, ← NNReal.coe_min] using congrArg Complex.im (h u)

lemma paste_eq {f g : Ω} (hb : 0 ≤ b) (h : EqOn (X f) (X g) (Icc 0 b)) (u : Ω) :
    paste b.toNNReal f u = paste b.toNNReal g u := by
  have e : stopMap2 b.toNNReal f = stopMap2 b.toNNReal g :=
    stop_eq _ (by rwa [Real.coe_toNNReal _ hb])
  have he (r : Ω) : paste b.toNNReal (stopMap2 b.toNNReal r) u = paste b.toNNReal r u := by
    apply Prod.ext <;> ext t <;> simp [paste,graft,stopMap2,stopMap]
  rw [← he f,e,he]

def safe (μ : Measure Ω) (E : Set World) (G : Set Ω) (b : ℝ) : Set World :=
  {p | ∀ᵐ g ∂μ, g ∈ G → (p.1,paste b.toNNReal p.2 g) ∉ E}

/-- Enlarge the trigger to all stopped paths for which the future success
event rules out the measurable failure. The original trigger need not be
measurable. Only the failure is tested by the catalogue. -/
lemma safe_meas [IsFiniteMeasure μ] {E : Set World} (he : MeasurableSet E) (G : Set Ω) (b : ℝ) :
    MeasurableSet (safe μ E G b) := by
  let H (z : World × Ω) : World := (z.1.1,paste b.toNNReal z.1.2 z.2)
  have hm : Measurable H := measurable_fst.fst.prodMk (paste_cont.measurable.comp
    ((measurable_const (a := b.toNNReal)).prodMk (measurable_fst.snd.prodMk measurable_snd)))
  let R := (Prod.snd ⁻¹' toMeasurable μ G) ∩ H ⁻¹' E
  have hr : MeasurableSet R :=
    ((measurableSet_toMeasurable _ _).preimage measurable_snd).inter (he.preimage hm)
  have eq : safe μ E G b = {p | μ (Prod.mk p ⁻¹' R) = 0} := by
    ext p
    change (∀ᵐ g ∂μ, g ∈ G → H (p,g) ∉ E) ↔ μ (Prod.mk p ⁻¹' R) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    constructor
    · intro h
      have ht : G ≤ᵐ[μ] (Prod.mk p ⁻¹' H ⁻¹' E)ᶜ := h
      have hs := cover_le μ ((he.preimage hm).preimage
        ((measurable_const (a := p)).prodMk measurable_id)).compl ht
      filter_upwards [hs] with g hg using fun hr' => hg hr'.1 hr'.2
    · intro h
      filter_upwards [h] with g hg using fun hg' he' => hg ⟨subset_toMeasurable _ _ hg',he'⟩
  rw [eq]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := μ) hr) measurable_const

lemma safe_null (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (v : ℝ) {E : Set World} (he : MeasurableSet E)
    (G : ℕ → Set Ω) (hg : Tendsto (fun n => (P.prod P).real (G n)) atTop (𝓝 1)) :
    ∀ᵐ p ∂law (P.prod P), p ∈ E →
      ∃ n, ∀ b : Grid a v, p ∉ safe (P.prod P) E (G n) b.1 := by
  let μ := P.prod P
  let A (n : ℕ) (b : Grid a v) := safe μ E (G n) b.1
  have hm (n b) : MeasurableSet (A n b) := safe_meas he _ _
  let M := {p | p ∈ E ∧ ∀ n, ∃ b, p ∈ A n b}
  have mM : MeasurableSet M := by
    simp only [M,ofPred_and,ofPred_forall,ofPred_exists,ofPred_mem_eq]
    exact he.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion (hm n))
  have h : ∀ᵐ p ∂law μ, p ∉ M := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun p => p ∉ M) mM.compl).mpr ?_
    refine Eventually.of_forall fun y => ?_
    have my : Measurable (Prod.mk y : Ω → World) := measurable_const.prodMk measurable_id
    change ∀ᵐ f ∂μ, f ∉ Prod.mk y ⁻¹' M
    apply measure_eq_zero_iff_ae_notMem.mp
    refine alarm_null hB ha (fun n b => Prod.mk y ⁻¹' A n b) (Prod.mk y ⁻¹' E)
      G (he.preimage my) (fun n b => (hm n b).preimage my) ?_ hg ?_
    · intro n b f g hfg
      have e := funext (paste_eq (ha.trans b.2.1) hfg)
      change (∀ᵐ u ∂μ, u ∈ G n → (y,paste (b.1:ℝ).toNNReal f u) ∉ E) ↔
        (∀ᵐ u ∂μ, u ∈ G n → (y,paste (b.1:ℝ).toNNReal g u) ∉ E)
      rw [e]
    · exact fun _ _ => Eventually.of_forall fun _ h => h
  filter_upwards [h] with p hp he'
  by_contra! h'
  exact hp ⟨he',h'⟩

/-- With probability one a true trigger cannot keep occurring in a failing world. -/
theorem restart (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (v : ℝ) {E : Set World} (he : NullMeasurableSet E (law (P.prod P)))
    (G : ℕ → Set Ω) (hg : Tendsto (fun n => (P.prod P).real (G n)) atTop (𝓝 1)) :
    ∀ᵐ p ∂law (P.prod P), p ∈ E →
      ∃ n, ∀ b : Grid a v, ¬ (∀ g, X g 0 = 0 → g ∈ G n →
        (p.1,paste (b.1:ℝ).toNNReal p.2 g) ∉ E) := by
  let μ := P.prod P
  let E' := toMeasurable (law μ) E
  have : IsFiniteMeasure (envLaw μ) := by unfold envLaw; infer_instance
  have h1 (b : Grid a v) : ∀ᵐ p ∂law μ, ∀ᵐ g ∂μ,
      (p.1,paste (b.1:ℝ).toNNReal p.2 g) ∈ E' → (p.1,paste (b.1:ℝ).toNNReal p.2 g) ∈ E := by
    have hp := (MeasurePreserving.id (envLaw μ)).prod
      (paste_preserving hB.toIsPreBrownianReal (b.1:ℝ).toNNReal)
    have ht : ∀ᵐ p ∂(envLaw μ).prod (μ.prod μ),
        (p.1,paste (b.1:ℝ).toNNReal p.2.1 p.2.2) ∈ E' →
        (p.1,paste (b.1:ℝ).toNNReal p.2.1 p.2.2) ∈ E :=
      hp.quasiMeasurePreserving.ae (p := fun z => z ∈ E' → z ∈ E)
        (he.toMeasurable_ae_eq.mono fun _ hz => hz.mp)
    have hs := (measurePreserving_prodAssoc (envLaw μ) μ μ).quasiMeasurePreserving.ae ht
    exact Measure.ae_ae_of_ae_prod hs
  filter_upwards [safe_null hB ha v (measurableSet_toMeasurable _ E) G hg,
    ae_all_iff.mpr h1] with p hp hk h
  obtain ⟨n,hn⟩ := hp (subset_toMeasurable _ _ h)
  refine ⟨n,fun b hb => hn b ?_⟩
  filter_upwards [hk b,ae_X_zero hB.toIsPreBrownianReal] with g he' hz
  exact fun hg' he'' => hb g hz hg' (he' he'')

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
end

section
-- SPDX-License-Identifier: Apache-2.0
-- The two-interval parameterization is from Support. The atom argument
-- adapts Catalogue to a trace with a gap, charging only its initial part.
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
open SupportAux MarkedClosureAux MarkedClosureAux.Panel
open CatalogueProof (sameComponent restore enumerateAtoms)
noncomputable section
private lemma dt_interval (f : ℝ → ℂ) (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : LocalAccessMain.PropertyS (f '' Icc 0 t) := by
  let g := fun s : ℝ => f (min s t)
  have hg : Continuous g := hf.comp (continuous_id.min continuous_const)
  have e : g '' Icc 0 t = f '' Icc 0 t :=
    Set.EqOn.image_eq (fun _ hx => congrArg f (min_eq_left hx.2))
  have h : g '' Icc 1 1 ⊆ f '' Icc 0 t := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨t, ⟨ht, le_rfl⟩, congrArg f (min_eq_right (ht'.trans hs.1)).symm⟩
  have H := LocalAccessMain.propertyS_of_two_intervals hg ht le_rfl
  rwa [e, union_eq_self_of_subset_right h] at H

private lemma dt_union {A B : Set ℂ} (ha : LocalAccessMain.PropertyS A)
    (hb : LocalAccessMain.PropertyS B) : LocalAccessMain.PropertyS (A ∪ B) := by
  intro ε he
  obtain ⟨i, f, hf, cf, df, af⟩ := ha ε he
  obtain ⟨j, g, hg, cg, dg, ag⟩ := hb ε he
  refine ⟨i+j, Fin.append f g, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨fun u => (hf u).trans subset_union_left, fun v => (hg v).trans subset_union_right⟩
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using And.intro cf cg
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using And.intro df dg
  · apply union_subset
    · exact af.trans (iUnion_subset fun u =>
        subset_iUnion_of_subset (Fin.castAdd j u) (by simp))
    · exact ag.trans (iUnion_subset fun v =>
        subset_iUnion_of_subset (Fin.natAdd i v) (by simp))

lemma view_props {c t : ℝ} (ht : 0 ≤ t) (htc : t < c) (hc : c ≤ 1) :
    let B := fun p : Env × Ω => past c p.1 p.2 t
    Effros B ∧ (∀ p, IsCompact (B p)) ∧ (∀ p, LocalAccessMain.PropertyS (B p)) := by
  let Y := fun (p : Env × Ω) s => p.1.2.1 + X p.1.2.2 s
  have hy : ∀ p, Continuous (Y p) := fun p => continuous_const.add (continuous_X _)
  have ef := effros_trace 0 t (g := fun p : Env × Ω => X p.2)
    (fun _ => continuous_X_uncurry.comp (continuous_snd.prodMk continuous_const))
  have eg := effros_trace 0 (1-c) (g := Y)
    (fun _ => continuous_fst.snd.fst.add (continuous_X_uncurry.comp
      (continuous_fst.snd.snd.prodMk continuous_const)))
  have eq (p : Env × Ω) : past c p.1 p.2 t = T p.2 t ∪ Y p '' Icc 0 (1-c) := by
    simp only [past, T, image_image, Y]
  refine ⟨?_, ?_, ?_⟩
  · simp only [eq]
    exact ef.union eg
  · intro p
    simp only [eq]
    exact (isCompact_Icc.image (continuous_X _)).union (isCompact_Icc.image (hy p))
  · intro p
    simp only [eq]
    exact dt_union (dt_interval _ (continuous_X _) ht (htc.le.trans hc))
      (dt_interval _ (hy p) (sub_nonneg.mpr hc) (by linarith))


variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} {ν : Measure World}
  {a b v w c : ℝ}

def view (c t : ℝ) (z : World) := past c z.1 z.2 t

def funded (c w : ℝ) (z : World) (L : Set ℂ) :=
  (∃ x ∈ KSet (view c w z), L = connectedComponentIn (KSet (view c w z)) x) ∧
    0 < occMass z.2 w L

lemma view_eq {f g : Ω} (y : Env) (c : ℝ) (h : EqOn (X f) (X g) (Icc 0 w)) :
    view c w (y,f) = view c w (y,g) := by
  unfold view past T
  rw [h.image_eq]

lemma funded_eq {f g : Ω} (y : Env) (c : ℝ) (h : EqOn (X f) (X g) (Icc 0 w)) (L : Set ℂ) :
    funded c w (y,f) L ↔ funded c w (y,g) L := by
  have hs : {u | u ∈ Icc 0 w ∧ X f u ∈ L} = {u | u ∈ Icc 0 w ∧ X g u ∈ L} := by
    ext u
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hu => by rw [h hu]
  simp only [funded,view_eq y c h,occMass,hs]

private lemma identify (p : World) (B : ℝ → Set ℂ)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 w),
      B t = closure (connectedComponentIn (KSet (view c w p)) (X p.2 t)))
    (H : Set ℂ) (hn : H.Nonempty) :
    0 < volume.restrict (Icc 0 w) {t | B t = H} ↔
      ∃ L, funded c w p L ∧ H = closure L ∧ H ∩ KSet (view c w p) = L := by
  let S := KSet (view c w p)
  have mass (x) (hx : x ∈ S) :
      volume.restrict (Icc 0 w) {t | B t = closure (connectedComponentIn S x)} =
        occMass p.2 w (connectedComponentIn S x) := by
    calc
      _ = volume.restrict (Icc 0 w) {t | X p.2 t ∈ connectedComponentIn S x} := by
        apply measure_congr
        filter_upwards [hb] with t ht
        simp only [ht]
        exact sameComponent hx
      _ = _ := by
        rw [Measure.restrict_apply' measurableSet_Icc,inter_comm]
        rfl
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.ne' (ae_restrict_of_ae hb)
    change B t = H at ht
    have eq : H = closure (connectedComponentIn S (X p.2 t)) := ht.symm.trans he
    have hx : X p.2 t ∈ S := by
      by_contra hh
      rw [eq,connectedComponentIn_eq_empty hh,closure_empty] at hn
      exact not_nonempty_empty hn
    refine ⟨_,⟨⟨_,hx,rfl⟩,?_⟩,eq,?_⟩
    · rw [← mass _ hx,← eq]
      exact h
    rw [eq]
    exact restore hx
  · rintro ⟨L,⟨⟨x,hx,rfl⟩,h⟩,rfl,_⟩
    rwa [mass _ hx]

theorem world_borel : StandardBorelSpace World := by
  have : StandardBorelSpace Ω := inferInstance
  have : StandardBorelSpace (ℂ × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace Env := StandardBorelSpace.prod
  exact StandardBorelSpace.prod


theorem list_funded (ν : Measure World) [IsFiniteMeasure ν]
    (hw : 0 ≤ w) (hc : w < c) (hc1 : c ≤ 1) :
    ∃ H : ℕ → World → Set ℂ, (∀ n z, IsCompact (H n z)) ∧ (∀ n, Effros (H n)) ∧
      ∀ᵐ z ∂ν, ∀ A : Set ℂ, A.Nonempty →
        ((∃ n, H n z = A) ↔
          ∃ L, funded c w z L ∧ A = closure L ∧ A ∩ KSet (view c w z) = L) := by
  have : StandardBorelSpace World := world_borel
  have : StandardBorelSpace (World × ℝ) := StandardBorelSpace.prod
  let ρ := volume.restrict (Icc 0 w)
  have : IsFiniteMeasure ρ := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have va : Effros (view c w) ∧ (∀ z, IsCompact (view c w z)) ∧
      (∀ z, LocalAccessMain.PropertyS (view c w z)) := view_props hw hc hc1
  let V (q : World × ℝ) := view c w q.1
  have hv : Effros V := va.1.pull measurable_fst
  let r (q : World × ℝ) := X q.1.2 q.2
  have hr : Measurable r := measurable_X_uncurry.comp (measurable_fst.snd.prodMk measurable_snd)
  obtain ⟨B,hk,he,h⟩ := version (ν.prod ρ) (X := fun q => KSet (V q)) hv
    (fun q => va.2.1 q.1) (fun _ => sdiff_subset)
    (Covered.exposed hv (fun q => va.2.1 q.1) (fun q => va.2.2 q.1)) hr
  obtain ⟨H,hH,hm,he'⟩ := enumerateAtoms ν ρ B he hk
  refine ⟨H,hH,hm,?_⟩
  filter_upwards [he',Measure.ae_ae_of_ae_prod h] with z hz ht
  exact fun A ha => (hz A ha).trans (identify z (fun t => B (z,t)) ht A ha)

def paid (c w : ℝ) (Q : World → Set ℂ → Set ℂ → Prop) : Set World :=
  {z | ∃ L, funded c w z L ∧ Q z (closure L) L}

def Readable (ν : Measure World) (c w : ℝ) (Q : World → Set ℂ → Set ℂ → Prop) :=
  ∀ H : World → Set ℂ, (∀ z, IsCompact (H z)) → Effros H →
    NullMeasurableSet {z | Q z (H z) (H z ∩ KSet (view c w z))} ν

theorem paid_read [IsFiniteMeasure ν]
    (hw : 0 ≤ w) (hc : w < c) (hc1 : c ≤ 1)
    {Q : World → Set ℂ → Set ℂ → Prop} (hQ : Readable ν c w Q) :
    NullMeasurableSet (paid c w Q) ν := by
  obtain ⟨H,hk,hm,hl⟩ := list_funded ν hw hc hc1
  let W (n : ℕ) := {z | (H n z).Nonempty} ∩ {z | Q z (H n z) (H n z ∩ KSet (view c w z))}
  have hm' (n : ℕ) : NullMeasurableSet (W n) ν :=
    ((hm n).nonempty).nullMeasurableSet.inter (hQ (H n) (hk n) (hm n))
  refine (NullMeasurableSet.iUnion hm').congr ?_
  filter_upwards [hl] with z hz
  constructor
  · intro h
    obtain ⟨n,hn,hq⟩ := mem_iUnion.mp h
    obtain ⟨L,hL,he',he⟩ := (hz (H n z) hn).mp ⟨n,rfl⟩
    refine ⟨L,hL,?_⟩
    change Q z (H n z) (H n z ∩ KSet (view c w z)) at hq
    rwa [he,he'] at hq
  · rintro ⟨L,hh,hq⟩
    obtain ⟨x,hx,rfl⟩ := hh.1
    have hne := closure_nonempty_iff.mpr (connectedComponentIn_nonempty_iff.mpr hx)
    obtain ⟨n,hn⟩ := (hz _ hne).mpr ⟨_,hh,rfl,restore hx⟩
    refine mem_iUnion.mpr ⟨n,?_⟩
    simp only [W,mem_inter_iff,mem_ofPred_eq,hn,restore hx]
    exact ⟨hne,hq⟩

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
end

section
-- SPDX-License-Identifier: Apache-2.0
-- Uses the community Support proof for frame installation and attachment.
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
open SupportAux MarkedClosureAux MarkedClosureAux.Panel
noncomputable section
private lemma charge_buried {A B : Set ℂ} {o : ℂ}
    (h : MapsTo (fun x => o+x) A B) : MapsTo (fun x => o+x) (KSet A) (KSet B) := by
  have h' : MapsTo (fun x => o+(1:ℂ)*x) A B := by simpa only [one_mul] using h
  simpa only [one_mul] using affine_buried one_ne_zero h'

private lemma charge_join {S D : Set ℂ} {x o : ℂ} {g : Ω} {t r R : ℝ}
    (hD : IsPreconnected D) (hsub : D ⊆ KSet S) (hx : x ∈ D)
    (hfar : R < dist x o) (hnear : (closure D ∩ ball o r).Nonempty)
    (hmap : MapsTo (fun z => o+z) (T g t) S)
    (hfr : frame t r R g) :
    ∃ C, 0 < occMass g t C ∧
      MapsTo (fun z => o+z) C (connectedComponentIn (KSet S) x) := by
  obtain ⟨A,hA,hpaid⟩ := hfr
  obtain ⟨p,hp,hball⟩ := hnear
  obtain ⟨u,hu,huD⟩ := mem_closure_iff_nhds.mp hp _ (isOpen_ball.mem_nhds hball)
  have hu' : ‖u-o‖ ≤ r := by simpa only [← dist_eq_norm] using (mem_ball.mp hu).le
  have hx' : R ≤ ‖x-o‖ := by simpa only [← dist_eq_norm] using hfar.le
  obtain ⟨z,⟨v,hv,rfl⟩,hz⟩ := hA.2 _
    (hD.image (fun w => w-o) ((continuous_id.sub continuous_const).continuousOn))
    _ (mem_image_of_mem _ huD) hu' _ (mem_image_of_mem _ hx) hx'
  obtain ⟨C, ⟨hk, hc, hm⟩, hzc⟩ := hpaid _ hz
  let W := (fun w => o+w) '' C
  have co : Continuous (fun w : ℂ => o+w) := continuous_const.add continuous_id
  have hw : v ∈ closure W := by
    have ht : MapsTo (fun w => o+w) C W := mapsTo_image _ _
    have hh := ht.closure co hzc
    simpa only [add_sub_cancel] using hh
  have hwk : W ⊆ KSet S := ((charge_buried hmap).mono_left hk).image_subset
  have hcon : IsPreconnected (W ∪ D) :=
    RootAux.join_contact (hc.2.image _ co.continuousOn) ⟨v,hw,hv⟩ hD
  have hh := hcon.subset_connectedComponentIn (Or.inr hx) (union_subset hwk hsub)
  exact ⟨C,hm,fun _ h => hh (Or.inl (mem_image_of_mem _ h))⟩

private theorem make_frame {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (l : Crossing (P.prod P)) :
    ∃ t : ℝ, 0 < t ∧ 0 < (P.prod P) {f | frame t (1/2) 2 f} := by
  obtain ⟨a, ha⟩ := build_wall l false (c := 3/5) (by norm_num)
  obtain ⟨b, hb⟩ := build_wall l false (c := -(3/5)) (by norm_num)
  obtain ⟨c, hc⟩ := build_wall l true (c := 3/5) (by norm_num)
  obtain ⟨d, hd⟩ := build_wall l true (c := -(3/5)) (by norm_num)
  obtain ⟨t, ht, h⟩ := install hB (a ++ b ++ c ++ d)
  refine ⟨t, ht, lt_of_lt_of_le h (measure_mono ?_)⟩
  intro f hf
  change complete _ f t at hf
  obtain ⟨A, hA, wA⟩ := ha f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨B, hB', wB⟩ := hb f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨C, hC, wC⟩ := hc f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨D, hD, wD⟩ := hd f t ht (fun p hp => hf p (by simp [hp]))
  refine ⟨_, ClockFoundation.four_sides wA wB wC wD, ?_⟩
  rintro z ((hz|hz)|(hz|hz))
  · exact ⟨A, hA, hz⟩
  · exact ⟨B, hB', hz⟩
  · exact ⟨C, hC, hz⟩
  · exact ⟨D, hD, hz⟩


variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {a b v w c : ℝ} {m n : ℕ}

theorem many_frames (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hr : ∀ᵐ f ∂P.prod P, RootAux.big f (1/2)) : plenty (P.prod P) := by
  have hs : ∀ᵐ f ∂P.prod P, ∃ C, seeds f C := by
    filter_upwards [hr] with f h
    exact ⟨DComp f 1 (X f (1/2)), connectedComponentIn_subset _ _,
      isConnected_connectedComponentIn_iff.mpr h.1,h.2.1,h.2.2⟩
  have hpos : 0 < (P.prod P) {f | ∃ C, seeds f C} := by
    by_contra! hn
    obtain ⟨f,hf,hn'⟩ := (hs.and
      (measure_eq_zero_iff_ae_notMem.mp (le_antisymm hn zero_le))).exists
    exact hn' hf
  obtain ⟨l⟩ := crossing_exists hB hpos
  exact amplify hB (make_frame hB l)

abbrev Label := World → Set ℂ → Set ℂ → Prop

def Stable (a : ℝ) (Q : Label) : Prop :=
  ∀ (y : Env) (f g : Ω), EqOn (X f) (X g) (Icc 0 a) →
    ∀ D L, D ⊆ L → Q (y,f) (closure D) D → Q (y,g) (closure L) L

def wakes (c b : ℝ) (m n : ℕ) (z : World) (D : Set ℂ) :=
  IsPreconnected D ∧ D ⊆ KSet (view c b z) ∧
  (∃ x ∈ D, eps m < dist x (X z.2 b)) ∧ (closure D ∩ ball (X z.2 b) (eps n)).Nonempty

def available (a v c : ℝ) (z : World) (D : Set ℂ) :=
  ∃ m : ℕ, ∀ n : ℕ, ∃ b : Grid a v, wakes c b.1 m n z D

private lemma attach {z : World} {g : Ω} {D : Set ℂ} (h0 : 0 ≤ b)
    (hbv : b ≤ v) (hvw : v < w) (hg : X g 0 = 0)
    (hh : wakes c b m n z D) (hfr : frame (w-v) (eps n) (eps m) g) :
    ∃ L, funded c w (z.1,paste b.toNNReal z.2 g) L ∧ D ⊆ L := by
  let h := paste b.toNNReal z.2 g
  have he : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ h0
  have hold (s : ℝ) (hs : s ≤ b) : X h s = X z.2 s :=
    X_paste_before (he.symm ▸ hs) z.2 g
  have hnew (s : ℝ) (hs : 0 ≤ s) : X h (b+s) = X z.2 b + X g s := by
    simpa only [he] using X_paste_after (t := b.toNNReal) hs z.2 g hg
  let S := past c z.1 h w
  have hsub : view c b z ⊆ S := by
    refine union_subset_union_left _ ?_
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1, hs.2.trans (hbv.trans hvw.le)⟩,hold _ hs.2⟩
  have hmap : MapsTo (fun t => X z.2 b+t) (T g (w-v)) S := by
    rintro _ ⟨s,hs,rfl⟩
    exact Or.inl ⟨b+s,⟨add_nonneg h0 hs.1,by linarith only [hs.2,hbv]⟩,hnew s hs.1⟩
  obtain ⟨hd,hs,⟨x,hx,hfar⟩,hnear⟩ := hh
  have hk : D ⊆ KSet S := hs.trans (SpliceAux.K_mono hsub)
  obtain ⟨C,hm,hC⟩ := charge_join hd hk hx hfar hnear hmap hfr
  refine ⟨_,⟨⟨x,hk hx,rfl⟩,?_⟩,hd.subset_connectedComponentIn hx hk⟩
  let A := {s | s ∈ Icc 0 (w-v) ∧ X g s ∈ C}
  have ht : 0 < (volume : Measure ℝ) ((fun s => b+s) '' A) := by
    rw [ClockAux.time_move]
    exact hm
  apply lt_of_lt_of_le ht
  apply measure_mono
  rintro _ ⟨s,⟨hts,hsc⟩,rfl⟩
  refine ⟨⟨add_nonneg h0 hts.1,by linarith only [hts.2,hbv]⟩, ?_⟩
  change X h (b+s) ∈ connectedComponentIn (KSet S) x
  rw [hnew s hts.1]
  exact hC hsc

def responds (a v w c : ℝ) (Q : Label) (z : World) :=
  ∀ D, available a v c z D → Q z (closure D) D → z ∈ paid c w Q

theorem answer (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : plenty (P.prod P)) (ha : 0 ≤ a) (hv : a < v)
    (hw : v < w) (hc : w < c) (hc1 : c ≤ 1) {Q : Label}
    (hs : Stable a Q) (hQ : Readable (law (P.prod P)) c w Q) :
    ∀ᵐ z ∂law (P.prod P), responds a v w c Q z := by
  let E := (paid c w Q)ᶜ
  have he : NullMeasurableSet E (law (P.prod P)) :=
    (paid_read (ha.trans (hv.trans hw).le) hc hc1 hQ).compl
  have h (m : ℕ) := restart hB ha v he
    (fun n => {g | frame (w-v) (eps n) (eps m) g})
    (hp (w-v) (eps m) (sub_pos.mpr hw) (by unfold eps; positivity))
  filter_upwards [ae_all_iff.mpr h] with z hz
  rintro D ⟨m,hm⟩ hq
  by_contra hn
  obtain ⟨n,hf⟩ := hz m hn
  obtain ⟨b,hb⟩ := hm n
  apply hf b
  intro g hg hfr h'
  obtain ⟨L,hL,hsub⟩ := attach (ha.trans b.2.1) b.2.2 hw hg hb hfr
  apply h'
  refine ⟨L,hL,hs _ _ _ ?_ _ _ hsub hq⟩
  intro t ht
  exact (X_paste_before (ht.2.trans (b.2.1.trans (Real.le_coe_toNNReal _))) _ _).symm

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
end

section
-- SPDX-License-Identifier: Apache-2.0
-- Uses the community Support change of law and MarkedClosure projective tests.
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
open SupportAux MarkedClosureAux MarkedClosureAux.Panel
noncomputable section

abbrev Rule := (ℕ → ℂ) → Set ℂ → Set ℂ → Prop

structure Valid (R : Rule) : Prop where
  mono : ∀ (d : ℕ → ℂ) (C L : Set ℂ), C ⊆ L → R d (closure C) C → R d (closure L) L
  read : ∀ (ν : Measure World) [IsFiniteMeasure ν] (w c : ℝ), 0 ≤ w → w < c → c ≤ 1 →
    ∀ d : ℕ → World → ℂ, (∀ n, Measurable (d n)) →
      Readable ν c w (fun z => R (fun n => d n z))

def respondsAll {ι : Type} (R : ι → Rule) (a v w c : ℝ) (z : World) :=
  Sus (view c a z) → ∃ d : ℕ → ℂ, Pierces (view c a z) (range d) ∧
    ∀ i, responds a v w c (fun _ => R i d) z

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {a b v w c : ℝ} {ι : Type} {R : ι → Rule}

theorem respond_world [Countable ι] (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : plenty (P.prod P)) (ha : 0 ≤ a) (hv : a < v)
    (hw : v < w) (hc : w < c) (hc1 : c ≤ 1) (hr : ∀ i, Valid (R i)) :
    ∀ᵐ z ∂law (P.prod P), respondsAll R a v w c z := by
  let ν := law (P.prod P)
  have : StandardBorelSpace World := world_borel
  let g (z : World) : World := (z.1,stopMap2 a.toNNReal z.2)
  have hg : Measurable g :=
    measurable_fst.prodMk ((measurable_stopMap2 _).comp measurable_snd)
  have he (z : World) : view c a (g z) = view c a z :=
    view_eq z.1 c (fun _ hu => X_stopMap2_of_le _ _ (hu.2.trans (Real.le_coe_toNNReal _)))
  obtain ⟨heff,hk,_⟩ := view_props ha (hv.trans (hw.trans hc)) hc1
  obtain ⟨D,hd,hD⟩ := measurable_piercing (ν.map g) (A := view c a) heff hk
  let d (n : ℕ) := D n ∘ g
  have dm (n : ℕ) : Measurable (d n) := (hd n).comp hg
  let Q (i : ι) (z : World) := R i (fun n => d n z)
  have hs (i : ι) : Stable a (Q i) := by
    intro y f f' heq C L hsub
    have he' : g (y,f) = g (y,f') := by
      have h : EqOn (X f) (X f') (Icc 0 (a.toNNReal:ℝ)) := by rwa [Real.coe_toNNReal _ ha]
      exact congrArg (fun h => (y,h)) (stop_eq _ h)
    dsimp only [Q,d,Function.comp_apply]
    rw [he']
    exact (hr i).mono _ _ _ hsub
  have hx (i : ι) := answer hB hp ha hv hw hc hc1 (hs i)
    ((hr i).read ν w c (ha.trans (hv.trans hw).le) hc hc1 d dm)
  filter_upwards [ae_of_ae_map hg.aemeasurable hD,ae_all_iff.mpr hx] with z hz ht
  intro hS
  refine ⟨fun n => d n z,?_,fun i => ht i⟩
  change Sus (view c a (g z)) → Pierces (view c a (g z)) (marks D (g z)) at hz
  rw [he z] at hz
  exact hz hS

theorem available_eq {f g : Ω} (y : Env) (c : ℝ) (ha : 0 ≤ a) (hw : v ≤ w)
    (h : EqOn (X f) (X g) (Icc 0 w)) (L : Set ℂ) :
    available a v c (y,f) L ↔ available a v c (y,g) L := by
  unfold available
  refine exists_congr fun m => forall_congr' fun n => exists_congr fun b => ?_
  have ht : EqOn (X f) (X g) (Icc 0 (b.1:ℝ)) :=
    h.mono (Icc_subset_Icc_right (b.2.2.trans hw))
  simp only [wakes,view_eq _ c ht,ht (show (b.1:ℝ) ∈ Icc 0 (b.1:ℝ) from
    ⟨ha.trans b.2.1,le_rfl⟩)]

theorem responds_eq (R : ι → Rule) {f g : Ω} (y : Env) (c : ℝ) (ha : 0 ≤ a)
    (hav : a ≤ v) (hw : v ≤ w) (h : EqOn (X f) (X g) (Icc 0 w)) :
    respondsAll R a v w c (y,f) ↔ respondsAll R a v w c (y,g) := by
  have ht := view_eq y c (h.mono (Icc_subset_Icc_right (hav.trans hw)))
  simp only [respondsAll,ht,responds,available_eq y c ha hw h,paid,mem_ofPred_eq,
    funded_eq y c h]

def detects (R : ι → Rule) (f : Ω) (s : ℝ) :=
  ∀ a v w c : ℚ, 0 ≤ (a:ℝ) → (a:ℝ) < v → (v:ℝ) < w → (w:ℝ) < c → (c:ℝ) ≤ 1 →
    respondsAll R a v w c (readEnv c f s,f)

theorem transfer [Countable ι] (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : plenty (P.prod P)) (hr : ∀ i, Valid (R i)) :
    ∀ᵐ f ∂P.prod P, ∃ s, detects R f s := by
  have test (a v w c : ℚ) : ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂volume.restrict I_unit,
      0 ≤ (a:ℝ) → (a:ℝ) < v → (v:ℝ) < w → (w:ℝ) < c → (c:ℝ) ≤ 1 →
        respondsAll R a v w c (readEnv c f s,f) := by
    by_cases h : 0 ≤ (a:ℝ) ∧ (a:ℝ) < v ∧ (v:ℝ) < w ∧ (w:ℝ) < c ∧ (c:ℝ) ≤ 1
    · obtain ⟨ha,hv,hw,hc,hc1⟩ := h
      have hl := change_law hB (ha.trans (hv.trans hw).le) hc
        (fun y f => respondsAll R a v w c (y,f))
        (fun y _ _ he => responds_eq R y c ha hv.le hw.le he)
        (respond_world hB hp ha hv hw hc hc1 hr)
      filter_upwards [hl] with f hf
      filter_upwards [hf] with s hs using fun _ _ _ _ _ => hs
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ ha hv hw hc hc1 =>
      (h ⟨ha,hv,hw,hc,hc1⟩).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun v =>
    ae_all_iff.mpr fun w => ae_all_iff.mpr (test a v w)] with f hf
  have : NeZero (volume.restrict I_unit) := by
    constructor
    intro e
    have h := congrArg (fun m : Measure ℝ => m univ) e
    simp [I_unit,Real.volume_Icc] at h
  have hs : ∀ᵐ s ∂volume.restrict I_unit, detects R f s :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun v => ae_all_iff.mpr fun w =>
      ae_all_iff.mpr (hf a v w)
  exact hs.exists

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
end

section
-- SPDX-License-Identifier: Apache-2.0
-- The last-contact argument uses Support and the local deletion lemma of Splice.
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
open SupportAux MarkedClosureAux MarkedClosureAux.Panel
noncomputable section

def timesIn (f : Ω) (H : Set ℂ) := {t | t ∈ I_unit ∧ X f t ∈ H}

private lemma finish_past (f : Ω) (s b c : ℝ) (hc : 0 ≤ c) :
    past c (readEnv c f s) f b = T f b ∪ X f '' Icc c 1 := by
  unfold past readEnv
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨c+t, ⟨le_add_of_nonneg_right ht.1, by linarith only [ht.2]⟩, ?_⟩
    simp only [X_shiftMap2 _ _ ht.1, Real.coe_toNNReal _ hc, add_sub_cancel]
  · rintro _ ⟨t, ht, rfl⟩
    have htc := sub_nonneg.mpr ht.1
    refine ⟨_, ⟨t-c, ⟨htc, by linarith only [ht.2]⟩, rfl⟩, ?_⟩
    simp only [X_shiftMap2 _ _ htc, Real.coe_toNNReal _ hc, add_sub_cancel]

private lemma finish_gap {f : Ω} {C : Set ℂ} {t r : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (htC : X f t ∈ closure C)
    (hn : (volume : Measure ℝ) (timesIn f (closure C) ∩ ball t r) = 0) :
    ∃ a c : ℚ, ∃ τ : ℝ, 0 ≤ (a:ℝ) ∧ (a:ℝ) < τ ∧ τ < (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      Icc (a:ℝ) c ⊆ ball t r ∧ X f τ ∈ closure C ∧
      ∀ b : ℝ, τ < b → Disjoint (X f '' Icc b c) (closure C) := by
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (max_lt ht.1 (sub_lt_self t hr))
  obtain ⟨ha0, hat'⟩ := max_lt_iff.mp ha
  let q := min 1 (t+r)
  have htq : t < q := lt_min ht.2 (lt_add_of_pos_right _ hr)
  have hpos : (volume : Measure ℝ) (Ioo t q) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr htq)).ne'
  obtain ⟨u, hu, hu'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hn))
  have hnu : X f u ∉ closure C := by
    intro h
    apply hu'
    exact ⟨⟨⟨ht.1.le.trans hu.1.le, hu.2.le.trans (min_le_left _ _)⟩, h⟩,
      mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith only [hr, hu.1, hu.2.trans_le (min_le_right 1 (t+r))])⟩
  have hopen : IsOpen (Ioo t q ∩ X f ⁻¹' (closure C)ᶜ) := isOpen_Ioo.inter
    (isClosed_closure.isOpen_compl.preimage (ExcursionsBrownianBase.continuous_X f))
  obtain ⟨c, hc⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨u, hu, hnu⟩
  obtain ⟨⟨htc, hc'⟩, hcx⟩ := hc
  let K := Icc t (c:ℝ) ∩ (X f ⁻¹' closure C)
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_closure.preimage (ExcursionsBrownianBase.continuous_X f))
  obtain ⟨τ, hτ, hmax⟩ := hK.exists_isGreatest ⟨t, ⟨le_rfl, htc.le⟩, htC⟩
  have htτ : t ≤ τ := hτ.1.1
  have hτc : τ < (c:ℝ) := hτ.1.2.lt_of_ne fun e => hcx (e ▸ hτ.2)
  refine ⟨a, c, τ, ha0.le, hat.trans_le htτ, hτc, hc'.le.trans (min_le_left _ _), ?_, hτ.2, ?_⟩
  · intro v hv
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hv.1, hv.2, hat', hc'.trans_le (min_le_right 1 (t+r))]
  · intro b hτb
    apply Set.disjoint_left.mpr
    rintro _ ⟨v, hv, rfl⟩ hx
    exact (hτb.trans_le hv.1).not_ge (hmax ⟨⟨htτ.trans (hτb.le.trans hv.1), hv.2⟩, hx⟩)


variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {a b v w c τ s : ℝ} {ι : Type} {R : ι → Rule} {C T₀ : Set ℂ} {x : ℂ} {f : Ω}

lemma survives (hs : C ⊆ KSet (T f 1)) (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hd : Disjoint (X f '' Icc b c) (closure C)) :
    C ⊆ KSet (view c b (readEnv c f s,f)) := by
  unfold view
  rw [finish_past _ _ _ _ (hb.trans hbc)]
  exact LocalAccessMain.subset_K_of_disjoint_closed (continuous_X f) hb hbc hc hs hd

lemma view_sub (f : Ω) (s : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    view c b (readEnv c f s,f) ⊆ T f 1 := by
  unfold view
  rw [finish_past _ _ _ _ (hb.trans hbc)]
  exact union_subset (image_mono (Icc_subset_Icc le_rfl (hbc.trans hc)))
    (image_mono (Icc_subset_Icc (hb.trans hbc) le_rfl))

lemma available_of_gap (hs : C ⊆ KSet (T f 1)) (hp : IsPreconnected C)
    (hn : ¬C.Subsingleton) (ha : 0 ≤ a) (hat : a < τ) (htv : τ < v)
    (hvc : v < c) (hc : c ≤ 1) (hτ : X f τ ∈ closure C)
    (hout : ∀ b : ℝ, τ < b → Disjoint (X f '' Icc b c) (closure C)) :
    available a v c (readEnv c f s,f) C := by
  obtain ⟨y,hy,he⟩ : ∃ y ∈ C, y ≠ X f τ := by
    by_contra! h
    exact hn fun _ hx _ hz => (h _ hx).trans (h _ hz).symm
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (dist_pos.mpr he)
  change eps m < dist y (X f τ) at hm
  refine ⟨m,fun n => ?_⟩
  have hX := continuous_X f
  have hmem : ∀ᶠ b in 𝓝 τ, eps m < dist y (X f b) ∧ dist (X f τ) (X f b) < eps n :=
    (show ∀ᶠ b in 𝓝 τ, eps m < dist y (X f b) from
      (continuous_const.dist hX).continuousAt.eventually (lt_mem_nhds hm)).and
      ((continuous_const.dist hX).continuousAt.eventually
        (gt_mem_nhds (show dist (X f τ) (X f τ) < eps n by rw [dist_self]; unfold eps; positivity)))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨b,htb,hb⟩ := exists_rat_btwn (lt_min htv (lt_add_of_pos_right τ hδ))
  obtain ⟨hbv,hbδ⟩ := lt_min_iff.mp hb
  have hbb : (b:ℝ) ∈ ball τ δ := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr htb)]
    linarith only [hbδ]
  obtain ⟨h1,h2⟩ := hsub hbb
  exact ⟨⟨b,(hat.trans htb).le,hbv.le⟩,hp,
    survives hs (ha.trans (hat.trans htb).le) (hbv.trans hvc).le hc (hout _ htb),
    ⟨y,hy,h1⟩,X f τ,hτ,h2⟩

lemma promote {L : Set ℂ} (hw : 0 ≤ w) (hwc : w < c) (hc : c ≤ 1)
    (hh : funded c w (readEnv c f s,f) L) : ∃ M, live f M ∧ L ⊆ M := by
  obtain ⟨⟨x,hx,rfl⟩,hm⟩ := hh
  have hs := SpliceAux.K_mono (view_sub f s hw hwc.le hc)
  have hi := connectedComponentIn_mono x hs
  refine ⟨_,⟨⟨x,hs hx,rfl⟩,lt_of_lt_of_le hm (measure_mono ?_)⟩,hi⟩
  intro t ht
  exact ⟨⟨ht.1.1,ht.1.2.trans (hwc.le.trans hc)⟩,hi ht.2⟩

/-- Each test realized by the missed component is also realized by an occupied
component. The marks work on any chosen closed part of the trace that does not
contain the entire component. -/
def Imitated (R : ι → Rule) (T : Set ℂ) (C : Set ℂ) (P : Set (Set ℂ)) :=
  ∀ W : Set ℂ, IsClosed W → ¬C ⊆ W → ∃ d : ℕ → ℂ, Pierces (T ∩ W) (range d) ∧
    ∀ i, R i d (closure C) C → ∃ L ∈ P, R i d (closure L) L

lemma missed_times (hx : x ∈ KSet (T f 1))
    (hk : ∀ᵐ t ∂volume.restrict I_unit, X f t ∈ KSet (T f 1))
    (hm : occMass f 1 (DComp f 1 x) = 0) :
    (volume : Measure ℝ) (timesIn f (closure (DComp f 1 x))) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm,
    (ae_restrict_iff' measurableSet_Icc).mp hk] with t ht hkt
  intro h
  apply ht
  exact ⟨h.1,(CatalogueProof.restore hx).subset ⟨h.2,hkt h.1⟩⟩

private lemma interior_mark (hp : IsPreconnected C) (hs : C ⊆ T f 1)
    (hn : ¬C.Subsingleton) {W : Set ℂ} (hw : IsClosed W) (h : ¬ C ⊆ W) :
    ∃ t ∈ Ioo (0:ℝ) 1, X f t ∈ C ∧ X f t ∉ W := by
  obtain ⟨y,hy,hyw⟩ := not_subset.mp h
  obtain ⟨r,hr,hrw⟩ := isOpen_iff.mp hw.isOpen_compl y hyw
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ C, y ≠ z := by
    by_contra! he
    exact hn fun _ hu _ hv => (he _ hu).symm.trans (he _ hv)
  let d := min r (dist y z)
  have hd : 0 < d := lt_min hr (dist_pos.mpr hne)
  obtain ⟨e,he,he0,he1⟩ : ∃ e ∈ Ioo 0 d, e ≠ dist y (X f 0) ∧ e ≠ dist y (X f 1) := by
    obtain ⟨e,he,hn'⟩ := (Ioo_infinite hd).exists_notMem_finite
      (show ({dist y (X f 0),dist y (X f 1)} : Set ℝ).Finite from by simp)
    exact ⟨e,he,fun h => hn' (Or.inl h),fun h => hn' (Or.inr h)⟩
  obtain ⟨q,hq,hqe⟩ := hp.intermediate_value hy hz
    (continuous_const.dist continuous_id).continuousOn
    (show e ∈ Icc (dist y y) (dist y z) from
      ⟨by rw [dist_self]; exact he.1.le,he.2.le.trans (min_le_right _ _)⟩)
  change dist y q = e at hqe
  have hqw : q ∉ W :=
    hrw (mem_ball.mpr ((dist_comm _ _).trans_lt (hqe.trans_lt (he.2.trans_le (min_le_left _ _)))))
  obtain ⟨t,ht,rfl⟩ := hs hq
  exact ⟨t,⟨ht.1.lt_of_ne (fun h => he0 (h ▸ hqe.symm)),
    ht.2.lt_of_ne (fun h => he1 (h ▸ hqe.symm))⟩,hq,hqw⟩

lemma imitated (hr : ∀ i, Valid (R i)) (hdet : detects R f s)
    (ht : Sus (T f 1)) (hx : x ∈ KSet (T f 1))
    (hn : ¬ (DComp f 1 x).Subsingleton)
    (hk : ∀ᵐ t ∂volume.restrict I_unit, X f t ∈ KSet (T f 1))
    (hm : occMass f 1 (DComp f 1 x) = 0) :
    Imitated R (T f 1) (DComp f 1 x) {L | live f L} := by
  let C := DComp f 1 x
  have hp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hC : C ⊆ KSet (T f 1) := connectedComponentIn_subset _ _
  intro W hw hW
  obtain ⟨t,hit,hxt,hxw⟩ := interior_mark hp (hC.trans sdiff_subset) hn hw hW
  obtain ⟨r,hr',hball⟩ := isOpen_iff.mp (hw.isOpen_compl.preimage (continuous_X f)) t hxw
  obtain ⟨a,c,τ,ha,hat,htc,hc,hac,hτ,hout⟩ :=
    finish_gap hit hr' (subset_closure hxt)
      (measure_mono_null inter_subset_left (missed_times hx hk hm))
  obtain ⟨v,htv,hvc⟩ := exists_rat_btwn htc
  obtain ⟨w,hvw,hwc⟩ := exists_rat_btwn hvc
  have hs := view_sub f s ha (hat.trans htc).le hc
  have hsu : Sus (view c a (readEnv c f s,f)) := by
    intro A ht' hd
    exact ht A (fun B h => ⟨(ht' B h).1.trans hs,(ht' B h).2⟩) hd
  obtain ⟨d,hd,hd'⟩ := hdet a v w c ha (hat.trans htv) hvw hwc hc hsu
  have hpart : T f 1 ∩ W ⊆ view c a (readEnv c f s,f) := by
    unfold view
    rw [finish_past _ _ _ _ (ha.trans (hat.trans htc).le)]
    rintro _ ⟨⟨u,hu,rfl⟩,hw'⟩
    rcases le_total u a with h|h
    · exact Or.inl ⟨u,⟨hu.1,h⟩,rfl⟩
    have hh : (c:ℝ) ≤ u := le_of_not_ge fun h' => hball (hac ⟨h,h'⟩) hw'
    exact Or.inr ⟨u,⟨hh,hu.2⟩,rfl⟩
  refine ⟨d,fun A h => hd A (h.trans hpart),?_⟩
  have hu := available_of_gap (s := s) hC hp hn ha hat htv hvc hc hτ hout
  intro i hi
  obtain ⟨L,hl,hq⟩ := hd' i C hu hi
  obtain ⟨M,hM,hs'⟩ := promote (ha.trans ((hat.trans htv).trans hvw).le) hwc hc hl
  exact ⟨M,hM,(hr i).mono d _ _ hs' hq⟩


theorem missed_imitated [Countable ι]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ᵐ f ∂P.prod P, Sus (T f 1)) (hr : ∀ i, Valid (R i)) :
    ∀ᵐ f ∂P.prod P, ∀ x ∈ KSet (T f 1), ¬ (DComp f 1 x).Subsingleton →
      occMass f 1 (DComp f 1 x) = 0 → Imitated R (T f 1) (DComp f 1 x) {L | live f L} := by
  obtain ⟨_,he|⟨_,hroot,_⟩⟩ :=
    Conjectures.BrownianBuriedPoints.RootDichotomy P inferInstance hB
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with f hf
    have hdisc : IsTotallyDisconnected (KSet (T f 1)) := not_not.mp hf
    exact fun x _ hn => (hn (hdisc _ (connectedComponentIn_subset _ (x := x))
      isPreconnected_connectedComponentIn)).elim
  have hp := many_frames hB (hroot (1/2) (by constructor <;> norm_num))
  filter_upwards [hs, RootAux.buried_times hB.toIsPreBrownianReal,
    transfer hB hp hr] with f ht hk h
  obtain ⟨s,hs'⟩ := h
  exact fun _ hx hn hm => imitated hr hs' ht hx hn hk hm

def pointRule (i : ℕ) : Rule := fun d _ L => d i ∈ L

lemma point_valid (i : ℕ) : Valid (pointRule i) := by
  refine ⟨fun _ _ _ h h' => h h',?_⟩
  intro ν _ w c hw hc hc1 d hd H hk he
  obtain ⟨hv,hk',hp⟩ := view_props hw hc hc1
  obtain ⟨M,hM,_,hm⟩ := Covered.exposed (A := view c w) hv hk' hp
  have hg := realm_graph hM
  have hg' : MeasurableSet (Graph (fun z => (KSet (view c w z))ᶜ)) := by
    rwa [show (fun z => (KSet (view c w z))ᶜ) = _ from (funext hm).symm]
  have m := measurable_id.prodMk (hd i)
  have hh := ((he.graph (fun z => (hk z).isClosed)).preimage m).inter (hg'.preimage m).compl
  have hu : MeasurableSet {z | d i z ∈ H z ∩ KSet (view c w z)} := by
    change MeasurableSet {z | d i z ∈ H z ∧ ¬ ¬ d i z ∈ KSet (view c w z)} at hh
    simpa only [not_not,mem_inter_iff] using hh
  exact hu.nullMeasurableSet

lemma live_disjoint (_hx : x ∈ KSet (T f 1)) (hm : occMass f 1 (DComp f 1 x) = 0)
    {L : Set ℂ} (hl : live f L) : Disjoint (DComp f 1 x) (closure L) := by
  obtain ⟨⟨y,hy,rfl⟩,h⟩ := hl
  apply disjoint_left.mpr
  intro z hz hz'
  have hzK : z ∈ KSet (T f 1) := connectedComponentIn_subset _ _ hz
  have hzy := (CatalogueProof.restore hy).subset ⟨hz',hzK⟩
  have e : DComp f 1 x = DComp f 1 y :=
    (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzy).symm
  exact h.ne' (e ▸ hm)

def Thin (C : Set ℂ) :=
  ∀ J ⊆ C, IsCompact J → IsPreconnected J → J.Subsingleton

lemma missed_thin (hx : x ∈ KSet (T f 1)) (hm : occMass f 1 (DComp f 1 x) = 0)
    (hi : Imitated pointRule (T f 1) (DComp f 1 x) {L | live f L}) :
    Thin (DComp f 1 x) := by
  let C := DComp f 1 x
  intro J hs hk hp
  by_contra hn
  obtain ⟨y,hy,z,hz,hyz⟩ := not_subsingleton_iff.mp hn
  let r := dist y z / 2
  have hd := dist_pos.mpr hyz
  have hr : 0 < r := half_pos hd
  have hr' : r < dist y z := half_lt_self hd
  have hyb := mem_ball_self (x := y) hr
  have hzb : z ∉ ball y r := fun h => hr'.not_ge
    (by rw [dist_comm]; exact (mem_ball.mp h).le)
  obtain ⟨t,⟨D,hkD,hcD,hyD,hD,ht⟩,he⟩ := Links.first
    (isClosed_closedBall (x := y) (ε := r)) isOpen_ball.isClosed_compl hk
      (fun _ _ => or_iff_not_imp_right.mpr fun h => ball_subset_closedBall (not_not.mp h))
      hp ⟨hy,not_not.mpr hyb⟩ ⟨z,hz,hzb⟩
  have hsub : D ⊆ C := hD.trans (inter_subset_left.trans hs)
  have hmiss : ¬ C ⊆ closedBall y r := fun h =>
    hr'.not_ge (by rw [dist_comm]; exact mem_closedBall.mp (h (hs hz)))
  obtain ⟨d,hd',hr''⟩ := hi _ isClosed_closedBall hmiss
  have hns : ¬ D.Subsingleton := fun h => he ((h ht hyD).symm ▸ hyb)
  have hc : C ⊆ T f 1 := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hh : ¬Disjoint D (range d) :=
    fun h => hns (hd' D (subset_inter (hsub.trans hc) (hD.trans inter_subset_right))
      hkD hcD h)
  obtain ⟨_,hu,⟨i,rfl⟩⟩ := not_disjoint_iff.mp hh
  obtain ⟨L,hL,hj⟩ := hr'' i (hsub hu)
  exact disjoint_left.mp (live_disjoint hx hm hL) (hsub hu) (subset_closure hj)

theorem thin_ae (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ᵐ f ∂P.prod P, Sus (T f 1)) :
    ∀ᵐ f ∂P.prod P, ∀ x ∈ KSet (T f 1), occMass f 1 (DComp f 1 x) = 0 →
      Thin (DComp f 1 x) := by
  filter_upwards [missed_imitated hB hs point_valid] with f hf
  intro x hx hm
  by_cases hn : (DComp f 1 x).Subsingleton
  · exact fun _ hs _ _ _ hu _ hv => hn (hs hu) (hs hv)
  exact missed_thin hx hm (hf x hx hn hm)

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
end
