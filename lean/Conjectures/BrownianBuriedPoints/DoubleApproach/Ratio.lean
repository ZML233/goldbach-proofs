import Conjectures.BrownianBuriedPoints.DoubleApproach.ArcClasses
import Conjectures.BrownianBuriedPoints.DoubleApproach.Tails

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {S A B W : Set ℂ} {x y z : ℂ} {g : ℝ → ℂ} {n : ℕ}

lemma truncate (hs : IsClosed S) (hw : IsClosed W)
    (hg : ContinuousOn g I_unit) (hi : InjOn g I_unit) (ht : MapsTo g I_unit (S ∪ W))
    (h₀ : g 0 ∉ W) (h₁ : g 1 ∈ B) :
    ∃ q : ℝ → ℂ, ContinuousOn q I_unit ∧ InjOn q I_unit ∧ MapsTo q I_unit S ∧
      q 0 = g 0 ∧ q 1 ∈ W ∪ B ∧ q '' I_unit ⊆ g '' I_unit := by
  by_cases h : (I_unit ∩ g ⁻¹' W).Nonempty
  swap
  · exact ⟨g,hg,hi,fun t ht' => (ht ht').resolve_right fun e => h ⟨t,ht',e⟩,
      rfl,.inr h₁,Subset.rfl⟩
  obtain ⟨u,hu,hl⟩ := (isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc hw) inter_subset_left).exists_isLeast h
  have hu₀ : 0 < u := hu.1.1.lt_of_ne (fun e => h₀ (e.symm ▸ (show g u ∈ W from hu.2)))
  have hm : Ico (0:ℝ) u ⊆ I_unit ∩ g ⁻¹' S := by
    intro t hti
    have htu : t ∈ I_unit := ⟨hti.1,hti.2.le.trans hu.1.2⟩
    exact ⟨htu,(ht htu).resolve_right fun e => hti.2.not_ge (hl ⟨htu,e⟩)⟩
  have hm' := closure_minimal hm (hg.preimage_isClosed_of_isClosed isClosed_Icc hs)
  rw [closure_Ico hu₀.ne] at hm'
  let q := pathSub g 0 u
  have hsub : q '' I_unit ⊆ g '' Icc 0 u := (pathSub_mapsTo_Icc hu₀.le).image_subset
  refine ⟨q,pathSub_continuousOn zero_mem_I_unit hu.1 hg,?_,
    mapsTo_iff_image_subset.mpr (hsub.trans (image_subset_iff.mpr (hm'.trans inter_subset_right))),
    pathSub_zero _ _ _,.inl (by unfold q; rw [pathSub_one]; exact hu.2),
    hsub.trans (image_mono (Icc_subset_Icc_right hu.1.2))⟩
  intro s hs t ht he
  have hst : ∀ v ∈ I_unit, v*u ∈ I_unit := fun v hv =>
    ⟨mul_nonneg hv.1 hu₀.le,(mul_le_of_le_one_left hu₀.le hv.2).trans hu.1.2⟩
  simp only [q,pathSub,mul_zero,zero_add] at he
  exact mul_right_cancel₀ hu₀.ne' (hi (hst _ hs) (hst _ ht) he)

lemma trim (hs : IsClosed S) (hw : IsClosed W)
    (hd : Disjoint A W) (h : arc (S ∪ W) A B n) : arc S A (W ∪ B) n := by
  obtain ⟨g,hg,hdis⟩ := h
  choose q hq hi ht h₀ h₁ hsub using fun i => truncate hs hw (hg i).1 (hg i).2.1
    (hg i).2.2.1 (disjoint_left.mp hd (hg i).2.2.2.1) (hg i).2.2.2.2
  exact ⟨q,fun i => ⟨hq i,hi i,ht i,(h₀ i).symm ▸ (hg i).2.2.2.1,h₁ i⟩,
    fun i j hne => (hdis i j hne).mono (hsub i) (hsub j)⟩

lemma cut_window (hs : IsClosed S) (hw : IsCompact W) (hx : x ∉ W) (hy : y ∈ RClass (S ∪ W) x) :
    (RClass S x ∩ W).Nonempty ∨ y ∈ RClass S x := by
  by_cases e : x = y
  · subst y
    exact .inr (related_self (hy.1.resolve_right hx))
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hw.isClosed.isOpen_compl _ hx
  have hc : comes S x (W ∪ {y}) := by
    intro r hr n
    have hh := trim hs hw.isClosed
      (show Disjoint (ball x (min δ r)) W from disjoint_left.mpr fun _ hz =>
        hsub (ball_subset_ball (min_le_left _ _) hz))
      (hy.2.2.resolve_left e _ (lt_min hδ hr) n)
    refine arc_expand hh Subset.rfl (ball_subset_ball (min_le_right _ _)) (union_subset ?_
      ((ball_subset_ball (min_le_right _ _)).trans (ball_subset_thickening (Or.inr rfl) r)))
    exact fun z hz => mem_thickening_iff.mpr ⟨z,.inl hz,by simpa⟩
  obtain ⟨p,hp,hp'|hp'⟩ := comes_hit hs (hw.union isCompact_singleton) hc
  · exact .inl ⟨p,hp,hp'⟩
  exact .inr ((show p = y from hp') ▸ hp)

lemma freeze (hs : IsClosed S) (hw : IsCompact W) (hx : x ∈ S ∪ W)
    (hd : Disjoint (RClass (S ∪ W) x) W) : RClass (S ∪ W) x = RClass S x := by
  refine Subset.antisymm (fun _ hy =>
    (cut_window hs hw (disjoint_left.mp hd (related_self hx)) hy).resolve_left ?_)
    (fun _ hy => related_mono hy subset_union_left)
  rintro ⟨z,hz,hz'⟩
  exact disjoint_left.mp hd (related_mono hz subset_union_left) hz'

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

def apart (f : Ω) (v d s t : ℝ) :=
  ∀ x ∈ HClass f v s, ∀ y ∈ HClass f v t, d ≤ dist x y

def pair (u v d m r : ℝ) := {f : Ω | ∃ s t,
  activeMark f v d m s ∧ activeMark f v d m t ∧ apart f v d s t ∧
  closeMark f u r s ∧ closeMark f u r t ∧ HClass f u s ≠ HClass f u t}

variable {f g : Ω} {u v d m r x y z c b : ℝ} {e : ℂ ≃ₜ ℂ}

lemma unit_pair (v d m r : ℝ) : evSet v 1 d m r 0 = pair 1 v d m r := by
  ext f
  constructor
  · rintro ⟨s,t,hs,ht,ha,hsep,hne,_⟩
    obtain ⟨k,l,n,h⟩ := ha s (mem_insert _ _)
    obtain ⟨k',l',n',h'⟩ := ha t (mem_insert_of_mem _ rfl)
    exact ⟨s,t,⟨hs,k,l,n⟩,⟨ht,k',l',n'⟩,hsep,h,h',hne⟩
  rintro ⟨s,t,hs,ht,hsep,h,h',hne⟩
  refine ⟨s,t,hs.1,ht.1,?_,hsep,hne,.inl rfl⟩
  intro a ha
  rcases ha with rfl|ha
  · exact ⟨hs.2.1,hs.2.2.1,hs.2.2.2,h⟩
  rw [mem_singleton_iff] at ha
  subst a
  exact ⟨ht.2.1,ht.2.2.1,ht.2.2.2,h'⟩

lemma pair_near (hv : v ≤ u) (hv' : v ≤ 2) : pair u v d m r ⊆ nearPair u d m r := by
  rintro f ⟨s,t,hs,ht,_,hs',ht',hn⟩
  exact ⟨v,s,t,hv,hv',hs,ht,hs',ht',hn⟩

lemma Dilation.pair (h : Dilation f g c b e) (hu : 0 ≤ u)
    (hf : f ∈ pair u v d m r) (hd : x ≤ b*d) (hm : y ≤ c*m) (hr : b*r ≤ z) :
    g ∈ pair (c*u) (c*v) x y z := by
  obtain ⟨s,t,hs,ht,hsep,hs',ht',hn⟩ := hf
  refine ⟨c*s,c*t,h.heavy hs hd hm,h.heavy ht hd hm,?_,h.close hu hs.1.1 hs' hr,
    h.close hu ht.1.1 ht' hr,?_⟩
  · unfold apart
    rw [h.group hs.1.1,h.group ht.1.1]
    rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [h.geom]
    exact hd.trans (mul_le_mul_of_nonneg_left (hsep _ hw _ hz) h.factor.le)
  rw [h.group hs.1.1,h.group ht.1.1]
  exact fun h' => hn (Set.image_injective.mpr e.injective h')

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {a h B p d m r : ℝ} {P : Measure F} [IsProbabilityMeasure P]

def tick (a h : ℝ) (i : ℕ) := a+i*h

lemma tick_ge (hh : 0 < h) (a : ℝ) (i : ℕ) : a ≤ tick a h i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)

lemma tick_nn (ha : 0 ≤ a) (hh : 0 < h) (i : ℕ) : 0 ≤ tick a h i :=
  ha.trans (tick_ge hh a i)

lemma tick_succ (a h : ℝ) (i : ℕ) : tick a h (i+1) = tick a h i+h := by
  unfold tick
  push_cast
  ring

lemma tick_mono (a : ℝ) (hh : 0 < h) : Monotone (tick a h) :=
  fun _ _ he => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hh.le) _

lemma bounded_increments (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 4)
    (k n : ℕ) : ∑ i ∈ Finset.range n, (g (i+k) - g i) ≤ k*4 := by
  have he : (∑ i ∈ Finset.range k, g i) + (∑ i ∈ Finset.range n, g (i+k)) =
      (∑ i ∈ Finset.range n, g i) + (∑ i ∈ Finset.range k, g (n+i)) := by
    simpa only [Nat.add_comm k] using ((Finset.sum_range_add g k n).symm.trans
      ((congrArg (fun x => ∑ i ∈ Finset.range x, g i) (Nat.add_comm k n)).trans
      (Finset.sum_range_add g n k)))
  have h₀ := Finset.sum_nonneg (s := Finset.range k) (f := g) fun i _ => hg i
  have h₁ := Finset.sum_le_sum (s := Finset.range k) fun i _ => hg' (n+i)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₁
  rw [Finset.sum_sub_distrib]
  linarith

lemma grid_cost (hB : IsBrownianReal (fun t (x : F) => x t) P) (hs : supply (P.prod P) B p)
    (ha : 0 ≤ a) (hh : 0 < h) (hm : 0 < m) (hr : 0 < r) (hd : 20*r < d) (n : ℕ) :
    (∑ i ∈ Finset.range n, (P.prod P).real (nearPair (tick a h i) d m r)) * (p*m^2) ≤
      (B*r^2/h+1)*4 := by
  let k := ⌊B*r^2/h⌋₊+1
  have h₀ : 0 ≤ B*r^2/h := div_nonneg (mul_nonneg hs.1.le (sq_nonneg _)) hh.le
  have h₁ : (k:ℝ) ≤ B*r^2/h+1 := by
    simp only [k,Nat.cast_add,Nat.cast_one,add_le_add_iff_right]
    exact Nat.floor_le h₀
  have h₂ : B*r^2 < k*h := (div_lt_iff₀ hh).mp (by
    simp only [k,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _)
  let g (i) := meter (P.prod P) (tick a h i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 4))
  refine le_trans ?_ (bounded_increments g (fun i => meter_nn _ _)
    (fun i => meter_le _ (tick_nn ha hh i)) k n)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (near_cost hB hs (tick_nn ha hh i) hm hr hd).trans ?_
  refine sub_le_sub ?_ le_rfl
  exact meter_mono _ (add_nonneg (tick_nn ha hh i) (mul_nonneg hs.1.le (sq_nonneg _))) (by
    unfold tick
    push_cast
    linarith)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {a b h v d m r u w s t : ℝ} {f : Ω}

lemma class_eq_later (hu : 0 ≤ u) (huw : u ≤ w)
    (hs : X f s ∈ KSet (T f u)) (ht : X f t ∈ KSet (T f u))
    (he : HClass f u s = HClass f u t) : HClass f w s = HClass f w t := by
  have h := SpliceAux.K_mono (sub_trace (f := f) huw)
  have hmem : X f t ∈ HClass f u s := he.symm ▸ related_self ht.1
  exact k_rule (hu.trans huw) (h hs) (h ht) (related_mono hmem (sub_trace huw))

lemma must_visit (hv : 0 ≤ v) (hvu : v ≤ u) (hw : u ≤ w) (hw' : w ≤ b)
    (hs : X f s ∈ KSet (T f v)) (ht : X f t ∈ KSet (T f v))
    (hne : HClass f u s ≠ HClass f u t) (he : HClass f w s = HClass f w t) :
    (HClass f u s ∩ (X f '' Icc u b)).Nonempty := by
  by_contra hn
  have hku := SpliceAux.K_mono (sub_trace (f := f) hvu)
  have hh : X f t ∈ HClass f w s := by
    rw [he]
    exact related_self (sub_trace (hvu.trans hw) ht.1)
  have hx : X f s ∉ X f '' Icc u b :=
    fun h => hn ⟨_,related_self (sub_trace hvu hs.1),h⟩
  have hi : T f b = T f u ∪ (X f '' Icc u b) := by
    unfold T
    rw [← image_union,Icc_union_Icc_eq_Icc (hv.trans hvu) (hw.trans hw')]
  have hb := related_mono hh (sub_trace hw')
  rw [hi] at hb
  have hm := cut_window (compact_trace f u).isClosed (isCompact_Icc.image (continuous_X f)) hx hb
  exact hne (k_rule (hv.trans hvu) (hku hs) (hku ht) (hm.resolve_left hn))

def episode (a b v d m : ℝ) := {f : Ω | ∃ s t,
  (∀ u ∈ Icc a b, activeMark f (u*v) d m s ∧ activeMark f (u*v) d m t ∧ apart f (u*v) d s t) ∧
  HClass f a s ≠ HClass f a t ∧ HClass f b s = HClass f b t}

def gridCount (a b h : ℝ) := ⌊(b-a)/h⌋₊+1

lemma tick_bound (ha : a ≤ b) (hh : 0 < h) {i : ℕ} (hi : i ∈ Finset.range (gridCount a b h)) :
    tick a h i ∈ Icc a b := by
  have hi' : i ≤ ⌊(b-a)/h⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hle := (le_div_iff₀ hh).mp ((Nat.cast_le (α := ℝ)).mpr hi' |>.trans
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hh.le)))
  exact ⟨tick_ge hh _ _,by unfold tick; linarith⟩

lemma changes (Q : ℝ → Prop) (ha : Q a) (hb : ¬ Q b) (hab : a ≤ b) (hh : 0 < h) :
    ∃ i ∈ Finset.range (gridCount a b h), Q (tick a h i) ∧
      ¬Q (min (tick a h i+h) b) := by
  by_contra! hn
  have hstep (i : ℕ) (hi : i ≤ gridCount a b h) : Q (min (tick a h i) b) := by
    induction i with
    | zero => simpa [tick,min_eq_left hab] using ha
    | succ i ih =>
      have hle := Nat.le_of_lt hi
      have he := tick_bound hab hh (Finset.mem_range.mpr hi)
      have hp := ih hle
      rw [min_eq_left he.2] at hp
      rw [tick_succ]
      exact hn i (Finset.mem_range.mpr hi) hp
  have he : b ≤ tick a h (gridCount a b h) := by
    have hgt : (b-a)/h < (gridCount a b h:ℝ) := by
      simp only [gridCount,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    unfold tick
    linarith [(div_lt_iff₀ hh).mp hgt]
  exact hb (by simpa only [min_eq_right he] using hstep _ le_rfl)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

def bandRadius (r : ℝ) (k : ℕ) := 2^k*r

def loose (u h d m r : ℝ) := nearPair u d m (2*r) ∩ fast u h r

def lost (a b h d m r : ℝ) := ⋃ i ∈ Finset.range (gridCount a b h), loose (tick a h i) h d m r
def kept (a b h v d m r : ℝ) :=
  ⋃ i ∈ Finset.range (gridCount a b h), pair (tick a h i) (tick a h i*v) d m r

variable {a b h v d m r u w s t : ℝ} {f : Ω}

lemma first_quiet (f : Ω) (u : ℝ) (hh : 0 < h) (hr : 0 < r) :
    f ∉ fast u h r ∨ ∃ k : ℕ, f ∈ fast u h (bandRadius r k) ∧ f ∉ fast u h (2 * bandRadius r k) := by
  classical
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right hh.le : u ≤ u+h))
    ((continuous_X f).dist (continuous_const (y := X f u))).continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (dist (X f t) (X f u)/r) (by norm_num : (1:ℝ) < 2)
  have hq : ∃ k : ℕ, f ∉ fast u h (bandRadius r k) := by
    refine ⟨n,?_⟩
    rintro ⟨s,hs,hs'⟩
    exact (ht hs).not_gt (((div_lt_iff₀ hr).mp hn).trans hs')
  have he := Nat.find_spec hq
  cases hw : Nat.find hq with
  | zero => left; rw [hw] at he; simpa [bandRadius] using he
  | succ k =>
    refine .inr ⟨k,not_not.mp (Nat.find_min hq (by omega : k < Nat.find hq)),?_⟩
    rw [hw,bandRadius,pow_succ',mul_assoc] at he
    exact he

lemma stationed (ha : 0 ≤ a) (hab : a ≤ b) (hv : 0 < v) (hv' : v ≤ 1)
    (hh : 0 < h) (he : f ∈ episode a b v d m) :
    ∃ i ∈ Finset.range (gridCount a b h),
      ∀ R : ℝ, f ∉ fast (tick a h i) h R → f ∈ pair (tick a h i) (tick a h i*v) d m R := by
  obtain ⟨s,t,hmark,hne,heq⟩ := he
  obtain ⟨i,hi,hn,hm⟩ := changes (fun x => HClass f x s ≠ HClass f x t)
    hne (not_not.mpr heq) hab hh
  let u := tick a h i
  have hu : u ∈ Icc a b := tick_bound hab hh hi
  have huw : u ≤ min (u+h) b := le_min (le_add_of_nonneg_right hh.le) hu.2
  have hw : min (u+h) b ≤ u+h := min_le_left _ _
  have hu₀ := ha.trans hu.1
  have hj := mul_nonneg hu₀ hv.le
  have hj' := mul_le_of_le_one_right hu₀ hv'
  obtain ⟨hs,ht,hsep⟩ := hmark u hu
  have hm' : HClass f (min (u+h) b) s = HClass f (min (u+h) b) t := not_not.mp hm
  obtain ⟨p,hp,x,hx,rfl⟩ := must_visit hj hj' huw hw hs.2.1 ht.2.1 hn hm'
  obtain ⟨q,hq,y,hy,rfl⟩ := must_visit hj hj' huw hw ht.2.1 hs.2.1 (Ne.symm hn) hm'.symm
  refine ⟨i,hi,fun R hf => ⟨s,t,hs,ht,hsep,⟨_,hp,mem_closedBall.mpr ?_⟩,
    ⟨_,hq,mem_closedBall.mpr ?_⟩,hn⟩⟩
  · exact le_of_not_gt fun h => hf ⟨x,hx,h⟩
  exact le_of_not_gt fun h => hf ⟨y,hy,h⟩

lemma partition (ha : 0 ≤ a) (hab : a ≤ b) (hv : 0 < v) (hv' : v ≤ 1)
    (hb : b*v ≤ 2) (hh : 0 < h) (hr : 0 < r) (d m : ℝ) :
    episode a b v d m ⊆ kept a b h v d m r ∪ ⋃ k : ℕ, lost a b h d m (bandRadius r k) := by
  intro f he
  obtain ⟨i,hi,hstat⟩ := stationed ha hab hv hv' hh he
  rcases first_quiet f (tick a h i) hh hr with hf|⟨k,hf,hn⟩
  · exact .inl (mem_biUnion hi (hstat _ hf))
  have hu := tick_bound hab hh hi
  have hv₁ := mul_le_of_le_one_right (ha.trans hu.1) hv'
  have hv₂ := (mul_le_mul_of_nonneg_right hu.2 hv.le).trans hb
  exact .inr (mem_iUnion.mpr ⟨k,mem_biUnion hi ⟨pair_near hv₁ hv₂ (hstat _ hn),hf⟩⟩)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {a b h d m r B p : ℝ}

def gridRate (b d m B p : ℝ) :=
  (B+1)*4/(p*m^2) + (b+1)*(20/d)^2

lemma gridRate_pos (hb : 0 ≤ b) (hd : 0 < d) (hm : 0 < m) (hB : 0 < B) (hp : 0 < p) :
    0 < gridRate b d m B p := by unfold gridRate; positivity

lemma gridCount_le (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hh' : h ≤ 1) :
    (gridCount a b h:ℝ) ≤ (b+1)/h := by
  simp only [gridCount,Nat.cast_add,Nat.cast_one]
  refine (add_le_add_left (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le)) 1).trans ?_
  rw [div_add_one hh.ne',div_le_div_iff_of_pos_right hh]
  linarith

lemma cost_all (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hh' : h ≤ 1)
    (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) (hle : h ≤ r^2) :
    (∑ i ∈ Finset.range (gridCount a b h),
      (P.prod P).real (nearPair (tick a h i) d m r)) ≤ gridRate b d m B p * r^2 / h := by
  have hb := ha.trans hab
  have h₁ := hs.1
  have h₂ := hs.2.1
  by_cases hsmall : 20*r < d
  · have ht := grid_cost hB hs ha hh hm hr hsmall (gridCount a b h)
    have hp := mul_pos h₂ (sq_pos_of_pos hm)
    refine ((le_div_iff₀ hp).mpr ht).trans ?_
    refine le_trans (b := (B+1)*4/(p*m^2) * r^2 / h) ?_ ?_
    · field_simp
      linarith
    apply div_le_div_of_nonneg_right _ hh.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg r)
  have hc : 1 ≤ (20/d)^2 * r^2 := by
    rw [← mul_pow]
    have h' : 1 ≤ 20/d*r := by rw [div_mul_eq_mul_div,le_div_iff₀ hd]; linarith
    nlinarith
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (gridCount a b h)) =>
    (measureReal_le_one (μ := P.prod P) (s := nearPair (tick a h i) d m r)))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  refine (gridCount_le ha hab hh hh').trans (div_le_div_of_nonneg_right ?_ hh.le)
  unfold gridRate
  rw [add_mul,mul_assoc (b+1)]
  exact (le_mul_of_one_le_right (by positivity) hc).trans (le_add_of_nonneg_left (by positivity))

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {a b h v d m r u : ℝ}

lemma shrink_pair (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : 1 ≤ u) (hb : u ≤ b) (v : ℝ) (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) :
    (P.prod P).real (pair u (u*v) d m r) ≤ (P.prod P).real (pair 1 v (d/b) (m/b) r) := by
  have hu₀ := zero_lt_one.trans_le hu
  have hu₁ := inv_pos.mpr hu₀
  have hu₂ : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have h₁ := (inv_le_inv₀ (hu₀.trans_le hb) hu₀).mpr hb
  have h₂ := (Real.le_sqrt hu₁.le hu₁.le).mpr (by nlinarith)
  have h₃ := Real.sqrt_le_one.mpr hu₂
  obtain ⟨φ,e,hφ,he⟩ := rescaling hB hu₁
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))
  refine measureReal_mono ?_
  intro f hf
  have hp := (he f).pair hu₀.le hf
    (show d/b ≤ Real.sqrt u⁻¹*d by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (h₁.trans h₂) hd.le)
    (show m/b ≤ u⁻¹*m by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h₁ hm.le)
    (mul_le_of_le_one_left hr.le h₃)
  rw [← mul_assoc,inv_mul_cancel₀ hu₀.ne',one_mul] at hp
  exact hp

lemma kept_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 1 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hh' : h ≤ 1)
    (v : ℝ) (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) :
    (P.prod P).real (kept a b h v d m r) ≤
      ((b+1)/h)*(P.prod P).real (pair 1 v (d/b) (m/b) r) := by
  unfold kept
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i (hi : i ∈ Finset.range (gridCount a b h)) =>
    shrink_pair hB (ha.trans (tick_ge hh a i)) (tick_bound hab hh hi).2 v hd hm hr)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (gridCount_le (zero_le_one.trans ha) hab hh hh') measureReal_nonneg


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {a b h d m r B p : ℝ}

lemma lost_one (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hh' : h ≤ 1)
    (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) (hle : h ≤ r^2) :
    (P.prod P).real (lost a b h d m r) ≤ 4*gridRate b d m B p * moment P * h / r^2 := by
  have hr' : 0 < 2*r := by positivity
  have hc := cost_all hB hs ha hab hh hh' hd hm hr' (by nlinarith)
  have hf := far_bound hB.toIsPreBrownianReal hh hr
  unfold lost
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (gridCount a b h)) =>
    fast_bound hB.toIsPreBrownianReal (ha.trans (tick_ge hh a i)) d m (2*r) h r)).trans ?_
  rw [← Finset.sum_mul]
  have hn := gridRate_pos (ha.trans hab) hd hm hs.1 hs.2.1
  refine (mul_le_mul hc hf measureReal_nonneg (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma quarter_union {μ : Measure Ω} [IsProbabilityMeasure μ] {z : ℝ}
    (S : ℕ → Set Ω) (hz : 0 ≤ z) (hh : ∀ k : ℕ, μ.real (S k) ≤ z*(1/4)^k) :
    μ.real (⋃ k, S k) ≤ 2*z := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_left z
  have h : μ (⋃ k, S k) ≤ ENNReal.ofReal (z*(1-1/4)⁻¹) := by
    rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    refine (measure_iUnion_le S).trans (tsum_le_tsum fun k => ?_)
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (S k))).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hh k))
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (by norm_num; positivity)]
  linarith

lemma lost_all (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hh' : h ≤ 1)
    (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) (hle : h ≤ r^2) :
    (P.prod P).real (⋃ k, lost a b h d m (bandRadius r k)) ≤
      8*gridRate b d m B p * moment P * h / r^2 := by
  have hn := gridRate_pos (ha.trans hab) hd hm hs.1 hs.2.1
  have hm' := moment_nn P
  refine le_trans (b := 2*(4*gridRate b d m B p * moment P * h / r^2)) ?_ (by ring_nf; exact le_rfl)
  refine quarter_union _ (by positivity) fun k => ?_
  have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have h₂ : r ≤ bandRadius r k := le_mul_of_one_le_left hr.le h₁
  refine (lost_one hB hs ha hab hh hh' hd hm (hr.trans_le h₂)
    (hle.trans (pow_le_pow_left₀ hr.le h₂ 2))).trans ?_
  unfold bandRadius
  rw [mul_pow,← pow_mul, Nat.mul_comm,pow_mul,div_pow,one_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact le_of_eq (by field_simp)


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {a v d m r B p : ℝ}

lemma lift_near (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hv : v ≤ 1) (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) :
    (P.prod P).real (pair 1 v d m r) ≤ (P.prod P).real (nearPair a d m (2*r)) := by
  have ha₀ := zero_lt_one.trans_le ha
  obtain ⟨φ,e,hφ,he⟩ := rescaling hB ha₀
  have h₁ : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
  have h₂ : Real.sqrt a ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))
  refine measureReal_mono ?_
  intro f hf
  have hp := (he f).pair zero_le_one hf (le_mul_of_one_le_left hd.le h₁)
    (le_mul_of_one_le_left hm.le ha) (mul_le_mul_of_nonneg_right h₂ hr.le)
  rw [mul_one] at hp
  have hle := mul_le_of_le_one_right ha₀.le hv
  exact pair_near hle (hle.trans ha') hp

def upperConst (B p m : ℝ) := (B*4+1)*4 / (p*m^2)

lemma uniform_upper (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (hv : v ≤ 1) (hd : 0 < d) (hm : 0 < m)
    (hr : 0 < r) (hr' : r < d/40) :
    (P.prod P).real (pair 1 v d m r) / r^2 ≤ upperConst B p m := by
  let n := ⌊1/r^2⌋₊+1
  have hp := sq_pos_of_pos hr
  have hh : 1/r^2 ≤ (n:ℝ) := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have he (i : ℕ) (hi : i ∈ Finset.range n) : tick 1 (r^2) i ≤ 2 := by
    have h : i ≤ ⌊1/r^2⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hl := (Nat.cast_le (α := ℝ)).mpr h
    have hl' := (le_div_iff₀ hp).mp (hl.trans (Nat.floor_le (by positivity)))
    unfold tick
    linarith
  have hc := grid_cost hB hs (a := 1) zero_le_one hp hm (show 0 < 2*r by positivity)
    (show 20*(2*r) < d by linarith) n
  rw [show B*(2*r)^2/r^2 = B*4 by field_simp;ring] at hc
  refine le_trans ?_ ((le_div_iff₀ (mul_pos hs.2.1 (sq_pos_of_pos hm))).mpr hc)
  let A := (P.prod P).real (pair 1 v d m r)
  calc
    _ = (1/r^2)*A := by unfold A; ring
    _ ≤ n*A := mul_le_mul_of_nonneg_right hh measureReal_nonneg
    _ = ∑ _i ∈ Finset.range n, A := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => lift_near hB.toIsPreBrownianReal
      (tick_ge hp 1 i) (he i hi) hv hd hm hr

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {a b v d m r B p : ℝ}

def positiveRatio (g : ℝ → ℝ) := ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧
  ∀ r : ℝ, 0 < r → r < δ → c ≤ g r ∧ g r ≤ C

lemma fine_mesh {z M : ℝ} (hz : 0 < z) (hM : 0 ≤ M) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ M*x ≤ z/2 := by
  let x := min 1 (z/(2*(M+1)))
  have hx : 0 < x := by unfold x; positivity
  have he : x ≤ z/(2*(M+1)) := min_le_right _ _
  refine ⟨x,hx,min_le_left _ _,?_⟩
  linarith [(le_div_iff₀ (show 0 < 2*(M+1) by positivity)).mp he]

lemma from_episode (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (ha : 1 ≤ a) (hab : a ≤ b)
    (hv : 0 < v) (hv' : v ≤ 1) (hb : b*v ≤ 2) (hd : 0 < d) (hm : 0 < m)
    (he : 0 < (P.prod P).real (episode a b v d m)) :
    ∃ d₁ m₁ : ℝ, 0 < d₁ ∧ 0 < m₁ ∧ positiveRatio (pFun (P.prod P) v 1 d₁ m₁ 0) := by
  let z := (P.prod P).real (episode a b v d m)
  have h₀ := zero_le_one.trans ha
  have hb' := (zero_lt_one.trans_le ha).trans_le hab
  have hd' := div_pos hd hb'
  have hm' := div_pos hm hb'
  have h₁ := gridRate_pos hb'.le hd hm hs.1 hs.2.1
  have h₂ := moment_nn P
  let M := 8*gridRate b d m B p*moment P
  obtain ⟨x,hx,hx',hx''⟩ := fine_mesh he (show 0 ≤ M by unfold M; positivity)
  refine ⟨d/b,m/b,hd',hm',x*z/(2*(b+1)),upperConst B p (m/b),min 1 (d/b/40),
    by unfold z; positivity,by positivity,?_⟩
  intro r hr hδ
  simp only [pFun,unit_pair]
  refine ⟨?_,uniform_upper hB hs hv' hd' hm' hr (lt_min_iff.mp hδ).2⟩
  let h := x*r^2
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ r^2 := mul_le_of_le_one_left (sq_nonneg _) hx'
  have hh' : h ≤ 1 := hle.trans (by nlinarith [(lt_min_iff.mp hδ).1])
  let y := (P.prod P).real (pair 1 v (d/b) (m/b) r)
  have hcost : z ≤ (b+1)/h*y + M*h/r^2 := by
    refine (measureReal_mono (partition h₀ hab hv hv' hb hh hr d m)).trans ?_
    exact (measureReal_union_le _ _).trans (add_le_add
      (kept_bound hB.toIsPreBrownianReal ha hab hh hh' v hd hm hr)
      (lost_all hB hs h₀ hab hh hh' hd hm hr hle))
  rw [show M*h/r^2 = M*x by unfold h;field_simp] at hcost
  change M*x ≤ z/2 at hx''
  have hz : z/2 ≤ (b+1)/h*y := by linarith
  change x*z/(2*(b+1)) ≤ y/r^2
  unfold h at hz
  field_simp at hz ⊢
  linarith


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end
