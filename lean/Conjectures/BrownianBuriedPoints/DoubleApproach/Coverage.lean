import Conjectures.BrownianBuriedPoints.DoubleApproach.Construction
import Conjectures.BrownianBuriedPoints.DoubleApproach.Midpoint

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0

Two staggered families of blocks. Choose the first path, then ask the
second to cover the remaining levels. The construction takes place in
an arbitrary conull set of pairs, so none of the routing events needs
to be measurable.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} {δ p : ℝ}

def stride (d i : ℕ) := d*4^i

lemma stride_next (d i : ℕ) : stride d (i+1) = 4*stride d i := by
  unfold stride
  ring

lemma stride_bound {d : ℕ} (hd : 0 < d) (i : ℕ) : 2^i ≤ stride d i :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ 4) i).trans (Nat.le_mul_of_pos_left _ hd)

lemma stride_tends {d : ℕ} (hd : 0 < d) : Tendsto (stride d) atTop atTop :=
  tendsto_atTop_mono (stride_bound hd) (tendsto_pow_atTop_atTop_of_one_lt (by decide))

lemma cover_side (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {L : Pattern (P.prod P)} (hδ : 0 < δ) (hp : 0 < p) (hp' : p ≤ 1) (ht : L.chance δ p)
    {d : ℕ} (hd : 0 < d) {N : Set ℕ} {H : ℕ → ℕ}
    (hF : ∀ᶠ i in atTop, feasible (stride d i) N (H i))
    {A : Ω → Prop} (hA : ∀ᵐ f ∂P.prod P, A f) :
    ∃ f, A f ∧ ∀ᶠ i in atTop, covers (stride d i) N (H i) (L.missed f) := by
  have hb := hB.toIsPreBrownianReal
  have hm := (stride_tends hd).eventually (eventually_ge_atTop 2)
  have htime : ∀ᶠ i in atTop,
      0 ≤ stamp (stride d (i+1)) ∧ stamp (stride d (i+1)) ≤ stamp (stride d i) := by
    filter_upwards [hm] with i hi
    rw [stride_next]
    exact ⟨(stamp_pos _).le,by linarith [stamp_gap hi,stamp_pos (stride d i)]⟩
  have hE : ∀ᶠ i in atTop, 1 - (289/p+1)*sizeAt i ≤
      (P.prod P).real (L.ready δ p (stride d i) N (H i)) := by
    filter_upwards [hm,hF] with i hi hf
    apply le_trans _ (ready_bound hB hp hp' ht hi hf)
    have hl := size_strict.antitone ((Nat.lt_two_pow_self (n := i)).le.trans (stride_bound hd i))
    have hr : 289/(p*(stride d i : ℝ)) ≤ 289/p * sizeAt i := by
      calc
        _ ≤ 289/(p*2^i) := by gcongr; exact_mod_cast stride_bound hd i
        _ = _ := by unfold sizeAt; rw [one_div,inv_pow]; field_simp
    linarith only [hl,hr]
  obtain ⟨f,⟨ha,hs⟩,hf⟩ := select_increments hb (t := fun i => stamp (stride d i))
    (E := fun i => L.ready δ p (stride d i) N (H i)) (C := 289/p + 1)
    (by positivity) htime hE (hA.and (small_start hb hδ))
  refine ⟨f,ha,?_⟩
  have hlim := (stride_tends hd).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hm,hF,hf,hlim.eventually hs] with i hi hfi hfit hsmall
  obtain ⟨g,hg,he⟩ := hfit
  simp only [Function.comp_apply, stride_next] at he hsmall
  exact fits_covers hp hi hfi.1 hsmall hg he

lemma paired (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {L : Pattern (P.prod P)} (hδ : 0 < δ) (hp : 0 < p) (hp' : p ≤ 1) (ht : L.chance δ p)
    {A : Ω → Ω → Prop} (hA : ∀ᵐ f ∂P.prod P, ∀ᵐ g ∂P.prod P, A f g) :
    ∃ f g, A f g ∧ ∀ᶠ j in atTop, j ∉ L.missed f ∩ L.missed g := by
  have hm : ∀ᶠ i : ℕ in atTop, 2 ≤ 4^i :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))).eventually
      (eventually_ge_atTop 2)
  have hF : ∀ᶠ i in atTop, feasible (stride 1 i) univ ((4^i)^2) := by
    simpa only [stride,one_mul] using hm.mono (fun _ hi => first_feasible hi)
  obtain ⟨f,ha,hf⟩ := cover_side hB hδ hp hp' ht (by decide : 0 < 1) hF hA
  simp only [stride, one_mul] at hf
  have hG : ∀ᶠ i in atTop, feasible (stride 2 i) (L.missed f) 1 := by
    filter_upwards [hm,hf,(tendsto_add_atTop_nat 1).eventually hf] with i hi hi' hn
    rw [pow_succ'] at hn
    exact second_feasible hi hi' hn
  obtain ⟨g,ha',hg⟩ := cover_side hB hδ hp hp' ht (H := fun _ => 1) (by decide : 0 < 2) hG ha
  exact ⟨f,g,ha',all_filled hf hg⟩

lemma accumulate {L : Pattern μ} {f g : Ω}
    (h : ∀ᶠ j in atTop, j ∉ L.missed f ∩ L.missed g) :
    ∃ U ⊆ KSet (T f 1 ∪ T g 1), IsPreconnected U ∧ 0 ∈ closure U ∧ ∃ z ∈ U, z ≠ 0 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have hc (n : ℕ) : ∃ C ⊆ KSet (T f 1 ∪ T g 1),
      L.route (sizeAt (k+n)) (2*sizeAt (k+n)) C := by
    have hn : ¬ (k+n ∈ L.missed f ∧ k+n ∈ L.missed g) := hk _ (Nat.le_add_right k n)
    rcases not_and_or.mp hn with hm | hm
    · obtain ⟨C,hs,hr⟩ := not_not.mp (show ¬ ¬ ∃ C ⊆ KSet (T f 1),
        L.route (sizeAt (k+n)) (2*sizeAt (k+n)) C from hm)
      exact ⟨C,hs.trans (SpliceAux.K_mono subset_union_left),hr⟩
    · obtain ⟨C,hs,hr⟩ := not_not.mp (show ¬ ¬ ∃ C ⊆ KSet (T g 1),
        L.route (sizeAt (k+n)) (2*sizeAt (k+n)) C from hm)
      exact ⟨C,hs.trans (SpliceAux.K_mono subset_union_right),hr⟩
  choose C hs hr using hc
  have hz (n : ℕ) : ∃ z ∈ C n, 0 < ‖z‖ ∧ ‖z‖ < sizeAt (k+n) := by
    obtain ⟨D,hd,ha⟩ := (hr n).2.1
    obtain ⟨z,hz,h₁,h₂⟩ := (Patch.info ha (size_pos _)).2
    exact ⟨z,hd hz,lt_trans (half_pos (size_pos _)) h₁,h₂⟩
  let V := fun n => C n ∪ C (n+1)
  have hv (n : ℕ) : IsPreconnected (V n) := by
    obtain ⟨D,hd,ha⟩ := (hr n).2.1
    obtain ⟨E,he,hb⟩ := (hr (n+1)).2.2
    rw [← Nat.add_assoc, size_next, show 2 * (sizeAt (k+n) / 2) = sizeAt (k+n) by ring] at hb
    obtain ⟨z,h₁,h₂⟩ := L.touch _ _ _ ha hb
    exact join_contact (hr n).1 ⟨z,closure_mono hd h₁,he h₂⟩ (hr (n+1)).1
  have hu (n : ℕ) : C n ⊆ ⋃ i, V i :=
    subset_union_left.trans (subset_iUnion V n)
  refine ⟨⋃ i, V i, iUnion_subset (fun i => union_subset (hs i) (hs _)),
    IsPreconnected.iUnion_of_chain hv ?_,Metric.mem_closure_iff.mpr ?_,?_⟩
  · intro n
    obtain ⟨z,hz',_⟩ := hz (n+1)
    exact ⟨z,Or.inr hz',Or.inl hz'⟩
  · intro ε hε
    obtain ⟨n,hn⟩ := (ClockAux.dy_tends.eventually (gt_mem_nhds hε)).exists
    obtain ⟨z,hz',_,hz''⟩ := hz n
    refine ⟨z,hu n hz',?_⟩
    rw [dist_zero_left]
    exact hz''.trans_le ((size_strict.antitone (Nat.le_add_left _ _)).trans
      (le_of_lt (show sizeAt n < ε from hn)))
  obtain ⟨z,hz',hp,_⟩ := hz 0
  exact ⟨z,hu 0 hz',norm_pos_iff.mp hp⟩

def couple (u : Ω × Ω) := glue (revFull2 1 (rotMap2 Real.pi u.1),u.2)

lemma couple_preserving (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    MeasurePreserving couple ((P.prod P).prod (P.prod P)) (P.prod P) :=
  (measurePreserving_scaleMap2 hb (by norm_num : (2:ℝ≥0) ≠ 0)).comp
    ((paste_preserving hb 1).comp (((measurePreserving_revFull2 hb 1).comp
      (measurePreserving_rotMap2 hb Real.pi)).prod (MeasurePreserving.id _)))

lemma couple_image {f g : Ω} (hf : X f 0 = 0) (hg : X g 0 = 0) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = X (couple (f,g)) (1/2) ∧
      MapsTo e (T f 1 ∪ T g 1) (T (couple (f,g)) 1) := by
  let a := revFull2 1 (rotMap2 Real.pi f)
  let e := (Homeomorph.addLeft (X a 1)).trans
    (Homeomorph.mulLeft₀ ((Real.sqrt 2)⁻¹ : ℂ) (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (by positivity))))
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : X a (1-t) = -X f 1 + X f t := by
    unfold a
    rw [X_revFull2_of_le _ _ (sub_nonneg.mpr ht.2) (by rw [NNReal.coe_one]; linarith [ht.1]),
      NNReal.coe_one, sub_sub_cancel, X_rotMap2, X_rotMap2, Complex.exp_pi_mul_I]
    ring
  have eq' : X a 1 = -X f 1 := by
    simpa only [sub_zero,hf,add_zero] using eq 0 ⟨le_rfl,zero_le_one⟩
  have before (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (1-t)/2 ∈ Icc (0:ℝ) 1 ∧ X (couple (f,g)) ((1-t)/2) = e (X f t) := by
    have hm : (1-t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hm,?_⟩
    change X (scaleMap2 2 (paste 1 a g)) _ = ((Real.sqrt 2)⁻¹ : ℂ) * (X a 1 + X f t)
    rw [X_scaleMap2 _ _ hm.1, NNReal.coe_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      X_paste_before (t := 1) (by rw [NNReal.coe_one]; linarith [ht.1] : 1-t ≤ (↑(1:ℝ≥0):ℝ)),
      eq t ht,eq']
  refine ⟨e,by simpa only [sub_zero,hf] using (before 0 ⟨le_rfl,zero_le_one⟩).2.symm,?_⟩
  rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
  · exact ⟨_,before t ht⟩
  have hm : (1+t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨_,hm,?_⟩
  have ha := X_paste_after (t := 1) ht.1 a g hg
  rw [NNReal.coe_one] at ha
  change X (scaleMap2 2 (paste 1 a g)) _ = _
  rw [X_scaleMap2 _ _ hm.1,NNReal.coe_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),ha]
  rfl

theorem reach_root (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < (P.prod P) event) : 0 < (P.prod P) rooted := by
  have hb := hB.toIsPreBrownianReal
  obtain ⟨L,δ,p,hδ,hp,hp',ht⟩ := links_exist hB he
  by_contra! h
  have hz := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)
  have ht' := (couple_preserving hb).quasiMeasurePreserving.ae
    ((buried hb (by norm_num : (1/2:ℝ) ∈ Ico (0:ℝ) 1)).and hz)
  have ha : ∀ᵐ f ∂P.prod P, ∀ᵐ g ∂P.prod P, X f 0 = 0 ∧ X g 0 = 0 ∧
      X (couple (f,g)) (1/2) ∈ KSet (T (couple (f,g)) 1) ∧ couple (f,g) ∉ rooted := by
    filter_upwards [Measure.ae_ae_of_ae_prod ht',ae_X_zero hb] with f hf hf0
    filter_upwards [hf,ae_X_zero hb] with g hg hg0
    exact ⟨hf0,hg0,hg⟩
  obtain ⟨f,g,⟨hf,hg,hx,hn⟩,hcov⟩ := paired hB (L := L) hδ hp hp' ht ha
  obtain ⟨U,hs,hu,h0,z,hz',hz0⟩ := accumulate hcov
  obtain ⟨e,he0,hm⟩ := couple_image hf hg
  have hi := hu.subset_closure (subset_insert 0 U) (insert_subset h0 subset_closure)
  have hk : e '' insert 0 U ⊆ KSet (T (couple (f,g)) 1) := by
    refine image_subset_iff.mpr (insert_subset ?_ (fun _ hy => map_buried e hm (hs hy)))
    rwa [mem_preimage,he0]
  have hr : e '' insert 0 U ⊆ root (couple (f,g)) :=
    (hi.image _ e.continuous.continuousOn).subset_connectedComponentIn
      ⟨0,mem_insert _ _,he0⟩ hk
  exact hn ⟨e z,hr (mem_image_of_mem e (mem_insert_of_mem _ hz')),
    e 0,hr (mem_image_of_mem e (mem_insert _ _)),e.injective.ne hz0⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end
