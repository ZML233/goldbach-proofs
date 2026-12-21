import Conjectures.BrownianBuriedPoints.ExtraBoundary.Restriction
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Gaussian

-- SPDX-License-Identifier: Apache-2.0

section
/-! Open conditions on one retained arm of a Brownian path.
The terminal region encodes a uniform chance to continue to the marked exit. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw ReunionAux AvoidanceRotationalTube
open Real

def boundarySet (B : Channel) (c : ℂ) := (fun z => c*z) '' (circ ∪ B.K)
def reachMark (B : Channel) (c : ℂ) (d : ℝ) (z : ℂ) :=
  landingInOpen (boundarySet B c) (ball c (‖c‖*d)) z

def pad (μ : Measure Ω) (B : Channel) (c : ℂ) (M : ℕ) :=
  interior {z : ℂ | ∀ d ∈ Ioo (0:ℝ) (1/M), d/π ≤ M*μ.real (reachMark B c d (c*z))}

def strand (μ : Measure Ω) (B : Channel) (c : ℂ) (M : ℕ) (T : ℝ≥0) (z : ℂ) : Set Ω :=
  {f | (∀ t ∈ Icc (0:ℝ) T, (z + X f t)/c ∈ disk \ B.K) ∧ (z + X f T)/c ∈ pad μ B c M}

variable {P : Measure F} [IsProbabilityMeasure P] {V : Set ℂ}
  {B : Channel} {c : ℂ} {M : ℕ} {μ : Measure Ω}

lemma boundary_closed (B : Channel) (c : ℂ) : IsClosed (boundarySet B c) :=
  (((isCompact_sphere (0:ℂ) 1).union B.compact).image
    (continuous_const.mul continuous_id : Continuous (fun z => c*z))).isClosed

lemma boundary_single (B : Channel) (c : ℂ) :
    boundarySet B c = Channel.bank (fun _ : Unit => B) {()} c := by
  rw [boundarySet,Channel.bank]
  congr 2
  ext z
  simp [Channel.wall_mem]

lemma boundary_avoid (hc : c ≠ 0) {z : ℂ} (hz : z/c ∈ disk \ B.K) :
    z ∉ boundarySet B c := by
  rintro ⟨x,hx,rfl⟩
  rw [mul_div_cancel_left₀ _ hc] at hz
  exact hx.elim (fun h => (in_disk.mp hz.1).ne (on_circ.mp h)) hz.2

lemma reach_joint (B : Channel) (c : ℂ) (d : ℝ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ reachMark B c d p.1} :=
  measurableSet_landingInOpen (boundary_closed B c) isOpen_ball

lemma reach_meas (B : Channel) (c : ℂ) (d : ℝ) (z : ℂ) :
    MeasurableSet (reachMark B c d z) :=
  (reach_joint B c d).preimage (measurable_const.prodMk measurable_id)

lemma reach_terminal (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : c ≠ 0) (ho : IsOpen V) (hv : V ⊆ disk \ B.K) (d : ℝ) :
    Terminal V d (fun z => (P.prod P).real (reachMark B c d (c*z))) := by
  have hh := boundary_single B c
  refine ⟨?_,fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩,?_⟩
  · unfold reachMark
    rw [hh]
    refine isHarmonicOn_comp_holo (Channel.exit_harmonic (fun _ : Unit => B) {()} hB c d) ho
      (differentiableOn_id.const_mul c) ?_
    intro z hz
    rw [← hh]
    exact boundary_avoid hc (by rw [mul_div_cancel_left₀ _ hc]; exact hv hz)
  intro x hx hxd
  have ha : c*x ∈ ball c (‖c‖*d) := mem_ball.mpr ((Channel.scale_dist c x).trans_lt
    (mul_lt_mul_of_pos_left hxd (norm_pos_iff.mpr hc)))
  have hb : c*x ∈ boundarySet B c := mem_image_of_mem _ (Or.inl hx)
  rw [hh] at hb
  unfold reachMark
  rw [hh]
  exact (probReal_landingInOpen_tendsto_one hB (Channel.bank_compact _ _ c)
    (Channel.bank_conn _ _ c) (Channel.bank_large _ _ hc) isOpen_ball hb ha).comp
    (continuous_const.mul continuous_id).continuousAt.continuousWithinAt.tendsto

lemma uniform_pad (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ho : IsOpen V) (hv : IsPreconnected V) (ha : Cap V 1) {x : ℂ} (hx : x ∈ V) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ y in 𝓝 x, ∀ (B : Channel) (c : ℂ) (M : ℕ),
      c ≠ 0 → N ≤ M → V ⊆ disk \ B.K → y ∈ pad (P.prod P) B c M := by
  obtain ⟨N,hN,he⟩ := terminal_lower ho hv ha hx
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  intro B c M hc hm h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hy] with z hz
  intro d hd
  have hm' : (N:ℝ) ≤ M := by exact_mod_cast hm
  have hdn := hd.2.trans_le (one_div_le_one_div_of_le (by positivity) hm')
  exact (hz d ⟨hd.1,hdn⟩ _ (reach_terminal hB hc ho h d)).trans
    (mul_le_mul_of_nonneg_right hm' measureReal_nonneg)

lemma open_along {E : Type*} [TopologicalSpace E] {a : E → ℝ → ℂ}
    (ha : Continuous (Function.uncurry a)) {V : Set ℂ} (ho : IsOpen V) (T : ℝ) :
    IsOpen {z | ∀ t ∈ Icc 0 T, a z t ∈ V} := by
  let S : Set (E × Icc 0 T) := {p | a p.1 p.2 ∉ V}
  have hs : IsClosed S := ho.isClosed_compl.preimage
    (ha.comp (show Continuous (fun p : E × Icc 0 T => (p.1,(p.2:ℝ))) by fun_prop))
  rw [show {z | ∀ t ∈ Icc 0 T, a z t ∈ V} = (Prod.fst '' S)ᶜ by
    ext z; simp [S]]
  exact (isClosedMap_fst_of_compactSpace S hs).isOpen_compl

lemma strand_open (μ : Measure Ω) (B : Channel) (c : ℂ) (M : ℕ) (T : ℝ≥0) :
    IsOpen {p : ℂ × Ω | p.2 ∈ strand μ B c M T p.1} := by
  change IsOpen ({p : ℂ × Ω | ∀ t ∈ Icc (0:ℝ) T, (p.1+X p.2 t)/c ∈ disk \ B.K} ∩
    (fun p : ℂ × Ω => (p.1+X p.2 T)/c) ⁻¹' pad μ B c M)
  apply IsOpen.inter (open_along (a := fun (p : ℂ × Ω) t => (p.1 + X p.2 t)/c)
    (by unfold Function.uncurry X; fun_prop) (open_disk.sdiff B.compact.isClosed) T)
  exact isOpen_interior.preimage (show Continuous (fun p : ℂ × Ω => (p.1+X p.2 T)/c)
    by unfold X; fun_prop)

set_option maxHeartbeats 900000 in
lemma strand_meas (μ : Measure Ω) (B : Channel) (c : ℂ) (M : ℕ) (T : ℝ≥0) (z : ℂ) :
    MeasurableSet (strand μ B c M T z) :=
  ((strand_open μ B c M T).preimage
    ((continuous_const (y := z)).prodMk ((continuous_id : Continuous (id : Ω → Ω))))).measurableSet

lemma strand_stop (T : ℝ≥0) (z : ℂ) (f : Ω) :
    stopMap2 T f ∈ strand μ B c M T z ↔ f ∈ strand μ B c M T z := by
  simp only [strand,mem_ofPred_eq,X_stopMap2_of_le T f le_rfl]
  exact and_congr_left' (forall_congr' fun t => forall_congr' fun ht => by
    rw [X_stopMap2_of_le _ _ ht.2])

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! The continuation estimate holds simultaneously for any finite union
of avoidance tests. Only the retained initial part is prescribed. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw ReunionAux AvoidanceRotationalTube Real

variable {P : Measure F} [IsProbabilityMeasure P]
lemma continue_cost (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {E A : Set Ω} {H : Set (Ω × Ω)} {p : ℝ} (hp : 0 ≤ p) (T : ℝ≥0)
    (hA : MeasurableSet A) (hS : stopMap2 T ⁻¹' A = A) (hH : MeasurableSet H)
    (hs : ∀ f, (stopMap2 T f,shiftMap2 T f) ∈ H → f ∈ E)
    (hv : ∀ f ∈ A, p ≤ (P.prod P).real {g | (stopMap2 T f,g) ∈ H}) :
    p * (P.prod P).real A ≤ (P.prod P).real E := by
  have hh : ENNReal.ofReal p * (P.prod P) A ≤ (P.prod P) E := by
    refine le_trans ?_ (measure_mono (show A ∩ {f : Ω | (stopMap2 T f,shiftMap2 T f) ∈ H} ⊆ E
      from fun f hf => hs f hf.2))
    rw [strongMarkov_single hB T hA hS hH,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with f hf
    exact (ENNReal.ofReal_le_of_le_toReal (hv f hf))
  have hh' := ENNReal.toReal_mono (measure_ne_top _ _) hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at hh'

variable {α : Type} (C : α → Channel) (I : Finset α)
  {c : ℂ} {d : ℝ} {M : ℕ} {μ : Measure Ω}

def anyMark (c : ℂ) (d : ℝ) (z : ℂ) := ⋃ i ∈ I, reachMark (C i) c d z
def anyStrand (μ : Measure Ω) (c : ℂ) (M : ℕ) (T : ℝ≥0) (z : ℂ) :=
  ⋃ i ∈ I, strand μ (C i) c M T z

lemma mark_mem {z : ℂ} {f : Ω} :
    f ∈ anyMark C I c d z ↔ ∃ i ∈ I, f ∈ reachMark (C i) c d z := by simp [anyMark]

lemma continuation (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hc : c ≠ 0) (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (T : ℝ≥0) (z : ℂ) :
    (d/π/M)*(P.prod P).real (anyStrand C I (P.prod P) c M T z) ≤
      (P.prod P).real (anyMark C I c d z) := by
  let μ := P.prod P
  let L := fun i => strand μ (C i) c M T z
  let A := anyStrand C I μ c M T z
  let H := ⋃ i ∈ I, {p : Ω × Ω | p.1 ∈ L i ∧ p.2 ∈ reachMark (C i) c d (z + X p.1 T)}
  have hA : MeasurableSet A :=
    MeasurableSet.biUnion I.countable_toSet fun i _ => strand_meas μ (C i) c M T z
  have hS : stopMap2 T ⁻¹' A = A := by
    ext f
    simp only [A,anyStrand,mem_preimage,mem_iUnion,exists_prop,strand_stop]
  have hH : MeasurableSet H := by
    apply MeasurableSet.biUnion I.countable_toSet
    intro i _
    have hm : Measurable (fun p : Ω × Ω => (z + X p.1 T,p.2)) :=
      ((measurable_const.add ((measurable_X_eval T).comp measurable_fst)).prodMk measurable_snd)
    exact ((strand_meas μ (C i) c M T z).preimage measurable_fst).inter
      ((reach_joint (C i) c d).preimage hm)
  have hd' := hd.1
  refine continue_cost hB (by positivity) T hA hS hH ?_ ?_
  · intro f hf
    obtain ⟨i,hi,hfi,hg⟩ := mem_iUnion₂.mp hf
    have hL : f ∈ strand μ (C i) c M T z := (strand_stop T z f).mp hfi
    rw [X_stopMap2_of_le _ _ le_rfl] at hg
    refine (mark_mem C I).mpr ⟨i,hi,?_⟩
    exact (landingInOpen_local (boundary_closed (C i) c) isOpen_ball
      (t₀ := T) (f := f) (z := z) (fun s hs => boundary_avoid hc (hL.1 s hs))).mpr hg
  intro f hf
  obtain ⟨i,hi,hfi⟩ := mem_iUnion₂.mp hf
  have h : f ∈ L i := hfi
  have hpad := interior_subset h.2 d hd
  rw [mul_div_cancel₀ _ hc] at hpad
  refine le_trans ((div_le_iff₀' (show 0 < (M:ℝ) by positivity)).mpr hpad) (measureReal_mono ?_)
  intro g hg
  apply mem_iUnion₂.mpr
  exact ⟨i,hi,(strand_stop T z f).mpr h,by rwa [X_stopMap2_of_le _ _ le_rfl]⟩

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Transfer of any finite union of one-arm tests to a common starting point. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw ReunionAux Real

def eligible (c : ℂ) (s : ℝ) (B : Channel) :=
  (∀ z ∈ boundarySet B c, 8*s < ‖z‖) ∧ B.deep (16*s/‖c‖)

variable {α : Type} {C : α → Channel} {P : Measure F} [IsProbabilityMeasure P]
  {c : ℂ} {s d : ℝ} {M : ℕ}

lemma anyMark_harmonic (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (I : Finset α) (d : ℝ) :
    IsHarmonicOn (fun z => (P.prod P).real (anyMark C I c d z)) (ball 0 (8*s)) := by
  have hm : MeasurableSet {p : ℂ × Ω | p.2 ∈ anyMark C I c d p.1} := by
    rw [show {p : ℂ × Ω | p.2 ∈ anyMark C I c d p.1} =
        ⋃ i ∈ I, {p : ℂ × Ω | p.2 ∈ reachMark (C i) c d p.1} by ext; simp [anyMark]]
    exact MeasurableSet.biUnion I.countable_toSet fun i _ => reach_joint (C i) c d
  refine isHarmonicOn_of_exitProb hB isOpen_ball (anyMark C I c d)
    ((isOpen_ball.measurableSet.preimage measurable_fst).inter hm) ?_
  intro z _ r _ hb t f ht
  rw [mark_mem,mark_mem]
  refine exists_congr fun i => and_congr_right fun _ =>
    landingInOpen_local (boundary_closed (C i) c) isOpen_ball ?_
  intro u hu hw
  have hh := mem_ball.mp (hb (ht u hu))
  rw [dist_zero_right] at hh
  exact (he i).1 _ hw |>.not_ge hh.le

lemma anyMark_limit (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s)
    {z : ℂ} (hz : ‖z‖ ≤ 2*s) (I : Finset α) (d : ℝ) :
    (P.prod P).real (anyMark C I c d z) ≤ 4*(P.prod P).real (anyMark C I c d 0) :=
  harnack (anyMark_harmonic hB he I d) (fun _ _ => measureReal_nonneg)
    (by positivity : 0 < 4*s) (closedBall_subset_ball (by linarith)) (by rw [dist_zero_right]; linarith)

lemma strand_to_mark (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) {z : ℂ} (hz : ‖z‖ ≤ 2*s)
    (T : ℝ≥0) (I : Finset α) :
    (P.prod P).real (anyStrand C I (P.prod P) c M T z) ≤
      (4*M/(d/π))*(P.prod P).real (anyMark C I c d 0) := by
  have ht := (continuation C I hB.toIsPreBrownianReal hc hM hd T z).trans
    (anyMark_limit hB he hs hz I d)
  have hp : 0 < d := hd.1
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
  linarith

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Inequalities for a finite family of events, uniform over subfamilies.
These inequalities are preserved by forming rectangles with matching indices. -/
open Set Filter MeasureTheory
open scoped Classical ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section

variable {X Y Z α : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

lemma real_to_mass [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {A : Set Y} {B : Set Z} {M : ℝ} (h : ν.real A ≤ M*ρ.real B) :
    ν A ≤ ENNReal.ofReal M * ρ B := by
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul' measureReal_nonneg,measureReal_def,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  exact h'

lemma mass_to_real [IsFiniteMeasure ρ] {A : Set Y} {B : Set Z} {M : ℝ} (hm : 0 ≤ M)
    (h : ν A ≤ ENNReal.ofReal M * ρ B) : ν.real A ≤ M*ρ.real B := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm] at hh

lemma sections_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {S : Set (X × Y)} {T : Set (X × Z)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ M * ρ.real (Prod.mk x ⁻¹' T)) :
    (μ.prod ν).real S ≤ M * (μ.prod ρ).real T := by
  apply mass_to_real hm
  rw [Measure.prod_apply hs,Measure.prod_apply ht,← lintegral_const_mul _
    (measurable_measure_prodMk_left ht)]
  exact lintegral_mono fun x => real_to_mass (h x)

def selection (I : Finset α) (A : α → Set X) := ⋃ i ∈ I, A i
def overlap (I : Finset α) (A : α → Set X) := ⋂ i ∈ I, A i

omit [MeasurableSpace X] in
lemma mem_selection {I : Finset α} {A : α → Set X} {x : X} :
    x ∈ selection I A ↔ ∃ i ∈ I, x ∈ A i := by simp [selection]

omit [MeasurableSpace X] in
lemma mem_overlap {I : Finset α} {A : α → Set X} {x : X} :
    x ∈ overlap I A ↔ ∀ i ∈ I, x ∈ A i := by simp [overlap]

lemma meas_selection {A : α → Set X} (h : ∀ i, MeasurableSet (A i)) (I : Finset α) :
    MeasurableSet (selection I A) := MeasurableSet.biUnion I.countable_toSet fun i _ => h i

lemma meas_overlap {A : α → Set X} (h : ∀ i, MeasurableSet (A i)) (I : Finset α) :
    MeasurableSet (overlap I A) := MeasurableSet.biInter I.countable_toSet fun i _ => h i

def rectangles (A : α → Set X) (B : α → Set Y) (i : α) := A i ×ˢ B i

lemma meas_rectangles {A : α → Set X} {B : α → Set Y} (ha : ∀ i, MeasurableSet (A i))
    (hb : ∀ i, MeasurableSet (B i)) : ∀ i, MeasurableSet (rectangles A B i) :=
  fun i => (ha i).prod (hb i)

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma overlap_rectangles (A : α → Set X) (B : α → Set Y) (I : Finset α) :
    overlap I (rectangles A B) = overlap I A ×ˢ overlap I B := by
  ext p
  simp only [mem_overlap,rectangles,mem_prod]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma select_slice (A : α → Set X) (B : α → Set Y) (I : Finset α) (x : X) :
    Prod.mk x ⁻¹' selection I (rectangles A B) =
      selection (I.filter fun i => x ∈ A i) B := by
  ext y
  simp only [mem_preimage,mem_selection,rectangles,mem_prod,Finset.mem_filter,and_assoc]

def Covers (μ : Measure X) (A : α → Set X) (ν : Measure Y) (B : α → Set Y) (M : ℝ) :=
  ∀ I : Finset α, μ.real (selection I A) ≤ M * ν.real (selection I B)

lemma covers_rest [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {A : α → Set X} {B : α → Set Y} {D : α → Set Z}
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) (hd : ∀ i, MeasurableSet (D i))
    {M : ℝ} (hm : 0 ≤ M) (h : Covers ν B ρ D M) :
    Covers (μ.prod ν) (rectangles A B) (μ.prod ρ) (rectangles A D) M := by
  intro I
  refine sections_le (meas_selection (meas_rectangles ha hb) I)
    (meas_selection (meas_rectangles ha hd) I) hm ?_
  intro x
  rw [select_slice,select_slice]
  exact h _

lemma rect_swap (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : α → Set X} {B : α → Set Y}
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) (I : Finset α) :
    (μ.prod ν).real (selection I (rectangles A B)) =
      (ν.prod μ).real (selection I (rectangles B A)) := by
  rw [← (Measure.measurePreserving_swap (μ := μ) (ν := ν)).measureReal_preimage
    (meas_selection (meas_rectangles hb ha) I).nullMeasurableSet]
  congr 1
  ext p
  simp only [mem_selection,rectangles,mem_prod,mem_preimage,Prod.fst_swap,Prod.snd_swap]
  exact exists_congr fun i => and_congr_right fun _ => and_comm

lemma covers_pair {W : Type} [MeasurableSpace W] {σ : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] {A : α → Set X} {B : α → Set Y} {D : α → Set Z} {G : α → Set W}
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i))
    (hd : ∀ i, MeasurableSet (D i)) (hg : ∀ i, MeasurableSet (G i))
    {M N : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : Covers μ A ρ D M) (h' : Covers ν B σ G N) :
    Covers (μ.prod ν) (rectangles A B) (ρ.prod σ) (rectangles D G) (M*N) := by
  intro I
  rw [mul_comm M N,mul_assoc]
  refine le_trans (covers_rest ha hb hg hn h' I) (mul_le_mul_of_nonneg_left ?_ hn)
  rw [rect_swap μ σ ha hg,rect_swap ρ σ hd hg]
  exact covers_rest hg ha hd hm h I

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Inclusion-exclusion with an arbitrary reference value for the empty intersection. -/
open Set MeasureTheory
open scoped Classical
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ReunionAux
variable {α X : Type} [MeasurableSpace X] {μ : Measure X} {A : α → Set X}

def total (p : Finset α → ℝ) (I : Finset α) := p ∅ - alt p I

lemma total_congr {p q : Finset α → ℝ} (hp : ∀ J, J.Nonempty → p J = q J)
    (I : Finset α) : total p I = total q I := by
  have h : (∅ : Finset α) ∈ I.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  unfold total alt
  rw [← Finset.add_sum_erase _ _ h,← Finset.add_sum_erase I.powerset (fun J => parity J * q J) h]
  have he : (∑ J ∈ I.powerset.erase ∅, parity J * p J) =
      ∑ J ∈ I.powerset.erase ∅, parity J * q J :=
    Finset.sum_congr rfl fun J hJ => by rw [hp J (Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp hJ).1)]
  rw [he,show parity (∅ : Finset α) = 1 by simp [parity]]
  ring

lemma total_div (p : Finset α → ℝ) (I : Finset α) (c : ℝ) :
    total p I / c = total (fun J => p J / c) I := by
  simp only [total,alt,← mul_div_assoc,← Finset.sum_div,sub_div]

lemma measures_diff [IsProbabilityMeasure μ] (hm : ∀ i, MeasurableSet (A i))
    (K J : Finset α) :
    diffSet (fun I => μ.real (overlap I A)) K J = μ.real (overlap K A \ selection J A) := by
  induction J using Finset.induction_on generalizing K with
  | empty => simp [ReunionAux.diff_empty,selection]
  | @insert j J hj ih =>
    rw [diff_insert _ K hj,ih,ih]
    have he : overlap (insert j K) A \ selection J A = (overlap K A \ selection J A) ∩ A j := by
      ext
      simp [mem_overlap]
      tauto
    have he' : overlap K A \ selection (insert j J) A = (overlap K A \ selection J A) \ A j := by
      ext
      simp [selection]
      tauto
    rw [he,he',sub_eq_iff_eq_add']
    exact (measureReal_inter_add_sdiff (hm j)).symm

lemma total_selection [IsProbabilityMeasure μ] (hm : ∀ i, MeasurableSet (A i))
    {p : Finset α → ℝ} (hp : ∀ I, I.Nonempty → μ.real (overlap I A) = p I) (I : Finset α) :
    μ.real (selection I A) = total p I := by
  rw [← total_congr hp I]
  have h := measures_diff (μ := μ) hm ∅ I
  simp only [diffSet,Finset.empty_union] at h
  have he : overlap (∅ : Finset α) A = univ := by simp [overlap]
  rw [total,alt,h,he,eq_sub_iff_add_eq]
  simpa only [univ_inter] using
    (measureReal_inter_add_sdiff (μ := μ) (s := univ) (meas_selection hm I))

def Modeled (μ : Measure X) (A : α → Set X) (p : Finset α → ℝ) (k : ℕ) (M : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (ν : Measure Z), IsProbabilityMeasure ν ∧
    ∃ D : α → Set Z, (∀ i, MeasurableSet (D i)) ∧
      (∀ I, I.Nonempty → ν.real (overlap I D) = (p I)^k) ∧ Covers μ A ν D M

lemma Modeled.bound {p : Finset α → ℝ} {k : ℕ} {M : ℝ} (h : Modeled μ A p k M)
    (I : Finset α) : μ.real (selection I A) ≤ M * total (fun J => (p J)^k) I := by
  obtain ⟨Z,_,ν,_,D,hd,hp,hc⟩ := h
  rw [← total_selection hd hp]
  exact hc I

lemma modeled_zero (μ : Measure X) [IsProbabilityMeasure μ] (p : Finset α → ℝ) :
    Modeled μ (fun _ => univ) p 0 1 := by
  refine ⟨X,inferInstance,μ,inferInstance,fun _ => univ,fun _ => MeasurableSet.univ,?_,?_⟩
  · intro I _
    simp [overlap]
  intro I
  rw [one_mul]

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Simultaneous marked exits have exactly one first landing on the union. -/
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open LandingAux LandingHarmonicLaw ReunionAux ExcursionsBrownianBase

lemma first_same {A H : Set ℂ} (ha : IsClosed A) (hh : IsClosed H) (hs : A ⊆ H)
    {f : Ω} {z : ℂ} (ht : ∃ t : ℝ, 0 ≤ t ∧ LandingAux.Y z f t ∈ H)
    (he : landingPt H z f ∈ A) : (∃ t : ℝ, 0 ≤ t ∧ LandingAux.Y z f t ∈ A) ∧
      landingPt A z f = landingPt H z f := by
  obtain ⟨h₁,_,h₂⟩ := hitTime_spec hh ht
  have ht' : ∃ t : ℝ, 0 ≤ t ∧ LandingAux.Y z f t ∈ A := ⟨_,h₁,he⟩
  obtain ⟨h₃,h₄,h₅⟩ := hitTime_spec ha ht'
  have heq : hitTime A z f = hitTime H z f :=
    le_antisymm (le_of_not_gt fun h => h₅ _ ⟨h₁,h⟩ he)
      (le_of_not_gt fun h => h₂ _ ⟨h₃,h⟩ (hs h₄))
  exact ⟨ht',congrArg (LandingAux.Y z f) heq⟩

variable {α : Type} (C : α → Channel) {c : ℂ} {d : ℝ}

def capClear (d : ℝ) := ∀ i, ∀ x ∈ (C i).K, d ≤ dist x 1

lemma eventually_clear [Fintype α] : ∀ᶠ d : ℝ in 𝓝[>] 0, capClear C d := by
  unfold capClear
  apply eventually_all.mpr
  intro i
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp (C i).compact.isClosed.isOpen_compl 1 (C i).tip
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hd
  intro x hx
  exact le_of_not_gt fun h => hh (mem_ball.mpr (h.trans hd)) hx

lemma bank_union {J : Finset α} (hj : J.Nonempty) (c : ℂ) :
    Channel.bank C J c = selection J (fun i => boundarySet (C i) c) := by
  ext z
  rw [mem_selection]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases hx with h|h
    · obtain ⟨i,hi⟩ := hj
      exact ⟨i,hi,x,Or.inl h,rfl⟩
    obtain ⟨i,hi,hx⟩ := (Channel.wall_mem C).mp h
    exact ⟨i,hi,x,Or.inr hx,rfl⟩
  rintro ⟨i,hi,x,hx,rfl⟩
  exact ⟨x,hx.imp_right (fun h => (Channel.wall_mem C).mpr ⟨i,hi,h⟩),rfl⟩

lemma reach_overlap (hd : capClear C d)
    {J : Finset α} (hj : J.Nonempty) (z : ℂ) :
    overlap J (fun i => reachMark (C i) c d z) = Channel.exitAt C J c d z := by
  let H := Channel.bank C J c
  have hh := (Channel.bank_compact C J c).isClosed
  have hs : ∀ i ∈ J, boundarySet (C i) c ⊆ H := by
    intro i hi x hx
    rw [show H = _ from bank_union C hj c]
    exact mem_selection.mpr ⟨i,hi,hx⟩
  ext f
  rw [mem_overlap]
  constructor
  · intro hf
    obtain ⟨i,hi⟩ := hj
    obtain ⟨t,ht,hh'⟩ := (hf i hi).1
    have he : ∃ t : ℝ, 0 ≤ t ∧ LandingAux.Y z f t ∈ H := ⟨t,ht,hs i hi hh'⟩
    have hx : landingPt H z f ∈ H := (hitTime_spec hh he).2.1
    rw [show H = _ from bank_union C (show J.Nonempty from ⟨i,hi⟩) c] at hx
    obtain ⟨j,hj,hx'⟩ := mem_selection.mp hx
    rw [← bank_union C (show J.Nonempty from ⟨i,hi⟩)] at hx'
    have heq := (first_same (boundary_closed _ _) hh (hs j hj) he hx').2
    exact ⟨he,heq ▸ (hf j hj).2⟩
  intro hf i hi
  have hx : landingPt H z f ∈ H := (hitTime_spec hh hf.1).2.1
  have hg : landingPt H z f ∈ ball c (‖c‖*d) := hf.2
  have him : landingPt H z f ∈ boundarySet (C i) c := by
    obtain ⟨x,hx',hx⟩ := hx
    rw [← hx,mem_ball,Channel.scale_dist] at hg
    refine ⟨x,Or.inl (hx'.resolve_right ?_),hx⟩
    intro h
    obtain ⟨j,_,h⟩ := (Channel.wall_mem C).mp h
    exact (hd j x h).not_gt (lt_of_mul_lt_mul_left hg (norm_nonneg _))
  obtain ⟨ha,he⟩ := first_same (boundary_closed _ _) hh (hs i hi) hf.1 him
  exact ⟨ha,he.symm ▸ hg⟩

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! A visit includes a backward arm and a forward arm, retained for fixed lengths. -/
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux FiniteContactAux

def arm (μ : Measure Ω) (B : Channel) (c : ℂ) (M : ℕ) (a : ℝ≥0) (g : ℝ → ℂ) :=
  (∀ u ∈ Icc (0:ℝ) a, g u / c ∈ disk \ B.K) ∧ g a / c ∈ pad μ B c M

def visit (μ : Measure Ω) (B : Channel) (c : ℂ) (s : ℝ) (M : ℕ) (a b : ℝ≥0)
    (z : ℂ) (f : Ω) (t : ℝ) : Prop :=
  ‖z + X f t‖ < 2*s ∧
    arm μ B c M a (fun u => z + X f (t-u)) ∧ arm μ B c M b (fun u => z + X f (t+u))

def target (B : Channel) (c : ℂ) (d : ℝ) :=
  reachMark B c d 0 ×ˢ reachMark B c d 0

def unitCost (M : ℕ) (d : ℝ) := 4*M/(d/Real.pi)
def visitCost (g : ℝ≥0) (s : ℝ) (M : ℕ) := 2/(g:ℝ)*s^2*(4*M)^2

lemma arm_open {E : Type*} [TopologicalSpace E] {g : E → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) (μ : Measure Ω) (B : Channel)
    (c : ℂ) (M : ℕ) (a : ℝ≥0) : IsOpen {z | arm μ B c M a (g z)} := by
  have h := open_along (a := fun z u => g z u / c) (hg.div_const c)
    (open_disk.sdiff B.compact.isClosed) a
  have ht : Continuous (fun z => g z a / c) :=
    (hg.comp (continuous_id.prodMk continuous_const)).div_const _
  exact h.inter (isOpen_interior.preimage ht)

lemma arm_congr {μ : Measure Ω} {B : Channel} {c : ℂ} {M : ℕ} {a : ℝ≥0}
    {g h : ℝ → ℂ} (he : EqOn g h (Icc 0 (a:ℝ))) :
    arm μ B c M a g ↔ arm μ B c M a h := by
  unfold arm
  rw [he (right_mem_Icc.mpr a.coe_nonneg)]
  exact and_congr_left' (forall_congr' fun u => forall_congr' fun hu => by rw [he hu])

lemma visit_open (μ : Measure Ω) (B : Channel) (c : ℂ) (s : ℝ) (M : ℕ)
    (a b : ℝ≥0) (t : ℝ) :
    IsOpen {p : ℂ × Ω | visit μ B c s M a b p.1 p.2 t} := by
  have hm := isOpen_lt (show Continuous (fun p : ℂ × Ω => ‖p.1 + X p.2 t‖)
    by unfold X; fun_prop) (continuous_const (y := 2*s))
  have ha := arm_open (g := fun (p : ℂ × Ω) u => p.1 + X p.2 (t-u))
    (by unfold Function.uncurry X; fun_prop) μ B c M a
  have hb := arm_open (g := fun (p : ℂ × Ω) u => p.1 + X p.2 (t+u))
    (by unfold Function.uncurry X; fun_prop) μ B c M b
  exact hm.inter (ha.inter hb)

lemma target_meas (B : Channel) (c : ℂ) (d : ℝ) : MeasurableSet (target B c d) :=
  (reach_meas B c d 0).prod (reach_meas B c d 0)

lemma target_exact {α : Type} (C : α → Channel) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℂ) {d : ℝ} (hd : capClear C d) {I : Finset α} (hi : I.Nonempty) :
    (μ.prod μ).real (overlap I (fun i => target (C i) c d)) =
      (μ.real (Channel.exitAt C I c d 0))^2 := by
  rw [show (fun i => target (C i) c d) =
    rectangles (fun i => reachMark (C i) c d 0) (fun i => reachMark (C i) c d 0) from rfl,
    overlap_rectangles,reach_overlap C hd hi,measureReal_prod_prod,pow_two]

variable {P : Measure F} [IsProbabilityMeasure P]
  {α : Type} {C : α → Channel} {c : ℂ} {s d : ℝ} {M : ℕ}

lemma pair_cost (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) {z : ℂ} (hz : ‖z‖ ≤ 2*s)
    (a b : ℝ≥0) :
    let μ := P.prod P
    Covers (μ.prod μ) (rectangles (fun i => strand μ (C i) c M a z)
      (fun i => strand μ (C i) c M b z))
      (μ.prod μ) (fun i => target (C i) c d) (unitCost M d ^ 2) := by
  intro μ
  have ht : 0 < d := hd.1
  have hp : 0 ≤ unitCost M d := by unfold unitCost; positivity
  rw [pow_two]
  exact covers_pair (fun i => strand_meas μ (C i) c M a z)
    (fun i => strand_meas μ (C i) c M b z) (fun i => reach_meas (C i) c d 0)
    (fun i => reach_meas (C i) c d 0) hp hp
    (strand_to_mark hB he hs hc hM hd hz a) (strand_to_mark hB he hs hc hM hd hz b)

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Reverse the first part of the window. The spatial integral is unchanged
when recentered at the pivot. -/
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux FiniteContactAux AvoidanceRotationalTube

def pivotSample (a : ℝ≥0) (p : ℂ × Ω × Ω) : ℂ × Ω :=
  (p.1 - X (back a p.2.1) a,paste a (back a p.2.1) p.2.2)

def window (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (a b : ℝ≥0) (B : Channel) :=
  {p : ℂ × Ω | visit μ B c s M a b p.1 p.2 a}

variable {P : Measure F} [IsProbabilityMeasure P]

lemma pivot_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P) (a : ℝ≥0) :
    let μ := P.prod P
    MeasurePreserving (pivotSample a) (A.prod (μ.prod μ)) (A.prod μ) := by
  intro μ
  have hg : MeasurePreserving (fun f : Ω × Ω => paste a (back a f.1) f.2)
      (μ.prod μ) μ := (paste_preserving hb a).comp ((back_law hb a).prod (MeasurePreserving.id μ))
  have h : MeasurePreserving (fun f : (Ω × Ω) × ℂ =>
      (paste a (back a f.1.1) f.1.2,f.2 - X (back a f.1.1) a))
      ((μ.prod μ).prod A) (μ.prod A) := by
    refine hg.skew_product (g := fun p y => y - X (back a p.1) a) ?_ ?_
    · exact measurable_snd.sub ((measurable_X_eval a).comp
        ((back_law hb a).measurable.comp (measurable_fst.comp measurable_fst)))
    filter_upwards with x
    simp_rw [sub_eq_add_neg]
    exact (measurePreserving_add_right A _).map_eq
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

lemma window_meas (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (a b : ℝ≥0) (B : Channel) :
    MeasurableSet (window μ c s M a b B) := (visit_open μ B c s M a b a).measurableSet

lemma window_at (μ : Measure Ω) (B : Channel) (c : ℂ) (s : ℝ) (M : ℕ)
    (a b : ℝ≥0) (z : ℂ) {f g : Ω} (hf : X f 0 = 0) (hg : X g 0 = 0)
    (h : pivotSample a (z,f,g) ∈ window μ c s M a b B) :
    z ∈ ball 0 (2*s) ∧ f ∈ strand μ B c M a z ∧ g ∈ strand μ B c M b z := by
  let v := z-X (back a f) a
  let F := paste a (back a f) g
  change visit μ B c s M a b v F a at h
  have hu : v + X F a = z := by unfold v F; rw [X_paste_before le_rfl,sub_add_cancel]
  have hleft : EqOn (fun t => v + X F (a-t)) (fun t => z + X f t) (Icc 0 (a:ℝ)) := by
    intro t ht
    dsimp only [v,F]
    rw [X_paste_before (sub_le_self _ ht.1),back_eq f hf ht.1 ht.2]
    abel
  have hright : EqOn (fun t => v + X F (a+t)) (fun t => z + X g t) (Icc 0 (b:ℝ)) := by
    intro t ht
    dsimp only [v,F]
    rw [X_paste_after ht.1 _ _ hg]
    abel
  refine ⟨?_,(arm_congr hleft).mp h.2.1,(arm_congr hright).mp h.2.2⟩
  rw [mem_ball,dist_zero_right,← hu]
  exact h.1

lemma zero_pair (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    let μ := P.prod P
    ∀ᵐ p ∂μ.prod μ, X p.1 0 = 0 ∧ X p.2 0 = 0 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hb)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hb))

variable {α : Type} {C : α → Channel} {c : ℂ} {s d : ℝ} {M : ℕ}

lemma window_mass (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (a b : ℝ≥0) (I : Finset α) :
    let μ := P.prod P
    (A.prod μ) (selection I (fun i => window μ c s M a b (C i))) ≤
      A (ball 0 (2*s)) * (ENNReal.ofReal (unitCost M d ^ 2) *
        (μ.prod μ) (selection I (fun i => target (C i) c d))) := by
  intro μ
  let S := selection I (fun i => window μ c s M a b (C i))
  have hm : MeasurableSet S := meas_selection (fun _ => window_meas _ _ _ _ _ _ _) _
  have hp := pivot_law hB.toIsPreBrownianReal a
  rw [← hp.measure_preimage hm.nullMeasurableSet,Measure.prod_apply (hm.preimage hp.measurable),
    mul_comm (A _),← setLIntegral_const,← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ ball (0:ℂ) (2*s)
  · rw [indicator_of_mem hz]
    have h0 : ‖z‖ < 2*s := by simpa using hz
    refine le_trans ?_ (real_to_mass (pair_cost hB he hs hc hM hd h0.le a b I))
    apply measure_mono_ae
    filter_upwards [zero_pair hB.toIsPreBrownianReal] with p h h'
    obtain ⟨i,hi,hp⟩ := mem_selection.mp h'
    exact mem_selection.mpr ⟨i,hi,(window_at _ _ _ _ _ _ _ _ h.1 h.2 hp).2⟩
  rw [indicator_of_notMem hz]
  apply le_of_eq
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [zero_pair hB.toIsPreBrownianReal] with p h h'
  obtain ⟨i,_,hp⟩ := mem_selection.mp h'
  exact hz (window_at _ _ _ _ _ _ _ _ h.1 h.2 hp).1

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Spatial cost of one pair of arms after a Gaussian gap. -/
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux Real

def displaced (z : ℂ) (p : ℂ × Ω) := (z + p.1,p.2)
def cost (g : ℝ≥0) (s : ℝ) (M : ℕ) (d : ℝ) := visitCost g s M / (d/π)^2

lemma cost_nonneg (g : ℝ≥0) (s : ℝ) (M : ℕ) (d : ℝ) : 0 ≤ cost g s M d := by
  unfold cost visitCost
  positivity

lemma gaussian_area (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ℝ≥0}
    (hg : 0 < g) (z : ℂ) {S : Set (ℂ × Ω)} (hm : MeasurableSet S) :
    ((gauss2D g).prod μ) (displaced z ⁻¹' S) ≤
      ENNReal.ofReal (1/(2*π*g)) * (A.prod μ) S := by
  have ha := ClockFoundation.gauss2D_shift_le_smul_volume hg.ne' z
  have h := Measure.prod_mono ha (le_refl μ)
  have he := Measure.map_prod_map (gauss2D g) μ
    (show Measurable (fun x : ℂ => z+x) by fun_prop) (measurable_id (α := Ω))
  rw [Measure.map_id] at he
  rw [Measure.prod_smul_left,he] at h
  have h' := h S
  rw [Measure.map_apply (by fun_prop) hm] at h'
  exact h'

lemma area_scalar {g : ℝ≥0} (hg : 0 < g) {s : ℝ} (hs : 0 < s) (M : ℕ) (d : ℝ) :
    ENNReal.ofReal (1/(2*π*g)) * A (ball 0 (2*s)) * ENNReal.ofReal (unitCost M d ^ 2) =
      ENNReal.ofReal (cost g s M d) := by
  have hg' : 0 < (g:ℝ) := hg
  rw [Complex.volume_ball,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold unitCost cost visitCost
  congr 1
  have hp := Real.pi_pos
  rw [div_pow,← mul_div_assoc]
  congr 1
  field_simp

variable {α : Type} {C : α → Channel} {P : Measure F} [IsProbabilityMeasure P]
  {c : ℂ} {s d : ℝ} {M : ℕ} {g : ℝ≥0}

lemma shifted_cost (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (hg : 0 < g)
    (a b : ℝ≥0) (z : ℂ) (I : Finset α) :
    let μ := P.prod P
    ((gauss2D g).prod μ).real (displaced z ⁻¹' selection I
      (fun i => window μ c s M a b (C i))) ≤
      cost g s M d * (μ.prod μ).real (selection I (fun i => target (C i) c d)) := by
  intro μ
  have hm := meas_selection (fun i => window_meas μ c s M a b (C i)) I
  apply mass_to_real (cost_nonneg _ _ _ _)
  refine (gaussian_area μ hg z hm).trans ((mul_le_mul_right
    (window_mass hB he hs hc hM hd a b I) _).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,area_scalar hg hs]

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Ordered windows along a single Brownian trajectory.
The latest visit is the first entry of the list. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux AvoidanceRotationalTube

structure Stamp where
  t : ℝ
  a : ℝ≥0
  b : ℝ≥0

def spaced (g : ℝ≥0) : List Stamp → Prop
  | [] => True
  | e :: l => (g:ℝ) ≤ e.t-e.a ∧ (∀ w ∈ l, w.t+w.b+g ≤ e.t-e.a) ∧ spaced g l

def visits (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp)
    (B : Channel) := {f : Ω | ∀ e ∈ l, visit μ B c s M e.a e.b z f e.t}

variable {μ : Measure Ω} {B : Channel} {c z : ℂ} {s : ℝ} {M : ℕ} {e : Stamp} {l : List Stamp}

lemma visits_cons {f : Ω} :
    f ∈ visits μ c s M z (e :: l) B ↔
      f ∈ visits μ c s M z l B ∧ visit μ B c s M e.a e.b z f e.t := by
  simp [visits,and_comm]

lemma visits_open (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp)
    (B : Channel) : IsOpen (visits μ c s M z l B) := by
  induction l with
  | nil => simp [visits]
  | cons e l ih =>
    have h := (visit_open μ B c s M e.a e.b e.t).preimage
      ((continuous_const (y := z)).prodMk (continuous_id : Continuous (id : Ω → Ω)))
    rw [show visits μ c s M z (e :: l) B = visits μ c s M z l B ∩
        {f : Ω | visit μ B c s M e.a e.b z f e.t} by ext; exact visits_cons]
    exact ih.inter h

lemma visit_stop {r : ℝ≥0} (hr : e.t+e.b ≤ r) (f : Ω) :
    visit μ B c s M e.a e.b z (stopMap2 r f) e.t ↔ visit μ B c s M e.a e.b z f e.t := by
  have ht := e.b.coe_nonneg
  unfold visit
  rw [X_stopMap2_of_le r f (by linarith : e.t ≤ r)]
  exact and_congr_right fun _ => and_congr
    (arm_congr (fun u hu => by rw [X_stopMap2_of_le r f (by linarith [hu.1] : e.t-u ≤ r)]))
    (arm_congr (fun u hu => by rw [X_stopMap2_of_le r f (by linarith [hu.2] : e.t+u ≤ r)]))

lemma visits_stop {r : ℝ≥0} (hr : ∀ w ∈ l, w.t+w.b ≤ r) (f : Ω) :
    stopMap2 r f ∈ visits μ c s M z l B ↔ f ∈ visits μ c s M z l B :=
  forall_congr' fun w => forall_congr' fun hw => visit_stop (hr w hw) f

lemma visit_shift {v : ℝ≥0} (hv : (v:ℝ)+e.a = e.t) (f : Ω) :
    visit μ B c s M e.a e.b z f e.t ↔
    (z+X f v,shiftMap2 v f) ∈ window μ c s M e.a e.b B := by
  have hh : ∀ u : ℝ, 0 ≤ u →
      z + X (shiftMap2 v f) u + X f v = z + X f (v+u) := by
    intro u hu
    rw [X_shiftMap2 v f hu]
    abel
  change _ ↔ visit μ B c s M e.a e.b (z+X f v) (shiftMap2 v f) e.a
  unfold visit
  rw [add_right_comm z (X f v),hh _ e.a.coe_nonneg,hv]
  refine and_congr_right fun _ => and_congr (arm_congr ?_) (arm_congr ?_)
  · intro u hu
    dsimp only
    rw [add_right_comm z (X f v),hh _ (sub_nonneg.mpr hu.2),← hv,add_sub_assoc]
  intro u hu
  dsimp only
  rw [add_right_comm z (X f v),hh _ (add_nonneg e.a.coe_nonneg hu.1),← hv,add_assoc]

def cutTriple (r g : ℝ≥0) (f : Ω) :=
  (stopMap2 r f,X f (r+g:ℝ≥0)-X f r,shiftMap2 (r+g) f)

def extended (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp)
    (e : Stamp) (r : ℝ≥0) (B : Channel) :=
  {p : Ω × ℂ × Ω | p.1 ∈ visits μ c s M z l B ∧
    displaced (z+X p.1 r) p.2 ∈ window μ c s M e.a e.b B}

lemma extended_meas (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp)
    (e : Stamp) (r : ℝ≥0) (B : Channel) : MeasurableSet (extended μ c s M z l e r B) := by
  have hm : Measurable (fun p : Ω × ℂ × Ω => displaced (z+X p.1 r) p.2) :=
    (((measurable_const.add ((measurable_X_eval r).comp measurable_fst)).add
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  exact ((visits_open μ c s M z l B).measurableSet.preimage measurable_fst).inter
    ((window_meas μ c s M e.a e.b B).preimage hm)

lemma visit_cut {r g : ℝ≥0} (hr : ∀ w ∈ l, w.t+w.b ≤ r)
    (hv : ((r+g:ℝ≥0):ℝ)+e.a = e.t) :
    visits μ c s M z (e :: l) B = cutTriple r g ⁻¹' extended μ c s M z l e r B := by
  ext f
  rw [visits_cons,visit_shift hv]
  simp only [mem_preimage,cutTriple,extended,mem_ofPred_eq,displaced,visits_stop hr,
    X_stopMap2_of_le r f le_rfl]
  rw [show z + X f r + (X f (r+g:ℝ≥0) - X f r) = z + X f (r+g:ℝ≥0) by abel]

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Splitting off the latest window, with the set of permissible channels
determined by the earlier observations. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux AvoidanceRotationalTube

variable {μ : Measure Ω} {α : Type} {C : α → Channel} {c z : ℂ} {s d : ℝ} {M : ℕ}
  {g r : ℝ≥0} {e : Stamp} {l : List Stamp}

lemma extended_slice (C : α → Channel) (I : Finset α) (f : Ω) :
    Prod.mk f ⁻¹' selection I (fun i => extended μ c s M z l e r (C i)) =
      displaced (z+X f r) ⁻¹' selection (I.filter fun i => f ∈ visits μ c s M z l (C i))
        (fun i => window μ c s M e.a e.b (C i)) := by
  ext p
  simp only [mem_preimage,mem_selection,extended,mem_ofPred_eq,Finset.mem_filter,and_assoc]

variable {P : Measure F} [IsProbabilityMeasure P]

lemma cut_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P) (r g : ℝ≥0) :
    let μ := P.prod P
    MeasurePreserving (cutTriple r g) μ
      ((μ.map (stopMap2 r)).prod ((gauss2D g).prod μ)) := by
  intro μ
  refine ⟨(measurable_stopMap2 r).prodMk (((measurable_X_eval _).sub (measurable_X_eval _)).prodMk
    (measurable_shiftMap2 _)),?_⟩
  unfold cutTriple
  simpa only [μ,add_tsub_cancel_left] using
    map_triple_2d_general hb (b := r) (c := r+g) (le_add_of_nonneg_right bot_le)

lemma visits_meas (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp)
    (C : α → Channel) : ∀ i, MeasurableSet (visits μ c s M z l (C i)) :=
  fun i => (visits_open μ c s M z l (C i)).measurableSet

lemma extended_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (hg : 0 < g)
    (τ : Measure Ω) [IsProbabilityMeasure τ] (I : Finset α) :
    let μ := P.prod P
    (τ.prod ((gauss2D g).prod μ)).real
        (selection I fun i => extended μ c s M z l e r (C i)) ≤
      cost g s M d * (τ.prod (μ.prod μ)).real
        (selection I (rectangles (fun i => visits μ c s M z l (C i))
          (fun i => target (C i) c d))) := by
  intro μ
  refine sections_le (meas_selection (fun i => extended_meas μ c s M z l e r (C i)) I)
    (meas_selection (meas_rectangles (visits_meas μ c s M z l C)
      (fun i => target_meas (C i) c d)) I) (cost_nonneg _ _ _ _) ?_
  intro f
  rw [extended_slice,select_slice]
  exact shifted_cost hB he hs hc hM hd hg _ _ _ _

lemma add_window (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (hg : 0 < g)
    (hr : ∀ w ∈ l, w.t+w.b ≤ r) (hv : ((r+g:ℝ≥0):ℝ)+e.a = e.t) (I : Finset α) :
    let μ := P.prod P
    μ.real (selection I fun i => visits μ c s M z (e :: l) (C i)) ≤
      cost g s M d * (μ.prod (μ.prod μ)).real
        (selection I (rectangles (fun i => visits μ c s M z l (C i))
          (fun i => target (C i) c d))) := by
  intro μ
  let τ := μ.map (stopMap2 r)
  have hp : MeasurePreserving (stopMap2 r) μ τ := ⟨measurable_stopMap2 _,rfl⟩
  have : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have ht := hp.prod (MeasurePreserving.id (μ.prod μ))
  have hl := cut_law hB.toIsPreBrownianReal r g
  have hu := extended_bound (e := e) (l := l) (z := z) (r := r) hB he hs hc hM hd hg τ I
  have h1 := hl.measureReal_preimage
    (meas_selection (fun i => extended_meas μ c s M z l e r (C i)) I).nullMeasurableSet
  have h2 := ht.measureReal_preimage
    (meas_selection (meas_rectangles (visits_meas μ c s M z l C)
      (fun i => target_meas (C i) c d)) I).nullMeasurableSet
  dsimp only [τ,μ] at hu h1 h2
  rw [← h1,← h2] at hu
  have h3 : (cutTriple r g) ⁻¹' selection I (fun i => extended μ c s M z l e r (C i)) =
      selection I (fun i => visits μ c s M z (e :: l) (C i)) := by
    ext f
    simp only [mem_preimage,mem_selection,visit_cut hr hv]
  have h4 : (Prod.map (stopMap2 r) id) ⁻¹' selection I
      (rectangles (fun i => visits μ c s M z l (C i)) (fun i => target (C i) c d)) =
      selection I (rectangles (fun i => visits μ c s M z l (C i)) (fun i => target (C i) c d)) := by
    ext f
    simp only [mem_preimage,mem_selection,rectangles,mem_prod,Prod.map_fst,Prod.map_snd,id_eq,
      visits_stop hr]
  unfold μ at h3 h4 ⊢
  rwa [h3,h4] at hu

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Induction over disjoint windows. Each window contributes two powers
of the marked exit probability. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux Real

variable {α : Type}

lemma Modeled.extend {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S U : α → Set X} {T : α → Set Y} {p : Finset α → ℝ} {k : ℕ} {L M : ℝ}
    (h : Modeled μ S p k L) (hs : ∀ i, MeasurableSet (S i))
    (ht : ∀ i, MeasurableSet (T i)) (hp : ∀ I, I.Nonempty → ν.real (overlap I T) = (p I)^2)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hu : Covers μ U (μ.prod ν) (rectangles S T) M) :
    Modeled μ U p (k+2) (M*L) := by
  obtain ⟨Z,m,ρ,hρ,D,hd,he,hc⟩ := h
  refine ⟨Z × Y,inferInstance,ρ.prod ν,inferInstance,rectangles D T,
    meas_rectangles hd ht,?_,?_⟩
  · intro I hi
    rw [overlap_rectangles,measureReal_prod_prod,he I hi,hp I hi,pow_add]
  intro I
  rw [mul_assoc]
  refine le_trans (hu I) (mul_le_mul_of_nonneg_left ?_ hm)
  rw [rect_swap μ ν hs ht,rect_swap ρ ν hd ht]
  exact covers_rest ht hs hd hl hc I

variable {C : α → Channel} {P : Measure F} [IsProbabilityMeasure P]
  {c : ℂ} {s d : ℝ} {M : ℕ} {g : ℝ≥0} {l : List Stamp}

lemma window_model (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (hg : 0 < g)
    (hclear : capClear C d) (z : ℂ) (hl : spaced g l) :
    let μ := P.prod P
    Modeled μ (fun i => visits μ c s M z l (C i))
      (fun I => μ.real (Channel.exitAt C I c d 0)) (2*l.length) (cost g s M d ^ l.length) := by
  intro μ
  induction l with
  | nil =>
    simp only [List.length_nil,mul_zero,pow_zero,show (fun i => visits μ c s M z [] (C i)) =
      (fun _ => univ) by ext; simp [visits]]
    exact modeled_zero μ _
  | cons e l ih =>
    rw [spaced] at hl
    obtain ⟨h₁,h₂,h₃⟩ := hl
    let r := (e.t-e.a-g).toNNReal
    have hr : (r:ℝ) = e.t-e.a-g := Real.coe_toNNReal _ (sub_nonneg.mpr h₁)
    have hrv : ∀ w ∈ l, w.t+w.b ≤ (r:ℝ) := by
      intro w hw
      rw [hr]
      linarith [h₂ w hw]
    have hv : ((r+g:ℝ≥0):ℝ)+e.a = e.t := by rw [NNReal.coe_add,hr]; ring
    rw [List.length_cons,mul_add,mul_one,pow_succ']
    exact (ih h₃).extend (visits_meas μ c s M z l C) (fun i => target_meas (C i) c d)
      (fun I hi => target_exact C μ c hclear hi) (pow_nonneg (cost_nonneg _ _ _ _) _)
      (cost_nonneg _ _ _ _) (fun I => add_window hB he hs hc hM hd hg hrv hv I)

lemma model_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hd : d ∈ Ioo (0:ℝ) (1/M)) (hg : 0 < g)
    (hclear : capClear C d) (z : ℂ) (hl : spaced g l) (I : Finset α) :
    let μ := P.prod P
    μ.real (selection I fun i => visits μ c s M z l (C i)) ≤
      visitCost g s M ^ l.length * total (fun J =>
        (μ.real (Channel.exitAt C J c d 0) / (d/π))^(2*l.length)) I := by
  intro μ
  refine ((window_model hB he hs hc hM hd hg hclear z hl).bound I).trans_eq ?_
  simp only [cost,div_pow,← pow_mul,← total_div]
  rw [div_mul_eq_mul_div,mul_div_assoc]

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! The multi-arm bound. There is no multiplicative loss for the number
of channels, even when they range over all continua satisfying the test. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux Real

lemma total_limit {α : Type} {f : ℝ → Finset α → ℝ} {p : Finset α → ℝ}
    (hf : ∀ I, Tendsto (fun d => f d I) (𝓝[>] 0) (𝓝 (p I))) (J : Finset α) :
    Tendsto (fun d => total (f d) J) (𝓝[>] 0) (𝓝 (total p J)) :=
  (hf ∅).sub (tendsto_finsetSum J.powerset fun I _ => (hf I).const_mul (parity I))

lemma open_bound {X α : Type} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : α → Set X) (ho : ∀ i, IsOpen (S i))
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ {β : Type} [Fintype β] (C : β → α), μ.real (selection Finset.univ (S ∘ C)) ≤ b) :
    μ (⋃ i, S i) ≤ ENNReal.ofReal b := by
  obtain ⟨T,hT,he⟩ := isOpen_iUnion_countable S ho
  have : Countable T := hT.to_subtype
  let W := fun I : Finset T => selection I (fun i => S i.1)
  have hm : Monotone W := by
    intro I J h x hx
    obtain ⟨i,hi,hx'⟩ := mem_selection.mp hx
    exact mem_selection.mpr ⟨i,h hi,hx'⟩
  have he' : (⋃ i ∈ T, S i) = ⋃ I, W I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨{⟨i,hi⟩},mem_selection.mpr ⟨_,Finset.mem_singleton_self _,hx⟩⟩
    intro hx
    obtain ⟨I,hx⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,hx⟩ := mem_selection.mp hx
    exact mem_iUnion₂.mpr ⟨i.1,i.2,hx⟩
  rw [← he,he',hm.measure_iUnion]
  apply iSup_le
  intro I
  let C : I → α := fun i => i.1.1
  have heI : W I = selection Finset.univ (S ∘ C) := by
    ext x
    dsimp only [W]
    rw [mem_selection,mem_selection]
    exact ⟨fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,Finset.mem_univ _,hx⟩,
      fun ⟨i,_,hx⟩ => ⟨i.1,i.2,hx⟩⟩
  rw [heI]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr (h C)

variable {P : Measure F} [IsProbabilityMeasure P] {c : ℂ} {s L η : ℝ}
  {M : ℕ} {g : ℝ≥0} {l : List Stamp}

lemma finite_estimate (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {α : Type} [Fintype α] (C : α → Channel)
    (he : ∀ i, eligible c s (C i)) (hs : 0 < s) (hc : c ≠ 0)
    (hM : 0 < M) (hg : 0 < g) (z : ℂ) (hl : spaced g l)
    (hd : DensityEstimate (2*l.length) η L) (hL : L*(16*s/‖c‖) ≤ 1) :
    let μ := P.prod P
    μ.real (selection Finset.univ fun i => visits μ c s M z l (C i)) ≤
      visitCost g s M ^ l.length * (L*(16*s/‖c‖))^η := by
  intro μ
  have ht := total_limit (fun J => (Channel.exit_density C J hB hc).pow (2*l.length))
    Finset.univ
  have hv : 0 ≤ visitCost g s M ^ l.length := by unfold visitCost; positivity
  refine le_trans (ge_of_tendsto (ht.const_mul (visitCost g s M ^ l.length)) ?_)
    (mul_le_mul_of_nonneg_left ?_ hv)
  · have hm : (0:ℝ) < M := by exact_mod_cast hM
    filter_upwards [eventually_clear C,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : 0 < 1/(M:ℝ)))] with d he' h₀ h₁
    exact model_bound hB he hs hc hM ⟨h₀,h₁⟩ hg he' z hl _
  have h := hd.bound C (16*s/‖c‖) (by positivity) hL (fun i => (he i).2)
  rw [total,Channel.density_empty,one_pow]
  exact sub_le_comm.mp h

def record (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp) :=
  ⋃ B : {B : Channel // eligible c s B}, visits μ c s M z l B.1

lemma record_open (μ : Measure Ω) (c : ℂ) (s : ℝ) (M : ℕ) (z : ℂ) (l : List Stamp) :
    IsOpen (record μ c s M z l) :=
  isOpen_iUnion fun _ => visits_open _ _ _ _ _ _ _

lemma record_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : 0 < s) (hc : c ≠ 0) (hM : 0 < M) (hg : 0 < g) (z : ℂ) (hl : spaced g l)
    (hd : DensityEstimate (2*l.length) η L) (hL : L*(16*s/‖c‖) ≤ 1) :
    let μ := P.prod P
    μ (record μ c s M z l) ≤ ENNReal.ofReal
      (visitCost g s M ^ l.length * (L*(16*s/‖c‖))^η) := by
  intro μ
  have hp : 0 < L := zero_lt_one.trans_le hd.large
  refine open_bound _ (fun _ => visits_open _ _ _ _ _ _ _) (by unfold visitCost; positivity) ?_
  intro β _ C
  exact finite_estimate hB (fun i => (C i).1) (fun i => (C i).2) hs hc hM hg z hl hd hL

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! A first moment estimate for random covers. Restricting to the enabled balls also works for exponent zero. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

def recurring {ι : ℕ → Type} (r : ℕ → ℝ) (z : ∀ n, ι n → ℂ)
    (A : ∀ n, ι n → Set Ω) (f : Ω) : Set ℂ :=
  {p | ∀ᶠ n in atTop, ∃ i, f ∈ A n i ∧ p ∈ ball (z n i) (r n)}

lemma recurring_zero {μ : Measure Ω} {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    {r b w : ℕ → ℝ} (z : ∀ n, ι n → ℂ) (A : ∀ n, ι n → Set Ω)
    (hA : ∀ n i, MeasurableSet (A n i))
    {d : ℝ} (hd : 0 ≤ d) (hr : ∀ n, 0 ≤ r n)
    (hs : Tendsto r atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ((Fintype.card (ι n) : ℝ) * (2*r n)^d * b n ≤ w n) ∧
      ∀ i, μ (A n i) ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ f ∂μ, μH[d] (recurring r z A f) = 0 := by
  let D (n : ℕ) := ENNReal.ofReal (2*r n)
  let J (n : ℕ) (i : ι n) := (A n i).indicator (fun _ => (D n)^d)
  let W (n : ℕ) (f : Ω) := ∑ i, J n i f
  have hJ : ∀ n i, Measurable (J n i) :=
    fun n i => measurable_const.indicator (hA n i)
  have hW : ∀ n, Measurable (W n) := fun n => Finset.measurable_fun_sum _ fun i _ => hJ n i
  have hz : ∫⁻ f, liminf (fun n => W n f) atTop ∂μ = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (lintegral_liminf_le hW).trans ?_
    have ht : Tendsto (fun n => ENNReal.ofReal (w n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hw
    rw [← ht.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hc] with n hn
    dsimp only [W]
    rw [lintegral_finsetSum _ (fun i _ => hJ n i)]
    refine (Finset.sum_le_sum (g := fun _ => D n ^ d * ENNReal.ofReal (b n)) ?_).trans ?_
    · intro i _
      unfold J
      rw [lintegral_indicator_const (hA n i)]
      exact mul_le_mul_right (hn.2 i) _
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have ht' := hr n
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hn.1)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,mul_assoc]
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hW)).mp hz] with f hf
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hs.const_mul 2)
  let U (n : ℕ) := ⋃ i : {i // f ∈ A n i}, ball (z n i.1) (r n)
  have hi : recurring r z A f ⊆ ⋃ N : ℕ, ⋂ n ≥ N, U n := by
    intro p hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp hp
    refine mem_iUnion.mpr ⟨N,mem_iInter₂.mpr ?_⟩
    intro n hn
    obtain ⟨i,ha,hb⟩ := hN n hn
    exact mem_iUnion.mpr ⟨⟨i,ha⟩,hb⟩
  refine measure_mono_null hi (measure_iUnion_null fun N => ?_)
  let T (n : ℕ) (i : {i // f ∈ A n i}) := ball (z n i.1) (r n)
  have he : ∀ n i, ediam (T n i) ≤ D n := by
    intro n i
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    have h := dist_triangle_right x y (z n i.1)
    linarith [mem_ball.mp hx,mem_ball.mp hy]
  refine nonpos_iff_eq_zero.mp ((Measure.hausdorffMeasure_le_liminf_sum d _ D hD T
    (.of_forall he) ((eventually_ge_atTop N).mono fun n hn => iInter₂_subset n hn)).trans ?_)
  change liminf (fun n => W n f) atTop = 0 at hf
  rw [← hf]
  refine liminf_le_liminf (.of_forall fun n => ?_)
  refine (Finset.sum_le_sum (g := fun i => J n i.1 f) ?_).trans ?_
  · intro i _
    rw [show J n i.1 f = D n ^ d from indicator_of_mem i.2 _]
    exact ENNReal.rpow_le_rpow (he n i) hd
  exact (le_self_add).trans
    (Fintype.sum_subtype_add_sum_subtype (fun i => f ∈ A n i) (fun i => J n i f)).le

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! A bounded spatial lattice with one net point per unit of dyadic time, up to a fixed factor. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

lemma base_small : base < 1 := by
  nlinarith [base_sq]

def edge (K n : ℕ) := ⌊2*K / base^n⌋₊+1

def coordinate (K n : ℕ) (j : Fin (edge K n)) : ℝ := j.val*base^n-K

lemma coord_near (n K : ℕ) (x : ℝ) (hx : |x| ≤ K) :
    ∃ j, |x-coordinate K n j| < base^n := by
  have h := base_pos
  have hn : 0 < base^n := by positivity
  obtain ⟨hl,ht⟩ := abs_le.mp hx
  let j := ⌊(x+K)/base^n⌋₊
  have hj : j < edge K n := Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hn.le))
  have hs : (j:ℝ) * base^n ≤ x+K := (le_div_iff₀ hn).mp
    (Nat.floor_le (div_nonneg (by linarith) hn.le))
  have hs' : x+K < ((j:ℝ)+1)*base^n := (div_lt_iff₀ hn).mp (Nat.lt_floor_add_one _)
  use ⟨j,hj⟩
  dsimp only [coordinate]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

abbrev Squares (K n : ℕ) := Fin (edge K n) × Fin (edge K n)

def lattice (K n : ℕ) (i : Squares K n) : ℂ :=
  ⟨coordinate K n i.1,coordinate K n i.2⟩

lemma lattice_near (n K : ℕ) (p : ℂ) (hp : ‖p‖ ≤ K) :
    ∃ i, dist p (lattice K n i) < 2 * base^n := by
  obtain ⟨j,hj⟩ := coord_near n K p.re ((Complex.abs_re_le_norm p).trans hp)
  obtain ⟨k,hk⟩ := coord_near n K p.im ((Complex.abs_im_le_norm p).trans hp)
  refine ⟨(j,k),?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  dsimp [lattice]
  linarith

lemma edge_sq (K n : ℕ) : (edge K n : ℝ)^2 ≤ (2*(K:ℝ)+1)^2 * (2:ℝ)^n := by
  have h := base_pos
  have hn : 0 < base^n := by positivity
  have h₀ : (edge K n : ℝ) * base^n ≤ 2*(K:ℝ)+1 := by
    unfold edge
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ hn).mp (Nat.floor_le (by positivity)))
      (pow_le_one₀ h.le base_small.le)
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul,base_sq,one_div,inv_pow,← div_eq_mul_inv] at h₁
  exact (div_le_iff₀ (by positivity)).mp h₁

abbrev Cells (m K n : ℕ) := Squares K n × (Fin m → Fin (2^n))

lemma cells_card (m K n : ℕ) :
    (Fintype.card (Cells m K n) : ℝ) ≤ (2*(K:ℝ)+1)^2 * 2^n * ((2:ℝ)^n)^m := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun]
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← sq]
  exact mul_le_mul_of_nonneg_right (edge_sq K n) (by positivity)

lemma at_mesh {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    ∃ j : Fin (2^n), grid n j.val = snap n t := by
  have h := snap_lt (K := 1) (by simpa using ht.2) ht.1.le n
  rw [one_mul] at h
  exact ⟨⟨_,h⟩,rfl⟩

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Scale parameters for the first moment. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

def ratio (m : ℕ) (d η ρ : ℝ) := (2 * ρ^2)^m * 2 * (ρ^d * ρ^η)

lemma choose_ratio (m : ℕ) {d η : ℝ} (hd : 2 < d+η) :
    ∃ ρ, base < ρ ∧ ρ < 1 ∧ ratio m d η ρ < 1 := by
  have hb := base_pos
  have hl : ratio m d η base < 1 := by
    have hh := Real.rpow_lt_rpow_of_exponent_gt hb base_small hd
    rw [Real.rpow_two,base_sq,Real.rpow_add hb] at hh
    unfold ratio
    rw [base_sq,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow]
    linarith
  have hc : ContinuousAt (ratio m d η) base := by
    unfold ratio
    have h : base ≠ 0 := hb.ne'
    fun_prop (disch := positivity)
  have he : ∀ᶠ ρ in 𝓝[>] base, base < ρ ∧ ρ < 1 ∧ ratio m d η ρ < 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds base_small),
        mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hl))] with x hx ht hu
      exact ⟨hx,ht,hu⟩
  exact he.exists

def size (ρ : ℝ) (n : ℕ) := 4*ρ^n

lemma size_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : 0 < size ρ n := by
  unfold size
  positivity

lemma size_limit {ρ : ℝ} (hρ : 0 < ρ) (ht : ρ < 1) :
    Tendsto (size ρ) atTop (𝓝 0) := by
  unfold size
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le ht).const_mul 4

def cellCost (g : ℝ≥0) (M m : ℕ) (c : ℂ) (L η s : ℝ) :=
  visitCost g s M ^ m * (L*(16*s/‖c‖))^η

lemma scale_rpow {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b) (n : ℕ) (d : ℝ) :
    (b * ρ^n)^d = b^d * (ρ^d)^n := by
  rw [Real.mul_rpow hb (by positivity),← Real.rpow_natCast_mul hρ.le,mul_comm (n:ℝ),
    Real.rpow_mul_natCast hρ.le]

lemma cost_growth (g : ℝ≥0) (M m : ℕ) (c : ℂ) (L η ρ : ℝ)
    (hρ : 0 < ρ) (hL : 0 < L) (n : ℕ) :
    cellCost g M m c L η (size ρ n) =
      cellCost g M m c L η 4 * (((ρ^2)^m * ρ^η)^n) := by
  have h : L * (16*size ρ n/‖c‖) = (L*(16*4/‖c‖))*ρ^n := by unfold size; ring
  have ht : visitCost g (size ρ n) M = visitCost g 4 M * (ρ^2)^n := by
    unfold visitCost size
    ring
  unfold cellCost
  rw [h,scale_rpow hρ (by positivity),ht]
  ring

lemma cost_total (g : ℝ≥0) (M K m : ℕ) (c : ℂ) (L η d ρ : ℝ)
    (hρ : 0 < ρ) (hL : 0 < L) (n : ℕ) :
    (Fintype.card (Cells m K n):ℝ) * (2*size ρ n)^d * cellCost g M m c L η (size ρ n) ≤
    (2*(K:ℝ)+1)^2 * 8^d * cellCost g M m c L η 4 * (ratio m d η ρ)^n := by
  have hp : 0 ≤ cellCost g M m c L η (size ρ n) := by unfold cellCost visitCost size; positivity
  have h := size_pos hρ n
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (cells_card m K n) (by positivity)) hp) ?_
  rw [cost_growth g M m c L η ρ hρ hL n,
    show 2*size ρ n = 8*ρ^n by unfold size; ring,scale_rpow hρ (by positivity)]
  unfold ratio
  exact le_of_eq (by ring)

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Countably many time lengths, marks and continuation thresholds. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

abbrev Duration := ↥(range (denseSeq ℝ≥0))
abbrev Direction := ↥(range (denseSeq ℂ))

local instance : Countable Duration := (Set.countable_range _).to_subtype
local instance : Countable Direction := (Set.countable_range _).to_subtype

structure Profile (m : ℕ) where
  g : Duration
  a : Fin m → Duration
  b : Fin m → Duration
  M : ℕ
  K : ℕ
  c : Direction
deriving Countable

variable {m : ℕ} (R : Profile m)

def Profile.good := 0 < R.g.val ∧ 0 < R.M ∧ R.c.val ≠ 0

def Profile.times (t : Fin m → ℝ) :=
  List.ofFn (fun i => (⟨t i,(R.a i).val,(R.b i).val⟩ : Stamp))

def Profile.moments (n : ℕ) (i : Cells m R.K n) :=
  R.times (fun k => grid n (i.2 k).val)

def Profile.anchor (n : ℕ) (i : Cells m R.K n) := lattice R.K n i.1

def Profile.test (μ : Measure Ω) (ρ : ℝ) (n : ℕ) (i : Cells m R.K n) :=
  {f | spaced R.g.val (R.moments n i) ∧
    f ∈ record μ R.c.val (size ρ n) R.M (-R.anchor n i) (R.moments n i)}

def Profile.set (μ : Measure Ω) (ρ : ℝ) := recurring (size ρ) R.anchor (R.test μ ρ)

lemma Profile.length (n : ℕ) (i : Cells m R.K n) :
    (R.moments n i).length = m := List.length_ofFn

lemma Profile.test_meas (μ : Measure Ω) (ρ : ℝ) (n : ℕ) (i : Cells m R.K n) :
    MeasurableSet (R.test μ ρ n i) := by
  by_cases h : spaced R.g.val (R.moments n i)
  · simpa [Profile.test,h] using (record_open μ R.c.val (size ρ n)
      R.M (-R.anchor n i) (R.moments n i)).measurableSet
  simp [Profile.test,h]

variable {P : Measure F} [IsProbabilityMeasure P] {ρ d η L : ℝ}

lemma Profile.ae_zero (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hR : R.good) (hd : 0 ≤ d) (he : DensityEstimate (2*m) η L)
    (hρ : 0 < ρ) (ht : ρ < 1) (hf : ratio m d η ρ < 1) :
    ∀ᵐ f ∂P.prod P, μH[d] (R.set (P.prod P) ρ f) = 0 := by
  have hL := zero_lt_one.trans_le he.large
  let C : ℝ := (2*(R.K:ℝ)+1)^2 * 8^d * cellCost R.g.val R.M m R.c.val L η 4
  have hw : Tendsto (fun n : ℕ => C * ratio m d η ρ ^ n) atTop (𝓝 0) := by
    have hr : 0 ≤ ratio m d η ρ := by unfold ratio; positivity
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hf).const_mul C
  have hc : Tendsto (fun n => L*(16*size ρ n/‖R.c.val‖)) atTop (𝓝 0) := by
    simpa using (((size_limit hρ ht).const_mul 16).div_const ‖R.c.val‖).const_mul L
  apply recurring_zero (b := fun n => cellCost R.g.val R.M m R.c.val L η (size ρ n))
    R.anchor _ (R.test_meas _ _) hd (fun n => (size_pos hρ n).le) (size_limit hρ ht) hw
  filter_upwards [hc.eventually (gt_mem_nhds zero_lt_one)] with n hn
  refine ⟨cost_total _ _ _ _ _ _ _ _ _ hρ hL n,?_⟩
  intro i
  by_cases h : spaced R.g.val (R.moments n i)
  · have hi : DensityEstimate (2*(R.moments n i).length) η L := by rwa [Profile.length]
    have hb := record_bound hB (size_pos hρ n) hR.2.2 hR.2.1 hR.1 (-R.anchor n i) h hi hn.le
    rw [R.length] at hb
    exact le_trans (measure_mono fun _ h => h.2) hb
  simp [Profile.test,h]

def sharedTests (μ : Measure Ω) (m : ℕ) (ρ : ℝ) (f : Ω) :=
  ⋃ R : {R : Profile m // R.good}, R.val.set μ ρ f

lemma shared_zero (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hd : 0 ≤ d) (he : DensityEstimate (2*m) η L) (hρ : 0 < ρ) (ht : ρ < 1)
    (hf : ratio m d η ρ < 1) :
    ∀ᵐ f ∂P.prod P, μH[d] (sharedTests (P.prod P) m ρ f) = 0 := by
  filter_upwards [ae_all_iff.mpr fun R : {R : Profile m // R.good} =>
    R.val.ae_zero hB R.property hd he hρ ht hf] with f h
  exact measure_iUnion_null h

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Transfer from stable geometric witnesses to the dyadic tests. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {P : Measure F} [IsProbabilityMeasure P]
  {f : Ω} {p : ℂ} {m : ℕ} {t : Fin m → ℝ} {ρ d : ℝ}

def sampled (μ : Measure Ω) (f : Ω) (p : ℂ) (t : Fin m → ℝ) :=
  ∀ (K : ℕ) (s : ℕ → ℝ) (q : ℕ → ℂ) (r : ℕ → Fin m → ℝ),
    (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) → (∀ n, dist p (q n) < s n) →
    Tendsto q atTop (𝓝 p) → (∀ i, Tendsto (fun n => r n i) atTop (𝓝 (t i))) →
    ∃ R : Profile m, R.good ∧ R.K = K ∧ ∀ᶠ n in atTop,
      spaced R.g.val (R.times (r n)) ∧
      ∃ B, eligible R.c.val (s n) B ∧ ∀ i,
        arm μ B R.c.val R.M (R.a i).val (fun u => -q n + X f (r n i-u)) ∧
        arm μ B R.c.val R.M (R.b i).val (fun u => -q n + X f (r n i+u))

def witnessed (μ : Measure Ω) (m : ℕ) (f : Ω) :=
  {p | ∃ t : Fin m → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1 ∧ X f (t i) = p) ∧ sampled μ f p t}

lemma grid_capture {μ : Measure Ω} (hρ : base < ρ) (ht : ρ < 1)
    (hf : fine ρ f) : witnessed μ m f ⊆ sharedTests μ m ρ f := by
  rintro p ⟨t,h,hp⟩
  have hr := base_pos.trans hρ
  obtain ⟨K,hK⟩ := exists_nat_gt ‖p‖
  choose j hj using fun n => lattice_near n K p hK.le
  choose k hk using fun n i => at_mesh (h i).1 n
  let q := fun n => lattice K n (j n)
  let r := fun n i => snap n (t i)
  have hq (n : ℕ) : dist p (q n) < size ρ n := by
    unfold size
    have h' := pow_le_pow_left₀ base_pos.le hρ.le n
    linarith [hj n,show 0 < ρ^n by positivity,show q n = lattice K n (j n) from rfl]
  have hs := size_limit hr ht
  have hq' : Tendsto q atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact (hq n).le) hs)
  obtain ⟨R,hR,rfl,hrec⟩ := hp K (size ρ) q r (size_pos hr) hs hq hq'
    (fun i => snap_limit (h i).1.1.le)
  apply mem_iUnion.mpr
  refine ⟨⟨R,hR⟩,?_⟩
  change ∀ᶠ n in atTop, ∃ i, f ∈ R.test μ ρ n i ∧ p ∈ ball (R.anchor n i) (size ρ n)
  filter_upwards [hrec,hf 1] with n hn hn'
  let i : Cells m R.K n := (j n,k n)
  have hm : R.moments n i = R.times (r n) := congrArg R.times (funext (hk n))
  refine ⟨i,?_,hq n⟩
  unfold Profile.test
  rw [mem_ofPred,hm]
  obtain ⟨hs',B,hB,ha⟩ := hn
  refine ⟨hs',mem_iUnion.mpr ⟨⟨B,hB⟩,?_⟩⟩
  intro e he
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp he
  refine ⟨?_,ha l⟩
  change ‖-q n + X f (snap n (t l))‖ < 2*size ρ n
  have hh := hn' (t l) (h l).1.1.le (by simpa using (h l).1.2)
  rw [(h l).2] at hh
  rw [neg_add_eq_sub,← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle _ p _)
  have := hq n
  unfold size at this ⊢
  linarith [show 0 < ρ^n by positivity]

lemma witnessed_null (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (H : FiniteContactAux.Lock (P.prod P)) (hm : 4 ≤ ((2*m:ℕ):ℝ))
    (hm' : ((2*m:ℕ):ℝ) ≤ 6) (hd : 0 ≤ d) (he : 2 < d + rate ((2*m:ℕ):ℝ)) :
    ∀ᵐ f ∂P.prod P, μH[d] (witnessed (P.prod P) m f) = 0 := by
  obtain ⟨η,hη,he'⟩ := exists_between (show 2-d < rate ((2*m:ℕ):ℝ) by linarith)
  obtain ⟨L,hL⟩ := density_estimates hB H hm hm' he'
  obtain ⟨ρ,hρ,ht,hf⟩ := choose_ratio (d := d) (η := η) m (by linarith)
  filter_upwards [fine_ae hB.toIsPreBrownianReal hρ ht,
    shared_zero hB hd hL (base_pos.trans hρ) ht hf] with f hh hn
  exact measure_mono_null (grid_capture hρ ht hh) hn

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Four arms give the dimension bound. Six arms exclude even a single point. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {P : Measure F} [IsProbabilityMeasure P]

lemma no_witnessed_three (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (H : FiniteContactAux.Lock (P.prod P)) :
    ∀ᵐ f ∂P.prod P, ∀ p, p ∉ witnessed (P.prod P) 3 f := by
  have he : 2 < 0 + rate (((2*3:ℕ):ℝ)) := by
    norm_num [rate]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 145 by norm_num)]
  filter_upwards [witnessed_null hB H (by norm_num) (by norm_num) le_rfl he] with f hf
  intro p hp
  have h := Measure.one_le_hausdorffMeasure_zero_of_nonempty
    (show (witnessed (P.prod P) 3 f).Nonempty from ⟨p,hp⟩)
  rw [hf] at h
  exact one_pos.not_ge h

lemma witnessed_two (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (H : FiniteContactAux.Lock (P.prod P)) :
    ∀ᵐ f ∂P.prod P, dimH (witnessed (P.prod P) 2 f) ≤
      ENNReal.ofReal ((1+Real.sqrt 97)/24) := by
  let d := (1+Real.sqrt 97)/24
  let r := fun n : ℕ => d + 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 ≤ r n := by unfold r d; positivity
  have he (n : ℕ) : 2 < r n + rate (((2*2:ℕ):ℝ)) := by
    norm_num [r,d,rate]
    linarith [show (0:ℝ) < ((n:ℝ)+1)⁻¹ by positivity]
  have ht : Tendsto r atTop (𝓝 d) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add d
  filter_upwards [ae_all_iff.mpr (fun n =>
    witnessed_null hB H (by norm_num) (by norm_num) (hd n) (he n))] with f hf
  apply ge_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards with n
  rw [ENNReal.ofReal]
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [Real.coe_toNNReal _ (hd n),hf]
  exact ENNReal.zero_ne_top

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end
