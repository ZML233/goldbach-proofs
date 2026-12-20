import Mathlib
import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.Splice.MeasureZero
import Conjectures.BrownianBuriedPoints.Splice.LocalAccessMain
import Conjectures.BrownianBuriedPoints.FrozenTargets.Defs
import Conjectures.BrownianBuriedPoints.MarkedClosure.Planar
import Conjectures.BrownianBuriedPoints.MarkedClosure.Envelope
import Conjectures.BrownianBuriedPoints.Catalogue
import Conjectures.BrownianBuriedPoints.Intersection.Barriers
import Conjectures.BrownianBuriedPoints.Clock.Foundation.AvoidLabels
import Conjectures.BrownianBuriedPoints.RootDichotomy.Midpoint
import Conjectures.BrownianBuriedPoints.Support

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
open Conjectures.BrownianBuriedPoints
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.FrozenTargets
open Conjectures.BrownianBuriedPoints.MarkedClosureAux.Panel
noncomputable section
namespace Conjectures.BrownianBuriedPoints.SeamAux

def late (f : Ω) (c : ℝ) : Set ℂ := X f '' Icc c 1

def Live (f : Ω) (C : Set ℂ) : Prop :=
  (∃ z ∈ KSet (T f 1), C = DComp f 1 z) ∧ 0 < occMass f 1 C

def Full (f : Ω) : Prop :=
  ∀ C, Live f C → ∀ z ∈ C, ∀ r : ℝ, 0 < r → 0 < occMass f 1 (C ∩ ball z r)

def Old (f : Ω) (c s t : ℝ) : Set ℂ :=
  closure (connectedComponentIn (KSet (T f t) ∩ T f c) (X f s))

def Seen (t : ℝ) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ∀ f, f ∈ A ↔ stopMap2 t.toNNReal f ∈ A

def Alarm (σ : Ω → ℝ) : Prop :=
  (∀ f, σ f ∈ Icc (0 : ℝ) 1) ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → Seen t {f | σ f < t}

def Deep (f : Ω) (s : ℝ) : Prop :=
  ∀ v : ℝ, s < v → v ≤ 1 → X f s ∈ KSet (X f '' Icc s v)

def Known (t : ℝ) (H : Ω → Set ℂ) : Prop :=
  ∀ (Q : Set ℂ), IsClosed Q → ∀ u v : ℝ, t ≤ u → u ≤ v → v ≤ 1 →
    Seen v {f | (H f ∩ Q ∩ (X f '' Icc u v)).Nonempty}

def Rich (f : Ω) (t : ℝ) (G : Set ℂ) : Prop :=
  IsConnected G → G.Nontrivial → (G ∩ (X f '' Ico t 1)).Nonempty →
    ∀ B : Set ℂ, IsCompact B → G ∩ KSet (T f 1) ∩ late f t ⊆ B → ¬ B.Countable

def net (c : ℝ) : Set ℝ := insert c (insert 1 (Icc c 1 ∩ Set.range (fun q : ℚ => (q : ℝ))))

def entry (c : ℝ) (H : ℝ → Ω → Set ℂ) (V : Set ℂ) (f : Ω) : ℝ :=
  sInf (insert 1 {t | t ∈ net c ∧ (H t f ∩ V).Nonempty})

def afterEntry (c : ℝ) (H : ℝ → Ω → Set ℂ) (V : Set ℂ) (r : ℝ) (f : Ω) : Set ℂ :=
  {z | ∀ t ∈ net c, entry c H V f < t → t < r → z ∈ H t f}

def Observed (t : ℝ) (G : Ω → Set ℂ) : Prop :=
  Effros G ∧ (∀ f, IsCompact (G f)) ∧ ∀ f, G (stopMap2 t.toNNReal f) = G f

def Safe (f : Ω) (c s : ℝ) : Prop :=
  IsPreconnected (Old f c s 1) ∧
  ∀ B : Set ℂ, IsCompact B → B.Countable →
    Old f c s 1 ∩ KSet (T f 1) ∩ late f c ⊆ B →
    Disjoint (Old f c s 1) (late f c)

def Bond (Y O : Set ℂ) (x y : ℂ) : Prop :=
  ∃ D : Set ℂ, IsCompact D ∧ IsPreconnected D ∧ D ⊆ Y ∩ O ∧ x ∈ D ∧ y ∈ D

def Chart (Y : Set ℂ) : Prop :=
  ∀ O : Set ℂ, IsOpen O → ∀ x ∈ Y ∩ O,
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Y ∩ ball x r, Bond Y O x y

def Fork (Y : Set ℂ) (b : ℂ) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ b ∈ O ∧ ∃ a : Fin 3 → ℂ,
   (∀ i, a i ≠ b ∧ Bond Y O b (a i)) ∧
   ∀ i j, i ≠ j → ¬ Bond Y (O \ {b}) (a i) (a j)

def RelOpen (E P : Set ℂ) : Prop := ∃ V : Set ℂ, IsOpen V ∧ E ∩ V = P

def Both (E P : Set ℂ) : Prop := RelOpen E P ∧ closure P ∩ E ⊆ P

def FinePart (E U A P : Set ℂ) : Prop :=
  P.Nonempty ∧ Both E P ∧ ∀ a ∈ A, ∃ R : ℝ, 0 < R ∧
   ∀ x ∈ P ∩ ball a R, connectedComponentIn (U ∩ ball a R) x ∩ E ⊆ P

def Ban (E A : Set ℂ) : Prop :=
  ∀ P : Set ℂ, P.Nonempty → RelOpen E P → ∀ L : Set ℂ, IsPreconnected L →
    P ⊆ L → L ⊆ E ∪ A → (L ∩ A).Nonempty → False

def Crowded (S : Set ℂ) (b : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → (S ∩ ball b r).Infinite

def EndAt (Y V : Set ℂ) (a : ℂ) : Prop :=
  ∀ p ∈ V, ∀ r : ℝ, 0 < r → ∃ L : Set ℂ, IsCompact L ∧ IsPreconnected L ∧
     p ∈ L ∧ a ∈ L ∧ L ⊆ V ∪ (Y ∩ ball a r)

structure Span (Y : Set ℂ) (S : Fin 5 → Set ℂ) where
  color : Fin 3 → Fin 5
  inj : Function.Injective color
  bridge : Fin 3 → Set ℂ
  endpoint : Fin 3 → Fin 3 → ℂ
  compact : ∀ j, IsCompact (bridge j)
  conn : ∀ j, IsPreconnected (bridge j)
  inside : ∀ j, bridge j ⊆ Y
  apart : ∀ j k, j ≠ k → Disjoint (bridge j) (bridge k)
  contact : ∀ i j, endpoint i j ∈ bridge j ∩ S (color i)
  distinct : ∀ i h j, i ≠ h → endpoint i j ≠ endpoint h j

private lemma windows_chart {h : ℝ} (hh : 0 < h) (f : Ω) : Chart (T f h) := by
  intro O ho x hx
  obtain ⟨ε, he, hsub⟩ := Metric.isOpen_iff.mp ho x hx.2
  obtain ⟨N, r, hr, hN, hcov, hpath⟩ :=
    peano_local_path_nhds (continuous_X f) hh.le hx.1 he
  refine ⟨r, hr, ?_⟩
  intro y hy
  obtain ⟨γ, hc, hm, h0, h1⟩ := hpath y (hcov hy)
  refine ⟨γ '' I_unit, isCompact_Icc.image_of_continuousOn hc,
    isPreconnected_Icc.image _ hc, hm.image_subset.trans (hN.trans
      (inter_subset_inter_right _ hsub)), ?_, ?_⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩

private def windowsSegment (f : Ω) (h : ℝ) (i : ℚ × ℚ) : Set ℂ :=
  X f '' Icc (max 0 (i.1 : ℝ)) (min h (i.2 : ℝ))

private def windowsBody (f : Ω) (h : ℝ) (J : Finset (ℚ × ℚ)) : Set ℂ :=
  ⋃ i ∈ J, windowsSegment f h i

private lemma windows_sub (f : Ω) (h : ℝ) (J : Finset (ℚ × ℚ)) :
    windowsBody f h J ⊆ T f h := by
  intro z hz
  obtain ⟨i, _, u, hu, rfl⟩ := mem_iUnion₂.mp hz
  exact ⟨u, ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩, rfl⟩

private lemma windows_compact (f : Ω) (h : ℝ) (J : Finset (ℚ × ℚ)) :
    IsCompact (windowsBody f h J) :=
  J.isCompact_biUnion fun _ _ => isCompact_Icc.image (continuous_X f)

private lemma windows_effros (h : ℝ) (J : Finset (ℚ × ℚ)) :
    Effros (fun z : Ω × ℂ => windowsBody z.1 h J) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro U _
    simp [Hit, windowsBody]
  | @insert i J _ ih =>
    have hs : Effros (fun z : Ω × ℂ => windowsSegment z.1 h i) :=
      effros_trace _ _ (g := fun z : Ω × ℂ => X z.1)
        (fun _ => continuous_X_uncurry.comp (continuous_fst.prodMk continuous_const))
    have he (f : Ω) : windowsBody f h (insert i J) =
        windowsSegment f h i ∪ windowsBody f h J := by
      simp only [windowsBody, Finset.set_biUnion_insert]
    simp only [he]
    exact hs.union ih

private lemma windows_cover {f : Ω} {h : ℝ} {D O : Set ℂ}
    (ho : IsOpen O) (hk : IsCompact D) (hs : D ⊆ T f h ∩ O) :
    ∃ J : Finset (ℚ × ℚ), D ⊆ windowsBody f h J ∧
      ∀ i ∈ J, windowsSegment f h i ⊆ O ∧ (D ∩ windowsSegment f h i).Nonempty := by
  classical
  let good := fun i : ℚ × ℚ =>
    windowsSegment f h i ⊆ O ∧ (D ∩ windowsSegment f h i).Nonempty
  let U := fun i : {i // good i} => Ioo (i.val.1 : ℝ) (i.val.2 : ℝ)
  have hpre : Icc (0 : ℝ) h ∩ X f ⁻¹' D ⊆ ⋃ i, U i := by
    rintro t ⟨ht, hD⟩
    obtain ⟨r, hr, hc⟩ := Metric.isOpen_iff.mp (ho.preimage (continuous_X f)) t (hs hD).2
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_self t hr)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_add_of_pos_right t hr)
    have hgood : good (a,b) := by
      constructor
      · rintro z ⟨s, hq, rfl⟩
        apply hc
        rw [mem_ball, Real.dist_eq, abs_lt]
        have h₁ : (a:ℝ) ≤ s := (le_max_right _ _).trans hq.1
        have h₂ : s ≤ (b:ℝ) := hq.2.trans (min_le_right _ _)
        constructor <;> linarith only [ha, hb', h₁, h₂]
      · exact ⟨X f t, hD, t, ⟨max_le ht.1 ha'.le, le_min ht.2 hb.le⟩, rfl⟩
    exact mem_iUnion.mpr ⟨⟨(a,b),hgood⟩, ha', hb⟩
  have hcomp := (isCompact_Icc (a := (0:ℝ)) (b := h)).inter_right
    (hk.isClosed.preimage (continuous_X f))
  obtain ⟨S, hS⟩ := hcomp.elim_finite_subcover U (fun _ => isOpen_Ioo) hpre
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := (hs hz).1
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hS ⟨ht, hz⟩)
    exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_image_of_mem _ hi, t,
      ⟨max_le ht.1 hm.1.le, le_min ht.2 hm.2.le⟩, rfl⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property

private lemma windows_characterize {f : Ω} {h : ℝ} {x y : ℂ} {O : Set ℂ}
    (ho : IsOpen O) :
    Bond (T f h) O x y ↔ ∃ J : Finset (ℚ × ℚ),
      windowsBody f h J ⊆ O ∧ IsPreconnected (windowsBody f h J) ∧
      x ∈ windowsBody f h J ∧ y ∈ windowsBody f h J := by
  constructor
  · rintro ⟨D, hk, hc, hs, hx, hy⟩
    obtain ⟨J, hJ, hh⟩ := windows_cover ho hk hs
    refine ⟨J, iUnion₂_subset (fun i hi => (hh i hi).1), ?_, hJ hx, hJ hy⟩
    apply isPreconnected_of_forall x
    intro z hz
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp hz
    have hp : IsPreconnected (windowsSegment f h i) :=
      isPreconnected_Icc.image _ (continuous_X f).continuousOn
    refine ⟨D ∪ windowsSegment f h i, union_subset hJ ?_, Or.inl hx, Or.inr hm,
      hc.union' (hh i hi).2 hp⟩
    exact fun _ hv => mem_iUnion₂.mpr ⟨i, hi, hv⟩
  · rintro ⟨J, hs, hc, hx, hy⟩
    exact ⟨_, windows_compact f h J, hc, subset_inter (windows_sub _ _ _) hs, hx, hy⟩

private lemma windows_mem (h : ℝ) (J : Finset (ℚ × ℚ))
    {x : Ω × ℂ → ℂ} (hx : Measurable x) :
    MeasurableSet {z : Ω × ℂ | x z ∈ windowsBody z.1 h J} :=
  (measurable_id.prodMk hx) ((windows_effros h J).graph
    (fun z => (windows_compact z.1 h J).isClosed))

private lemma windows_borel (h : ℝ) {U : Ω × ℂ → Set ℂ}
    (ho : ∀ z, IsOpen (U z))
    (hu : ∀ J : Finset (ℚ × ℚ), MeasurableSet {z : Ω × ℂ | windowsBody z.1 h J ⊆ U z})
    {x y : Ω × ℂ → ℂ} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {z : Ω × ℂ | Bond (T z.1 h) (U z) (x z) (y z)} := by
  simp only [windows_characterize (ho _), ofPred_exists]
  exact MeasurableSet.iUnion fun J => (hu J).inter
    (((windows_effros h J).preconnected (fun z => windows_compact z.1 h J)).inter
      ((windows_mem h J hx).inter (windows_mem h J hy)))

private lemma windows_symm {Y O : Set ℂ} {x y : ℂ} (h : Bond Y O x y) :
    Bond Y O y x := by
  obtain ⟨D, hk, hc, hs, hx, hy⟩ := h
  exact ⟨D, hk, hc, hs, hy, hx⟩

private lemma windows_trans {Y O : Set ℂ} {x y z : ℂ} (h : Bond Y O x y)
    (g : Bond Y O y z) : Bond Y O x z := by
  obtain ⟨A, hk, hc, hs, hx, hy⟩ := h
  obtain ⟨B, hk', hc', hs', hy', hz⟩ := g
  exact ⟨A ∪ B, hk.union hk', hc.union y hy hy' hc', union_subset hs hs',
    Or.inl hx, Or.inr hz⟩

private lemma windows_mono {Y O P : Set ℂ} {x y : ℂ} (h : Bond Y O x y)
    (hOP : O ⊆ P) : Bond Y P x y := by
  obtain ⟨D, hk, hc, hs, hx, hy⟩ := h
  exact ⟨D, hk, hc, hs.trans (inter_subset_inter_right _ hOP), hx, hy⟩

private lemma windows_right {Y O : Set ℂ} {x y : ℂ} (h : Bond Y O x y) :
    y ∈ Y ∩ O := by
  obtain ⟨_, _, _, hs, _, hy⟩ := h
  exact hs hy

private lemma windows_access {Y O P : Set ℂ} {a b : ℂ}
    (hc : Chart Y) (hp : IsOpen P) (hb : b ∈ P) (hne : a ≠ b)
    (ha : Bond Y O b a) : ∃ z ∈ Y ∩ (P \ {b}), Bond Y P b z ∧ Bond Y (O \ {b}) a z := by
  obtain ⟨D, hk, hd, hs, hbD, haD⟩ := ha
  obtain ⟨r, hr, hq⟩ := hc P hp b ⟨(hs hbD).1, hb⟩
  obtain ⟨δ, hδ, hm⟩ := exists_between (lt_min hr (dist_pos.mpr hne))
  have hspl : D ⊆ (ball b δ)ᶜ ∪ closedBall b δ := by
    intro x _
    exact or_iff_not_imp_left.mpr fun hn => ball_subset_closedBall (not_not.mp hn)
  obtain ⟨z, ⟨L, hl, hlc, hal, hls, hzl⟩, hz⟩ :=
    MarkedClosureAux.Links.first (isOpen_ball.isClosed_compl) isClosed_closedBall
      hk hspl hd ⟨haD, fun h => (lt_min_iff.mp hm).2.not_ge (mem_closedBall.mp h)⟩
      ⟨b, hbD, mem_closedBall_self hδ.le⟩
  have sub : L ⊆ Y ∩ (O \ {b}) := by
    intro x hx
    have h := hs (hls hx).1
    exact ⟨h.1, h.2, fun e => (hls hx).2 ((mem_singleton_iff.mp e).symm ▸ mem_ball_self hδ)⟩
  have hbond : Bond Y P b z :=
    hq z ⟨(sub hzl).1, closedBall_subset_ball (lt_min_iff.mp hm).1 hz⟩
  exact ⟨z, ⟨(sub hzl).1, (windows_right hbond).2, (sub hzl).2.2⟩, hbond,
    L, hl, hlc, sub, hal, hzl⟩

private def windowsFork (Y O : Set ℂ) (b : ℂ) (a : Fin 3 → ℂ) : Prop :=
  b ∈ O ∧ (∀ i, a i ≠ b ∧ Bond Y O b (a i)) ∧
    ∀ i j, i ≠ j → ¬ Bond Y (O \ {b}) (a i) (a j)

private lemma windows_unique {Y O : Set ℂ} (hc : Chart Y) (ho : IsOpen O)
    {a : Fin 3 → ℂ} : {b | windowsFork Y O b a}.Subsingleton := by
  intro b hb c hc'
  by_contra hne
  have step (i : Fin 3) : Bond Y (O \ {b}) (a i) c ∨ Bond Y (O \ {c}) b (a i) := by
    have hp : b ∈ O \ {c} := ⟨hb.1, notMem_singleton_iff.mpr hne⟩
    obtain ⟨z, _, hz, L, hk, hl, hs, ha, hzl⟩ :=
      windows_access hc (ho.sdiff isClosed_singleton) hp (hb.2.1 i).1 (hb.2.1 i).2
    by_cases hh : c ∈ L
    · exact Or.inl ⟨L, hk, hl, hs, ha, hh⟩
    · have hs' : L ⊆ O \ {c} :=
        subset_sdiff_singleton (fun _ hx => (hs hx).2.1) hh
      exact Or.inr (windows_trans hz ⟨L, hk, hl, subset_inter (hs.trans inter_subset_left) hs',
        hzl, ha⟩)
  have one (i j : Fin 3) (hij : i ≠ j)
      (hi : Bond Y (O \ {b}) (a i) c) (hj : Bond Y (O \ {b}) (a j) c) : False :=
    hb.2.2 i j hij (windows_trans hi (windows_symm hj))
  have two (i j : Fin 3) (hij : i ≠ j)
      (hi : Bond Y (O \ {c}) b (a i)) (hj : Bond Y (O \ {c}) b (a j)) : False :=
    hc'.2.2 i j hij (windows_trans (windows_symm hi) hj)
  rcases step 0 with h | h
  · exact two 1 2 (by decide) ((step 1).resolve_left (one 0 1 (by decide) h))
      ((step 2).resolve_left (one 0 2 (by decide) h))
  · exact one 1 2 (by decide) ((step 1).resolve_right (two 0 1 (by decide) h))
      ((step 2).resolve_right (two 0 2 (by decide) h))

private def windowsMark (f : Ω) (h : ℝ) (q : ℚ) := X f (min h (max 0 (q : ℝ)))

private lemma windows_dense {h : ℝ} (hh : 0 < h) (f : Ω) {O : Set ℂ} {z : ℂ}
    (ho : IsOpen O) (hz : z ∈ T f h ∩ O) :
    ∃ q : ℚ, Bond (T f h) O z (windowsMark f h q) := by
  obtain ⟨r, hr, hx⟩ := windows_chart hh f O ho z hz
  let g := fun u : ℝ => X f (min h (max 0 u))
  have hcont : Continuous g :=
    (continuous_X f).comp (continuous_const.min (continuous_const.max continuous_id))
  have hne : (g ⁻¹' ball z r).Nonempty := by
    obtain ⟨u, hu, rfl⟩ := hz.1
    refine ⟨u, ?_⟩
    change X f (min h (max 0 u)) ∈ ball (X f u) r
    rw [max_eq_right hu.1, min_eq_right hu.2]
    exact mem_ball_self hr
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_ball.preimage hcont) hne
  exact ⟨q, hx _ ⟨⟨min h (max 0 (q:ℝ)), ⟨le_min hh.le (le_max_left _ _), min_le_left _ _⟩, rfl⟩,
    hq⟩⟩

private lemma windows_code {h : ℝ} (hh : 0 < h) (f : Ω) (b : ℂ) :
    Fork (T f h) b ↔ ∃ i : Base, ∃ q : Fin 3 → ℚ,
      windowsFork (T f h) (cell i) b (fun j => windowsMark f h (q j)) := by
  constructor
  · rintro ⟨O, ho, hb, a, ha, hsep⟩
    obtain ⟨i, hi, hsub⟩ := refine_cell ho hb
    have step (j : Fin 3) : ∃ q : ℚ, windowsMark f h q ≠ b ∧
        Bond (T f h) (cell i) b (windowsMark f h q) ∧
        Bond (T f h) (O \ {b}) (a j) (windowsMark f h q) := by
      obtain ⟨z, hz, hzb, hza⟩ :=
        windows_access (windows_chart hh f) (cell_open i) hi (ha j).1 (ha j).2
      obtain ⟨q, hq⟩ := windows_dense hh f ((cell_open i).sdiff isClosed_singleton) hz
      exact ⟨q, notMem_singleton_iff.mp (windows_right hq).2.2,
        windows_trans hzb (windows_mono hq sdiff_subset),
        windows_trans hza (windows_mono hq (sdiff_subset_sdiff hsub Subset.rfl))⟩
    choose q hne hbq haq using step
    refine ⟨i, q, hi, fun j => ⟨hne j,hbq j⟩, ?_⟩
    intro j k hjk h
    exact hsep j k hjk (windows_trans (haq j)
      (windows_trans (windows_mono h (sdiff_subset_sdiff hsub Subset.rfl))
        (windows_symm (haq k))))
  · rintro ⟨i,q,hb,ha,hsep⟩
    exact ⟨cell i, cell_open i, hb, (fun j => windowsMark f h (q j)), ha, hsep⟩

private lemma windows_mark_meas (h : ℝ) (q : ℚ) :
    Measurable (fun z : Ω × ℂ => windowsMark z.1 h q) :=
  (measurable_X_eval _).comp measurable_fst

private lemma windows_avoid (h : ℝ) (i : Base) (J : Finset (ℚ × ℚ)) :
    MeasurableSet {z : Ω × ℂ | windowsBody z.1 h J ⊆ cell i \ {z.2}} := by
  have h : ∀ z : Ω × ℂ, windowsBody z.1 h J ⊆ cell i \ {z.2} ↔
      windowsBody z.1 h J ⊆ cell i ∧ z.2 ∉ windowsBody z.1 h J := by
    intro z
    exact ⟨fun hs => ⟨hs.trans sdiff_subset, fun hx => (hs hx).2 rfl⟩,
      fun hs => subset_sdiff_singleton hs.1 hs.2⟩
  simp only [h, ofPred_and]
  exact ((windows_effros _ J).in_open (fun z => windows_compact z.1 _ J) (cell_open i)).inter
    (windows_mem _ J measurable_snd).compl

private lemma windows_at_meas (h : ℝ) (i : Base) (q : Fin 3 → ℚ) :
    MeasurableSet {z : Ω × ℂ |
      windowsFork (T z.1 h) (cell i) z.2 (fun j => windowsMark z.1 h (q j))} := by
  have hpos (j : Fin 3) : MeasurableSet {z : Ω × ℂ |
      windowsMark z.1 h (q j) ≠ z.2 ∧ Bond (T z.1 h) (cell i) z.2
        (windowsMark z.1 h (q j))} := by
    have hne := (measurableSet_eq_fun (windows_mark_meas h (q j)) measurable_snd).compl
    rw [ofPred_and]
    exact hne.inter <| windows_borel h (U := fun _ => cell i) (fun _ => cell_open i)
      (fun J => (windows_effros h J).in_open (fun z => windows_compact z.1 h J) (cell_open i))
      measurable_snd (windows_mark_meas h (q j))
  have hneg (j k : Fin 3) : MeasurableSet {z : Ω × ℂ |
      j ≠ k → ¬Bond (T z.1 h) (cell i \ {z.2})
        (windowsMark z.1 h (q j)) (windowsMark z.1 h (q k))} := by
    apply (MeasurableSet.const (j ≠ k)).imp
    exact (windows_borel h (U := fun z => cell i \ {z.2})
      (fun _ => (cell_open i).sdiff isClosed_singleton) (windows_avoid h i)
      (windows_mark_meas h (q j)) (windows_mark_meas h (q k))).compl
  unfold windowsFork
  rw [ofPred_and]
  refine MeasurableSet.inter (measurable_snd (cell_open i).measurableSet) ?_
  rw [ofPred_and, ofPred_forall, ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter hpos) (MeasurableSet.iInter ?_)
  intro j
  rw [ofPred_forall]
  exact MeasurableSet.iInter (hneg j)

theorem window_data {h : ℝ} (hh : 0 < h) :
    (∀ f : Ω, Chart (T f h)) ∧
    MeasurableSet {z : Ω × ℂ | Fork (T z.1 h) z.2} ∧
    ∀ f : Ω, {b : ℂ | Fork (T f h) b}.Countable := by
  refine ⟨windows_chart hh, ?_, ?_⟩
  · simp only [windows_code hh, ofPred_exists]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion (windows_at_meas h i)
  · intro f
    simp only [windows_code hh, ofPred_exists]
    exact countable_iUnion fun i => countable_iUnion fun _ =>
      (windows_unique (windows_chart hh f) (cell_open i)).countable

private lemma avoid_bond {Y O Y' O' : Set ℂ} {x y : ℂ} {e : ℂ → ℂ}
    (he : Continuous e) (hY : MapsTo e Y Y') (hO : MapsTo e O O')
    (h : Bond Y O x y) : Bond Y' O' (e x) (e y) := by
  obtain ⟨D,hk,hp,hs,hx,hy⟩ := h
  refine ⟨e '' D, hk.image he, hp.image e he.continuousOn, ?_,
    mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hY (hs hz).1, hO (hs hz).2⟩

private lemma avoid_chart (e : ℂ ≃ᵢ ℂ) {Y : Set ℂ} (h : Chart Y) : Chart (e '' Y) := by
  rintro O ho _ ⟨⟨x,hx,rfl⟩, hxo⟩
  obtain ⟨r,hr,hb⟩ := h (e ⁻¹' O) (ho.preimage e.continuous) x ⟨hx,hxo⟩
  refine ⟨r,hr,?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩, hxy⟩
  apply avoid_bond e.continuous (mapsTo_image e Y) (show MapsTo e (e ⁻¹' O) O from fun _ he => he)
  apply hb
  exact ⟨hy, by simpa only [mem_ball, e.dist_eq] using hxy⟩

private lemma avoid_fork (e : ℂ ≃ᵢ ℂ) {Y : Set ℂ} {b : ℂ}
    (h : Fork (e '' Y) (e b)) : Fork Y b := by
  obtain ⟨O,ho,hb,a,ha,hsep⟩ := h
  refine ⟨e ⁻¹' O, ho.preimage e.continuous, hb, fun i => e.symm (a i), ?_, ?_⟩
  · have hY : MapsTo e.symm (e '' Y) Y := by
      rintro _ ⟨x,hx,rfl⟩
      simpa only [e.symm_apply_apply] using hx
    have hO : MapsTo e.symm O (e ⁻¹' O) := by
      intro x hx
      simpa only [mem_preimage, e.apply_symm_apply] using hx
    intro i
    refine ⟨fun hi => (ha i).1 ?_, ?_⟩
    · simpa only [e.apply_symm_apply] using congrArg e hi
    · simpa only [e.symm_apply_apply] using
        (avoid_bond e.symm.continuous hY hO (ha i).2)
  · intro i j hij h
    have hO : MapsTo e ((e ⁻¹' O) \ {b}) (O \ {e b}) :=
      fun _ hx => ⟨hx.1, fun hy => hx.2 (e.injective hy)⟩
    apply hsep i j hij
    simpa only [e.apply_symm_apply] using
      (avoid_bond e.continuous (mapsTo_image e Y) hO h)

private lemma avoid_late (f : Ω) {c : ℝ} (hc : 0 ≤ c) :
    late f c = (IsometryEquiv.addLeft (X f c)) '' T (shiftMap2 c.toNNReal f) (1-c) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htc := sub_nonneg.mpr ht.1
    refine ⟨_, ⟨t-c, ⟨htc, by linarith only [ht.2]⟩, rfl⟩, ?_⟩
    change X f c + X (shiftMap2 c.toNNReal f) (t-c) = X f t
    rw [X_shiftMap2 _ _ htc, Real.coe_toNNReal _ hc, add_sub_cancel, add_sub_cancel]
  · rintro _ ⟨_, ⟨t,ht,rfl⟩, rfl⟩
    refine ⟨c+t, ⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2]⟩, ?_⟩
    change X f (c+t) = X f c + X (shiftMap2 c.toNNReal f) t
    rw [X_shiftMap2 _ _ ht.1, Real.coe_toNNReal _ hc, add_sub_cancel]

private lemma avoid_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ g ∂P.prod P, X g 0 ∈ KSet (T g d) := by
  let u : ℝ≥0 := ⟨d,hd.le⟩
  have hu : u ≠ 0 := ne_of_gt (show 0 < u from hd)
  have hb := RootAux.buried hB (t := 0) ⟨le_rfl,zero_lt_one⟩
  filter_upwards [(measurePreserving_scaleMap2 hB hu).quasiMeasurePreserving.ae hb] with g hg
  have hp : (Real.sqrt (u:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  let e := Homeomorph.mulLeft₀ (Real.sqrt (u:ℝ) : ℂ) hp
  have he (t : ℝ) (ht : 0 ≤ t) : e (X (scaleMap2 u g) t) = X g ((u:ℝ) * t) := by
    change (Real.sqrt (u:ℝ) : ℂ) * X (scaleMap2 u g) t = _
    rw [X_scaleMap2 _ _ ht, mul_inv_cancel_left₀ hp]
  have hm : MapsTo e (T (scaleMap2 u g) 1) (T g d) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(u:ℝ)*t, ⟨mul_nonneg hd.le ht.1, mul_le_of_le_one_right hd.le ht.2⟩,
      (he t ht.1).symm⟩
  have hi := RootAux.map_buried e hm hg
  rw [he 0 le_rfl, mul_zero] at hi
  exact hi

private lemma avoid_center {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᵐ f ∂P.prod P, X f c ∈ KSet (late f c) := by
  have hb := avoid_zero hB (sub_pos.mpr hc1)
  filter_upwards [(measurePreserving_shiftMap2 hB c.toNNReal).quasiMeasurePreserving.ae hb] with f hf
  rw [avoid_late f hc.le]
  let e := IsometryEquiv.addLeft (X f c)
  have hi := RootAux.map_buried e.toHomeomorph
    (A := T (shiftMap2 c.toNNReal f) (1-c)) (mapsTo_image e _) hf
  have hx : e (X (shiftMap2 c.toNNReal f) 0) = X f c := by
    change X f c + X (shiftMap2 c.toNNReal f) 0 = X f c
    rw [X_shiftMap2 _ _ le_rfl, Real.coe_toNNReal _ hc.le, add_zero, sub_self, add_zero]
  change e (X (shiftMap2 c.toNNReal f) 0) ∈ KSet (e '' T (shiftMap2 c.toNNReal f) (1-c)) at hi
  rw [hx] at hi
  exact hi

private lemma avoid_past_label {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ g ∂(P.prod P).map (stopMap2 c.toNNReal), X g c + z ∉ T g c := by
  have hm : MeasurableSet {g : Ω | X g c + z ∈ T g c} :=
    (measurableSet_trace_Icc 0 c hc.le).preimage
      (measurable_id.prodMk ((measurable_X_eval c).add measurable_const))
  apply (ae_map_iff (measurable_stopMap2 _).aemeasurable hm.compl).mpr
  have ha := ClockFoundation.avoidsLabel_ae (Y := fun _ => -z) hB measurable_const
    (show (0:ℝ) ≤ 0 from le_rfl)
  have hp := measurePreserving_revFull2 hB.toIsPreBrownianReal c.toNNReal
  filter_upwards [hp.quasiMeasurePreserving.ae ha] with f hf
  rintro ⟨t,ht,he⟩
  have hc' := Real.coe_toNNReal c hc.le
  rw [X_stopMap2_of_le _ _ (ht.2.trans hc'.ge),
    X_stopMap2_of_le _ _ hc'.ge] at he
  have htc : t < c := ht.2.lt_of_ne fun e => hz (by
    subst t
    exact (add_left_cancel (show X f c + z = X f c + 0 by rw [add_zero, ← he])))
  apply hf (c-t) (sub_pos.mpr htc)
  change X (revFull2 c.toNNReal f) (c-t) = -z
  rw [X_revFull2_of_le _ _ (sub_nonneg.mpr ht.2)
    ((sub_le_self _ ht.1).trans hc'.ge), hc', sub_sub_cancel, he]
  abel

private def avoidBad (c : ℝ) : Set (Ω × Ω) :=
  {p | ∃ z : ℂ, z ≠ 0 ∧ Fork (T p.1 (1-c)) z ∧ X p.2 c + z ∈ T p.2 c}

private lemma avoid_prod {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (P.prod P).prod ((P.prod P).map (stopMap2 c.toNNReal)) (avoidBad c) = 0 := by
  let ν := (P.prod P).map (stopMap2 c.toNNReal)
  obtain ⟨_,hgraph,hct⟩ := window_data (sub_pos.mpr hc1)
  have hbad : NullMeasurableSet (avoidBad c) ((P.prod P).prod ν) := by
    let S : Set ((Ω × Ω) × ℂ) := {p | p.2 ≠ 0 ∧ Fork (T p.1.1 (1-c)) p.2 ∧
      X p.1.2 c + p.2 ∈ T p.1.2 c}
    have hm : MeasurableSet S := by
      have hm1 : Measurable (fun p : (Ω × Ω) × ℂ => p.1.1) := measurable_fst.fst
      have hm2 : Measurable (fun p : (Ω × Ω) × ℂ => p.1.2) := measurable_fst.snd
      exact (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        ((hgraph.preimage (hm1.prodMk measurable_snd)).inter
          ((measurableSet_trace_Icc 0 c hc.le).preimage
            (hm2.prodMk (((measurable_X_eval c).comp hm2).add measurable_snd))))
    have : StandardBorelSpace Ω := inferInstance
    exact null_projection _ hm
  rw [Measure.prod_apply₀ hbad]
  have hs (g : Ω) : ν (Prod.mk g ⁻¹' avoidBad c) = 0 := by
    have hh : ∀ᵐ f ∂ν, ∀ z ∈ {z : ℂ | Fork (T g (1-c)) z}, z ≠ 0 → X f c + z ∉ T f c := by
      apply (ae_ball_iff (hct g)).mpr
      intro z _
      by_cases hz : z = 0
      · exact Eventually.of_forall fun _ h => (h hz).elim
      · exact (avoid_past_label hB hc hz).mono fun _ h _ => h
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hh] with f hf
    rintro ⟨z,hz,hfork,hin⟩
    exact hf z hfork hz hin
  simp only [hs, lintegral_zero]

private lemma avoid_pair {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᵐ f ∂P.prod P, (shiftMap2 c.toNNReal f,stopMap2 c.toNNReal f) ∉ avoidBad c := by
  let B := fun f : Ω => (stopMap2 c.toNNReal f,shiftMap2 c.toNNReal f)
  have hm : Measurable B := (measurable_stopMap2 _).prodMk (measurable_shiftMap2 _)
  have he : (P.prod P).map (Prod.swap ∘ B) (avoidBad c) = 0 := by
    rw [← Measure.map_map measurable_swap hm]
    unfold B
    rw [map_stopMap2_shiftMap2 hB.toIsPreBrownianReal, Measure.prod_swap]
    exact avoid_prod hB hc hc1
  exact ae_of_ae_map (measurable_swap.comp hm).aemeasurable (measure_eq_zero_iff_ae_notMem.mp he)

theorem avoid_forks {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᵐ f ∂P.prod P, Chart (late f c) ∧ X f c ∈ KSet (late f c) ∧
      X f 1 ∉ T f c ∧
      ∀ b ∈ T f c ∩ late f c, b ≠ X f c → ¬ Fork (late f c) b := by
  filter_upwards [avoid_center hB.toIsPreBrownianReal hc hc1,
    ae_point_notMem_past hB.toIsPreBrownianReal le_rfl hc.le hc1,
    avoid_pair hB hc hc1] with f hcenter hend hpair
  refine ⟨?_,hcenter,hend,?_⟩
  · rw [avoid_late f hc.le]
    exact avoid_chart _ ((window_data (sub_pos.mpr hc1)).1 _)
  · rw [avoid_late f hc.le]
    rintro _ ⟨hy,⟨z,_,rfl⟩⟩ hne hfork
    have hz : z ≠ 0 := by
      intro he
      apply hne
      change X f c + z = X f c
      rw [he,add_zero]
    apply hpair
    refine ⟨z,hz,avoid_fork _ hfork,?_⟩
    change X (stopMap2 c.toNNReal f) c + z ∈ T (stopMap2 c.toNNReal f) c
    obtain ⟨t, ht, h⟩ := hy
    have hu := (Real.coe_toNNReal c hc.le).ge
    exact ⟨t,ht,by rw [X_stopMap2_of_le _ _ (ht.2.trans hu),
      X_stopMap2_of_le _ _ hu]; exact h⟩

private lemma samples_cover (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ → Prop) (hR : MeasurableSet {p : Ω × ℝ | R p.1 p.2}) :
    ∃ a : ℕ → ℝ, ∀ᵐ f ∂μ, ∀ᵐ t ∂(volume : Measure ℝ),
      R f t → ∃ n, R f (a n) := by
  obtain ⟨a, ha⟩ := CatalogueProof.maximalSections μ R hR
  refine ⟨a, (Measure.ae_ae_comm (p := fun f t => R f t → ∃ n, R f (a n)) ?_).mpr
    (Eventually.of_forall ha)⟩
  have hm : MeasurableSet {f | ∃ n, R f (a n)} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurable_prodMk_right hR
  exact hR.imp (measurable_fst hm)

private lemma samples_close (K : Set ℂ) (x : ℂ) (hx : x ∈ K) :
    closure (connectedComponentIn K x) ∩ K = connectedComponentIn K x := by
  have sub : connectedComponentIn K x ⊆ closure (connectedComponentIn K x) ∩ K :=
    subset_inter subset_closure (connectedComponentIn_subset K x)
  exact Subset.antisymm
    ((isPreconnected_connectedComponentIn.subset_closure sub inter_subset_left).subset_connectedComponentIn
      (sub (mem_connectedComponentIn hx)) inter_subset_right) sub

theorem choose_samples {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ S : Set ℝ, S.Countable ∧ S ⊆ Ioo 0 c ∧
      ∀ᵐ f ∂P.prod P, ∀ C : Set ℂ, Live f C → ∀ V : Set ℂ, IsOpen V →
        0 < occMass f c (C ∩ V) → ∃ s ∈ S, X f s ∈ C ∩ V := by
  classical
  obtain ⟨H, hK, hE, hH⟩ := CatalogueProof.catalogue (P.prod P)
  let I := ℕ × ↥(TopologicalSpace.countableBasis ℂ)
  have : Countable ↥(TopologicalSpace.countableBasis ℂ) :=
    (TopologicalSpace.countable_countableBasis ℂ).to_subtype
  let R := fun (i : I) (f : Ω) (t : ℝ) => t ∈ Ioo 0 c ∧ X f t ∈ H i.1 f ∩ i.2.val
  have hm : ∀ i : I, MeasurableSet {p : Ω × ℝ | R i p.1 p.2} := by
    intro i
    have hu := (TopologicalSpace.isBasis_countableBasis ℂ).isOpen i.2.property
    exact (measurable_snd measurableSet_Ioo).inter
      (((measurable_fst.prodMk measurable_X_uncurry)
        ((hE i.1).graph fun f => (hK i.1 f).isClosed)).inter (measurable_X_uncurry hu.measurableSet))
  choose a ha using fun i => samples_cover (P.prod P) (R i) (hm i)
  let S := Ioo 0 c ∩ ⋃ i, range (a i)
  have hS : S.Countable :=
    (countable_iUnion fun i => countable_range (a i)).mono inter_subset_right
  have hb : ∀ᵐ f ∂P.prod P, ∀ s ∈ S, X f s ∈ KSet (T f 1) :=
    (ae_ball_iff hS).mpr fun s hs =>
      RootAux.buried hB.toIsPreBrownianReal ⟨hs.1.1.le, hs.1.2.trans hc1⟩
  refine ⟨S, hS, inter_subset_left, ?_⟩
  filter_upwards [hH, hb, ae_all_iff.mpr ha] with f hcat hbury hhit
  rintro C ⟨⟨x, hx, rfl⟩, hpos⟩ V hV hmass
  have eqc : closure (DComp f 1 x) ∩ KSet (T f 1) = DComp f 1 x := samples_close _ x hx
  obtain ⟨j, hj⟩ := (hcat (closure (DComp f 1 x))
    ⟨x, subset_closure (mem_connectedComponentIn hx)⟩).mpr ⟨x, hx, rfl, eqc, hpos⟩
  have ht : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 c → t ∈ Ioo 0 c := by
    filter_upwards [Ioo_ae_eq_Icc (a := (0:ℝ)) (b := c)] with t h
    exact h.mpr
  have _ := hc
  change 0 < volume {s | s ∈ Icc 0 c ∧ X f s ∈ DComp f 1 x ∩ V} at hmass
  obtain ⟨s, ⟨hs, hsC, hsV⟩, hs', hall⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hmass.ne'
      (ae_restrict_of_ae (ht.and (ae_all_iff.mpr hhit)))
  obtain ⟨U, hU, hu, huv⟩ :=
    (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hsV hV
  let i : I := (j, ⟨U, hU⟩)
  have hj' : X f s ∈ H j f := hj.symm ▸ subset_closure hsC
  obtain ⟨n, hn, hnH, hnU⟩ := hall i ⟨hs' hs, hj', hu⟩
  have hmS : a i n ∈ S := ⟨hn, mem_iUnion.mpr ⟨i, mem_range_self n⟩⟩
  refine ⟨_, hmS, ?_, huv hnU⟩
  exact eqc ▸ (show X f (a i n) ∈ closure (DComp f 1 x) ∩ KSet (T f 1) from
    ⟨hj ▸ (show X f (a i n) ∈ H j f from hnH), hbury _ hmS⟩)

private lemma restart_meas {σ : Ω → ℝ} (h : Alarm σ) : Measurable σ := by
  apply measurable_of_Iio
  intro t
  by_cases ht : 0 < t
  · by_cases ht' : t ≤ 1
    · exact (h.2 t ht ht').1
    · have hU : σ ⁻¹' Iio t = univ := by
        exact eq_univ_of_forall fun f => (h.1 f).2.trans_lt (lt_of_not_ge ht')
      rw [hU]
      exact MeasurableSet.univ
  · have hE : σ ⁻¹' Iio t = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun f hf => ht ((h.1 f).1.trans_lt hf)
    rw [hE]
    exact MeasurableSet.empty

private lemma restart_stop_eq {t : ℝ} (ht : 0 ≤ t) {f g : Ω}
    (h : EqOn (X f) (X g) (Icc 0 t)) :
    stopMap2 t.toNNReal f = stopMap2 t.toNNReal g := by
  have he (a : ℝ≥0) : X f ((min a t.toNNReal : ℝ≥0) : ℝ) = X g ((min a t.toNNReal : ℝ≥0) : ℝ) := by
    apply h
    exact ⟨(min a t.toNNReal).2, by
      calc
        ((min a t.toNNReal : ℝ≥0) : ℝ) ≤ (t.toNNReal : ℝ) := min_le_right _ _
        _ = t := Real.coe_toNNReal _ ht⟩
  apply Prod.ext
  · apply ContinuousMap.ext
    intro a
    have h := he a
    unfold X at h
    rw [Real.toNNReal_coe] at h
    change f.1 (min a t.toNNReal) = g.1 (min a t.toNNReal)
    simpa using congrArg Complex.re h
  · apply ContinuousMap.ext
    intro a
    have h := he a
    unfold X at h
    rw [Real.toNNReal_coe] at h
    change f.2 (min a t.toNNReal) = g.2 (min a t.toNNReal)
    simpa using congrArg Complex.im h

private lemma restart_delay {σ : Ω → ℝ} (h : Alarm σ) {d : ℝ} (hd : 0 < d) :
    ClockFoundation.Past (fun f => σ f + d) univ := by
  refine ⟨fun f => add_nonneg (h.1 f).1 hd.le, MeasurableSet.univ, ?_⟩
  intro t _ht
  refine ⟨measurableSet_le ((restart_meas h).add_const d) measurable_const, ?_⟩
  intro f g he ht
  refine ⟨?_, Iff.rfl⟩
  change σ f + d ≤ t at ht
  change σ g + d ≤ t
  by_contra! hgt
  obtain ⟨r, hr, hr'⟩ := exists_between
    (show t - d < min t (σ g) from lt_min (sub_lt_self _ hd) (by linarith only [hgt]))
  have hfr : σ f < r := by linarith only [hr, ht]
  have hr0 := (h.1 f).1.trans_lt hfr
  have hr1 := (lt_min_iff.mp hr').2.le.trans (h.1 g).2
  have hfg := restart_stop_eq hr0.le (he.mono (Icc_subset_Icc_right (lt_min_iff.mp hr').1.le))
  have hrule := (h.2 r hr0 hr1).2
  have hgr : σ g < r := (hrule g).mpr (by rw [← hfg]; exact (hrule f).mp hfr)
  exact (lt_min_iff.mp hr').2.not_ge hgr.le

private lemma restart_shift_cont :
    Continuous (fun p : ℝ≥0 × Ω => shiftMap2 p.1 p.2) := by
  have hm : Continuous (fun p : ℝ≥0 × F => shiftMap p.1 p.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (ℝ≥0 × F) × ℝ≥0 =>
      x.1.2 (x.1.1 + x.2) - x.1.2 x.1.1)
    fun_prop
  exact (hm.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (hm.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

private def restart_tail (σ : Ω → ℝ) (f : Ω) : Ω :=
  shiftMap2 (σ f).toNNReal f

private lemma restart_tail_meas {σ : Ω → ℝ} (h : Measurable σ) :
    Measurable (restart_tail σ) :=
  restart_shift_cont.measurable.comp
    ((measurable_real_toNNReal.comp h).prodMk measurable_id)

private lemma restart_shift_paste (s : ℝ≥0) (f g : Ω) (hg : X g 0 = 0) :
    shiftMap2 s (FiniteContactAux.paste s f g) = g := by
  have h (t : ℝ≥0) : X (shiftMap2 s (FiniteContactAux.paste s f g)) t = X g t := by
    rw [X_shiftMap2 (t := (t : ℝ)) s _ t.2,
      FiniteContactAux.X_paste_after (u := (t : ℝ)) t.2 _ _ hg,
      FiniteContactAux.X_paste_before le_rfl, add_sub_cancel_left]
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    simpa [X] using congrArg Complex.re (h t)
  · apply ContinuousMap.ext
    intro t
    simpa [X] using congrArg Complex.im (h t)

private lemma restart_past_law {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {σ : Ω → ℝ} (hp : ClockFoundation.Past σ univ) :
    MeasurePreserving (restart_tail σ) (P.prod P) (P.prod P) := by
  have hm := restart_tail_meas hp.meas
  refine ⟨hm, ?_⟩
  let μ := P.prod P
  let J (p : Ω × Ω) := ClockFoundation.spliceAt σ p.1 p.2
  have hJ : MeasurePreserving J (μ.prod μ) μ := hp.law hb
  have hS : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  calc
    μ.map (restart_tail σ) = (μ.prod μ).map (restart_tail σ ∘ J) := by
      rw [← Measure.map_map hm hJ.measurable, hJ.map_eq]
    _ = (μ.prod μ).map Prod.snd := by
      apply Measure.map_congr
      filter_upwards [hS.quasiMeasurePreserving.ae
        (AvoidanceRotationalTube.ae_X_zero hb)] with p hg
      change shiftMap2 (σ (ClockFoundation.spliceAt σ p.1 p.2)).toNNReal
        (ClockFoundation.spliceAt σ p.1 p.2) = p.2
      rw [(hp.prefix_eq p.1 p.2).1]
      exact restart_shift_paste _ _ _ hg
    _ = μ := hS.map_eq

private def restart_eps (n : ℕ) := 1/((n : ℝ)+1)

private lemma restart_cont_const (s : ℝ) (f : Ω) :
    Continuous (fun d : ℝ => shiftMap2 (s + d).toNNReal f) :=
  restart_shift_cont.comp
    ((continuous_real_toNNReal.comp (continuous_const.add continuous_id)).prodMk continuous_const)

private lemma restart_conv (σ : Ω → ℝ) (f : Ω) :
    Tendsto (fun n => restart_tail (fun g => σ g + restart_eps n) f)
      atTop (𝓝 (restart_tail σ f)) := by
  have hu : Tendsto restart_eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he := ((restart_cont_const (σ f) f).tendsto 0).comp hu
  rw [add_zero] at he
  exact he

private lemma restart_mp_limit {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    [HasOuterApproxClosed A] [BorelSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {G : ℕ → A → A} {g : A → A}
    (hG : ∀ n, MeasurePreserving (G n) μ μ) (hm : Measurable g)
    (ht : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    MeasurePreserving g μ μ := by
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
  rw [integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable]
  have hd : Tendsto (fun n => ∫ x, φ (G n x) ∂μ) atTop (𝓝 (∫ x, φ (g x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => φ (G n x))
      (f := fun x => φ (g x)) (fun _ => ‖φ‖) ?_ (integrable_const _) ?_ ?_
    · exact fun n => (φ.continuous.measurable.comp (hG n).measurable).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun x => φ.norm_coe_le_norm (G n x)
    · exact Eventually.of_forall fun x => (φ.continuous.tendsto _).comp (ht x)
  have hE (n : ℕ) : (∫ x, φ (G n x) ∂μ) = ∫ x, φ x ∂μ := by
    rw [← integral_map (hG n).measurable.aemeasurable φ.continuous.aestronglyMeasurable,
      (hG n).map_eq]
  simp only [hE] at hd
  exact tendsto_nhds_unique hd tendsto_const_nhds

private lemma restart_law {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {σ : Ω → ℝ} (hs : Alarm σ) :
    MeasurePreserving (restart_tail σ) (P.prod P) (P.prod P) := by
  refine restart_mp_limit (G := fun n => restart_tail (fun f => σ f + restart_eps n))
    ?_ (restart_tail_meas (restart_meas hs)) (restart_conv σ)
  intro n
  exact restart_past_law hb (restart_delay hs (d := restart_eps n) Nat.one_div_pos_of_nat)

private lemma restart_bury {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ f ∂P.prod P, X f 0 ∈ KSet (T f h) := by
  have h' := (Real.toNNReal_pos.mpr hh).ne'
  have he : (Real.sqrt h : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  let e := Homeomorph.mulLeft₀ (Real.sqrt h : ℂ) he
  filter_upwards [(measurePreserving_scaleMap2 hb h').quasiMeasurePreserving.ae
    (RootAux.buried hb (t := 0) ⟨le_rfl, zero_lt_one⟩)] with f hf
  have heq (t : ℝ) (ht : 0 ≤ t) : e (X (scaleMap2 h.toNNReal f) t) = X f (h*t) := by
    change (Real.sqrt h : ℂ) * X (scaleMap2 h.toNNReal f) t = _
    rw [X_scaleMap2 _ _ ht, Real.coe_toNNReal _ hh.le, mul_inv_cancel_left₀ he]
  have hmap : MapsTo e (T (scaleMap2 h.toNNReal f) 1) (T f h) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨h*t, ⟨mul_nonneg hh.le ht.1, mul_le_of_le_one_right hh.le ht.2⟩,
      (heq t ht.1).symm⟩
  simpa only [heq 0 le_rfl, mul_zero] using (RootAux.map_buried e hmap hf)

theorem deep_alarm {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {σ : Ω → ℝ} (hσ : Alarm σ) :
    ∀ᵐ f ∂P.prod P, Deep f (σ f) := by
  have hb := hB.toIsPreBrownianReal
  have hs := restart_law hb hσ
  have h (n : ℕ) : ∀ᵐ f ∂P.prod P,
      X (restart_tail σ f) 0 ∈ KSet (T (restart_tail σ f) (restart_eps n)) :=
    hs.quasiMeasurePreserving.ae (restart_bury hb Nat.one_div_pos_of_nat)
  filter_upwards [ae_all_iff.mpr h] with f hf
  intro v hv _
  have ht : Tendsto restart_eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hv))).exists
  let e := Homeomorph.addLeft (X f (σ f))
  have heq (t : ℝ) (ht : 0 ≤ t) :
      e (X (restart_tail σ f) t) = X f (σ f + t) := by
    change X f (σ f) + X (shiftMap2 (σ f).toNNReal f) t = _
    rw [X_shiftMap2 _ _ ht, Real.coe_toNNReal _ (hσ.1 f).1, add_sub_cancel]
  have hmap : MapsTo e (T (restart_tail σ f) (restart_eps n)) (X f '' Icc (σ f) v) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨σ f + t, ⟨le_add_of_nonneg_right ht.1, by linarith only [ht.2, hn]⟩,
      (heq t ht.1).symm⟩
  simpa only [heq 0 le_rfl, add_zero] using (RootAux.map_buried e hmap (hf n))

private def perfectTimes (r : ℝ) (G : Ω → Set ℂ) (Q : Set ℂ) (f : Ω) : Set ℝ :=
  insert 1 (Icc r 1 ∩ X f ⁻¹' (G f ∩ Q))

private def perfectFirst (r : ℝ) (G : Ω → Set ℂ) (Q : Set ℂ) (f : Ω) :=
  sInf (perfectTimes r G Q f)

private lemma perfectBelow {r : ℝ} (hr1 : r < 1) (G : Ω → Set ℂ)
    (Q : Set ℂ) (f : Ω) : r ∈ lowerBounds (perfectTimes r G Q f) := by
  intro s hs
  rcases hs with rfl | hs
  · exact hr1.le
  · exact hs.1.1

private lemma perfectStop {u t : ℝ} (hut : u ≤ t) (f : Ω) :
    stopMap2 u.toNNReal (stopMap2 t.toNNReal f) = stopMap2 u.toNNReal f := by
  apply Prod.ext
  · apply ContinuousMap.ext
    intro x
    change f.1 (min (min x u.toNNReal) t.toNNReal) = f.1 (min x u.toNNReal)
    rw [min_eq_left ((min_le_right _ _).trans (Real.toNNReal_mono hut))]
  · apply ContinuousMap.ext
    intro x
    change f.2 (min (min x u.toNNReal) t.toNNReal) = f.2 (min x u.toNNReal)
    rw [min_eq_left ((min_le_right _ _).trans (Real.toNNReal_mono hut))]

private lemma perfectSeen {u t : ℝ} (hut : u ≤ t) {E : Set Ω} (h : Seen u E) :
    Seen t E := by
  refine ⟨h.1, ?_⟩
  intro f
  exact (h.2 f).trans ((h.2 (stopMap2 t.toNNReal f)).trans
    (by rw [perfectStop hut])).symm

private lemma perfectAlarm {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {G : Ω → Set ℂ}
    (hG : Known r G) {Q : Set ℂ} (hQ : IsClosed Q) :
    Alarm (perfectFirst r G Q) := by
  constructor
  · intro f
    have hl := perfectBelow hr1 G Q f
    have hm : (1:ℝ) ∈ perfectTimes r G Q f := mem_insert _ _
    exact ⟨hr.trans (le_csInf ⟨1,hm⟩ hl), csInf_le ⟨r,hl⟩ hm⟩
  intro t _ ht
  let J := {q : ℚ // r ≤ (q:ℝ) ∧ (q:ℝ) < t}
  let E := fun q : J => {f : Ω | (G f ∩ Q ∩ (X f '' Icc r (q.1:ℝ))).Nonempty}
  have he : ∀ q : J, Seen t (E q) := fun q =>
    perfectSeen q.2.2.le (hG Q hQ r q.1 le_rfl q.2.1 (q.2.2.le.trans ht))
  have hu : {f | perfectFirst r G Q f < t} = ⋃ q : J, E q := by
    ext f
    have hne : (perfectTimes r G Q f).Nonempty := ⟨1,mem_insert _ _⟩
    rw [mem_ofPred_eq, perfectFirst, csInf_lt_iff ⟨r, perfectBelow hr1 G Q f⟩ hne,
      mem_iUnion]
    constructor
    · rintro ⟨s, hs, hst⟩
      have hs' := (Set.mem_insert_iff.mp hs).resolve_left (ne_of_lt (hst.trans_le ht))
      obtain ⟨q,hq,hqt⟩ := exists_rat_btwn hst
      exact ⟨⟨q, hs'.1.1.trans hq.le, hqt⟩, X f s, hs'.2, s, ⟨hs'.1.1,hq.le⟩, rfl⟩
    · rintro ⟨q, _, hx, s, hs, rfl⟩
      have hst := hs.2.trans_lt q.2.2
      exact ⟨s, Or.inr ⟨⟨hs.1, hst.le.trans ht⟩,hx⟩, hst⟩
  rw [hu]
  refine ⟨MeasurableSet.iUnion fun q => (he q).1, ?_⟩
  intro f
  rw [mem_iUnion, mem_iUnion]
  exact exists_congr fun q => (he q).2 f

private lemma perfectRealize {r : ℝ} (hr1 : r < 1) {G : Ω → Set ℂ} {f : Ω}
    (hG : IsClosed (G f)) {Q : Set ℂ} (hQ : IsClosed Q)
    {u : ℝ} (hu : u ∈ Ico r 1) (hit : X f u ∈ G f ∩ Q) :
    perfectFirst r G Q f ∈ Ico r 1 ∧ X f (perfectFirst r G Q f) ∈ G f ∩ Q := by
  have hm : u ∈ perfectTimes r G Q f := Or.inr ⟨⟨hu.1, hu.2.le⟩,hit⟩
  have hclosed : IsClosed (perfectTimes r G Q f) := by
    rw [perfectTimes, insert_eq]
    exact isClosed_singleton.union (isClosed_Icc.inter ((hG.inter hQ).preimage (continuous_X f)))
  have hl : BddBelow (perfectTimes r G Q f) := ⟨r, perfectBelow hr1 G Q f⟩
  have ht : perfectFirst r G Q f < 1 := (csInf_le hl hm).trans_lt hu.2
  have he := (Set.mem_insert_iff.mp (hclosed.csInf_mem ⟨u,hm⟩ hl)).resolve_left ht.ne
  exact ⟨⟨he.1.1, ht⟩, he.2⟩

private lemma perfectOther {G Y : Set ℂ} {x : ℂ} (hc : IsPreconnected G)
    (hn : G.Nontrivial) (hY : IsClosed Y) (hx : x ∈ G) (hk : x ∈ KSet Y) :
    ∃ y ∈ G ∩ Y, y ≠ x := by
  by_contra! h
  obtain ⟨y, hy, hyx⟩ := hn.exists_ne x
  have hyY : y ∉ Y := fun h' => hyx (h y ⟨hy,h'⟩)
  let U := connectedComponentIn Yᶜ y
  have ho : IsOpen U := hY.isOpen_compl.connectedComponentIn
  have hu : y ∈ U := mem_connectedComponentIn hyY
  have hU : U ⊆ Yᶜ := connectedComponentIn_subset _ _
  have hxU : x ∉ U := fun h' => hU h' hk.1
  have hfront : x ∉ closure U := by
    intro h'
    apply hk.2
    exact ⟨y,hyY,h',fun hj => hxU (interior_subset hj)⟩
  have rel : closure U ∩ G ⊆ U := by
    rintro z ⟨hz,hzG⟩
    have hzy : z ∈ Yᶜ := by
      intro hmem
      exact hfront (h z ⟨hzG,hmem⟩ ▸ hz)
    have hc' : IsPreconnected (insert z U) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hz subset_closure)
    exact hc'.subset_connectedComponentIn (mem_insert_of_mem _ hu) (insert_subset hzy hU)
      (mem_insert _ _)
  exact hxU (hc.subset_of_closure_inter_subset ho ⟨y,hy,hu⟩ rel hx)

private def perfectPoints (f : Ω) (r : ℝ) (G : Set ℂ) : Set ℂ :=
  {x | x ∈ G ∧ ∃ s ∈ Ico r 1, X f s = x ∧ Deep f s}

private def perfectDense (f : Ω) (r : ℝ) (G : Set ℂ) : Prop :=
  ∀ u ∈ Ico r 1, X f u ∈ G → ∀ V ∈ 𝓝 (X f u),
    (V ∩ perfectPoints f r G).Nonempty

private lemma perfectDense_of_alarm {r : ℝ} (hr1 : r < 1)
    {G : Ω → Set ℂ} {f : Ω} (hcl : IsClosed (G f)) {B : ℕ → Set ℂ}
    (hB : TopologicalSpace.IsTopologicalBasis (range B))
    (hd : ∀ i, Deep f (perfectFirst r G (closure (B i)) f)) :
    perfectDense f r (G f) := by
  intro u hu hx V hV
  obtain ⟨_, ⟨i, rfl⟩, hi, his⟩ := hB.exists_closure_subset hV
  obtain ⟨he, h⟩ := perfectRealize hr1 hcl isClosed_closure hu ⟨hx, subset_closure hi⟩
  exact ⟨_, his h.2, h.1, _, he, rfl, hd i⟩

private lemma perfectDeep_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {G : Ω → Set ℂ} (hG : Known r G) (hcl : ∀ᵐ f ∂P.prod P, IsClosed (G f)) :
    ∀ᵐ f ∂P.prod P, perfectDense f r (G f) := by
  obtain ⟨B, hbase⟩ := TopologicalSpace.exists_seq_basis ℂ
  have hd : ∀ᵐ f ∂P.prod P, ∀ i, Deep f (perfectFirst r G (closure (B i)) f) := by
    rw [ae_all_iff]
    intro i
    exact deep_alarm hB (perfectAlarm hr hr1 hG isClosed_closure)
  filter_upwards [hcl, hd] with f hc hf
  exact perfectDense_of_alarm hr1 hc hbase hf

private lemma perfectShort {f : Ω} {r s : ℝ} {G : Set ℂ}
    (hc : IsPreconnected G) (hn : G.Nontrivial) (hs : s ∈ Ico r 1)
    (hx : X f s ∈ G) (hd : Deep f s) {V : Set ℂ} (hV : V ∈ 𝓝 (X f s)) :
    ∃ u ∈ Ico r 1, X f u ∈ G ∧ X f u ∈ V ∧ X f u ≠ X f s := by
  have ht : X f ⁻¹' V ∈ 𝓝 s := (continuous_X f).continuousAt.preimage_mem_nhds hV
  obtain ⟨t, hst, htV⟩ := exists_Ico_subset_of_mem_nhds ht ⟨1, hs.2⟩
  obtain ⟨v, hsv, hv⟩ := exists_between (lt_min hst hs.2)
  obtain ⟨hvt, hv1⟩ := lt_min_iff.mp hv
  have hY : IsClosed (X f '' Icc s v) :=
    (isCompact_Icc.image (continuous_X f)).isClosed
  obtain ⟨_, ⟨hy, u, hu, rfl⟩, hne⟩ := perfectOther hc hn hY hx (hd v hsv hv1.le)
  exact ⟨u, ⟨hs.1.trans hu.1, hu.2.trans_lt hv1⟩, hy,
    htV ⟨hu.1, hu.2.trans_lt hvt⟩, hne⟩

private lemma perfectCrowded {f : Ω} {r : ℝ} {G : Set ℂ} (h : perfectDense f r G)
    (hc : IsConnected G) (hn : G.Nontrivial) : Preperfect (perfectPoints f r G) := by
  rw [preperfect_iff_nhds]
  rintro _ ⟨hx, s, hs, rfl, hd⟩ V hV
  obtain ⟨u, hu, huG, huV, hne⟩ := perfectShort hc.isPreconnected hn hs hx hd
    (interior_mem_nhds.mpr hV)
  have hU : interior V ∩ {z | z ≠ X f s} ∈ 𝓝 (X f u) :=
    (isOpen_interior.inter isOpen_ne).mem_nhds ⟨huV,hne⟩
  obtain ⟨z, ⟨hz,hzx⟩, hzG⟩ := h u hu huG _ hU
  exact ⟨z, ⟨interior_subset hz,hzG⟩, hzx⟩

private lemma perfectSubset {f : Ω} {r : ℝ} {G : Set ℂ} (hr : 0 ≤ r) :
    perfectPoints f r G ⊆ G ∩ KSet (T f 1) ∩ late f r := by
  rintro _ ⟨hx, s, hs, rfl, hd⟩
  have hm : MapsTo (Homeomorph.refl ℂ) (X f '' Icc s 1) (T f 1) :=
    Set.image_mono (Icc_subset_Icc_left (hr.trans hs.1))
  exact ⟨⟨hx, RootAux.map_buried _ hm (hd 1 hs.2 le_rfl)⟩, s, ⟨hs.1, hs.2.le⟩, rfl⟩

private lemma perfectUncountable {A : Set ℂ} (hp : Preperfect A) (hn : A.Nonempty) :
    ¬ (closure A).Countable := by
  intro hc
  obtain ⟨g, hg, _, hi⟩ := hp.perfect_closure.exists_nat_bool_injection hn.closure
  have hpre : (univ : Set (ℕ → Bool)).Countable :=
    (hc.preimage hi).mono (fun x _ => hg ⟨x,rfl⟩)
  obtain ⟨s, hs⟩ := hpre.exists_eq_range univ_nonempty
  let b : ℕ → Bool := fun i => !(s i i)
  obtain ⟨j,hj⟩ : b ∈ range s := hs ▸ mem_univ b
  have he : s j j = !(s j j) := congrFun hj j
  cases h : s j j <;> simp [h] at he

theorem perfect_hit {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {G : Ω → Set ℂ} (hG : Known r G) (hcl : ∀ᵐ f ∂P.prod P, IsClosed (G f)) :
    ∀ᵐ f ∂P.prod P, Rich f r (G f) := by
  filter_upwards [perfectDeep_ae hB hr hr1 hG hcl] with f hf
  rintro hc hn ⟨_,hx,s,hs,rfl⟩ B hb hsub hct
  obtain ⟨z,_,hz⟩ := hf s hs hx _ univ_mem
  have hclosed := closure_minimal ((perfectSubset hr).trans hsub) hb.isClosed
  exact perfectUncountable (perfectCrowded hf hc hn) ⟨z,hz⟩ (hct.mono hclosed)

private lemma adapt_stop {t v : ℝ} (htv : t ≤ v) (f : Ω) :
    stopMap2 t.toNNReal (stopMap2 v.toNNReal f) = stopMap2 t.toNNReal f := by
  have h := Real.toNNReal_mono htv
  apply Prod.ext
  · ext s
    change f.1 (min (min s t.toNNReal) v.toNNReal) = f.1 (min s t.toNNReal)
    rw [min_assoc, min_eq_left h]
  · ext s
    change f.2 (min (min s t.toNNReal) v.toNNReal) = f.2 (min s t.toNNReal)
    rw [min_assoc, min_eq_left h]

private lemma adapt_stable {t v : ℝ} {H : Ω → Set ℂ} (ho : Observed t H)
    (htv : t ≤ v) (f : Ω) : H (stopMap2 v.toNNReal f) = H f := by
  rw [← ho.2.2 (stopMap2 v.toNNReal f), adapt_stop htv, ho.2.2 f]

private lemma adapt_seen {t v : ℝ} {E : Set Ω} (he : Seen t E) (htv : t ≤ v)
    (f : Ω) : f ∈ E ↔ stopMap2 v.toNNReal f ∈ E := by
  have h := he.2 (stopMap2 v.toNNReal f)
  rw [adapt_stop htv] at h
  exact (he.2 f).trans h.symm

private lemma adapt_trace (u v : ℝ) : Effros (fun f : Ω => X f '' Icc u v) := by
  apply effros_trace u v (g := X)
  intro t
  unfold X
  fun_prop

private lemma adapt_known {r : ℝ} (hr : 0 ≤ r) {H : Ω → Set ℂ} (hm : Effros H)
    (hc : ∀ f, IsClosed (H f))
    (hs : ∀ v : ℝ, r ≤ v → ∀ f, H (stopMap2 v.toNNReal f) = H f) : Known r H := by
  intro Q hQ u v hu huv _
  have hK : ∀ f : Ω, IsCompact (X f '' Icc u v) :=
    fun f => isCompact_Icc.image (continuous_X f)
  have htr : ∀ f : Ω, X (stopMap2 v.toNNReal f) '' Icc u v = X f '' Icc u v :=
    fun f => image_congr fun _ ht =>
      X_stopMap2_of_le _ _ (by rw [Real.coe_toNNReal v ((hr.trans hu).trans huv)]; exact ht.2)
  constructor
  · have h' := hm.inter_closed (adapt_trace u v) hc (fun f => (hK f).isClosed)
    have h'' := h'.compact_hit (fun f => (hK f).inter_left (hc f)) hQ
    have eq : {f : Ω | (H f ∩ Q ∩ (X f '' Icc u v)).Nonempty} =
        Hit (fun f => H f ∩ (X f '' Icc u v)) Q := by
      ext f
      change (H f ∩ Q ∩ (X f '' Icc u v)).Nonempty ↔
        (H f ∩ (X f '' Icc u v) ∩ Q).Nonempty
      rw [inter_assoc, inter_assoc, inter_comm Q]
    rw [eq]
    exact h''
  · intro f
    simp only [mem_ofPred_eq, hs v (hu.trans huv) f, htr f]

theorem observed_known {r : ℝ} (hr : 0 ≤ r) {H : Ω → Set ℂ}
    (hH : Observed r H) : Known r H := by
  exact adapt_known hr hH.1 (fun f => (hH.2.1 f).isClosed) (fun _ hv => adapt_stable hH hv)

private lemma adapt_closed_inter {ι : Type} (A : ι → Ω → Set ℂ)
    (hc : ∀ i f, IsClosed (A i f)) (s : Finset ι) (f : Ω) :
    IsClosed (⋂ i ∈ s, A i f) :=
  isClosed_iInter fun i => isClosed_iInter fun _ => hc i f

private lemma adapt_finite {ι : Type} (A : ι → Ω → Set ℂ)
    (hm : ∀ i, Effros (A i)) (hc : ∀ i f, IsClosed (A i f)) (s : Finset ι) :
    Effros (fun f => ⋂ i ∈ s, A i f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
    intro U _
    exact MeasurableSet.const _
  | @insert a s _ ih =>
    simp only [Finset.set_biInter_insert]
    exact (hm a).inter_closed ih (hc a) (adapt_closed_inter A hc s)

private lemma adapt_countable {ι : Type} [Countable ι] {r : ℝ} (hr : 0 ≤ r)
    (A : ι → Ω → Set ℂ) (hm : ∀ i, Effros (A i)) (hc : ∀ i f, IsClosed (A i f))
    (hs : ∀ i, ∀ v : ℝ, r ≤ v → ∀ f, A i (stopMap2 v.toNNReal f) = A i f) :
    Known r (fun f => ⋂ i, A i f) := by
  intro Q hQ u v hu huv hv
  have hseen (s : Finset ι) :
      Seen v {f : Ω | ((⋂ i ∈ s, A i f) ∩ Q ∩ (X f '' Icc u v)).Nonempty} := by
    have hstab : ∀ t : ℝ, r ≤ t → ∀ f,
        (⋂ i ∈ s, A i (stopMap2 t.toNNReal f)) = (⋂ i ∈ s, A i f) := by
      intro t ht f
      simp only [fun i => hs i t ht f]
    exact adapt_known hr (adapt_finite A hm hc s) (adapt_closed_inter A hc s)
      hstab Q hQ u v hu huv hv
  have hx (f : Ω) :
      ((⋂ i, A i f) ∩ Q ∩ (X f '' Icc u v)).Nonempty ↔
      ∀ s : Finset ι, ((⋂ i ∈ s, A i f) ∩ Q ∩ (X f '' Icc u v)).Nonempty := by
    constructor
    · rintro ⟨z, ⟨h, hz⟩, ht⟩ s
      exact ⟨z, ⟨mem_iInter.2 (fun i => mem_iInter.2 (fun _ => mem_iInter.1 h i)), hz⟩, ht⟩
    · intro h
      have hk : IsCompact (Q ∩ (X f '' Icc u v)) :=
        (isCompact_Icc.image (continuous_X f)).inter_left hQ
      have ht : ∀ s : Finset ι, ((Q ∩ (X f '' Icc u v)) ∩ (⋂ i ∈ s, A i f)).Nonempty := by
        intro s
        obtain ⟨z, ⟨ha, hq⟩, hz⟩ := h s
        exact ⟨z, ⟨hq, hz⟩, ha⟩
      obtain ⟨z, ⟨hq, hz⟩, ha⟩ := hk.inter_iInter_nonempty
        (fun i => A i f) (fun i => hc i f) ht
      exact ⟨z, ⟨ha, hq⟩, hz⟩
  constructor
  · have e : {f : Ω | ((⋂ i, A i f) ∩ Q ∩ (X f '' Icc u v)).Nonempty} =
        ⋂ s : Finset ι, {f : Ω | ((⋂ i ∈ s, A i f) ∩ Q ∩ (X f '' Icc u v)).Nonempty} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
      exact hx f
    rw [e]
    exact MeasurableSet.iInter fun s => (hseen s).1
  · intro f
    simp only [mem_ofPred_eq, hx]
    exact forall_congr' fun s => (hseen s).2 f

private lemma adapt_net_countable (c : ℝ) : (net c).Countable :=
  (((countable_range (fun q : ℚ => (q : ℝ))).mono inter_subset_right).insert 1).insert c

private lemma adapt_net_bounds {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t ∈ net c) :
    0 < t ∧ t ≤ 1 := by
  rcases ht with rfl | rfl | ⟨h, _⟩
  · exact ⟨hc, hc1.le⟩
  · exact ⟨zero_lt_one, le_rfl⟩
  · exact ⟨hc.trans_le h.1, h.2⟩

private lemma adapt_lower {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (H : ℝ → Ω → Set ℂ) (V : Set ℂ) (f : Ω) :
    (0:ℝ) ∈ lowerBounds (insert 1 {t | t ∈ net c ∧ (H t f ∩ V).Nonempty}) := by
  rintro t (rfl | ht)
  · exact zero_le_one
  · exact (adapt_net_bounds hc hc1 ht.1).1.le

private lemma adapt_small {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (H : ℝ → Ω → Set ℂ) (V : Set ℂ) (f : Ω) (ht : t ≤ 1) :
    entry c H V f < t ↔ ∃ i : net c, i.val < t ∧ (H i.val f ∩ V).Nonempty := by
  unfold entry
  rw [csInf_lt_iff ⟨0, adapt_lower hc hc1 H V f⟩ (insert_nonempty _ _)]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases ha with rfl | ha
    · exact False.elim ((not_lt_of_ge ht) h)
    · exact ⟨⟨a, ha.1⟩, h, ha.2⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i.val, Or.inr ⟨i.property, h⟩, hi⟩

private lemma adapt_alarm {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {H : ℝ → Ω → Set ℂ} (hH : ∀ t ∈ net c, Observed t (H t))
    (V : Set ℂ) (hV : IsOpen V) : Alarm (entry c H V) := by
  have : Countable (net c) := (adapt_net_countable c).to_subtype
  constructor
  · intro f
    exact ⟨le_csInf (insert_nonempty _ _) (adapt_lower hc hc1 H V f),
      csInf_le ⟨0, adapt_lower hc hc1 H V f⟩ (mem_insert _ _)⟩
  intro t _ ht
  constructor
  · have e : {f | entry c H V f < t} =
        ⋃ i : net c, {f : Ω | i.val < t ∧ (H i.val f ∩ V).Nonempty} := by
      ext f
      simp only [mem_iUnion, mem_ofPred_eq]
      exact adapt_small hc hc1 H V f ht
    rw [e]
    exact MeasurableSet.iUnion fun i =>
      (MeasurableSet.const (i.val < t)).inter ((hH i.val i.property).1 V hV)
  · intro f
    simp only [mem_ofPred_eq, adapt_small hc hc1 H V _ ht]
    refine exists_congr fun i => and_congr_right fun h => ?_
    rw [adapt_stable (hH i.val i.property) h.le f]

private lemma adapt_conditional {P : Ω → Prop} [DecidablePred P]
    {G : Ω → Set ℂ} (hp : MeasurableSet {f | P f}) (hg : Effros G) :
    Effros (fun f => if P f then G f else univ) := by
  intro U hu
  have e : Hit (fun f => if P f then G f else univ) U =
      {f | P f}.ite (Hit G U) {f : Ω | ((univ : Set ℂ) ∩ U).Nonempty} := by
    ext f
    by_cases h : P f <;> simp [Hit, Set.ite, h]
  rw [e]
  exact hp.ite (hg U hu) (MeasurableSet.const _)

theorem entry_known {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {H : ℝ → Ω → Set ℂ} (hH : ∀ t ∈ net c, Observed t (H t))
    (V : Set ℂ) (hV : IsOpen V) :
    Alarm (entry c H V) ∧
      ∀ r : ℝ, c < r → r < 1 → Known r (afterEntry c H V r) := by
  have alarm := adapt_alarm hc hc1 hH V hV
  refine ⟨alarm, ?_⟩
  intro r hr _
  have : Countable (net c) := (adapt_net_countable c).to_subtype
  let I := {i : net c // i.val < r}
  let M : I → Ω → Set ℂ := fun i f =>
    if entry c H V f < i.val.val then H i.val.val f else univ
  have ht (i : I) : Seen i.val.val {f | entry c H V f < i.val.val} :=
    alarm.2 i.val.val (adapt_net_bounds hc hc1 i.val.property).1
      (adapt_net_bounds hc hc1 i.val.property).2
  have eq : afterEntry c H V r = fun f => ⋂ i : I, M i f := by
    ext f z
    rw [mem_iInter]
    constructor
    · intro h i
      unfold M
      split
      · exact h i.val.val i.val.property (by assumption) i.property
      · exact mem_univ z
    · intro h t ht he htr
      have hm := h ⟨⟨t, ht⟩, htr⟩
      simpa only [M, ite_eq_left he] using hm
  rw [eq]
  refine adapt_countable (hc.trans hr).le M ?_ ?_ ?_
  · intro i
    exact adapt_conditional (ht i).1 (hH i.val.val i.val.property).1
  · intro i f
    unfold M
    split
    · exact ((hH i.val.val i.val.property).2.1 f).isClosed
    · exact isClosed_univ
  · intro i v hv f
    have hi := i.property.le.trans hv
    have e := adapt_seen (ht i) hi f
    simp only [mem_ofPred_eq] at e
    simp only [M, ← e, adapt_stable (hH i.val.val i.val.property) hi f]

private lemma detect_mono (f : Ω) (c s : ℝ) {u v : ℝ} (huv : u ≤ v) :
    Old f c s u ⊆ Old f c s v := by
  have h : KSet (T f u) ⊆ KSet (T f v) :=
    SpliceAux.K_mono (image_mono (Icc_subset_Icc_right huv))
  exact closure_mono (connectedComponentIn_mono _ (inter_subset_inter_left _ h))

private lemma detect_compact (f : Ω) (c s t : ℝ) :
    IsCompact (Old f c s t) ∧ Old f c s t ⊆ T f c := by
  have ht : IsCompact (T f c) := isCompact_Icc.image (continuous_X f)
  have h : Old f c s t ⊆ T f c :=
    closure_minimal ((connectedComponentIn_subset _ _).trans inter_subset_right) ht.isClosed
  exact ⟨ht.of_isClosed_subset isClosed_closure h, h⟩

private lemma detect_root {f : Ω} {c s t : ℝ} (hr : X f s ∈ KSet (T f c))
    (ht : c ≤ t) :
    IsConnected (Old f c s t) ∧ X f s ∈ Old f c s t := by
  have h : X f s ∈ KSet (T f t) ∩ T f c :=
    ⟨SpliceAux.K_mono (image_mono (Icc_subset_Icc_right ht)) hr, hr.1⟩
  exact ⟨(isConnected_connectedComponentIn_iff.mpr h).closure,
    subset_closure (mem_connectedComponentIn h)⟩

private lemma detect_trim {f : Ω} {u v : ℝ} {C : Set ℂ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) (hC : C ⊆ KSet (T f v)) (hd : Disjoint (X f '' Icc u v) (closure C)) :
    C ⊆ KSet (T f u) := by
  let r (t : ℝ) := min v (min (2*t) (2*(1-t)))
  let g (t : ℝ) := X f (r t)
  have hg : Continuous g := (continuous_X f).comp (show Continuous r by unfold r; fun_prop)
  have hwhole : T f v ⊆ g '' Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨t/2, ⟨by linarith only [ht.1], by linarith only [ht.2,hv]⟩, ?_⟩
    change X f (r (t/2)) = _
    have he : r (t/2) = t := by
      unfold r
      rw [min_eq_left (show 2*(t/2) ≤ 2*(1-t/2) by linarith only [ht.2,hv]),
        mul_div_cancel₀ _ (by norm_num), min_eq_right ht.2]
    rw [he]
  have hmid : g '' Icc (u/2) (1-u/2) ⊆ X f '' Icc u v := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨r t, ⟨le_min huv (le_min (by linarith only [ht.1]) (by linarith only [ht.2])),
      min_le_left _ _⟩, rfl⟩
  have houter : g '' Icc 0 (u/2) ∪ g '' Icc (1-u/2) 1 ⊆ T f u := by
    have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ r t :=
      le_min (hu.trans huv) (le_min (by linarith only [ht.1]) (by linarith only [ht.2]))
    rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · refine ⟨r t, ⟨hp t ⟨ht.1, by linarith only [ht.2,huv,hv]⟩, ?_⟩, rfl⟩
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [ht.2]))
    · refine ⟨r t, ⟨hp t ⟨by linarith only [ht.1,huv,hv], ht.2⟩, ?_⟩, rfl⟩
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith only [ht.1]))
  have hgC : C ⊆ LocalAccessMain.KSet (g '' Icc 0 1) := hC.trans (SpliceAux.K_mono hwhole)
  have hsmall := LocalAccessMain.subset_K_of_disjoint_closed hg
    (show 0 ≤ u/2 by linarith only [hu]) (show u/2 ≤ 1-u/2 by linarith only [huv,hv])
    (show 1-u/2 ≤ 1 by linarith only [hu]) hgC (hd.mono_left hmid)
  exact hsmall.trans (SpliceAux.K_mono houter)

private lemma detect_back {f : Ω} {c s u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hr : X f s ∈ KSet (T f c)) (hcv : c ≤ v)
    (hd : Disjoint (X f '' Icc u v) (Old f c s v)) : Old f c s v ⊆ Old f c s u := by
  let C := connectedComponentIn (KSet (T f v) ∩ T f c) (X f s)
  have hs : X f s ∈ KSet (T f v) ∩ T f c :=
    ⟨SpliceAux.K_mono (image_mono (Icc_subset_Icc_right hcv)) hr, hr.1⟩
  have hC : C ⊆ KSet (T f v) ∩ T f c := connectedComponentIn_subset _ _
  have hCu : C ⊆ KSet (T f u) := detect_trim hu huv hv (hC.trans inter_subset_left) hd
  exact closure_mono (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hs) (subset_inter hCu (hC.trans inter_subset_right)))

private lemma detect_net {c t : ℝ} (hc : c ≤ 1) (ht : t ∈ net c) : c ≤ t ∧ t ≤ 1 := by
  rcases mem_insert_iff.mp ht with rfl | h
  · exact ⟨le_rfl, hc⟩
  rcases mem_insert_iff.mp h with rfl | h
  · exact ⟨hc, le_rfl⟩
  exact h.1

private lemma detect_rat {c : ℝ} {q : ℚ} (hl : c ≤ (q:ℝ)) (hr : (q:ℝ) ≤ 1) :
    (q:ℝ) ∈ net c :=
  mem_insert_of_mem _ (mem_insert_of_mem _ ⟨⟨hl, hr⟩, q, rfl⟩)

private def detectTimes (f : Ω) (c s : ℝ) (V : Set ℂ) : Set ℝ :=
  {u | u ∈ net c ∧ (Old f c s u ∩ V).Nonempty}

private lemma detect_first {f : Ω} {c s : ℝ} {V : Set ℂ} (hc : c ≤ 1)
    (h : (Old f c s 1 ∩ V).Nonempty) :
    1 ∈ detectTimes f c s V ∧ c ∈ lowerBounds (detectTimes f c s V) ∧
    c ≤ sInf (detectTimes f c s V) ∧ sInf (detectTimes f c s V) ≤ 1 := by
  have h1 : 1 ∈ detectTimes f c s V := ⟨mem_insert_of_mem _ (mem_insert _ _), h⟩
  have hlow : c ∈ lowerBounds (detectTimes f c s V) :=
    fun _ hu => (detect_net hc hu.1).1
  exact ⟨h1, hlow, le_csInf ⟨1,h1⟩ (fun _ hu => hlow hu), csInf_le ⟨c, hlow⟩ h1⟩

private lemma detect_entry {f : Ω} {c s : ℝ} {V : Set ℂ}
    {H : ℝ → Ω → Set ℂ} (hH : ∀ t ∈ net c, H t f = Old f c s t)
    (h : (Old f c s 1 ∩ V).Nonempty) :
    entry c H V f = sInf (detectTimes f c s V) := by
  unfold entry
  apply congrArg sInf
  ext t
  rw [mem_insert_iff]
  constructor
  · rintro (rfl | ⟨ht,hx⟩)
    · exact ⟨mem_insert_of_mem _ (mem_insert _ _), h⟩
    · exact ⟨ht, by rwa [← hH t ht]⟩
  · rintro ⟨ht,hx⟩
    exact Or.inr ⟨ht, by rwa [hH t ht]⟩

private lemma detect_before {f : Ω} {c s : ℝ} {V : Set ℂ} (hc : c ≤ 1)
    (hmiss : ¬(Old f c s c ∩ V).Nonempty) (h : (Old f c s 1 ∩ V).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℝ, c ≤ u ∧ sInf (detectTimes f c s V) - δ < u ∧
      u ≤ sInf (detectTimes f c s V) ∧ ¬(Old f c s u ∩ V).Nonempty := by
  obtain ⟨_, hlow, hct, ht1⟩ := detect_first hc h
  rcases eq_or_lt_of_le hct with he | hl
  · exact ⟨c, le_rfl, by linarith only [he,hδ], hct, hmiss⟩
  · have hlt : max c (sInf (detectTimes f c s V) - δ) < sInf (detectTimes f c s V) :=
      max_lt hl (sub_lt_self _ hδ)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
    obtain ⟨hcq, heq⟩ := max_lt_iff.mp hq
    refine ⟨q, hcq.le, heq, hq'.le, ?_⟩
    intro hh
    have hm : (q:ℝ) ∈ detectTimes f c s V :=
      ⟨detect_rat hcq.le (hq'.le.trans ht1), hh⟩
    exact (not_lt_of_ge (csInf_le ⟨c, hlow⟩ hm)) hq'

private lemma detect_tip {f : Ω} {c s t : ℝ} {V : Set ℂ} (hc : 0 < c) (hc1 : c < 1)
    (hr : X f s ∈ KSet (T f c))
    (hmiss : ¬(Old f c s c ∩ V).Nonempty) (h : (Old f c s 1 ∩ V).Nonempty)
    (ht : t ∈ detectTimes f c s V) :
    X f (sInf (detectTimes f c s V)) ∈ Old f c s t := by
  let a := sInf (detectTimes f c s V)
  obtain ⟨h1, hlow, hct, _⟩ := detect_first hc1.le h
  by_contra hn
  have ho : IsOpen ((X f) ⁻¹' (Old f c s t)ᶜ) :=
    ((detect_compact f c s t).1.isClosed.isOpen_compl).preimage (continuous_X f)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (x := a) hn)
  obtain ⟨u,hcu,hulo,hua,hmu⟩ := detect_before hc1.le hmiss h hδ
  obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt (s := detectTimes f c s V) ⟨1,h1⟩
    (show a < a+δ from lt_add_of_pos_right _ hδ)
  have hmin : min b t ∈ detectTimes f c s V := by
    rcases le_total b t with hbt|htb
    · rwa [min_eq_left hbt]
    · rwa [min_eq_right htb]
  have hab : a ≤ min b t := csInf_le ⟨c, hlow⟩ hmin
  have hd' : Disjoint (X f '' Icc u (min b t)) (Old f c s (min b t)) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hx'
    have hm : x ∈ ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hxb := hx.2.trans (min_le_left _ _)
      change a - δ < u at hulo
      constructor <;> linarith only [hx.1,hulo,hxb,hba]
    exact hd hm (detect_mono _ _ _ (min_le_right _ _) hx')
  have hsub := detect_back (hc.le.trans hcu) (hua.trans hab)
    (detect_net hc1.le hmin.1).2 hr (hct.trans hab) hd'
  obtain ⟨x,hx,hx'⟩ := hmin.2
  exact hmu ⟨x,hsub hx,hx'⟩

private def detectRight (f : Ω) (c s a : ℝ) : Set ℂ :=
  {z | ∀ t ∈ net c, a < t → z ∈ Old f c s t}

private lemma detect_connected {f : Ω} {c s a : ℝ} (ha : c ≤ a) (ha' : a < 1)
    (hr : X f s ∈ KSet (T f c)) :
    IsConnected (detectRight f c s a) ∧ X f s ∈ detectRight f c s a ∧
    detectRight f c s a ⊆ Old f c s 1 := by
  have h1 : 1 ∈ net c := mem_insert_of_mem _ (mem_insert _ _)
  refine ⟨?_, fun t _ hat => (detect_root hr (ha.trans hat.le)).2, fun _ hz => hz 1 h1 ha'⟩
  let J := {t : ℝ // t ∈ net c ∧ a < t}
  have hJ : Nonempty J := ⟨⟨1,h1,ha'⟩⟩
  let D (j : J) := Old f c s j.1
  have hd : Directed (· ⊇ ·) D := by
    intro i j
    rcases le_total i.val j.val with hij|hji
    · exact ⟨i, Subset.rfl, detect_mono f c s hij⟩
    · exact ⟨j, detect_mono f c s hji, Subset.rfl⟩
  have heq : detectRight f c s a = ⋂ j : J, D j := by
    ext z
    rw [mem_iInter]
    exact ⟨fun hz j => hz j.1 j.2.1 j.2.2,
      fun h t ht hat => h ⟨t,ht,hat⟩⟩
  rw [heq]
  exact MarkedClosureAux.Alarm.nested D hd (fun j => (detect_compact f c s j.1).1)
    (fun j => (detect_root hr (ha.trans j.2.2.le)).1)

private lemma detect_tip_right {f : Ω} {c s : ℝ} {V : Set ℂ} (hc : 0 < c) (hc1 : c < 1)
    (hr : X f s ∈ KSet (T f c))
    (hmiss : ¬(Old f c s c ∩ V).Nonempty) (h : (Old f c s 1 ∩ V).Nonempty) :
    X f (sInf (detectTimes f c s V)) ∈ detectRight f c s (sInf (detectTimes f c s V)) := by
  intro t _ hat
  obtain ⟨b,hb,hbt⟩ := exists_lt_of_csInf_lt ⟨1,(detect_first hc1.le h).1⟩ hat
  exact detect_mono f c s hbt.le (detect_tip hc hc1 hr hmiss h hb)

private lemma detect_after {f : Ω} {c s a r : ℝ} {V : Set ℂ}
    {H : ℝ → Ω → Set ℂ} (hH : ∀ t ∈ net c, H t f = Old f c s t)
    (he : entry c H V f = a) (ha : c ≤ a) (har : a < r) (hr : r ≤ 1) :
    afterEntry c H V r f = detectRight f c s a := by
  unfold afterEntry
  rw [he]
  ext x
  constructor
  · intro hx t ht hat
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn har
    have hq' := detect_rat (ha.trans hq.le) (hqr.le.trans hr)
    by_cases htr : t < r
    · rw [← hH t ht]
      exact hx t ht hat htr
    · apply detect_mono f c s (hqr.le.trans (le_of_not_gt htr))
      rw [← hH q hq']
      exact hx q hq' hq hqr
  · intro hx t ht hat _
    rw [hH t ht]
    exact hx t ht hat

private lemma detect_other {G Y : Set ℂ} {x : ℂ} (hG : IsConnected G)
    (hY : IsClosed Y) (hx : x ∈ G) (hk : x ∈ KSet Y) (hd : G.Nontrivial) :
    ∃ y ∈ G ∩ Y, y ≠ x := by
  by_contra! h
  obtain ⟨p,hp,hpx⟩ := hd.exists_ne x
  have hpY : p ∈ Yᶜ := fun hpy => hpx (h p ⟨hp,hpy⟩)
  let U := connectedComponentIn Yᶜ p
  have hpU : p ∈ U := mem_connectedComponentIn hpY
  have hsub : U ⊆ Yᶜ := connectedComponentIn_subset _ _
  have hmiss : x ∉ U := fun hu => hsub hu hk.1
  have hfront : x ∉ closure U := fun hb =>
    hk.2 ⟨p, hpY, hb, fun hxi => hmiss (interior_subset hxi)⟩
  apply hmiss
  apply hG.isPreconnected.subset_of_closure_inter_subset
    (show IsOpen U from hY.isOpen_compl.connectedComponentIn) ⟨p,hp,hpU⟩ _ hx
  rintro z ⟨hz,hzg⟩
  have hzy : z ∈ Yᶜ := fun hzy => hfront (h z ⟨hzg,hzy⟩ ▸ hz)
  have hconn : IsPreconnected (insert z U) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hz subset_closure)
  exact hconn.subset_connectedComponentIn (mem_insert_of_mem _ hpU)
    (insert_subset hzy hsub) (mem_insert _ _)

private lemma detect_again {f : Ω} {a : ℝ} {G : Set ℂ} (ha : a < 1)
    (hx : X f a ∈ G) (hc : IsConnected G) (hn : G.Nontrivial) (hd : Deep f a) :
    ∃ r : ℚ, a < (r:ℝ) ∧ (r:ℝ) < 1 ∧ (G ∩ X f '' Ico (r:ℝ) 1).Nonempty := by
  obtain ⟨v,hav,hv⟩ := exists_between ha
  have hy : IsClosed (X f '' Icc a v) := (isCompact_Icc.image (continuous_X f)).isClosed
  obtain ⟨_,⟨hz,t,ht,rfl⟩,hneq⟩ := detect_other hc hy hx (hd v hav hv.le) hn
  have hat : a < t := lt_of_le_of_ne ht.1 (fun he => hneq (congrArg (X f) he.symm))
  obtain ⟨r,har,hrt⟩ := exists_rat_btwn hat
  have ht1 := ht.2.trans_lt hv
  exact ⟨r,har,hrt.trans ht1,_,hz,t,⟨hrt.le,ht1⟩,rfl⟩

theorem large_tip {f : Ω} {s c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hs : s ∈ Ioo 0 c) (hroot : X f s ∈ KSet (T f c))
    (hsep : X f s ∉ late f c) (hlast : X f 1 ∉ T f c)
    {H : ℝ → Ω → Set ℂ} (hH : ∀ t ∈ net c, H t f = Old f c s t)
    (hD : ∀ i : Base, Deep f (entry c H (cell i) f))
    (hcold : Rich f c (H c f))
    (hrich : ∀ i : Base, ∀ r : ℚ, c < (r : ℝ) → (r : ℝ) < 1 →
      Rich f (r : ℝ) (afterEntry c H (cell i) r f)) : Safe f c s := by
  have hx : X f s ∈ T f c := ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have ho := detect_root hroot hc1.le
  refine ⟨ho.1.isPreconnected, ?_⟩
  intro B hB hcount hsub
  rw [disjoint_left]
  intro z hz hzy
  by_cases hold : Old f c s 1 ⊆ Old f c s c
  · have heq := Subset.antisymm hold (detect_mono f c s hc1.le)
    rw [hH c (mem_insert _ _), ← heq] at hcold
    have hn : (Old f c s 1).Nontrivial := ⟨z, hz, _, ho.2, ne_of_mem_of_not_mem hzy hsep⟩
    obtain ⟨t, ht, htz⟩ := hzy
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
      rintro rfl
      exact hlast (htz.symm ▸ (detect_compact f c s 1).2 hz))
    exact hcold ho.1 hn ⟨z,hz,t,⟨ht.1,ht1⟩,htz⟩ B hB hsub hcount
  · obtain ⟨p,hp,hpc⟩ := Set.not_subset.mp hold
    obtain ⟨i, hi, hi'⟩ := refine_cell ((detect_compact f c s c).1.isClosed.isOpen_compl) hpc
    have hhit : (Old f c s 1 ∩ cell i).Nonempty := ⟨p,hp,hi⟩
    have hmiss : ¬(Old f c s c ∩ cell i).Nonempty := by
      rintro ⟨y,hy,hy'⟩
      exact hi' hy' hy
    let a := sInf (detectTimes f c s (cell i))
    obtain ⟨h1, _, hca, ha1⟩ := detect_first hc1.le hhit
    have htip : X f a ∈ Old f c s 1 := detect_tip hc hc1 hroot hmiss hhit h1
    have ha : a < 1 := lt_of_le_of_ne ha1 (fun he =>
      hlast (he ▸ (detect_compact f c s 1).2 htip))
    have he : entry c H (cell i) f = a := detect_entry hH hhit
    have hdeep : Deep f a := he ▸ hD i
    have ht : X f a ∈ detectRight f c s a := detect_tip_right hc hc1 hroot hmiss hhit
    obtain ⟨hconn,hsroot,hsm⟩ := detect_connected hca ha hroot
    have hny : X f a ∈ late f c := ⟨a,⟨hca,ha.le⟩,rfl⟩
    have hn : (detectRight f c s a).Nontrivial :=
      ⟨_,ht,_,hsroot,ne_of_mem_of_not_mem hny hsep⟩
    obtain ⟨r,har,hr,hy⟩ := detect_again ha ht hconn hn hdeep
    have hcr := hca.trans_lt har
    have hr' := hrich i r hcr hr
    rw [detect_after hH he hca har hr.le] at hr'
    have hls : late f r ⊆ late f c := image_mono (Icc_subset_Icc_left hcr.le)
    exact hr' hconn hn hy B hB
      ((inter_subset_inter (inter_subset_inter_left _ hsm) hls).trans hsub) hcount

theorem probes_property (f : Ω) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    LocalAccessMain.PropertyS (X f '' Icc a b) := by
  let g := fun u : ℝ => X f (max a (min u b))
  have hg : Continuous g := (continuous_X f).comp
    (continuous_const.max (continuous_id.min continuous_const))
  have he : g '' Icc 0 1 ∪ g '' Icc 1 1 = X f '' Icc a b := by
    rw [union_eq_self_of_subset_right (image_mono (Icc_subset_Icc (by norm_num) le_rfl))]
    apply Subset.antisymm
    · rintro _ ⟨u,_,rfl⟩
      exact ⟨_,⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      refine ⟨u,⟨ha.trans hu.1,hu.2.trans hb⟩,?_⟩
      simp only [g, min_eq_left hu.2, max_eq_right hu.1]
  rw [← he]
  exact LocalAccessMain.propertyS_of_two_intervals hg zero_le_one le_rfl

private theorem probes_stopped (t : ℝ≥0) (f : Ω) :
    stopMap2 t (stopMap2 t f) = stopMap2 t f := by
  ext u <;> simp [stopMap2,stopMap]

private theorem probes_effros (c : ℝ) : Effros (fun f : Ω => T f c) := by
  apply effros_trace (g := X)
  intro t
  unfold X
  fun_prop

private theorem probes_trace_equal (f : Ω) {q u : ℝ} (h : u ≤ q) :
    T (stopMap2 q.toNNReal f) u = T f u := by
  apply Set.image_congr
  intro t ht
  exact X_stopMap2_of_le _ _ (ht.2.trans (h.trans (Real.le_coe_toNNReal _)))

private theorem probes_version {c s q : ℝ} (hc : 0 < c) (hs : s < c)
    (hqc : c ≤ q) (hq : q ≤ 1) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ G : Ω → Set ℂ, Observed q G ∧ ∀ᵐ f ∂μ, G f = Old f c s q := by
  let stop := stopMap2 q.toNNReal
  have hm : Measurable stop := measurable_stopMap2 _
  obtain ⟨G,hk,he,hg⟩ := MarkedClosureAux.restricted_version (μ.map stop)
    (probes_effros c) (probes_effros q)
    (fun f => isCompact_Icc.image (continuous_X f))
    (fun f => isCompact_Icc.image (continuous_X f))
    (fun f => probes_property f le_rfl (hc.le.trans hqc) hq)
    (measurable_X_eval s)
  refine ⟨fun f => G (stop f), ⟨he.pull hm,fun f => hk _,fun f => ?_⟩,?_⟩
  · exact congrArg G (probes_stopped _ _)
  · filter_upwards [ae_of_ae_map hm.aemeasurable hg] with f hf
    dsimp only [stop] at hf ⊢
    rw [hf,probes_trace_equal _ hqc,probes_trace_equal _ le_rfl,
      X_stopMap2_of_le _ _ ((hs.le.trans hqc).trans (Real.le_coe_toNNReal _))]
    rfl

private theorem probes_old_buried {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {s c : ℝ} (hc : 0 < c) (hs : s ∈ Ioo 0 c) :
    ∀ᵐ f ∂P.prod P, X f s ∈ KSet (T f c) := by
  let q : ℝ≥0 := ⟨c,hc.le⟩
  have hq : q ≠ 0 := ne_of_gt (show 0 < q from hc)
  have hs' : s/c ∈ Ico 0 1 := ⟨div_nonneg hs.1.le hc.le, (div_lt_one hc).mpr hs.2⟩
  have hpr := measurePreserving_scaleMap2 hB.toIsPreBrownianReal hq
  have hh := RootAux.buried hB.toIsPreBrownianReal hs'
  filter_upwards [hpr.quasiMeasurePreserving.ae hh] with f hf
  have hn : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  let e := Homeomorph.mulLeft₀ (Real.sqrt c : ℂ) hn
  have eval (u : ℝ) (hu : 0 ≤ u) : e (X (scaleMap2 q f) u) = X f (c*u) := by
    rw [X_scaleMap2 _ _ hu]
    change (Real.sqrt c : ℂ) * ((Real.sqrt c : ℂ)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ hn]
    rfl
  have hmap : MapsTo e (T (scaleMap2 q f) 1) (T f c) := by
    rintro _ ⟨u, hu,rfl⟩
    exact ⟨c*u,⟨mul_nonneg hc.le hu.1,mul_le_of_le_one_right hc.le hu.2⟩,(eval u hu.1).symm⟩
  have h := RootAux.map_buried e hmap hf
  rw [eval _ hs'.1, mul_div_cancel₀ _ hc.ne'] at h
  exact h

theorem probe_data {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {s c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hs : s ∈ Ioo 0 c) :
    ∃ H : ℝ → Ω → Set ℂ, (∀ t ∈ net c, Observed t (H t)) ∧
     ∀ᵐ f ∂P.prod P, X f s ∈ KSet (T f c) ∧ X f s ∉ late f c ∧
        ∀ t ∈ net c, H t f = Old f c s t := by
  have hv : ∀ t : ℝ, ∃ G : Ω → Set ℂ, t ∈ net c →
      Observed t G ∧ ∀ᵐ f ∂P.prod P, G f = Old f c s t := by
    intro t
    by_cases ht : t ∈ net c
    · have ht' : t ∈ Icc c 1 := by
        rcases ht with h|h|h
        · exact h.symm ▸ left_mem_Icc.mpr hc1.le
        · exact h.symm ▸ right_mem_Icc.mpr hc1.le
        · exact h.1
      obtain ⟨G,hg⟩ := probes_version hc hs.2 ht'.1 ht'.2 (P.prod P)
      exact ⟨G,fun _ => hg⟩
    · exact ⟨fun _ => ∅,fun h => (ht h).elim⟩
  choose H hH using hv
  have hnet : (net c).Countable :=
    ((Set.countable_range (fun q : ℚ => (q : ℝ))).mono inter_subset_right).insert 1 |>.insert c
  have hall : ∀ᵐ f ∂P.prod P, ∀ t ∈ net c, H t f = Old f c s t :=
    (ae_ball_iff hnet).mpr fun t ht => (hH t ht).2
  refine ⟨H,fun t ht => (hH t ht).1,?_⟩
  filter_upwards [hall,probes_old_buried hB hc hs,
    ClockFoundation.label_missed hB (measurable_X_eval s) hs.1.le hs.2 hc1.le]
    with f ht hx hy
  rw [X_stopMap2_of_le _ _ (Real.le_coe_toNNReal s)] at hy
  exact ⟨hx,hy,ht⟩

private lemma pieces_sub {E U A P : Set ℂ} (h : FinePart E U A P) : P ⊆ E := by
  obtain ⟨V, _, hv⟩ := h.2.1.1
  rw [← hv]
  exact inter_subset_left

private lemma pieces_full {E U A : Set ℂ} (hne : E.Nonempty) :
    FinePart E U A E := by
  refine ⟨hne, ⟨⟨univ, isOpen_univ, inter_univ E⟩, inter_subset_right⟩, ?_⟩
  exact fun _ _ => ⟨1, zero_lt_one, fun _ _ => inter_subset_right⟩

private lemma pieces_slice {E U A P V W : Set ℂ}
    (hp : FinePart E U A P) (hv : IsOpen V) (hw : IsOpen W)
    (hd : Disjoint V W) (hcover : P ∪ (A ∩ closure P) ⊆ V ∪ W)
    (hne : ((P ∪ (A ∩ closure P)) ∩ V).Nonempty) :
    FinePart E U A (P ∩ V) ∧ A ∩ closure (P ∩ V) ⊆ V := by
  have hcl : closure (P ∩ V) ⊆ closure P := closure_mono inter_subset_left
  have hdis : Disjoint (closure (P ∩ V)) W :=
    (disjoint_of_subset_left inter_subset_right hd).closure_left hw
  have hside {x : ℂ} (hx : x ∈ closure (P ∩ V)) (h : x ∈ P ∪ (A ∩ closure P)) :
      x ∈ V := (hcover h).resolve_right (Set.disjoint_left.mp hdis hx)
  have hfoot : A ∩ closure (P ∩ V) ⊆ V :=
    fun _ h => hside h.2 (Or.inr ⟨h.1, hcl h.2⟩)
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, hfoot⟩
  · obtain ⟨x, hx, hxv⟩ := hne
    have hxp : x ∈ closure P := hx.elim (fun h => subset_closure h) (fun h => h.2)
    have hc : x ∈ closure (V ∩ P) := hv.inter_closure ⟨hxv, hxp⟩
    rw [inter_comm]
    exact Set.Nonempty.of_closure ⟨x, hc⟩
  · obtain ⟨O, ho, he⟩ := hp.2.1.1
    exact ⟨O ∩ V, ho.inter hv, by rw [← inter_assoc, he]⟩
  · rintro x ⟨hx, he⟩
    have hxP := hp.2.1.2 ⟨hcl hx, he⟩
    exact ⟨hxP, hside hx (Or.inl hxP)⟩
  · intro a ha
    by_cases hc : a ∈ closure (P ∩ V)
    · obtain ⟨R, hR, hcut⟩ := hp.2.2 a ha
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hv a (hfoot ⟨ha, hc⟩)
      refine ⟨min R r, lt_min hR hr, ?_⟩
      rintro x ⟨⟨hx, _⟩, hxb⟩ y ⟨hy, hye⟩
      have hs : U ∩ ball a (min R r) ⊆ U ∩ ball a R :=
        inter_subset_inter_right U (ball_subset_ball (min_le_left _ _))
      refine ⟨hcut x ⟨hx, ball_subset_ball (min_le_left _ _) hxb⟩
        ⟨connectedComponentIn_mono x hs hy, hye⟩, ?_⟩
      exact hb (ball_subset_ball (min_le_right _ _)
        (connectedComponentIn_subset _ _ hy).2)
    · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl a hc
      exact ⟨r, hr, fun _ hx => (hb hx.2 (subset_closure hx.1)).elim⟩

private lemma pieces_split {E U A P : Set ℂ}
    (hh : ∀ Q : Set ℂ, Q.Nonempty → Both E Q → (A ∩ closure Q).Nonempty)
    (hban : Ban E A) (hp : FinePart E U A P) :
    ∃ Q R : Set ℂ, FinePart E U A Q ∧ FinePart E U A R ∧
      Q ⊆ P ∧ R ⊆ P ∧ Disjoint Q R ∧
      Disjoint (A ∩ closure Q) (A ∩ closure R) := by
  have hn : ¬ IsPreconnected (P ∪ (A ∩ closure P)) := by
    intro hc
    obtain ⟨a, ha, hx⟩ := hh P hp.1 hp.2.1
    exact hban P hp.1 hp.2.1.1 _ hc subset_union_left
      (union_subset_union (pieces_sub hp) inter_subset_left) ⟨a, Or.inr ⟨ha, hx⟩, ha⟩
  obtain ⟨V, W, hv, hw, hd, hcov, hl, hr⟩ := exists_separated hn
  obtain ⟨hQ, hQ'⟩ := pieces_slice hp hv hw hd hcov hl
  obtain ⟨hR, hR'⟩ := pieces_slice hp hw hv hd.symm (by rw [union_comm W V]; exact hcov) hr
  exact ⟨_, _, hQ, hR, inter_subset_left, inter_subset_left,
    Set.disjoint_of_subset inter_subset_right inter_subset_right hd,
    Set.disjoint_of_subset hQ' hR' hd⟩

private lemma pieces_infinite {E U A P : Set ℂ}
    (hh : ∀ Q : Set ℂ, Q.Nonempty → Both E Q → (A ∩ closure Q).Nonempty)
    (hban : Ban E A) (hp : FinePart E U A P) :
    (A ∩ closure P).Infinite := by
  intro hf
  let F : Set (Set ℂ) :=
    {s | ∃ Q ⊆ P, FinePart E U A Q ∧ s = A ∩ closure Q}
  have hfin : F.Finite := by
    apply hf.powerset.subset
    rintro _ ⟨Q, hs, _, rfl⟩
    exact mem_powerset (inter_subset_inter_right A (closure_mono hs))
  obtain ⟨s, hs, hmin⟩ := hfin.exists_minimal
    (show F.Nonempty from ⟨_, P, Subset.rfl, hp, rfl⟩)
  obtain ⟨Q, hQ, hq, rfl⟩ := hs
  obtain ⟨R, T', hr, ht, hR, hT, _, hd⟩ := pieces_split hh hban hq
  have hsm : A ∩ closure Q ⊆ A ∩ closure R :=
    hmin ⟨R, hR.trans hQ, hr, rfl⟩ (inter_subset_inter_right A (closure_mono hR))
  obtain ⟨x, hx, hx'⟩ := hh T' ht.1 ht.2.1
  exact Set.disjoint_left.mp hd (hsm ⟨hx, closure_mono hT hx'⟩) ⟨hx, hx'⟩

private lemma pieces_common {E U A B : Set ℂ} (hne : E.Nonempty)
    (hA : A ⊆ B) (hck : IsCompact B) (hct : B.Countable)
    (hh : ∀ P : Set ℂ, P.Nonempty → Both E P → (A ∩ closure P).Nonempty)
    (hban : Ban E A) :
    ∃ P : Set ℂ, FinePart E U A P ∧ ∃ b ∈ B, ∀ Q,
      FinePart E U A Q → Q ⊆ P → b ∈ derivedSet (A ∩ closure Q) := by
  by_contra hbad
  have hi : FinePart E U A E := pieces_full hne
  have hneB : B.Nonempty :=
    (hh E hne hi.2.1).mono (inter_subset_left.trans hA)
  obtain ⟨b, hb⟩ := hct.exists_eq_range hneB
  have hmem (n : ℕ) : b n ∈ B := by rw [hb]; exact mem_range_self n
  let Y := {P : Set ℂ // FinePart E U A P}
  have hstep (n : ℕ) (P : Y) :
      ∃ Q : Y, Q.val ⊆ P.val ∧ b n ∉ derivedSet (A ∩ closure Q.val) := by
    have h : ¬ ∀ Q, FinePart E U A Q → Q ⊆ P.val →
        b n ∈ derivedSet (A ∩ closure Q) :=
      fun h => hbad ⟨P.val, P.property, b n, hmem n, h⟩
    push Not at h
    obtain ⟨Q, hq, hs, hn⟩ := h
    exact ⟨⟨Q, hq⟩, hs, hn⟩
  choose step hs using hstep
  let P : ℕ → Y := Nat.rec (motive := fun _ => Y) ⟨E,hi⟩ step
  let K (n : ℕ) := B ∩ derivedSet (A ∩ closure (P n).val)
  have hdec (n : ℕ) : K (n+1) ⊆ K n :=
    inter_subset_inter_right B (derivedSet_mono _ _
      (inter_subset_inter_right A (closure_mono (hs n (P n)).1)))
  have hneK (n : ℕ) : (K n).Nonempty := by
    have hInf := pieces_infinite hh hban (P n).property
    obtain ⟨x, hx, hx'⟩ := hInf.exists_accPt_of_subset_isCompact hck
      (inter_subset_left.trans hA)
    exact ⟨x, hx, hx'⟩
  have hcl (n : ℕ) : IsClosed (K n) := hck.isClosed.inter (isClosed_derivedSet _)
  have hc : IsCompact (K 0) :=
    hck.of_isClosed_subset (hcl 0) inter_subset_left
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hdec hneK hc hcl
  have hxB := (mem_iInter.mp hx 0).1
  rw [hb] at hxB
  obtain ⟨n,rfl⟩ := hxB
  exact (hs n (P n)).2 (mem_iInter.mp hx (n+1)).2

private lemma pieces_crowded {S : Set ℂ} {b : ℂ}
    (h : b ∈ derivedSet S) : Crowded S b := by
  intro r hr
  apply Set.Infinite.of_accPt (x := b)
  apply accPt_iff_frequently.mpr
  have hb : ∀ᶠ x in 𝓝 b, x ∈ ball b r := ball_mem_nhds b hr
  exact ((accPt_iff_frequently.mp (mem_derivedSet.mp h)).and_eventually hb).mono
    (fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩)

private lemma pieces_many {E U A P : Set ℂ}
    (hh : ∀ Q : Set ℂ, Q.Nonempty → Both E Q → (A ∩ closure Q).Nonempty)
    (hban : Ban E A) (hp : FinePart E U A P) (n : ℕ) :
    ∃ R : Fin n → Set ℂ, (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      ∀ i, FinePart E U A (R i) ∧ R i ⊆ P := by
  induction n generalizing P with
  | zero =>
    exact ⟨fun _ => ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Q, T', hq, ht, hQ, hT, hd, _⟩ := pieces_split hh hban hp
    obtain ⟨R, hdis, hr⟩ := ih ht
    refine ⟨Fin.cons (α := fun _ : Fin (n+1) => Set ℂ) Q R, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · intro _
        simpa only [Fin.cons_zero, Fin.cons_succ] using
          disjoint_of_subset_right (hr _).2 hd
      · intro _
        simpa only [Fin.cons_zero, Fin.cons_succ] using
          disjoint_of_subset_left (hr _).2 hd.symm
      · intro h
        simp only [Fin.cons_succ]
        exact hdis _ _ (fun he => h (congrArg Fin.succ he))
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using And.intro hq hQ
      | succ j =>
        simpa only [Fin.cons_succ] using And.intro (hr j).1 ((hr j).2.trans hT)

theorem five_pieces {E U A B : Set ℂ} (hEU : E ⊆ U) (hne : E.Nonempty)
    (hA : A ⊆ B) (hck : IsCompact B) (hct : B.Countable)
    (hh : ∀ P : Set ℂ, P.Nonempty → Both E P → (A ∩ closure P).Nonempty)
    (hban : Ban E A) :
    ∃ b ∈ B ∩ closure U, ∃ R : Fin 5 → Set ℂ,
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (∀ i, FinePart E U A (R i)) ∧
      ∀ i Q, FinePart E U A Q → Q ⊆ R i → Crowded (A ∩ closure Q) b := by
  obtain ⟨P, hp, b, hb, h⟩ := pieces_common (U := U) hne hA hck hct hh hban
  have hsub := (pieces_sub hp).trans hEU
  have hbu : b ∈ closure U :=
    closure_minimal (inter_subset_right.trans (closure_mono hsub)) isClosed_closure
      (derivedSet_subset_closure _ (h P hp Subset.rfl))
  obtain ⟨R, hd, hr⟩ := pieces_many hh hban hp 5
  exact ⟨b, ⟨hb, hbu⟩, R, hd, fun i => (hr i).1, fun i Q hQ hqs =>
    pieces_crowded (h Q hQ (hqs.trans (hr i).2))⟩

private def portsOpen (E U P : Set ℂ) : Set ℂ :=
  {z | ∃ x ∈ P, ∃ r : ℝ, 0 < r ∧
      connectedComponentIn (U ∩ ball x (3*r)) x ∩ E ⊆ P ∧
      z ∈ connectedComponentIn (U ∩ ball x r) x}

private lemma portsClosed {S : Set ℂ} {x : ℂ} (hx : x ∈ S) :
    closure (connectedComponentIn S x) ∩ S ⊆ connectedComponentIn S x := by
  have hh : IsPreconnected (closure (connectedComponentIn S x) ∩ S) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
  exact hh.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx),hx⟩
    inter_subset_right

private lemma portsIsOpen {E U P : Set ℂ} (ho : IsOpen U) :
    IsOpen (portsOpen E U P) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨x,hx,r,hr,hsub,hz⟩
  exact Filter.mem_of_superset
    ((LocalAccessMain.isOpen_connectedComponentIn_complex (ho.inter isOpen_ball) x).mem_nhds hz)
    (fun _ h => ⟨x,hx,r,hr,hsub,h⟩)

private lemma portsSub {E U P : Set ℂ} : portsOpen E U P ⊆ U := by
  rintro z ⟨x,_,r,_,_,hz⟩
  exact (connectedComponentIn_subset _ _ hz).1

private lemma portsTrace {E U P : Set ℂ} : E ∩ portsOpen E U P ⊆ P := by
  rintro z ⟨hz,x,_,r,hr,hs,hw⟩
  exact hs ⟨connectedComponentIn_mono x
    (inter_subset_inter_right U (ball_subset_ball (by linarith : r ≤ 3*r))) hw,hz⟩

private lemma portsIn {E U P : Set ℂ} (hEU : E ⊆ U) (hP : RelOpen E P) :
    P ⊆ E ∩ portsOpen E U P := by
  obtain ⟨W,hW,rfl⟩ := hP
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hW x hx.2
  refine ⟨hx.1,x,hx,r/3,by positivity,?_,
    mem_connectedComponentIn ⟨hEU hx.1,mem_ball_self (by positivity)⟩⟩
  intro z hz
  refine ⟨hz.2,hs ?_⟩
  have hw := (connectedComponentIn_subset _ _ hz.1).2
  rwa [show 3 * (r/3) = r by ring] at hw

private lemma portsTouch {U : Set ℂ} {x y z : ℂ} {r s : ℝ}
    (h : s ≤ r) (hx : z ∈ connectedComponentIn (U ∩ ball x r) x)
    (hy : z ∈ connectedComponentIn (U ∩ ball y s) y) :
    y ∈ connectedComponentIn (U ∩ ball x (3*r)) x := by
  have hzx := (connectedComponentIn_subset _ _ hx).2
  have hzy := (connectedComponentIn_subset _ _ hy).2
  have hx' := connectedComponentIn_nonempty_iff.mp ⟨z,hx⟩
  have hy' := connectedComponentIn_nonempty_iff.mp ⟨z,hy⟩
  have hc := isPreconnected_connectedComponentIn.union z hx hy isPreconnected_connectedComponentIn
  refine hc.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx')) ?_
    (Or.inr (mem_connectedComponentIn hy'))
  intro w hw
  rcases hw with hw | hw
  · have hw' := connectedComponentIn_subset _ _ hw
    exact ⟨hw'.1, ball_subset_ball (by linarith only [mem_ball.mp hzx,dist_nonneg (x := z) (y := x)]
      : r ≤ 3*r) hw'.2⟩
  · have hw' := connectedComponentIn_subset _ _ hw
    refine ⟨hw'.1,mem_ball.mpr ?_⟩
    have hzy' := mem_ball'.mp hzy
    linarith only [mem_ball.mp hw'.2, hzy', mem_ball.mp hzx, dist_triangle w y x,
      dist_triangle y z x, h]

private lemma portsDisjoint {E U P Q : Set ℂ} (hEU : E ⊆ U)
    (hp : RelOpen E P) (hq : RelOpen E Q) (hd : Disjoint P Q) :
    Disjoint (portsOpen E U P) (portsOpen E U Q) := by
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,r,_,hxr,hz⟩ ⟨y,hy,s,_,hys,hw⟩
  rcases le_total s r with h | h
  · exact Set.disjoint_left.mp hd (hxr ⟨portsTouch h hz hw,(portsIn hEU hq hy).1⟩) hy
  · exact Set.disjoint_left.mp hd hx (hys ⟨portsTouch h hw hz,(portsIn hEU hp hx).1⟩)

private lemma portsLocal {E U P : Set ℂ} {a x w : ℂ} {R δ : ℝ}
    (hR : 0 < R) (hδ : δ ≤ R/10)
    (hf : ∀ y ∈ P ∩ ball a R, connectedComponentIn (U ∩ ball a R) y ∩ E ⊆ P)
    (hx : x ∈ P) (hxv : x ∈ connectedComponentIn (portsOpen E U P) w)
    (hxb : x ∈ ball a δ) :
    closure (connectedComponentIn (U ∩ ball a δ) x) ∩ U ⊆
      connectedComponentIn (portsOpen E U P) w := by
  have hxu := portsSub (connectedComponentIn_subset _ _ hxv)
  have hxa := mem_ball.mp hxb
  have hxw : x ∈ connectedComponentIn (U ∩ ball a δ) x :=
    mem_connectedComponentIn ⟨hxu,hxb⟩
  let W := connectedComponentIn (U ∩ ball a δ) x
  have hW : W ⊆ U ∩ ball a δ := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (closure W ∩ U) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (hW.trans inter_subset_left)) inter_subset_left
  have hw : x ∈ closure W ∩ U := ⟨subset_closure hxw,hxu⟩
  have hsmall : closure W ∩ U ⊆ connectedComponentIn (U ∩ ball x (R/4)) x := by
    refine hpre.subset_connectedComponentIn hw ?_
    intro z hz
    have hza : z ∈ closedBall a δ :=
      closure_ball_subset_closedBall (closure_mono (hW.trans inter_subset_right) hz.1)
    exact ⟨hz.2, closedBall_subset_ball' (by rw [dist_comm a x]; linarith) hza⟩
  have hbig : ball x (3*(R/4)) ⊆ ball a R :=
    ball_subset_ball' (by linarith only [hxa,hR,hδ])
  have hpart : connectedComponentIn (U ∩ ball x (3*(R/4))) x ∩ E ⊆ P := by
    refine Subset.trans ?_ (hf x ⟨hx, mem_ball.mpr (by linarith)⟩)
    exact inter_subset_inter_left E (connectedComponentIn_mono x (inter_subset_inter_right U hbig))
  rw [connectedComponentIn_eq hxv]
  exact hpre.subset_connectedComponentIn hw (fun _ hz =>
    ⟨x,hx,R/4,by positivity,hpart,hsmall hz⟩)

private lemma portsSlice {E U A P : Set ℂ} {w : ℂ} (ho : IsOpen U)
    (hEU : E ⊆ U) (hP : FinePart E U A P) (hw : w ∈ P) :
    FinePart E U A (E ∩ connectedComponentIn (portsOpen E U P) w) := by
  have he := portsIn hEU hP.2.1.1 hw
  have hop := LocalAccessMain.isOpen_connectedComponentIn_complex
    (portsIsOpen (E := E) (P := P) ho) w
  have hsub : E ∩ connectedComponentIn (portsOpen E U P) w ⊆ P :=
    fun _ h => portsTrace ⟨h.1,connectedComponentIn_subset _ _ h.2⟩
  refine ⟨⟨w,he.1,mem_connectedComponentIn he.2⟩,⟨⟨_,hop,rfl⟩,?_⟩,?_⟩
  · rintro z ⟨hz,hze⟩
    have hzp := hP.2.1.2 ⟨closure_mono hsub hz,hze⟩
    exact ⟨hze,portsClosed he.2 ⟨closure_mono inter_subset_right hz,
      (portsIn hEU hP.2.1.1 hzp).2⟩⟩
  · intro a ha
    obtain ⟨R,hR,hf⟩ := hP.2.2 a ha
    refine ⟨R/10,by positivity,?_⟩
    rintro x ⟨hx,hxb⟩ y ⟨hy,hye⟩
    exact ⟨hye,portsLocal hR le_rfl hf (hsub hx) hx.2 hxb
      ⟨subset_closure hy,hEU hye⟩⟩

private lemma portsPick {Y U Q : Set ℂ} {u a : ℂ} {δ : ℝ}
    (hY : IsClosed Y) (hp : LocalAccessMain.PropertyS Y)
    (hU : U = connectedComponentIn Yᶜ u) (hQ : Q ⊆ U)
    (hδ : 0 < δ) (hno : ¬ U ⊆ ball a δ) (ha : a ∈ closure Q) :
    ∃ x ∈ Q ∩ ball a δ, a ∈ closure (connectedComponentIn (U ∩ ball a δ) x) := by
  let F := {W : Set ℂ | ∃ z ∈ U ∩ ball a (δ/8),
    W = connectedComponentIn (U ∩ ball a δ) z}
  have hfin : F.Finite := by
    unfold F
    rw [hU] at hno ⊢
    exact LocalAccessMain.finite_crossing_components hY hp hδ hno
  have hclosed : IsClosed (⋃ W ∈ F, closure (W ∩ Q)) :=
    hfin.isClosed_biUnion fun _ _ => isClosed_closure
  have hsub : Q ∩ ball a (δ/8) ⊆ ⋃ W ∈ F, closure (W ∩ Q) := by
    intro z hz
    have hz' : z ∈ U ∩ ball a (δ/8) := ⟨hQ hz.1,hz.2⟩
    have hz'' : z ∈ U ∩ ball a δ := ⟨hz'.1,ball_subset_ball (by linarith : δ/8 ≤ δ) hz.2⟩
    exact mem_biUnion ⟨z,hz',rfl⟩ (subset_closure ⟨mem_connectedComponentIn hz'',hz.1⟩)
  have hm : a ∈ closure (Q ∩ ball a (δ/8)) :=
    isOpen_ball.closure_inter ⟨ha,mem_ball_self (by positivity)⟩
  obtain ⟨W,hW,h⟩ := mem_iUnion₂.mp (closure_minimal hsub hclosed hm)
  obtain ⟨x,hx,hxQ⟩ := closure_nonempty_iff.mp ⟨a,h⟩
  obtain ⟨z,_,rfl⟩ := hW
  refine ⟨x,⟨hxQ,(connectedComponentIn_subset _ _ hx).2⟩,?_⟩
  rw [← connectedComponentIn_eq hx]
  exact closure_mono inter_subset_left h

private lemma portsEnd {Y E U A P : Set ℂ} {u a w : ℂ}
    (hY : IsClosed Y) (hp : LocalAccessMain.PropertyS Y) (hu : u ∉ Y)
    (hU : U = connectedComponentIn Yᶜ u) (hEU : E ⊆ U) (hA : A ⊆ Y)
    (hP : FinePart E U A P)
    (ha : a ∈ A ∩ closure (E ∩ connectedComponentIn (portsOpen E U P) w)) :
    EndAt Y (connectedComponentIn (portsOpen E U P) w) a := by
  let V := connectedComponentIn (portsOpen E U P) w
  have ho : IsOpen U := hU.symm ▸
    LocalAccessMain.isOpen_connectedComponentIn_complex hY.isOpen_compl u
  have hv : IsOpen V :=
    LocalAccessMain.isOpen_connectedComponentIn_complex (portsIsOpen ho) w
  intro p hpV r hr
  obtain ⟨R,hR,hf⟩ := hP.2.2 a ha.1
  have hdist : 0 < dist u a := dist_pos.mpr fun h => hu (h.symm ▸ hA ha.1)
  let δ := min (R/10) (min (r/2) (dist u a))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδR : δ ≤ R/10 := min_le_left _ _
  have hδr : δ < r := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr)
  have hδu : δ ≤ dist u a := (min_le_right _ _).trans (min_le_right _ _)
  have hno : ¬ U ⊆ ball a δ := by
    intro h
    have hun : u ∈ U := hU.symm ▸ mem_connectedComponentIn hu
    exact hδu.not_gt (mem_ball.mp (h hun))
  obtain ⟨x,⟨⟨hxe,hxv⟩,hxb⟩,hx⟩ := portsPick hY hp hU
    (inter_subset_left.trans hEU) hδ hno ha.2
  let W := connectedComponentIn (U ∩ ball a δ) x
  have hxin : x ∈ W := mem_connectedComponentIn ⟨hEU hxe,hxb⟩
  have hwin : closure W ∩ U ⊆ V :=
    portsLocal hR hδR hf (portsTrace ⟨hxe,connectedComponentIn_subset _ _ hxv⟩) hxv hxb
  have hwcl : closure W ⊆ closedBall a δ :=
    Subset.trans
      (closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_right)) closure_ball_subset_closedBall
  have hwcp : IsCompact (closure W) :=
    (isCompact_closedBall a δ).of_isClosed_subset isClosed_closure hwcl
  have hxp : x ∈ connectedComponentIn V p :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hpV Subset.rfl hxv
  obtain ⟨L,hlc,hlp,hpl,hxl,hls⟩ := IntersectionAux.link_of_mem hv hxp
  refine ⟨L ∪ closure W,hlc.union hwcp,
    hlp.union x hxl (subset_closure hxin) isPreconnected_connectedComponentIn.closure,
    Or.inl hpl,Or.inr hx,?_⟩
  rintro y (hy|hy)
  · exact Or.inl (hls hy)
  by_cases hyY : y ∈ Y
  · exact Or.inr ⟨hyY,closedBall_subset_ball hδr (hwcl hy)⟩
  have hucl : y ∈ closure U :=
    closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hy
  have hyu : y ∈ U := by
    rw [hU] at hucl ⊢
    exact portsClosed hu ⟨hucl,hyY⟩
  exact Or.inl (hwin ⟨hy,hyu⟩)

theorem five_ports {Y E U A : Set ℂ} {b u : ℂ}
    (hY : IsClosed Y) (hp : LocalAccessMain.PropertyS Y) (hu : u ∉ Y)
    (hU : U = connectedComponentIn Yᶜ u) (hEU : E ⊆ U) (hA : A ⊆ Y)
    {R : Fin 5 → Set ℂ} (hdis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hpart : ∀ i, FinePart E U A (R i))
    (hacc : ∀ i Q, FinePart E U A Q → Q ⊆ R i → Crowded (A ∩ closure Q) b) :
    ∃ V S : Fin 5 → Set ℂ,
      (∀ i, V i ⊆ U ∧ (V i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i, S i ⊆ A ∧ Crowded (S i) b) ∧
      ∀ i a, a ∈ S i → EndAt Y (V i) a := by
  have ho : IsOpen U := by
    rw [hU]
    exact LocalAccessMain.isOpen_connectedComponentIn_complex hY.isOpen_compl u
  choose w hw using fun i => (hpart i).1
  let V (i : Fin 5) := connectedComponentIn (portsOpen E U (R i)) (w i)
  have hsv (i : Fin 5) : V i ⊆ portsOpen E U (R i) := connectedComponentIn_subset _ _
  have hq (i : Fin 5) : FinePart E U A (E ∩ V i) :=
    portsSlice ho hEU (hpart i) (hw i)
  refine ⟨V,fun i => A ∩ closure (E ∩ V i),?_,?_,?_,?_⟩
  · intro i
    exact ⟨(hsv i).trans portsSub,(hq i).1.mono inter_subset_right⟩
  · intro i j hij
    exact (portsDisjoint hEU (hpart i).2.1.1 (hpart j).2.1.1 (hdis i j hij)).mono
      (hsv i) (hsv j)
  · intro i
    exact ⟨inter_subset_left,hacc i _ (hq i) (fun _ h => portsTrace ⟨h.1,hsv i h.2⟩)⟩
  · intro i a ha
    exact portsEnd hY hp hu hU hEU hA (hpart i) ha

private lemma bridges_points (n : ℕ) (S : Fin n → Set ℂ)
    (hs : ∀ i, (S i).Infinite) :
    ∃ x : Fin n → ℂ, Function.Injective x ∧ ∀ i, x i ∈ S i := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hx, hmem⟩ := ih (fun i => S i.succ) (fun i => hs i.succ)
    obtain ⟨a, ha, hn⟩ := (hs 0).exists_notMem_finite (finite_range x)
    refine ⟨Fin.cons a x, Fin.cons_injective_iff.mpr ⟨hn, hx⟩, ?_⟩
    rw [Fin.forall_fin_succ]
    exact ⟨ha, fun i => by rw [Fin.cons_succ]; exact hmem i⟩

private lemma bridges_three (f : Fin 5 → Bool) :
    ∃ c : Fin 3 ↪ Fin 5, ∀ i, f (c i) = f (c 0) := by
  obtain ⟨v, hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (n := 2) (by norm_num)
  let U := Finset.univ.filter fun i => f i = v
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card U := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hv
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let c : Fin 3 ↪ Fin 5 := g.trans (Function.Embedding.subtype (· ∈ U))
  have hc (i) : f (c i) = v := (Finset.mem_filter.mp (g i).2).2
  exact ⟨c, fun i => (hc i).trans (hc 0).symm⟩

private lemma bridges_symm {Y O : Set ℂ} {x y : ℂ} (h : Bond Y O x y) :
    Bond Y O y x := by
  obtain ⟨D, hk, hp, hs, hx, hy⟩ := h
  exact ⟨D, hk, hp, hs, hy, hx⟩

private lemma bridges_join {Y O : Set ℂ} {x y z : ℂ}
    (h : Bond Y O x y) (h' : Bond Y O x z) : Bond Y O y z := by
  obtain ⟨D, hk, hp, hs, hx, hy⟩ := h
  obtain ⟨E, hk', hp', hs', hx', hz⟩ := h'
  exact ⟨D ∪ E, hk.union hk', IsPreconnected.union x hx hx' hp hp',
    union_subset hs hs', Or.inl hy, Or.inr hz⟩

private lemma bridges_other {Y O : Set ℂ} {b x y z : ℂ} (ho : IsOpen O) (hb : b ∈ O)
    (hf : ¬Fork Y b) (hx : x ≠ b ∧ Bond Y O b x) (hy : y ≠ b ∧ Bond Y O b y)
    (hz : z ≠ b ∧ Bond Y O b z) (hy' : ¬Bond Y (O \ {b}) x y)
    (hz' : ¬Bond Y (O \ {b}) x z) : Bond Y (O \ {b}) y z := by
  by_contra hn
  refine hf ⟨O, ho, hb, ![x,y,z], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hy'
    · exact hz'
    · exact fun h => hy' (bridges_symm h)
    · exact (hij rfl).elim
    · exact hn
    · exact fun h => hz' (bridges_symm h)
    · exact fun h => hn (bridges_symm h)
    · exact (hij rfl).elim

private lemma bridges_group {Y O : Set ℂ} {b : ℂ} (ho : IsOpen O) (hb : b ∈ O)
    (hf : ¬Fork Y b) (x : Fin 5 → ℂ) (hx : ∀ i, x i ≠ b ∧ Bond Y O b (x i)) :
    ∃ c : Fin 3 ↪ Fin 5, ∀ i, Bond Y (O \ {b}) (x (c 0)) (x (c i)) := by
  classical
  let side := fun i => decide (Bond Y (O \ {b}) (x 0) (x i))
  obtain ⟨c, hc⟩ := bridges_three side
  refine ⟨c, fun i => ?_⟩
  have he : Bond Y (O \ {b}) (x 0) (x (c i)) ↔ Bond Y (O \ {b}) (x 0) (x (c 0)) :=
    decide_eq_decide.mp (hc i)
  by_cases h : Bond Y (O \ {b}) (x 0) (x (c 0))
  · exact bridges_join h (he.mpr h)
  · exact bridges_other ho hb hf (hx 0) (hx (c 0)) (hx (c i)) h (mt he.mp h)

private def bridgesGood (Y : Set ℂ) (b : ℂ) (S : Fin 5 → Set ℂ)
    (c : Fin 3 ↪ Fin 5) (D : Set ℂ) : Prop :=
  IsCompact D ∧ IsPreconnected D ∧ D ⊆ Y ∧ b ∉ D ∧
    ∃ e : Fin 3 → ℂ, Function.Injective e ∧ ∀ i, e i ∈ D ∩ S (c i)

private lemma bridges_one {Y : Set ℂ} {b : ℂ} (hY : Chart Y) (hb : b ∈ Y)
    (hf : ¬ Fork Y b) {S : Fin 5 → Set ℂ}
    (hs : ∀ i, S i ⊆ Y ∧ Crowded (S i) b) {r : ℝ} (hr : 0 < r) :
    ∃ c : Fin 3 ↪ Fin 5, ∃ D, bridgesGood Y b S c D ∧ D ⊆ ball b r := by
  obtain ⟨t, ht, hm⟩ := hY (ball b r) isOpen_ball b ⟨hb, mem_ball_self hr⟩
  obtain ⟨x, hinj, hx⟩ := bridges_points 5 (fun i => ((S i ∩ ball b t) \ {b}))
    (fun i => ((hs i).2 t ht).sdiff (finite_singleton b))
  have hp (i) : x i ≠ b ∧ Bond Y (ball b r) b (x i) :=
    ⟨(hx i).2, hm _ ⟨(hs i).1 (hx i).1.1, (hx i).1.2⟩⟩
  obtain ⟨c, hc⟩ := bridges_group isOpen_ball (mem_ball_self hr) hf x hp
  unfold Bond at hc
  choose D hD using hc
  have hsub : (⋃ i, D i) ⊆ Y ∩ (ball b r \ {b}) :=
    iUnion_subset fun i => (hD i).2.2.1
  refine ⟨c, ⋃ i, D i, ⟨isCompact_iUnion fun i => (hD i).1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isPreconnected_iUnion ⟨x (c 0), mem_iInter.mpr fun i => (hD i).2.2.2.1⟩
      fun i => (hD i).2.1
  · exact fun _ hz => (hsub hz).1
  · exact fun hz => (hsub hz).2.2 rfl
  · exact ⟨x ∘ c, hinj.comp c.injective, fun i =>
      ⟨mem_iUnion.mpr ⟨i, (hD i).2.2.2.2⟩, (hx (c i)).1.1⟩⟩
  · exact fun _ hz => (hsub hz).2.1

private lemma bridges_repeat {b : ℂ} {P : Set ℂ → Prop}
    (h : ∀ O ∈ 𝓝 b, ∃ D, P D ∧ IsCompact D ∧ b ∉ D ∧ D ⊆ O)
    (n : ℕ) :
    ∃ D : Fin n → Set ℂ, (∀ i, P (D i) ∧ IsCompact (D i) ∧ b ∉ D i) ∧
      ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨D, hd, hdis⟩ := ih
    have hk : IsCompact (⋃ i, D i) := isCompact_iUnion fun i => (hd i).2.1
    have hb : b ∈ (⋃ i, D i)ᶜ := by
      intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (hd i).2.2 hi
    obtain ⟨E, he, hc, hne, hs⟩ := h _ (hk.isClosed.isOpen_compl.mem_nhds hb)
    have ht (i) : Disjoint E (D i) :=
      disjoint_left.mpr fun _ hx hy => hs hx (mem_iUnion.mpr ⟨i,hy⟩)
    refine ⟨Fin.cons E D, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨⟨he, hc, hne⟩, fun i => by rw [Fin.cons_succ]; exact hd i⟩
    · rw [Fin.forall_fin_succ]
      constructor
      · rw [Fin.forall_fin_succ]
        refine ⟨fun hn => (hn rfl).elim, fun j _ => ?_⟩
        rw [Fin.cons_zero, Fin.cons_succ]
        exact ht j
      · intro i
        rw [Fin.forall_fin_succ]
        constructor
        · intro _
          rw [Fin.cons_zero, Fin.cons_succ]
          exact (ht i).symm
        · intro j hij
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hdis i j fun h => hij (congrArg Fin.succ h)

theorem three_bridges {Y : Set ℂ} {b : ℂ} (hY : Chart Y) (hb : b ∈ Y)
    (hf : ¬ Fork Y b) {S : Fin 5 → Set ℂ}
    (hs : ∀ i, S i ⊆ Y ∧ Crowded (S i) b) : Nonempty (Span Y S) := by
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ c : Fin 3 ↪ Fin 5, ∃ D,
      bridgesGood Y b S c D ∧ D ⊆ ball b r := by
    filter_upwards [self_mem_nhdsWithin] with r hr using bridges_one hY hb hf hs hr
  obtain ⟨c, hc⟩ := frequently_exists.mp hr.frequently
  have ho (O : Set ℂ) (hO : O ∈ 𝓝 b) : ∃ D,
      bridgesGood Y b S c D ∧ IsCompact D ∧ b ∉ D ∧ D ⊆ O := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hO
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
    obtain ⟨_, ⟨D, hd, hs⟩, ht⟩ := (hc.and_eventually he).exists
    exact ⟨D, hd, hd.1, hd.2.2.2.1, hs.trans ((ball_subset_ball ht.le).trans hsub)⟩
  obtain ⟨D, hD, hdis⟩ := bridges_repeat ho 3
  have hg (j) : bridgesGood Y b S c (D j) := (hD j).1
  choose e he using fun j => (hg j).2.2.2.2
  exact ⟨⟨c, c.injective, D, fun i j => e j i,
    fun j => (hg j).1, fun j => (hg j).2.1, fun j => (hg j).2.2.1, hdis,
    fun i j => (he j).2 i, fun _ _ j hn heq => hn ((he j).1 heq)⟩⟩

-- The open strict nearest-point regions separate all nine endpoints.
-- We shrink them further away from the two other compact bridges.
private lemma triple_neighborhood {Y : Set ℂ} {S : Fin 5 → Set ℂ} (sp : Span Y S)
    (i j : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (sp.endpoint i j) r,
      (∀ k, j ≠ k → x ∉ sp.bridge k) ∧
      ∀ a k, i ≠ a ∨ j ≠ k → dist x (sp.endpoint i j) < dist x (sp.endpoint a k) := by
  have hclear : ∀ᶠ x in 𝓝 (sp.endpoint i j), ∀ k, j ≠ k → x ∉ sp.bridge k := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun h => ?_
    exact (sp.compact k).isClosed.isOpen_compl.mem_nhds
      (disjoint_left.mp (sp.apart j k h) (sp.contact i j).1)
  have hdist : ∀ᶠ x in 𝓝 (sp.endpoint i j), ∀ a k, i ≠ a ∨ j ≠ k →
      dist x (sp.endpoint i j) < dist x (sp.endpoint a k) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun k => eventually_all.mpr fun h => ?_
    have hn : sp.endpoint i j ≠ sp.endpoint a k := by
      by_cases hjk : j = k
      · subst k
        exact sp.distinct i a j (h.resolve_right (not_not.mpr rfl))
      · intro he
        exact disjoint_left.mp (sp.apart j k hjk) (sp.contact i j).1
          (he.symm ▸ (sp.contact a k).1)
    exact (isOpen_lt (continuous_id.dist (continuous_const (y := sp.endpoint i j)))
      (continuous_id.dist (continuous_const (y := sp.endpoint a k)))).mem_nhds
      (by simpa only [mem_ofPred_eq, id_eq, dist_self] using dist_pos.mpr hn)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hclear.and hdist)
  exact ⟨r, hr, fun _ hx => h (mem_ball.mp hx)⟩

theorem bridge_impossible {Y : Set ℂ} {V S : Fin 5 → Set ℂ}
    (hv : ∀ i, V i ⊆ Yᶜ ∧ (V i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (he : ∀ i a, a ∈ S i → EndAt Y (V i) a)
    (sp : Span Y S) : False := by
  choose pin hpin using fun i : Fin 3 => (hv (sp.color i)).2
  choose r hr hball using triple_neighborhood sp
  choose L hL hconn hstart hend hsub using fun i j : Fin 3 =>
    he (sp.color i) (sp.endpoint i j) (sp.contact i j).2 (pin i) (hpin i) (r i j) (hr i j)
  have havoid (i j k : Fin 3) (h : j ≠ k) : Disjoint (L i j) (sp.bridge k) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases hsub i j hx with hn | hn
    · exact (hv (sp.color i)).1 hn (sp.inside k hy)
    · exact (hball i j x hn.2).1 k h hy
  have hlegs (i a : Fin 3) (hia : i ≠ a) (j k : Fin 3) : Disjoint (L i j) (L a k) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases hsub i j hx with hf | hf <;> rcases hsub a k hy with hg | hg
    · exact disjoint_left.mp (hd _ _ (sp.inj.ne hia)) hf hg
    · exact (hv _).1 hf hg.1
    · exact (hv _).1 hg hf.1
    · exact lt_asymm ((hball i j x hf.2).2 a k (Or.inl hia))
        ((hball a k x hg.2).2 i j (Or.inl hia.symm))
  let R : Fin 3 → MarkedClosureAux.Triple.Row sp.bridge := fun i =>
    { pin := pin i
      leg := L i
      compact := hL i
      connected := hconn i
      start := hstart i
      finish := fun j => ⟨_, hend i j, (sp.contact i j).1⟩
      clear := havoid i }
  refine MarkedClosureAux.Triple.Row.impossible R sp.compact sp.conn sp.apart ?_
  intro i a hia
  change Disjoint (⋃ j, L i j) (⋃ k, L a k)
  exact disjoint_iUnion_left.mpr fun j => disjoint_iUnion_right.mpr (hlegs i a hia j)

theorem support_space {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, Full f := by
  filter_upwards [Conjectures.BrownianBuriedPoints.Support P inferInstance hB] with f hf
  intro C hl z hz r hr
  exact ((hf C hl).1 z).mp (subset_closure hz) r hr

private theorem reduction_live {f : Ω} {C : Set ℂ} (hl : Live f C) :
    C ⊆ KSet (T f 1) ∧ IsPreconnected C ∧ closure C ∩ KSet (T f 1) ⊆ C := by
  obtain ⟨⟨z,hz,rfl⟩,_⟩ := hl
  exact ⟨connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn,
    (CatalogueProof.restore hz).subset⟩

private theorem reduction_patch {Y : Set ℂ} {u : ℂ} (hu : u ∉ Y) :
    closure (connectedComponentIn Yᶜ u) ∩ Yᶜ ⊆ connectedComponentIn Yᶜ u := by
  let R := connectedComponentIn Yᶜ u
  have hs : R ⊆ closure R ∩ Yᶜ :=
    fun _ hy => ⟨subset_closure hy,connectedComponentIn_subset _ _ hy⟩
  have hp : IsPreconnected R := isPreconnected_connectedComponentIn
  exact (hp.subset_closure hs inter_subset_left).subset_connectedComponentIn
    (hs (mem_connectedComponentIn hu)) inter_subset_right

private theorem reduction_oldSubset {f : Ω} {c s : ℝ} {C : Set ℂ}
    (hl : Live f C) (hx : X f s ∈ C) : Old f c s 1 ⊆ closure C := by
  obtain ⟨⟨z,_,hC⟩,_⟩ := hl
  rw [hC] at hx ⊢
  change X f s ∈ connectedComponentIn (KSet (T f 1)) z at hx
  change _ ⊆ closure (connectedComponentIn (KSet (T f 1)) z)
  rw [connectedComponentIn_eq hx]
  exact closure_mono (connectedComponentIn_mono _ inter_subset_left)

private theorem reduction_inPrior {f : Ω} {c : ℝ} {C U : Set ℂ} (hl : Live f C)
    (hU : U ⊆ (late f c)ᶜ) : C ∩ U ⊆ T f c := by
  intro z hz
  obtain ⟨t,ht,htz⟩ := ((reduction_live hl).1 hz.1).1
  refine ⟨t, ⟨ht.1, ?_⟩,htz⟩
  exact le_of_not_gt fun hx => hU hz.2 ⟨t,⟨hx.le,ht.2⟩,htz⟩

private theorem reduction_foot {f : Ω} {c : ℝ} (C : Set ℂ) (hl : Live f C)
    (hpost : 0 < L_real {t | t ∈ Icc c 1 ∧ X f t ∈ C})
    {u : ℂ} (hu : u ∉ late f c) (hU : IsOpen (connectedComponentIn (late f c)ᶜ u))
    (R : Set ℂ) (hne : R.Nonempty) (hb : Both (C ∩ connectedComponentIn (late f c)ᶜ u) R) :
    ((C ∩ (T f c ∩ late f c)) ∩ closure R).Nonempty := by
  let U := connectedComponentIn (late f c)ᶜ u
  have hUY : U ⊆ (late f c)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨V,hV,he⟩ := hb.1
  have he' : C ∩ (U ∩ V) = R := (inter_assoc _ _ _).symm.trans he
  have hRT : closure R ⊆ T f c := by
    have ht : R ⊆ C ∩ U := he ▸ inter_subset_left
    exact closure_minimal (ht.trans (reduction_inPrior hl hUY))
      (isCompact_Icc.image (continuous_X f)).isClosed
  by_contra hn
  have hin : C ∩ closure R ⊆ R := by
    intro z hz
    have hy : z ∉ late f c := fun h => hn ⟨z,⟨hz.1,hRT hz.2,h⟩,hz.2⟩
    have hru : R ⊆ U := he' ▸ (inter_subset_right.trans inter_subset_left)
    exact hb.2 ⟨hz.2, hz.1, reduction_patch hu ⟨closure_mono hru hz.2, hy⟩⟩
  have hcov : C ⊆ U ∩ V ∪ (closure R)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ closure R
    · exact Or.inl (show z ∈ C ∩ (U ∩ V) from he'.symm ▸ hin ⟨hz,hz'⟩).2
    · exact Or.inr hz'
  have hdis : C ∩ ((U ∩ V) ∩ (closure R)ᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    exact hz.2.2 (subset_closure (he' ▸ (show z ∈ C ∩ (U ∩ V) from ⟨hz.1,hz.2.1⟩)))
  rcases (isPreconnected_iff_subset_of_disjoint.mp (reduction_live hl).2.1
      _ _ (hU.inter hV) isClosed_closure.isOpen_compl hcov hdis) with h|h
  · obtain ⟨t,ht,ht'⟩ := nonempty_of_measure_ne_zero hpost.ne'
    exact hUY (h ht').1 ⟨t,ht,rfl⟩
  · obtain ⟨z,hz⟩ := hne
    exact h (show z ∈ C ∩ (U ∩ V) from he'.symm ▸ hz).1 (subset_closure hz)

private theorem reduction_ban {f : Ω} {c : ℝ}
    (hfull : Full f) {S : Set ℝ} (hsafe : ∀ s ∈ S, X f s ∉ late f c ∧ Safe f c s)
    (hsamp : ∀ C : Set ℂ, Live f C → ∀ V : Set ℂ, IsOpen V →
        0 < occMass f c (C ∩ V) → ∃ s ∈ S, X f s ∈ C ∩ V)
    {C : Set ℂ} (hl : Live f C)
    {B : Set ℂ} (hck : IsCompact B) (hA : C ∩ (T f c ∩ late f c) ⊆ B)
    (hct : B.Countable) {U : Set ℂ} (ho : IsOpen U) (hU : U ⊆ (late f c)ᶜ) :
    Ban (C ∩ U) (C ∩ (T f c ∩ late f c)) := by
  rintro P ⟨z,hz⟩ ⟨V,hV,he⟩ L hL hPL hLE ⟨w,hw,hw'⟩
  have hze : z ∈ (C ∩ U) ∩ V := he.symm ▸ hz
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp (ho.inter hV) z ⟨hze.1.2,hze.2⟩
  have hpos : 0 < occMass f c (C ∩ (U ∩ V)) := by
    refine lt_of_lt_of_le (hfull C hl z hze.1.1 r hr) (measure_mono ?_)
    rintro t ⟨ht,ht'⟩
    have htuv : X f t ∈ U ∩ V := hr' ht'.2
    have htc : t ≤ c := le_of_not_gt fun hx => hU htuv.1 ⟨t,⟨hx.le,ht.2⟩,rfl⟩
    exact ⟨⟨ht.1,htc⟩,ht'.1,htuv⟩
  obtain ⟨s,hs,hsc,hsuv⟩ := hsamp C hl _ (ho.inter hV) hpos
  have hsp : X f s ∈ P := he ▸ (show X f s ∈ (C ∩ U) ∩ V from ⟨⟨hsc,hsuv.1⟩,hsuv.2⟩)
  have hLK : L ⊆ KSet (T f 1) ∩ T f c := by
    intro a ha
    rcases hLE ha with h|h
    · exact ⟨(reduction_live hl).1 h.1, reduction_inPrior hl hU h⟩
    · exact ⟨(reduction_live hl).1 h.1, h.2.1⟩
  have hsub := hL.subset_connectedComponentIn (hPL hsp) hLK
  have hfold : Old f c s 1 ⊆ T f c := by
    apply closure_minimal
    · exact (connectedComponentIn_subset _ _).trans inter_subset_right
    · exact (isCompact_Icc.image (continuous_X f)).isClosed
  have hit : Old f c s 1 ∩ KSet (T f 1) ∩ late f c ⊆ B := by
    rintro z ⟨⟨hz',hk⟩,hy⟩
    exact hA ⟨(reduction_live hl).2.2 ⟨reduction_oldSubset hl hsc hz', hk⟩,hfold hz',hy⟩
  exact Set.disjoint_left.mp ((hsafe s hs).2.2 B hck hct hit) (subset_closure (hsub hw)) hw'.2.2

theorem local_setup {f : Ω} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hfull : Full f) (hchart : Chart (late f c)) (hbur : X f c ∈ KSet (late f c))
    (hfork : ∀ b ∈ T f c ∩ late f c, b ≠ X f c → ¬ Fork (late f c) b)
    {S : Set ℝ} (hS : S ⊆ Ioo 0 c)
    (hsafe : ∀ s ∈ S, X f s ∉ late f c ∧ Safe f c s)
    (hsamp : ∀ C : Set ℂ, Live f C → ∀ V : Set ℂ, IsOpen V →
        0 < occMass f c (C ∩ V) → ∃ s ∈ S, X f s ∈ C ∩ V)
    (C : Set ℂ) (hl : Live f C) (hpre : 0 < occMass f c C)
    (hpost : 0 < L_real {t | t ∈ Icc c 1 ∧ X f t ∈ C})
    (B : Set ℂ) (hck : IsCompact B) (hA : C ∩ (T f c ∩ late f c) ⊆ B)
    (hsub : B ⊆ closure C ∩ (T f c ∩ late f c)) (hct : B.Countable) :
    ∃ U E : Set ℂ, ∃ u : ℂ,
      IsClosed (late f c) ∧ LocalAccessMain.PropertyS (late f c) ∧ u ∉ late f c ∧
      U = connectedComponentIn (late f c)ᶜ u ∧
      (∀ b ∈ B ∩ closure U, ¬ Fork (late f c) b) ∧
      E ⊆ U ∧ E.Nonempty ∧
      (∀ R : Set ℂ, R.Nonempty → Both E R →
        ((C ∩ (T f c ∩ late f c)) ∩ closure R).Nonempty) ∧
      Ban E (C ∩ (T f c ∩ late f c)) := by
  have _ := hchart
  have _ := hS
  have hpre' : 0 < occMass f c (C ∩ univ) := by rwa [inter_univ]
  obtain ⟨s,hs,hsC,_⟩ := hsamp C hl _ isOpen_univ hpre'
  let u := X f s
  have hu : u ∉ late f c := (hsafe s hs).1
  let U := connectedComponentIn (late f c)ᶜ u
  have hY : IsClosed (late f c) := (isCompact_Icc.image (continuous_X f)).isClosed
  have ho : IsOpen U := LocalAccessMain.isOpen_connectedComponentIn_complex hY.isOpen_compl _
  have hub : U ⊆ (late f c)ᶜ := connectedComponentIn_subset _ _
  have hp : LocalAccessMain.PropertyS (late f c) := probes_property f hc.le hc1.le le_rfl
  refine ⟨U,C ∩ U,u,hY,hp,hu,rfl,?_,inter_subset_right,
    ⟨u,hsC,mem_connectedComponentIn hu⟩,reduction_foot C hl hpost hu ho,
    reduction_ban hfull hsafe hsamp hl hck hA hct ho hub⟩
  intro b hb
  apply hfork b (hsub hb.1).2
  intro he
  subst b
  exact hbur.2 ⟨u,hu,hb.2,fun h => hub (interior_subset h) hbur.1⟩

theorem mark_ready {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {s c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hs : s ∈ Ioo 0 c) :
    ∀ᵐ f ∂P.prod P, X f s ∉ late f c ∧ Safe f c s := by
  obtain ⟨H,hH,hv⟩ := probe_data hB hc hc1 hs
  have h0 := hH c (by simp only [net, mem_insert_iff, true_or])
  have h1 := perfect_hit hB hc.le hc1 (observed_known hc.le h0)
    (Filter.Eventually.of_forall fun f => (h0.2.1 f).isClosed)
  have hd : ∀ᵐ f ∂P.prod P, ∀ i : Base, Deep f (entry c H (cell i) f) :=
    ae_all_iff.mpr fun i => deep_alarm hB (entry_known hc hc1 hH _ (cell_open i)).1
  have hr : ∀ᵐ f ∂P.prod P, ∀ i : Base, ∀ r : ℚ, c < (r : ℝ) → (r : ℝ) < 1 →
      Rich f (r : ℝ) (afterEntry c H (cell i) r f) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro r
    by_cases hb : c < (r : ℝ) ∧ (r : ℝ) < 1
    · have he := (entry_known hc hc1 hH _ (cell_open i)).2 r hb.1 hb.2
      have hcl : ∀ᵐ f ∂P.prod P, IsClosed (afterEntry c H (cell i) r f) := by
        filter_upwards with f
        unfold afterEntry
        simp only [ofPred_forall]
        exact isClosed_iInter fun t => isClosed_iInter fun ht =>
          isClosed_iInter fun _ => isClosed_iInter fun _ => ((hH t ht).2.1 f).isClosed
      filter_upwards [perfect_hit hB (hc.trans hb.1).le hb.2 he hcl] with f hf _ _
      exact hf
    · filter_upwards with f h₁ h₂
      exact (hb ⟨h₁,h₂⟩).elim
  filter_upwards [hv, h1, hd, hr, avoid_forks hB hc hc1] with f hu hRich hDeep hAll hz
  exact ⟨hu.2.1, large_tip hc hc1 hs hu.1 hu.2.1 hz.2.2.1 hu.2.2 hDeep hRich hAll⟩

theorem finish_planar {Y E U A B : Set ℂ} {u : ℂ}
    (hY : IsClosed Y) (hp : LocalAccessMain.PropertyS Y) (hu : u ∉ Y)
    (hU : U = connectedComponentIn Yᶜ u)
    (ht : Chart Y) (hf : ∀ b ∈ B ∩ closure U, ¬ Fork Y b)
    (hEU : E ⊆ U) (hne : E.Nonempty) (hAY : A ⊆ Y) (hBY : B ⊆ Y)
    (hA : A ⊆ B) (hck : IsCompact B) (hct : B.Countable)
    (hh : ∀ R : Set ℂ, R.Nonempty → Both E R → (A ∩ closure R).Nonempty)
    (hban : Ban E A) : False := by
  obtain ⟨b,hb,R,hr,hr',hacc⟩ := five_pieces hEU hne hA hck hct hh hban
  obtain ⟨V,S,hv,hd,hs,he⟩ := five_ports hY hp hu hU hEU hAY hr hr' hacc
  obtain ⟨sp⟩ := three_bridges ht (hBY hb.1) (hf b hb)
    (S := S) (fun i => ⟨(hs i).1.trans hAY,(hs i).2⟩)
  exact bridge_impossible (fun i => ⟨(hv i).1.trans
    (hU ▸ connectedComponentIn_subset Yᶜ u), (hv i).2⟩) hd he sp

theorem assembled {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∀ᵐ f ∂P.prod P, ∀ C : Set ℂ, Live f C → 0 < occMass f c C →
        0 < L_real {t | t ∈ Icc c 1 ∧ X f t ∈ C} →
        (C ∩ (T f c ∩ late f c)).Infinite ∧
        ∀ B : Set ℂ, IsCompact B → C ∩ (T f c ∩ late f c) ⊆ B →
        B ⊆ closure C ∩ (T f c ∩ late f c) → ¬ B.Countable := by
  obtain ⟨S,hct,hS,hp⟩ := choose_samples hB hc hc1
  have hr : ∀ᵐ f ∂P.prod P, ∀ s ∈ S, X f s ∉ late f c ∧ Safe f c s :=
    (ae_ball_iff hct).mpr fun s hs => mark_ready hB hc hc1 (hS hs)
  filter_upwards [hp, hr, avoid_forks hB hc hc1, support_space hB] with f hsample hready ho hf
  intro C hl hl' hl''
  have no : ∀ B : Set ℂ, IsCompact B → C ∩ (T f c ∩ late f c) ⊆ B →
        B ⊆ closure C ∩ (T f c ∩ late f c) → ¬ B.Countable := by
    intro B hck hA hsub hcount
    obtain ⟨U,E,u,hy,hps,hu,hU,hfork,heu,he,hh,hban⟩ :=
      local_setup hc hc1 hf ho.1 ho.2.1 ho.2.2.2 hS hready hsample C hl hl' hl'' B hck hA hsub hcount
    exact finish_planar (A := C ∩ (T f c ∩ late f c)) hy hps hu hU ho.1 hfork heu he (fun _ hz => hz.2.2)
      (fun _ hz => (hsub hz).2.2) hA hck hcount hh hban
  refine ⟨?_,no⟩
  intro hfin
  exact no _ hfin.isCompact Subset.rfl (fun _ hz => ⟨subset_closure hz.1,hz.2⟩) hfin.countable

end Conjectures.BrownianBuriedPoints.SeamAux
end

private abbrev seamStatement : Prop := (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let live (f : Ω) (C : Set ℂ) := (∃ x ∈ K (T f 1), C = D f 1 x) ∧ 0 < mass f 1 C
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ f in MeasureTheory.ae μ,
    ∀ C : Set ℂ, live f C → 0 < mass f c C → 0 < L {t | t ∈ Set.Icc c 1 ∧ X f t ∈ C} →
    let S := T f c ∩ (X f '' Set.Icc c 1)
    let A := C ∩ S
    let J := closure C ∩ S
    A.Infinite ∧ ∀ B : Set ℂ, IsCompact B → A ⊆ B → B ⊆ J → ¬ B.Countable)

theorem Conjectures.BrownianBuriedPoints.Seam : seamStatement := by
  unfold seamStatement
  exact fun P hP hB => @Conjectures.BrownianBuriedPoints.SeamAux.assembled P hP hB
