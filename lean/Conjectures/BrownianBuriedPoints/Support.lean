import Mathlib
import Conjectures.BrownianBuriedPoints.RootDichotomy
import Conjectures.BrownianBuriedPoints.Catalogue
import Conjectures.BrownianBuriedPoints.Exposed.MultiBallLoop
import Conjectures.BrownianBuriedPoints.FrozenTargets
import Conjectures.BrownianBuriedPoints.Splice

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.SupportAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

def seeds (f : Ω) (C : Set ℂ) : Prop :=
  C ⊆ KSet (T f 1) ∧ IsConnected C ∧ ¬ C.Subsingleton ∧ 0 < occMass f 1 C

def draws (N : ℝ) (H : Set ℂ → Prop) : Set Ω :=
  {f | T f 1 ⊆ closedBall 0 N ∧ ∃ C, seeds f C ∧ H C}

structure Crossing (μ : Measure Ω) where
  N : ℝ
  hN : 0 < N
  H : Set ℂ → Prop
  V : Set ℂ → Prop
  hH : 0 < μ (draws N H)
  hV : 0 < μ (draws N V)
  w : ℂ × ℂ
  live : w.2 ≠ 0
  cross : ∀ᶠ u in 𝓝 w, ∀ C D : Set ℂ, H C → V D →
    IsConnected C → IsConnected D → C ⊆ closedBall 0 N → D ⊆ closedBall 0 N →
    (closure C ∩ (aff u '' D)).Nonempty

structure Piece (μ : Measure Ω) where
  N : ℝ
  hN : 0 < N
  Q : Set ℂ → Prop
  pos : 0 < μ (draws N Q)
  a : ℂ
  b : ℂ
  hb : b ≠ 0
  W : Set ℂ
  hw : W ∈ 𝓝 a

def Piece.placed {μ : Measure Ω} (p : Piece μ) (f : Ω) (t : ℝ) : Prop :=
  ∃ x ∈ p.W, ∃ C : Set ℂ, p.Q C ∧ IsConnected C ∧ C ⊆ closedBall 0 p.N ∧
    MapsTo (fun y => x + p.b*y) C (KSet (T f t)) ∧
    0 < occMass f t ((fun y => x + p.b*y) '' C)

def complete {μ : Measure Ω} (ps : List (Piece μ)) (f : Ω) (t : ℝ) : Prop :=
  ∀ p ∈ ps, p.placed f t

def rich (f : Ω) (t : ℝ) (C : Set ℂ) : Prop :=
  C ⊆ KSet (T f t) ∧ IsConnected C ∧ 0 < occMass f t C

def frame (t r R : ℝ) (f : Ω) : Prop :=
  ∃ A : Set ℂ, InfiniteArmsAux.barrier r R A ∧
    ∀ p ∈ A, ∃ C : Set ℂ, rich f t C ∧ p ∈ closure C

def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def plenty (μ : Measure Ω) : Prop :=
  ∀ δ d : ℝ, 0 < δ → 0 < d →
    Tendsto (fun n : ℕ => μ.real {f | frame δ (eps n) d f}) atTop (𝓝 1)

abbrev Env := ℝ × ℂ × Ω

def envLaw (μ : Measure Ω) : Measure Env :=
  (volume.restrict I_unit).prod ((gauss2D 1).prod μ)

def past (c : ℝ) (y : Env) (f : Ω) (t : ℝ) : Set ℂ :=
  T f t ∪ ((fun z => y.2.1 + z) '' T y.2.2 (1-c))

def marker (a c : ℝ) (y : Env) (f : Ω) : ℂ :=
  if y.1 ≤ a then X f y.1 else y.2.1 + X y.2.2 (y.1-c)

def shade (a c t : ℝ) (y : Env) (f : Ω) : Set ℂ :=
  closure (connectedComponentIn (KSet (past c y f t)) (marker a c y f))

def dry (a w : ℝ) (f : Ω) (H : Set ℂ) : Prop :=
  (volume : Measure ℝ) {u | u ∈ Icc a w ∧ X f u ∈ H} = 0

def probe (a c t : ℝ) (m n : ℕ) (y : Env) (f : Ω) (H : Set ℂ) : Prop :=
  eps m < dist (marker a c y f) (X f t) ∧ (H ∩ ball (X f t) (eps n)).Nonempty

abbrev Grid (a v : ℝ) := {b : ℚ // a ≤ (b:ℝ) ∧ (b:ℝ) ≤ v}

def clears (a v w c : ℝ) (y : Env) (f : Ω) : Prop :=
  dry a w f (shade a c w y f) →
  ∀ m : ℕ, ∃ n : ℕ, ∀ b : Grid a v, ¬probe a c b.1 m n y f (shade a c b.1 y f)

def readEnv (c : ℝ) (f : Ω) (s : ℝ) : Env := (s, X f c, shiftMap2 c.toNNReal f)

def clearPath (f : Ω) (s : ℝ) : Prop :=
  ∀ a v w c : ℚ, 0 ≤ a → a < v → v < w → w < c → c ≤ 1 →
    clears a v w c (readEnv c f s) f

def once (f : Ω) (s : ℝ) : Prop :=
  ∀ t ∈ I_unit, X f t = X f s → t = s

def typical (f : Ω) : Prop :=
  once f 0 ∧ once f 1 ∧ ∀ᵐ s ∂volume.restrict I_unit, once f s

def live (f : Ω) (C : Set ℂ) : Prop :=
  (∃ x ∈ KSet (T f 1), C = DComp f 1 x) ∧ 0 < occMass f 1 C

def supports (f : Ω) : Prop :=
  ∀ C : Set ℂ, live f C →
  let A := {u : ℝ | u ∈ I_unit ∧ X f u ∈ C}
  let U := {u ∈ A | ∀ v ∈ I_unit, X f v = X f u → v = u}
  (∀ x : ℂ, x ∈ closure C ↔ (∀ r : ℝ, 0 < r → 0 < occMass f 1 (C ∩ ball x r))) ∧
  (∀ t ∈ I_unit, (X f t ∈ closure C ↔
    (∀ r : ℝ, 0 < r → 0 < (volume : Measure ℝ) (A ∩ ball t r))) ∧
    (X f t ∈ closure C ↔ t ∈ closure U))

-- The argument uses the verified Brownian results of MarkedClosure,
-- RootDichotomy, FiniteContact, Clock, Excursions, Splice, and Intersection.
-- The occupied configurations are constructed in finite windows.
-- Scanning the retained path in forward time leaves fresh increments.

section

theorem affine_buried {A S : Set ℂ} {o z : ℂ} (hz : z ≠ 0)
    (h : MapsTo (fun x => o + z*x) A S) :
    MapsTo (fun x => o + z*x) (KSet A) (KSet S) := by
  let g : ℂ → ℂ := fun y => (y-o)/z
  have hg : Continuous g := (continuous_id.sub continuous_const).div_const z
  have hc : MapsTo g Sᶜ Aᶜ := by
    intro y hy hA
    apply hy
    have e : o + z * g y = y := by
      rw [show g y = (y-o)/z from rfl, mul_div_cancel₀ _ hz, add_sub_cancel]
    exact e ▸ h hA
  intro x hx
  refine ⟨h hx.1, ?_⟩
  rintro ⟨y, hy, hf⟩
  have hcomp : MapsTo g (connectedComponentIn Sᶜ y) (connectedComponentIn Aᶜ (g y)) :=
    (hg.continuousOn.mapsTo_connectedComponentIn (show y ∈ Sᶜ from hy)).mono_right
      (connectedComponentIn_mono _ hc.image_subset)
  have hcl : g (o + z*x) ∈ closure (connectedComponentIn Aᶜ (g y)) :=
    hcomp.closure hg hf.1
  rw [show g (o + z*x) = x by simp [g, hz]] at hcl
  exact hx.2 ⟨g y, hc hy, hcl, fun hi =>
    (connectedComponentIn_subset _ _ (interior_subset hi)) hx.1⟩

end

section

open IntersectionAux

private lemma lock_trace_compact (f : Ω) : IsCompact (T f 1) :=
  isCompact_Icc.image (ExcursionsBrownianBase.continuous_X f)

private lemma lock_closure_subset {f : Ω} {C : Set ℂ} (h : seeds f C) :
    closure C ⊆ T f 1 :=
  closure_minimal (fun _ hx => (h.1 hx).1) (lock_trace_compact f).isClosed

private def lockShield (i : Test) (C : Set ℂ) : Prop :=
  lo i ∉ closure C ∧ IntersectionAux.hi i ∉ closure C ∧
    Blocks (window i) (lo i) (IntersectionAux.hi i) (closure C)

private lemma lock_extract {μ : Measure Ω}
    (h : 0 < μ {f | ∃ C, seeds f C}) :
    ∃ (N : ℝ) (x y : ℂ) (i : Test), 0 < N ∧ x ≠ y ∧
      lo i ∈ window i ∧ IntersectionAux.hi i ∈ window i ∧
      0 < μ (draws N (lockShield i)) ∧
      ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (draws N (PairIn U)) := by
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis (ℂ × ℂ)
  have he : ∀ᵐ f ∂μ, ∀ n : ℕ, ∀ i : Test, f ∈ draws n (lockShield i) →
      0 < μ (draws n (lockShield i)) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => typical_event μ _
  have hp : ∀ᵐ f ∂μ, ∀ n j : ℕ, f ∈ draws n (PairIn (B j)) →
      0 < μ (draws n (PairIn (B j))) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => typical_event μ _
  obtain ⟨f, ⟨C, hC⟩, hf, hfp⟩ := sample_pos h (he.and hp)
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hC.2.2.1
  have hT := lock_trace_compact f
  obtain ⟨r, hr, hrT⟩ := hT.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hbound : T f 1 ⊆ closedBall 0 (n : ℝ) :=
    hrT.trans (closedBall_subset_closedBall hn.le)
  have hs := lock_closure_subset hC
  have hc := hT.of_isClosed_subset isClosed_closure hs
  obtain ⟨i, hl, hu, hsep⟩ := exists_test hT hs hc hC.2.1.2.closure
    (fun hsub => hC.2.2.1 (subsingleton_closure.mp hsub))
  refine ⟨n, x, y, i, hr.trans hn, hxy, hl.1, hu.1, hf n i ?_, ?_⟩
  · exact ⟨hbound, C, hC, fun hmem => hl.2 (hs hmem), fun hmem => hu.2 (hs hmem), hsep⟩
  · intro U ho hmem
    obtain ⟨V, ⟨j, rfl⟩, hm, hv⟩ := hB.exists_subset_of_mem_open hmem ho
    refine lt_of_lt_of_le (hfp n j ⟨hbound, C, hC, x, hx, y, hy, hm⟩) (measure_mono ?_)
    rintro g ⟨ht, D, hd, a, ha, c, hc', hac⟩
    exact ⟨ht, D, hd, a, ha, c, hc', hv hac⟩

private def lockFree (μ : Measure Ω) (i : Test) : Set ℂ :=
  {p | ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → p ∉ closure C}

private def lockReach (μ : Measure Ω) (N : ℝ) (i : Test) (p q : ℂ) : Prop :=
  ∀ᵐ f ∂μ, ∀ C, seeds f C → T f 1 ⊆ closedBall 0 N → lockShield i C →
    q ∈ connectedComponentIn (window i \ closure C) p

private lemma lock_trans {μ : Measure Ω} {N : ℝ} {i : Test}
    (p q r : ℂ) (h : lockReach μ N i p q) (h' : lockReach μ N i q r) :
    lockReach μ N i p r := by
  unfold lockReach at *
  filter_upwards [h, h'] with f hf hf'
  intro C hc ht he
  rw [connectedComponentIn_eq (hf C hc ht he)]
  exact hf' C hc ht he

private lemma lock_local {x y : ℂ} (N : ℝ) {U : Set ℂ}
    (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ p ∈ V, ∀ q ∈ V, ∀ t ∈ closedBall (0:ℂ) N, aff (align x y p q) t ∈ U := by
  have ht : ∀ᶠ a : ℂ × ℂ in 𝓝 (z,z), ∀ t ∈ closedBall (0:ℂ) N,
      aff (align x y a.1 a.2) t ∈ U := by
    apply tubeAt (g := fun a : ℂ × ℂ => aff (align x y a.1 a.2))
      (isCompact_closedBall _ _) ho
    · unfold aff align
      fun_prop
    · intro t _
      simpa only [aff, align, sub_self, zero_div, zero_mul, sub_zero, add_zero] using hz
  obtain ⟨A, B, ha, hza, hb, hzb, hab⟩ := mem_nhds_prod_iff'.mp ht
  refine ⟨A ∩ B ∩ U, (ha.inter hb).inter ho, ⟨⟨hza, hzb⟩, hz⟩, inter_subset_right, ?_⟩
  intro p hp q hq
  exact hab (a := (p,q)) ⟨hp.1.1, hq.1.2⟩

private lemma lock_pair {μ : Measure Ω} {N : ℝ} {i : Test} {x y : ℂ}
    (hd : Dense (avoids μ)) (hl : lo i ∈ window i)
    (hu : IntersectionAux.hi i ∈ window i) (hp : 0 < μ (draws N (lockShield i))) :
    ∃ p ∈ window i ∩ lockFree μ i, ∃ q ∈ window i ∩ lockFree μ i,
      ¬ lockReach μ N i p q ∧ p ≠ q ∧
      ∀ z ∈ closedBall (0 : ℂ) N, aff (align x y p q) z ∈ window i := by
  have hg : Dense (lockFree μ i) := by
    refine hd.mono ?_
    intro z hz
    change ∀ᵐ f ∂μ, z ∉ T f 1 at hz
    change ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → z ∉ closure C
    filter_upwards [hz] with f hf
    exact fun _ hc _ hmem => hf (lock_closure_subset hc hmem)
  have hlo : lo i ∈ window i ∩ lockFree μ i :=
    ⟨hl, by
      change ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → lo i ∉ closure C
      exact Eventually.of_forall fun _ _ _ he => he.1⟩
  have hhi : IntersectionAux.hi i ∈ window i ∩ lockFree μ i :=
    ⟨hu, by
      change ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → IntersectionAux.hi i ∉ closure C
      exact Eventually.of_forall fun _ _ _ he => he.2.1⟩
  by_contra hno
  have hlocal : ∀ z ∈ window i, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∀ p ∈ V ∩ lockFree μ i, ∀ q ∈ V ∩ lockFree μ i, lockReach μ N i p q := by
    intro z hz
    obtain ⟨V, hv, hzv, hs, hclose⟩ := lock_local (x := x) (y := y) N (window_open i) hz
    refine ⟨V, hv, hzv, ?_⟩
    rintro p ⟨hpv, hpf⟩ q ⟨hqv, hqf⟩
    by_cases heq : p = q
    · subst q
      unfold lockReach
      change ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → p ∉ closure C at hpf
      filter_upwards [hpf] with f hf
      intro C hc _ he
      exact mem_connectedComponentIn ⟨hs hpv, hf C hc he⟩
    · by_contra hn
      exact hno ⟨p, ⟨hs hpv, hpf⟩, q, ⟨hs hqv, hqf⟩, hn, heq, hclose p hpv q hqv⟩
  have hreach := preconnected_local (window_convex i).isPreconnected hg
    (lock_trans (N := N)) hlocal hlo hhi
  unfold lockReach at hreach
  obtain ⟨f, ⟨ht, C, hc, he⟩, hf⟩ := sample_pos hp hreach
  exact he.2.2 (hf C hc ht he)

private lemma lock_ports {μ : Measure Ω} {N : ℝ} {i : Test} {p q : ℂ}
    (hp : p ∈ window i ∩ lockFree μ i) (hq : q ∈ window i ∩ lockFree μ i)
    (hn : ¬ lockReach μ N i p q) :
    ∃ r : ℝ, 0 < r ∧ 0 < μ (draws N (fun C => ports (window i) p q r (closure C))) := by
  let A := draws N (fun C => lockShield i C ∧ Blocks (window i) p q (closure C))
  have hA : 0 < μ A := by
    apply pos_iff_ne_zero.mpr
    intro h0
    apply hn
    unfold lockReach
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with f hf
    intro C hc ht he
    by_contra hh
    exact hf ⟨ht, C, hc, he, hh⟩
  let B := fun r : ℝ => draws N (fun C => ports (window i) p q r (closure C))
  have hb : ∀ᵐ f ∂μ, ∀ r : ℚ, f ∈ B r → 0 < μ (B r) :=
    ae_all_iff.mpr fun _ => typical_event μ _
  have hp' : ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → p ∉ closure C := hp.2
  have hq' : ∀ᵐ f ∂μ, ∀ C, seeds f C → lockShield i C → q ∉ closure C := hq.2
  obtain ⟨f, ⟨ht, C, hc, he, hsep⟩, hf, hfp, hfq⟩ := sample_pos hA (hb.and (hp'.and hq'))
  have ho : IsOpen (window i \ closure C) := (window_open i).sdiff isClosed_closure
  obtain ⟨a, ha, hpa⟩ := Metric.isOpen_iff.mp ho p ⟨hp.1, hfp C hc he⟩
  obtain ⟨c, hc', hqc⟩ := Metric.isOpen_iff.mp ho q ⟨hq.1, hfq C hc he⟩
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min ha hc')
  exact ⟨r, hr, hf r ⟨ht, C, hc, hsep, (ball_subset_ball (le_of_lt (lt_min_iff.mp hr').1)).trans hpa,
    (ball_subset_ball (le_of_lt (lt_min_iff.mp hr').2)).trans hqc⟩⟩

private lemma lock_align_open {x y p q : ℂ} {r : ℝ} (hne : x ≠ y) (hr : 0 < r) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ (x,y) ∈ V ∧
      ∀ᶠ u in 𝓝 (align x y p q), ∀ z ∈ V, aff u z.1 ∈ ball p r ∧ aff u z.2 ∈ ball q r := by
  let w := align x y p q
  have hx : aff w x = p := by
    unfold w aff align
    ring
  have hy : aff w y = q := by
    change p - (q-p)/(y-x)*x + (q-p)/(y-x)*y = q
    calc
      _ = p + (q-p)/(y-x)*(y-x) := by ring
      _ = q := by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
        ring
  let g := fun a : (ℂ × ℂ) × (ℂ × ℂ) => (aff a.1 a.2.1, aff a.1 a.2.2)
  have hcont : Continuous g := by unfold g aff; fun_prop
  have he : g ⁻¹' (ball p r ×ˢ ball q r) ∈ 𝓝 (w, (x,y)) := by
    apply ((isOpen_ball.prod isOpen_ball).preimage hcont).mem_nhds
    change aff w x ∈ ball p r ∧ aff w y ∈ ball q r
    rw [hx, hy]
    exact ⟨mem_ball_self hr, mem_ball_self hr⟩
  obtain ⟨A, V, ha, hwa, hv, hxy, hAV⟩ := mem_nhds_prod_iff'.mp he
  refine ⟨V, hv, hxy, ?_⟩
  filter_upwards [ha.mem_nhds hwa] with u hu
  intro z hz
  exact hAV (a := (u,z)) ⟨hu, hz⟩

theorem crossing_exists {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hseed : 0 < (P.prod P) {f | ∃ C, seeds f C}) :
    Nonempty (Crossing (P.prod P)) := by
  obtain ⟨N, x, y, i, hN, hxy, hlo, hhi, hpos, hpair⟩ := lock_extract hseed
  obtain ⟨p, hp, q, hq, hgap, hpq, hfit⟩ :=
    lock_pair (x := x) (y := y) (dense_avoids hB) hlo hhi hpos
  obtain ⟨r, hr, hports⟩ := lock_ports hp hq hgap
  obtain ⟨V, hv, hxv, hnear⟩ := lock_align_open (p := p) (q := q) hxy hr
  have ht : ∀ᶠ u in 𝓝 (align x y p q), ∀ z ∈ closedBall (0:ℂ) N, aff u z ∈ window i :=
    tubeAt (g := aff) (isCompact_closedBall _ _) (window_open i) (by unfold aff; fun_prop) hfit
  refine ⟨⟨N, hN, (fun C => ports (window i) p q r (closure C)), PairIn V,
    hports, hpair V hv hxv, align x y p q, ?_, ?_⟩⟩
  · exact div_ne_zero (sub_ne_zero.mpr hpq.symm) (sub_ne_zero.mpr hxy.symm)
  · filter_upwards [ht, hnear] with u hu huv
    intro C D hC hD _ hconn _ hb
    obtain ⟨s, hs, t, ht', hst⟩ := hD
    obtain ⟨hps, hqt⟩ := huv (s,t) hst
    refine ports_meet hr hC (hconn.2.image (aff u) (by unfold aff; fun_prop)) ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hu z (hb hz)
    · exact ⟨aff u s, ⟨s, hs, rfl⟩, hps⟩
    · exact ⟨aff u t, ⟨t, ht', rfl⟩, hqt⟩

end

section

open IntersectionAux

private def wallsPoint (d : Bool) (c r : ℝ) : ℂ :=
  axis d ((r : ℂ) + (c : ℂ) * Complex.I)

private def wallsLine (d : Bool) (c : ℝ) : Set ℂ :=
  wallsPoint d c '' Icc (-(2/3) : ℝ) (2/3)

private def wallsTube (K : Set ℂ) : Set ℂ :=
  (fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall 0 (1/200))

private lemma walls_point_cont (d : Bool) (c : ℝ) : Continuous (wallsPoint d c) :=
  (axis_continuous d).comp (Complex.continuous_ofReal.add continuous_const)

private lemma walls_line_compact (d : Bool) (c : ℝ) : IsCompact (wallsLine d c) :=
  isCompact_Icc.image (walls_point_cont d c)

private lemma walls_line_conn (d : Bool) (c : ℝ) : IsPreconnected (wallsLine d c) :=
  isPreconnected_Icc.image _ (walls_point_cont d c).continuousOn

private lemma walls_axis (d : Bool) (c r : ℝ) :
    (axis d (wallsPoint d c r)).re = r ∧ (axis d (wallsPoint d c r)).im = c := by
  simp [wallsPoint, axis_inverse]

private lemma walls_close {x y : ℂ} (h : y ∈ ball x (1/200)) :
    y ∈ ball x (1/100) :=
  ball_subset_ball (by norm_num : (1:ℝ)/200 ≤ 1/100) h

private lemma walls_in {K : Set ℂ} {x y : ℂ} (hx : x ∈ K) (hy : y ∈ ball x (1/200)) :
    y ∈ wallsTube K := by
  refine ⟨(x,y-x), ⟨hx, ?_⟩, add_sub_cancel x y⟩
  rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact (mem_ball.mp hy).le

private lemma walls_geometry {d : Bool} {c : ℝ} {C : Set ℂ}
    (hs : C ⊆ wallsTube (wallsLine d c)) (hp : IsPreconnected C)
    {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C)
    (hl : x ∈ ball (wallsPoint d c (-(2/3))) (1/200))
    (hr : y ∈ ball (wallsPoint d c (2/3)) (1/200)) :
    ClockFoundation.wall d c (closure C) := by
  have hk : IsCompact (wallsTube (wallsLine d c)) :=
    ((walls_line_compact d c).prod (isCompact_closedBall _ _)).image
      (continuous_fst.add continuous_snd)
  have hc := closure_minimal hs hk.isClosed
  refine ⟨hk.of_isClosed_subset isClosed_closure hc, hp.closure, ?_,
    ⟨x, subset_closure hx, ?_⟩, ⟨y, subset_closure hy, ?_⟩⟩
  · intro z hz
    obtain ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩ := hc hz
    obtain ⟨r, _, rfl⟩ := hu
    have hh : wallsPoint d c r + v ∈ ball (wallsPoint d c r) (1/200+1/400) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_closedBall, dist_zero_right] at hv
      linarith only [hv]
    have h := (ClockFoundation.axis_close d
      (ball_subset_ball (by norm_num : (1:ℝ)/200+1/400 ≤ 1/100) hh)).2
    rw [(walls_axis d c r).2] at h
    exact h
  · have h := (ClockFoundation.axis_close d (walls_close hl)).1
    rw [(walls_axis d c _).1] at h
    linarith only [(abs_lt.mp h).2]
  · have h := (ClockFoundation.axis_close d (walls_close hr)).1
    rw [(walls_axis d c _).1] at h
    linarith only [(abs_lt.mp h).1]

private def wallsSafe (N : ℝ) (b : ℂ) (U : Set ℂ) : Prop :=
  ∀ p ∈ U, ∀ z ∈ closedBall (0:ℂ) N, p + b*z ∈ ball (0:ℂ) (1/200)

private def wallsMatch {μ : Measure Ω} (l : Crossing μ) (e : ℂ) (U V : Set ℂ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ V, ∀ C D, l.H C → l.V D → IsConnected C → IsConnected D →
    C ⊆ closedBall 0 l.N → D ⊆ closedBall 0 l.N →
    (closure C ∩ (aff ((q-p)/e, l.w.2) '' D)).Nonempty

private lemma walls_small (N : ℝ) (a b : ℂ) :
    ∀ᶠ e in 𝓝 (0:ℂ), ∀ z ∈ closedBall (0:ℂ) N,
      e*a + e*b*z ∈ ball (0:ℂ) (1/200) := by
  refine tubeAt (g := fun e z => e*a + e*b*z)
    (isCompact_closedBall _ _) isOpen_ball (by fun_prop) ?_
  intro z _
  simpa only [zero_mul, add_zero] using
    (mem_ball_self (by norm_num : (0:ℝ) < 1/200) : (0:ℂ) ∈ ball (0:ℂ) (1/200))

private lemma walls_safe_near {N : ℝ} {x b : ℂ}
    (h : ∀ z ∈ closedBall (0:ℂ) N, x + b*z ∈ ball (0:ℂ) (1/200)) :
    ∀ᶠ p in 𝓝 x, ∀ z ∈ closedBall (0:ℂ) N, p + b*z ∈ ball (0:ℂ) (1/200) :=
  tubeAt (g := fun p z => p + b*z)
    (isCompact_closedBall _ _) isOpen_ball (by fun_prop) h

private lemma walls_data {μ : Measure Ω} (l : Crossing μ) :
    ∃ (e : ℂ) (U V : Set ℂ), e ≠ 0 ∧ IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ e*l.w.1 ∈ V ∧
      wallsSafe l.N e U ∧ wallsSafe l.N (e*l.w.2) V ∧ wallsMatch l e U V := by
  have hs := (walls_small l.N 0 1).and (walls_small l.N l.w.1 l.w.2)
  obtain ⟨e, ⟨h₁, h₂⟩, he⟩ :=
    ((hs.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have he' : e ≠ 0 := he
  simp only [mul_zero, mul_one] at h₁
  let g := fun p : ℂ × ℂ => ((p.2-p.1)/e, l.w.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hlim : Tendsto g (𝓝 (0,e*l.w.1)) (𝓝 l.w) := by
    have hg0 : g (0,e*l.w.1) = l.w := by simp [g, he']
    simpa only [hg0] using (hg.tendsto (0,e*l.w.1))
  have hH := (continuous_fst.tendsto ((0,e*l.w.1) : ℂ × ℂ)).eventually (walls_safe_near h₁)
  have hV := (continuous_snd.tendsto ((0,e*l.w.1) : ℂ × ℂ)).eventually (walls_safe_near h₂)
  obtain ⟨U, V, hU, hu, hV', hv, h⟩ :=
    mem_nhds_prod_iff'.mp ((hlim.eventually l.cross).and (hH.and hV))
  refine ⟨e,U,V,he',hU,hu,hV',hv,?_,?_,?_⟩
  · intro p hp
    exact (h (a := (p,e*l.w.1)) ⟨hp,hv⟩).2.1
  · intro q hq
    exact (h (a := (0,q)) ⟨hu,hq⟩).2.2
  · intro p hp q hq
    exact (h (a := (p,q)) ⟨hp,hq⟩).1

private def wallsAt (N : ℝ) (Q : Set ℂ → Prop) (b : ℂ) (U : Set ℂ)
    (f : Ω) (t : ℝ) (u : ℂ) (A : Set ℂ) : Prop :=
  rich f t A ∧ ∃ p : ℂ, p-u ∈ U ∧ ∃ C : Set ℂ, Q C ∧ IsConnected C ∧
    C ⊆ closedBall 0 N ∧ A = (fun z => p + b*z) '' C

private lemma walls_at_near {N : ℝ} {Q : Set ℂ → Prop} {b : ℂ} {U : Set ℂ}
    {f : Ω} {t : ℝ} {u : ℂ} {A : Set ℂ} (hU : IsOpen U)
    (h : wallsAt N Q b U f t u A) :
    ∀ᶠ v in 𝓝 u, wallsAt N Q b U f t v A := by
  obtain ⟨hr,p,hp,hC⟩ := h
  have ho : IsOpen {v : ℂ | p-v ∈ U} :=
    hU.preimage (continuous_const.sub continuous_id)
  filter_upwards [ho.mem_nhds (x := u) hp] with v hv
  exact ⟨hr,p,hv,hC⟩

private lemma walls_at_small {N : ℝ} {Q : Set ℂ → Prop} {b : ℂ} {U : Set ℂ}
    {f : Ω} {t : ℝ} {u : ℂ} {A : Set ℂ}
    (hsafe : wallsSafe N b U) (h : wallsAt N Q b U f t u A) :
    A ⊆ ball u (1/200) := by
  obtain ⟨_,p,hp,C,_,_,hb,rfl⟩ := h
  rintro _ ⟨z, hz, rfl⟩
  have h' := hsafe _ hp _ (hb hz)
  rw [mem_ball, dist_zero_right] at h'
  rw [mem_ball, dist_eq_norm, show p + b*z - u = p-u + b*z by ring]
  exact h'

private def wallsCover (K : Set ℂ) (N : ℝ) (Q : Set ℂ → Prop) (b : ℂ) (U : Set ℂ)
    (f : Ω) (t : ℝ) : Prop :=
  ∀ u ∈ K, ∃ A, wallsAt N Q b U f t u A

private lemma walls_finite {μ : Measure Ω} {K : Set ℂ} (hK : IsCompact K)
    {N : ℝ} (hN : 0 < N) (Q : Set ℂ → Prop) (hp : 0 < μ (draws N Q))
    {b : ℂ} (hb : b ≠ 0) {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) :
    ∃ ps : List (Piece μ), ∀ f t, complete ps f t → wallsCover K N Q b U f t := by
  classical
  let works (p : Piece μ) := {v | ∀ f t, p.placed f t → ∃ A, wallsAt N Q b U f t v A}
  have hs : K ⊆ ⋃ p : Piece μ, interior (works p) := by
    intro u _
    have hc : Continuous (fun w : ℂ × ℂ => w.1 - w.2) := continuous_fst.sub continuous_snd
    have hnear : (fun w : ℂ × ℂ => w.1 - w.2) ⁻¹' U ∈ 𝓝 (u+a,u) :=
      (hU.preimage hc).mem_nhds (by simpa only [mem_preimage, add_sub_cancel_left] using ha)
    obtain ⟨W, hw, V, hv, hwv⟩ := mem_nhds_prod_iff.mp hnear
    let p : Piece μ := ⟨N,hN,Q,hp,u+a,b,hb,W,hw⟩
    apply mem_iUnion.mpr
    refine ⟨p, mem_interior_iff_mem_nhds.mpr (mem_of_superset hv ?_)⟩
    intro v hv' f t hh
    obtain ⟨x,hx,C,hq,hc',hbound,hm,hpos⟩ := hh
    refine ⟨(fun z => x+b*z) '' C, ⟨hm.image_subset,
      hc'.image _ (show Continuous (fun z => x+b*z) by fun_prop).continuousOn,hpos⟩,
      x,hwv (a := (x,v)) ⟨hx,hv'⟩,C,hq,hc',hbound,rfl⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_interior) hs
  refine ⟨F.toList, ?_⟩
  intro f t h u hu
  obtain ⟨p,hp',hv⟩ := mem_iUnion₂.mp (hF hu)
  exact interior_subset hv f t (h p (Finset.mem_toList.mpr hp'))

private lemma walls_cross {μ : Measure Ω} {l : Crossing μ} {e : ℂ} (he : e ≠ 0)
    {U V : Set ℂ} (h : wallsMatch l e U V)
    {f : Ω} {t : ℝ} {u : ℂ} {A B : Set ℂ}
    (ha : wallsAt l.N l.H e U f t u A) (hb : wallsAt l.N l.V (e*l.w.2) V f t u B) :
    (closure A ∩ B).Nonempty := by
  obtain ⟨_,p,hp,C,hC,hc,hcb,rfl⟩ := ha
  obtain ⟨_,q,hq,D,hD,hd,hdb,rfl⟩ := hb
  obtain ⟨_,hx,y,hy,rfl⟩ := h _ hp _ hq C D hC hD hc hd hcb hdb
  refine ⟨q+e*l.w.2*y,?_,y,hy,rfl⟩
  refine image_closure_subset_closure_image
    (show Continuous (fun z => p+e*z) by fun_prop) ⟨_,hx,?_⟩
  simp only [aff]
  field_simp
  ring

private lemma walls_link {S A B : Set ℂ} (h : (closure A ∩ B).Nonempty)
    (ha : IsConnected A) (hb : IsConnected B) (hsa : A ⊆ S) (hsb : B ⊆ S)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ B) :
    connectedComponentIn S x = connectedComponentIn S y := by
  obtain ⟨z,hz,hz'⟩ := h
  have hu : IsPreconnected (insert z A ∪ B) :=
    (ha.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)).union
      z (mem_insert _ _) hz' hb.isPreconnected
  exact connectedComponentIn_eq (hu.subset_connectedComponentIn
    (Or.inl (mem_insert_of_mem _ hx)) (union_subset (insert_subset (hsb hz') hsa) hsb)
    (Or.inr hy))

private lemma walls_between {μ : Measure Ω} {l : Crossing μ} {e : ℂ} (he : e ≠ 0)
    {U V : Set ℂ} (hV : IsOpen V) (hu : wallsSafe l.N e U)
    (hv : wallsSafe l.N (e*l.w.2) V) (h : wallsMatch l e U V) {f : Ω} {t : ℝ}
    {K : Set ℂ} (hK : IsPreconnected K) (hA : wallsCover K l.N l.H e U f t)
    (hB : wallsCover K l.N l.V (e*l.w.2) V f t)
    {u v : ℂ} (hu' : u ∈ K) (hv' : v ∈ K) {A B : Set ℂ}
    (ha : wallsAt l.N l.H e U f t u A) (hb : wallsAt l.N l.H e U f t v B)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ B) :
    let S := KSet (T f t) ∩ wallsTube K
    connectedComponentIn S x = connectedComponentIn S y := by
  intro S
  have meet {r : ℂ} (hr : r ∈ K) {C D : Set ℂ}
      (hc : wallsAt l.N l.H e U f t r C) (hd : wallsAt l.N l.V (e*l.w.2) V f t r D)
      {p q : ℂ} (hp : p ∈ C) (hq : q ∈ D) :
      connectedComponentIn S p = connectedComponentIn S q :=
    walls_link (S := S) (walls_cross he h hc hd) hc.1.2.1 hd.1.2.1
      (fun _ hm => ⟨hc.1.1 hm, walls_in hr (walls_at_small hu hc hm)⟩)
      (fun _ hm => ⟨hd.1.1 hm, walls_in hr (walls_at_small hv hd hm)⟩) hp hq
  let R := fun r s : ℂ => ∀ C D, wallsAt l.N l.H e U f t r C →
    wallsAt l.N l.H e U f t s D → ∀ p ∈ C, ∀ q ∈ D,
    connectedComponentIn S p = connectedComponentIn S q
  suffices hh : R u v from hh A B ha hb x hx y hy
  refine hK.induction₂ R ?_ ?_ ?_ hu' hv'
  · intro r hr
    obtain ⟨D,hd⟩ := hB r hr
    obtain ⟨q,hq⟩ := hd.1.2.1.nonempty
    filter_upwards [(walls_at_near hV hd).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hsd hs
    intro C E hc hE p hp z hz
    exact (meet hr hc hd hp hq).trans (meet hs hE hsd hz hq).symm
  · intro r s w _ hs _ hrs hsw C E hc hE p hp z hz
    obtain ⟨D,hd⟩ := hA s hs
    obtain ⟨q,hq⟩ := hd.1.2.1.nonempty
    exact (hrs _ _ hc hd _ hp _ hq).trans (hsw _ _ hd hE _ hq _ hz)
  · intro r s _ _ hrs C D hc hd p hp q hq
    exact (hrs D C hd hc q hq p hp).symm

private lemma walls_finish {μ : Measure Ω} {l : Crossing μ} {e : ℂ} (he : e ≠ 0)
    {U V : Set ℂ} (hV : IsOpen V) (hu : wallsSafe l.N e U)
    (hv : wallsSafe l.N (e*l.w.2) V) (h : wallsMatch l e U V) {f : Ω} {t : ℝ}
    {d : Bool} {c : ℝ} (hA : wallsCover (wallsLine d c) l.N l.H e U f t)
    (hB : wallsCover (wallsLine d c) l.N l.V (e*l.w.2) V f t) :
    ∃ C, rich f t C ∧ ClockFoundation.wall d c (closure C) := by
  have hl : wallsPoint d c (-(2/3)) ∈ wallsLine d c :=
    mem_image_of_mem _ (left_mem_Icc.mpr (by norm_num))
  have hr : wallsPoint d c (2/3) ∈ wallsLine d c :=
    mem_image_of_mem _ (right_mem_Icc.mpr (by norm_num))
  obtain ⟨A,ha⟩ := hA _ hl
  obtain ⟨B,hb⟩ := hA _ hr
  obtain ⟨x,hx⟩ := ha.1.2.1.nonempty
  obtain ⟨y,hy⟩ := hb.1.2.1.nonempty
  let S := KSet (T f t) ∩ wallsTube (wallsLine d c)
  let C := connectedComponentIn S x
  have hsa : A ⊆ S := fun _ hm => ⟨ha.1.1 hm, walls_in hl (walls_at_small hu ha hm)⟩
  have hsb : B ⊆ S := fun _ hm => ⟨hb.1.1 hm, walls_in hr (walls_at_small hu hb hm)⟩
  have hsub : A ⊆ C := ha.1.2.1.isPreconnected.subset_connectedComponentIn hx hsa
  have hyc : y ∈ C := by
    unfold C S
    rw [walls_between he hV hu hv h (walls_line_conn d c) hA hB hl hr ha hb hx hy]
    exact mem_connectedComponentIn (hsb hy)
  have hc : IsConnected C := isConnected_connectedComponentIn_iff.mpr (hsa hx)
  have hs : C ⊆ S := connectedComponentIn_subset _ _
  refine ⟨C, ⟨hs.trans inter_subset_left,hc,?_⟩,
    walls_geometry (hs.trans inter_subset_right) hc.2 (hsub hx) hyc
      (walls_at_small hu ha hx) (walls_at_small hu hb hy)⟩
  exact ha.1.2.2.trans_le (measure_mono (fun _ hz => ⟨hz.1,hsub hz.2⟩))

private lemma walls_build {μ : Measure Ω} (l : Crossing μ) (d : Bool) (c : ℝ) :
    ∃ ps : List (Piece μ), ∀ (f : Ω) (t : ℝ), 0 < t → complete ps f t →
      ∃ C, rich f t C ∧ ClockFoundation.wall d c (closure C) := by
  obtain ⟨e,U,V,he,hU,hu,hV,hv,hs,hs',hm⟩ := walls_data l
  obtain ⟨ps,hps⟩ := walls_finite (walls_line_compact d c) l.hN l.H l.hH he hU hu
  obtain ⟨qs,hqs⟩ := walls_finite (walls_line_compact d c) l.hN l.V l.hV
    (mul_ne_zero he l.live) hV hv
  refine ⟨ps ++ qs,?_⟩
  intro f t _ hft
  exact walls_finish he hV hs hs' hm
    (hps f t (fun p hp => hft p (List.mem_append.mpr (Or.inl hp))))
    (hqs f t (fun p hp => hft p (List.mem_append.mpr (Or.inr hp))))

theorem build_wall {μ : Measure Ω} (l : Crossing μ) (d : Bool)
    {c : ℝ} (hc : |c| = 3/5) :
    ∃ ps : List (Piece μ), ∀ (f : Ω) (t : ℝ), 0 < t → complete ps f t →
      ∃ C, rich f t C ∧ ClockFoundation.wall d c (closure C) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3/5)).mp hc with h | h <;>
    subst c <;> exact walls_build l d _

end

section

private lemma install_volume {a c : ℝ} (hc : c ≠ 0)
    {U V : Set ℝ} (hu : 0 < volume U)
    (h : MapsTo (fun s => a + c*s) U V) : 0 < volume V := by
  have hh : U ⊆ (fun s => c*s) ⁻¹' ((fun s => a+s) ⁻¹' V) := h
  have hp := hu.trans_le (measure_mono hh)
  rw [Real.volume_preimage_mul_left hc, measure_preimage_add] at hp
  by_contra! he
  rw [nonpos_iff_eq_zero.mp he, mul_zero] at hp
  exact lt_irrefl _ hp

private lemma install_keep {μ : Measure Ω} {p : Piece μ}
    {f g : Ω} {t u : ℝ} (htu : t ≤ u) (he : EqOn (X f) (X g) (Icc 0 t))
    (hp : p.placed f t) : p.placed g u := by
  obtain ⟨x, hx, C, hq, hc, hn, hm, hv⟩ := hp
  have htr : T f t ⊆ T g u := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs.1, hs.2.trans htu⟩, (he hs).symm⟩
  have hK : KSet (T f t) ⊆ KSet (T g u) := SpliceAux.K_mono htr
  refine ⟨x, hx, C, hq, hc, hn, hm.mono_right hK, hv.trans_le (measure_mono ?_)⟩
  rintro s ⟨hs, hsC⟩
  exact ⟨⟨hs.1, hs.2.trans htu⟩, he hs ▸ hsC⟩

private lemma install_new {μ : Measure Ω} {p : Piece μ}
    {f g : Ω} {x : ℂ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hx : x ∈ p.W) (hg : g ∈ draws p.N p.Q)
    (he : ∀ s ∈ I_unit, X f (a + c*s) = x + p.b * X g s) :
    p.placed f (a+c) := by
  obtain ⟨hn, C, ⟨hs, hcon, _, hv⟩, hq⟩ := hg
  have ht {s : ℝ} (hu : s ∈ I_unit) : a + c*s ∈ Icc 0 (a+c) :=
    ⟨add_nonneg ha (mul_nonneg hc.le hu.1), add_le_add_right (mul_le_of_le_one_right hc.le hu.2) _⟩
  have him : MapsTo (fun z => x + p.b*z) (T g 1) (T f (a+c)) := by
    rintro _ ⟨s, hu, rfl⟩
    exact ⟨_, ht hu, he s hu⟩
  refine ⟨x, hx, C, hq, hcon, hs.trans (Subset.trans sdiff_subset hn),
    fun _ h => affine_buried p.hb him (hs h), ?_⟩
  apply install_volume (a := a) hc.ne' hv
  rintro s ⟨hu, hsC⟩
  exact ⟨ht hu, X g s, hsC, (he s hu).symm⟩

private def installJoin (t : ℝ≥0) (φ : Ω → Ω) (z : Ω × Ω × Ω) : Ω :=
  paste t z.1 (paste 1 z.2.1 (φ z.2.2))

private lemma install_law {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (t : ℝ≥0) {φ : Ω → Ω} (hφ : MeasurePreserving φ (P.prod P) (P.prod P)) :
    MeasurePreserving (installJoin t φ)
      ((P.prod P).prod ((P.prod P).prod (P.prod P))) (P.prod P) := by
  have hi := MeasurePreserving.id (P.prod P)
  have h := (paste_preserving hB 1).comp (hi.prod hφ)
  exact (paste_preserving hB t).comp (hi.prod h)

private lemma install_join {μ : Measure Ω} {p : Piece μ} {ps : List (Piece μ)}
    (t τ : ℝ≥0) (ht : 0 < (τ : ℝ)) {φ : Ω → Ω}
    (hz : ∀ v s, 0 ≤ s → X (φ v) ((τ : ℝ)*s) = p.b * X v s)
    (f g v : Ω) (hf : complete ps f t)
    (hx : X f t + X g 1 ∈ p.W) (hg : X g 0 = 0)
    (hv : v ∈ draws p.N p.Q) (hφ : X (φ v) 0 = 0) :
    complete (p :: ps) (installJoin t φ (f,g,v)) ((t : ℝ)+1+τ) := by
  have hz₀ : X (paste 1 g (φ v)) 0 = 0 := by
    rw [X_paste_before (show (0:ℝ) ≤ ((1 : ℝ≥0) : ℝ) by norm_num), hg]
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · apply install_new (add_nonneg t.coe_nonneg zero_le_one) ht hx hv
    intro s hs
    have hts := mul_nonneg ht.le hs.1
    change X (paste t f (paste 1 g (φ v))) _ = _
    rw [add_assoc, X_paste_after (add_nonneg zero_le_one hts) _ _ hz₀]
    have hm := X_paste_after (t := 1) hts g (φ v) hφ
    rw [NNReal.coe_one, hz v s hs.1] at hm
    rw [hm, add_assoc]
  · refine install_keep (by linarith only [ht]) ?_ (hf q hq)
    exact fun _ h => (X_paste_before h.2 f (paste 1 g (φ v))).symm

private lemma install_more {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (p : Piece (P.prod P)) {ps : List (Piece (P.prod P))}
    (t : ℝ≥0) (hf : 0 < (P.prod P) {f | complete ps f t}) :
    ∃ u : ℝ, 0 < u ∧ 0 < (P.prod P) {f | complete (p :: ps) f u} := by
  obtain ⟨τ, ht, φ, hφ, hz⟩ := zoom hB p.hb
  refine ⟨(t:ℝ)+1+τ, by positivity, ?_⟩
  by_contra! hn
  have he := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hn)
  have h := (install_law hB t hφ).quasiMeasurePreserving.ae he
  obtain ⟨f, hfp, hfl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hf.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h))
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp p.hw
  have hgap := RootAux.gap_pos hB (X f t) isOpen_ball ⟨p.a, mem_ball_self hr⟩
  obtain ⟨g, hgU, hg, hgl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hgap.ne'
    (ae_restrict_of_ae ((ae_X_zero hB).and (Measure.ae_ae_of_ae_prod hfl)))
  obtain ⟨v, hv, hv₀, hvl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae p.pos.ne'
    (ae_restrict_of_ae ((hφ.quasiMeasurePreserving.ae (ae_X_zero hB)).and hgl))
  exact hvl (install_join t τ ht hz f g v hfp (hu hgU) hg hv hv₀)

theorem install {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ps : List (Piece (P.prod P))) :
    ∃ t : ℝ, 0 < t ∧ 0 < (P.prod P) {f | complete ps f t} := by
  induction ps with
  | nil =>
    refine ⟨1, zero_lt_one, ?_⟩
    simp [complete]
  | cons p ps ih =>
    obtain ⟨t, ht, hp⟩ := ih
    exact install_more hB.toIsPreBrownianReal p ⟨t,ht.le⟩ hp

end

section

open scoped symmDiff

private lemma amp_barrier {a d r : ℝ} (hr : 0 < r)
    (ha : a ≤ r * (1/2)) (hd : r * 2 ≤ d) {A : Set ℂ}
    (h : InfiniteArmsAux.barrier (1/2) 2 A) :
    InfiniteArmsAux.barrier a d ((fun x : ℂ => (r : ℂ)*x) '' A) := by
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let L : ℂ → ℂ := fun x => (r : ℂ)⁻¹ * x
  have hn (x : ℂ) : ‖L x‖ = ‖x‖ / r := by
    simp only [L, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_eq_inv_mul]
  refine ⟨h.1.image _ (by fun_prop), ?_⟩
  intro D hD x hx hx' y hy hy'
  have hi : ‖L x‖ ≤ 1/2 := by
    rw [hn, div_le_iff₀ hr, mul_comm]
    exact hx'.trans ha
  have ho : 2 ≤ ‖L y‖ := by
    rw [hn, le_div_iff₀ hr, mul_comm]
    exact hd.trans hy'
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ :=
    h.2 (L '' D) (hD.image L (by unfold L; fun_prop))
      (L x) (mem_image_of_mem L hx) hi (L y) (mem_image_of_mem L hy) ho
  exact ⟨w, hw, L w, hz, mul_inv_cancel_left₀ hne w⟩

private lemma amp_rich {f g : Ω} {t δ u r : ℝ} (hu : 0 < u)
    (hr : 0 < r) (ht : u*t ≤ δ)
    (he : ∀ s ∈ Icc (0:ℝ) t, X g (u*s) = (r : ℂ)*X f s)
    {C : Set ℂ} (hc : rich f t C) :
    rich g δ ((fun x : ℂ => (r : ℂ)*x) '' C) := by
  have hs (s : ℝ) (h : s ∈ Icc (0:ℝ) t) : u*s ∈ Icc (0:ℝ) δ :=
    ⟨mul_nonneg hu.le h.1, (mul_le_mul_of_nonneg_left h.2 hu.le).trans ht⟩
  have hm : MapsTo (fun x : ℂ => 0 + (r : ℂ)*x) (T f t) (T g δ) := by
    rintro _ ⟨s, h, rfl⟩
    exact ⟨u*s, hs s h, by simpa only [zero_add] using he s h⟩
  have hk := affine_buried (Complex.ofReal_ne_zero.mpr hr.ne') hm
  refine ⟨?_, hc.2.1.image _ (by fun_prop), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [zero_add] using hk (hc.1 hx)
  · let D := (fun x : ℂ => (r : ℂ)*x) '' C
    let U := {s | s ∈ Icc (0:ℝ) δ ∧ X g s ∈ D}
    have hsub : {s | s ∈ Icc (0:ℝ) t ∧ X f s ∈ C} ⊆ (u * ·) ⁻¹' U := by
      intro s h
      exact ⟨hs s h.1, X f s, h.2, (he s h.1).symm⟩
    have hp : 0 < volume ((u * ·) ⁻¹' U) := hc.2.2.trans_le (measure_mono hsub)
    rw [Real.volume_preimage_mul_left hu.ne'] at hp
    change 0 < volume U
    exact pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hp; exact lt_irrefl _ hp

private lemma amp_frame {f g : Ω} {t δ u r a d : ℝ} (hu : 0 < u)
    (hr : 0 < r) (ht : u*t ≤ δ)
    (ha : a ≤ r * (1/2)) (hd : r * 2 ≤ d)
    (he : ∀ s ∈ Icc (0:ℝ) t, X g (u*s) = (r : ℂ)*X f s)
    (hf : frame t (1/2) 2 f) : frame δ a d g := by
  obtain ⟨A, hA, hall⟩ := hf
  refine ⟨_, amp_barrier hr ha hd hA, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨C, hc, hxC⟩ := hall x hx
  refine ⟨_, amp_rich hu hr ht he hc, ?_⟩
  exact image_closure_subset_closure_image
    (show Continuous fun z : ℂ => (r : ℂ)*z by fun_prop) (mem_image_of_mem _ hxC)

private def ampPaste (c : ℝ≥0) : C(Ω × Ω, Ω) :=
  ⟨fun z => paste c z.1 z.2, paste_cont.comp (continuous_const.prodMk continuous_id)⟩

private lemma amp_cont : Continuous ampPaste := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact paste_cont

private lemma amp_zero (f g : Ω) (hf : X f 0 = 0) (hg : X g 0 = 0) :
    ampPaste 0 (f,g) = g := by
  have h (u : ℝ≥0) : X (paste 0 f g) u = X g u := by
    simpa only [NNReal.coe_zero, zero_add, hf] using
      (X_paste_after (t := 0) u.coe_nonneg f g hg)
  change paste 0 f g = g
  refine Prod.ext (ContinuousMap.ext fun u => ?_) (ContinuousMap.ext fun u => ?_)
  · simpa [X] using congrArg Complex.re (h u)
  · simpa [X] using congrArg Complex.im (h u)

private lemma amp_scale {u : ℝ≥0} (hu : 0 < u) (f : Ω) {s : ℝ} (hs : 0 ≤ s) :
    X (scaleMap2 u⁻¹ f) ((u:ℝ)*s) = (Real.sqrt (u:ℝ) : ℂ) * X f s := by
  have hp := NNReal.coe_pos.mpr hu
  rw [X_scaleMap2 _ _ (mul_nonneg hp.le hs), NNReal.coe_inv,
    inv_mul_cancel_left₀ hp.ne', Real.sqrt_inv, Complex.ofReal_inv, inv_inv]

private lemma amp_put {t δ d : ℝ} (ht : 0 < t)
    {u : ℝ≥0} (hu : 0 < u) (htδ : (u:ℝ)*t ≤ δ)
    (hd : Real.sqrt (u:ℝ)*2 ≤ d) {f : Ω} (hf : frame t (1/2) 2 f) (g : Ω) :
    ampPaste (u*t.toNNReal) (scaleMap2 u⁻¹ f, g) ∈
      ⋃ n : ℕ, {w | frame δ (eps n) d w} := by
  have hp := NNReal.coe_pos.mpr hu
  have hr := Real.sqrt_pos.2 hp
  have hlim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hlim.eventually
    (gt_mem_nhds (mul_pos hr (show (0:ℝ) < 1/2 by norm_num)))).exists
  apply mem_iUnion.mpr
  refine ⟨n, amp_frame hp hr htδ (le_of_lt hn) hd ?_ hf⟩
  intro s hs
  have hs' : (u:ℝ)*s ≤ ((u*t.toNNReal : ℝ≥0):ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ ht.le]
    exact mul_le_mul_of_nonneg_left hs.2 hp.le
  exact (X_paste_before hs' _ _).trans (amp_scale hu f hs.1)

private lemma amp_cost {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {t δ d : ℝ} (ht : 0 < t)
    {u : ℝ≥0} (hu : 0 < u) (htδ : (u:ℝ)*t ≤ δ)
    (hd : Real.sqrt (u:ℝ)*2 ≤ d) {E : Set Ω} (hE : MeasurableSet E)
    (hsub : (⋃ n : ℕ, {w | frame δ (eps n) d w}) ⊆ E) :
    let μ := P.prod P
    μ {f | frame t (1/2) 2 f} * μ Eᶜ ≤
      μ.prod μ ((ampPaste (u*t.toNNReal) ⁻¹' E) ∆ (ampPaste 0 ⁻¹' E)) := by
  intro μ
  let B := (ampPaste (u*t.toNNReal) ⁻¹' E) ∆ (ampPaste 0 ⁻¹' E)
  have hb : MeasurableSet B :=
    ((ampPaste _).continuous.measurable hE).symmDiff ((ampPaste _).continuous.measurable hE)
  have hmp : MeasurePreserving (Prod.map (scaleMap2 u⁻¹) (id : Ω → Ω))
      (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_scaleMap2 hB.toIsPreBrownianReal (inv_ne_zero hu.ne')).prod
      (MeasurePreserving.id μ)
  change _ ≤ (μ.prod μ) B
  rw [← hmp.measure_preimage hb.nullMeasurableSet, ← Measure.prod_prod]
  apply measure_mono_ae
  have h0 := ae_X_zero hB.toIsPreBrownianReal
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
    Measure.quasiMeasurePreserving_snd.ae h0] with z hz₁ hz₂
  intro hz
  have hf : X (scaleMap2 u⁻¹ z.1) 0 = 0 := by
    simpa only [mul_zero, hz₁] using (X_scaleMap2 u⁻¹ z.1 (le_refl (0:ℝ)))
  change (scaleMap2 u⁻¹ z.1, z.2) ∈ B
  refine Or.inl ⟨hsub (amp_put ht hu htδ hd hz.1 z.2), ?_⟩
  change ampPaste 0 (scaleMap2 u⁻¹ z.1, z.2) ∉ E
  rw [amp_zero _ _ hf hz₂]
  exact hz.2

private lemma amp_full {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {t δ d : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hd : 0 < d)
    (hp : 0 < (P.prod P) {f | frame t (1/2) 2 f}) :
    (P.prod P) (⋃ n : ℕ, {w | frame δ (eps n) d w}) = 1 := by
  let μ := P.prod P
  let U := ⋃ n : ℕ, {w | frame δ (eps n) d w}
  let E := toMeasurable μ U
  have hE : MeasurableSet E := measurableSet_toMeasurable μ U
  have hsub : U ⊆ E := subset_toMeasurable μ U
  have mp (c : ℝ≥0) : MeasurePreserving (ampPaste c) (μ.prod μ) μ :=
    paste_preserving hB.toIsPreBrownianReal c
  have hconv : Tendsto (fun u : ℝ≥0 => ampPaste (u*t.toNNReal))
      (𝓝[>] 0) (𝓝 (ampPaste 0)) := by
    have hc : Continuous (fun u : ℝ≥0 => ampPaste (u*t.toNNReal)) :=
      amp_cont.comp (continuous_id.mul continuous_const)
    simpa only [zero_mul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Ω × Ω) :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
      (X := Ω × Ω)
  have hz := tendsto_measure_symmDiff_preimage_nhds_zero hconv
    (Eventually.of_forall fun u => mp (u*t.toNNReal)) (mp 0)
    hE.nullMeasurableSet (measure_ne_top μ E)
  have ht0 : Tendsto (fun u : ℝ≥0 => (u:ℝ)*t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ≥0 => (u:ℝ)*t) := by fun_prop
    simpa only [NNReal.coe_zero, zero_mul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hd0 : Tendsto (fun u : ℝ≥0 => Real.sqrt (u:ℝ)*2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ≥0 => Real.sqrt (u:ℝ)*2) := by fun_prop
    simpa only [NNReal.coe_zero, Real.sqrt_zero, zero_mul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hz' : μ Eᶜ = 0 := by
    by_contra hn
    have hp' : 0 < μ {f | frame t (1/2) 2 f} * μ Eᶜ := ENNReal.mul_pos hp.ne' hn
    obtain ⟨u, ⟨hu, htu⟩, hdu, hlt⟩ :=
      (((eventually_mem_nhdsWithin.and (ht0.eventually (gt_mem_nhds hδ))).and
        ((hd0.eventually (gt_mem_nhds hd)).and (hz.eventually (gt_mem_nhds hp'))))).exists
    exact (not_lt_of_ge (amp_cost hB ht hu (le_of_lt htu) (le_of_lt hdu) hE hsub)) hlt
  have hsum := measure_add_measure_compl hE (μ := μ)
  rw [hz', add_zero, measure_univ] at hsum
  exact (measure_toMeasurable (μ := μ) U).symm.trans hsum

theorem amplify {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : ∃ t : ℝ, 0 < t ∧ 0 < (P.prod P) {f | frame t (1/2) 2 f}) :
    plenty (P.prod P) := by
  obtain ⟨t, ht, hp⟩ := h
  intro δ d hδ hd
  let G : ℕ → Set Ω := fun n => {w | frame δ (eps n) d w}
  have hm : Monotone G := by
    intro n m hnm f h
    have hj : eps m ≤ eps n := by
      unfold eps
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    obtain ⟨A, ha, hC⟩ := h
    exact ⟨A, ⟨ha.1, fun D hD x hx h1 y hy h2 =>
      ha.2 D hD x hx (h1.trans hj) y hy h2⟩, hC⟩
  have hf : (P.prod P) (⋃ n, G n) = 1 := amp_full hB ht hδ hd hp
  have hlim := tendsto_measure_iUnion_atTop (μ := P.prod P) hm
  rw [hf] at hlim
  simpa only [ENNReal.toReal_one, Function.comp_def, G, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim

end

section

-- 在一个已确定的报警时刻拼接，只对新段的成功集使用外量。
private lemma alarmSlice {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (b : ℝ≥0) {D E G : Set Ω} (he : MeasurableSet E)
    (hkeep : ∀ f ∈ D, ∀ g, paste b f g ∈ D)
    (hs : ∀ᵐ f ∂P.prod P, f ∈ D → ∀ᵐ g ∂P.prod P, g ∈ G → paste b f g ∉ E) :
    (P.prod P).real (D ∩ E) ≤ (P.prod P).real D * (1 - (P.prod P).real G) := by
  have hgood : (P.prod P).real D * (P.prod P).real G ≤ (P.prod P).real (D \ E) := by
    apply outer_single (paste_preserving hB.toIsPreBrownianReal b) _ _ measureReal_nonneg
    filter_upwards [hs] with f hf
    intro hd
    apply outer_mono
    filter_upwards [hf hd] with g hg
    intro hG
    exact ⟨hkeep f hd g, hg hG⟩
  have hsplit := measureReal_inter_add_sdiff (μ := P.prod P) (s := D) he
  linarith only [hgood, hsplit]

private def alarmAny {a v : ℝ} (A : Grid a v → Set Ω) (J : Finset (Grid a v)) : Set Ω :=
  {f | ∃ i ∈ J, f ∈ A i}

private lemma alarmMeas {a v : ℝ} {A : Grid a v → Set Ω}
    (hm : ∀ i, MeasurableSet (A i)) (J : Finset (Grid a v)) :
    MeasurableSet (alarmAny A J) := by
  have e : alarmAny A J = ⋃ i ∈ J, A i := by
    ext f
    rw [mem_iUnion₂]
    constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, hi, h⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i

private lemma alarmAdvance {a v : ℝ} (ha : 0 ≤ a) {A : Grid a v → Set Ω}
    (hp : ∀ (i : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (i.1:ℝ)) →
      (f ∈ A i ↔ g ∈ A i))
    {i : Grid a v} {J : Finset (Grid a v)}
    (hmax : ∀ j ∈ J, (j.1:ℝ) ≤ (i.1:ℝ)) :
    ∀ f ∈ A i \ alarmAny A J, ∀ g, paste (i.1:ℝ).toNNReal f g ∈ A i \ alarmAny A J := by
  intro f hf g
  have hsame (j : Grid a v) (hj : (j.1:ℝ) ≤ (i.1:ℝ)) :
      f ∈ A j ↔ paste (i.1:ℝ).toNNReal f g ∈ A j := by
    apply hp
    intro u hu
    have ht : u ≤ ↑(i.1:ℝ).toNNReal := by
      rw [Real.coe_toNNReal _ (ha.trans i.2.1)]
      exact hu.2.trans hj
    exact (X_paste_before ht f g).symm
  refine ⟨(hsame i le_rfl).mp hf.1, ?_⟩
  rintro ⟨j, hj, h⟩
  exact hf.2 ⟨j, hj, (hsame j (hmax j hj)).mpr h⟩

-- 每次只添加最晚时刻的新增片，避免把各时刻的失败概率直接相加。
private lemma alarmFinite {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a v : ℝ} (ha : 0 ≤ a) (A : Grid a v → Set Ω) (E G : Set Ω)
    (he : MeasurableSet E) (hm : ∀ i, MeasurableSet (A i))
    (hp : ∀ (i : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (i.1:ℝ)) →
      (f ∈ A i ↔ g ∈ A i))
    (hs : ∀ i : Grid a v, ∀ᵐ f ∂P.prod P, f ∈ A i →
      ∀ᵐ g ∂P.prod P, g ∈ G → paste (i.1:ℝ).toNNReal f g ∉ E)
    (J : Finset (Grid a v)) :
    (P.prod P).real (alarmAny A J ∩ E) ≤
      (P.prod P).real (alarmAny A J) * (1 - (P.prod P).real G) := by
  classical
  induction J using Finset.induction_on_max_value (fun i : Grid a v => (i.1:ℝ)) with
  | empty => simp [alarmAny]
  | insert i S _ hmax ih =>
    let D := A i \ alarmAny A S
    have hnew : (P.prod P).real (D ∩ E) ≤
        (P.prod P).real D * (1 - (P.prod P).real G) := by
      apply alarmSlice hB (i.1:ℝ).toNNReal he (alarmAdvance ha hp hmax)
      filter_upwards [hs i] with f hf
      exact fun hd => hf hd.1
    have e : alarmAny A (insert i S) = alarmAny A S ∪ D := by
      ext f
      simp only [D, alarmAny, mem_ofPred_eq, Finset.mem_insert, mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨j, hj | hj, hu⟩
        · subst j
          by_cases h : ∃ j ∈ S, f ∈ A j
          · exact Or.inl h
          · exact Or.inr ⟨hu, h⟩
        · exact Or.inl ⟨j, hj, hu⟩
      · rintro (⟨j, hj, hu⟩ | ⟨hu, _⟩)
        · exact ⟨j, Or.inr hj, hu⟩
        · exact ⟨i, Or.inl rfl, hu⟩
    have hd : Disjoint (alarmAny A S) D := disjoint_left.mpr fun _ hx hy => hy.2 hx
    have hud := measureReal_union_le (μ := P.prod P) (alarmAny A S ∩ E) (D ∩ E)
    rw [e, union_inter_distrib_right, measureReal_union' hd (alarmMeas hm S), add_mul]
    exact hud.trans (add_le_add ih hnew)

theorem alarm_null {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a v : ℝ} (ha : 0 ≤ a) (A : ℕ → Grid a v → Set Ω) (E : Set Ω) (G : ℕ → Set Ω)
    (he : MeasurableSet E) (hm : ∀ n i, MeasurableSet (A n i))
    (hp : ∀ n (i : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (i.1:ℝ)) →
      (f ∈ A n i ↔ g ∈ A n i))
    (hg : Tendsto (fun n => (P.prod P).real (G n)) atTop (𝓝 1))
    (hs : ∀ n (i : Grid a v), ∀ᵐ f ∂P.prod P, f ∈ A n i →
      ∀ᵐ g ∂P.prod P, g ∈ G n → paste (i.1:ℝ).toNNReal f g ∉ E) :
    (P.prod P) {f | f ∈ E ∧ ∀ n, ∃ i, f ∈ A n i} = 0 := by
  classical
  have hlim : Tendsto (fun n => ENNReal.ofReal (1 - (P.prod P).real (G n))) atTop (𝓝 0) := by
    simpa only [sub_self, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).sub hg)
  refine le_antisymm (ge_of_tendsto' hlim ?_) bot_le
  intro n
  let U (S : Finset (Grid a v)) := alarmAny (A n) S ∩ E
  have hmono : Monotone U := by
    intro S J hSJ f hf
    obtain ⟨⟨i, hi, hx⟩, hy⟩ := hf
    exact ⟨⟨i, hSJ hi, hx⟩, hy⟩
  have hsub : {f | f ∈ E ∧ ∀ n, ∃ i, f ∈ A n i} ⊆ ⋃ S, U S := by
    intro f hf
    obtain ⟨i, hi⟩ := hf.2 n
    exact mem_iUnion.mpr ⟨{i}, ⟨i, Finset.mem_singleton_self _, hi⟩, hf.1⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun S => ?_
  have hub : (P.prod P).real (U S) ≤ 1 - (P.prod P).real (G n) := by
    refine (alarmFinite hB ha (A n) E (G n) he (hm n) (hp n) (hs n) S).trans ?_
    exact mul_le_of_le_one_left (sub_nonneg.mpr measureReal_le_one) measureReal_le_one
  exact (ofReal_measureReal (μ := P.prod P) (s := U S)).symm.trans_le (ENNReal.ofReal_le_ofReal hub)

end

section

private lemma transfer_map_ae {A B : Type} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [TopologicalSpace B] [SecondCountableTopology B]
    [OpensMeasurableSpace B] [T2Space B] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → B} (hf : Measurable f) {R : B → Prop}
    (h : ∀ᵐ a ∂μ, R (f a)) : ∀ᵐ b ∂μ.map f, R b := by
  obtain ⟨N, hsub, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hI := ClockAux.null_analytic (μ.map f) (hm.compl.analyticSet_image hf)
  apply ae_iff.mpr
  have hz : μ.map f (f '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hI.compl]
    apply measure_mono_null _ hn
    intro a ha
    by_contra ha'
    exact ha (mem_image_of_mem f ha')
  apply measure_mono_null _ hz
  rintro b hb ⟨a, ha, rfl⟩
  exact ha (hsub hb)

private lemma transfer_translate (ν μ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (w : ℝ) :
    MeasurePreserving (fun p : Ω × ℂ × Ω => (p.1, X p.1 w + p.2.1, p.2.2))
      (ν.prod ((volume : Measure ℂ).prod μ)) (ν.prod ((volume : Measure ℂ).prod μ)) := by
  refine (MeasurePreserving.id ν).skew_product
    (g := fun f : Ω => Prod.map (fun x : ℂ => X f w + x) (id : Ω → Ω)) ?_ ?_
  · exact (((measurable_X_eval w).comp measurable_fst).add
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  · exact Eventually.of_forall fun f =>
      ((measurePreserving_add_left (volume : Measure ℂ) (X f w)).prod
        (MeasurePreserving.id μ)).map_eq

private lemma transfer_sort (μ : Measure Ω) [IsFiniteMeasure μ]
    {R : Env → Ω → Prop} (h : ∀ᵐ p ∂(envLaw μ).prod μ, R p.1 p.2) :
    ∀ᵐ p ∂(volume.restrict I_unit).prod (μ.prod ((gauss2D 1).prod μ)),
      R (p.1,p.2.2) p.2.1 := by
  let L := volume.restrict I_unit
  let A := (gauss2D 1).prod μ
  have swap : MeasurePreserving Prod.swap (μ.prod A) (A.prod μ) :=
    Measure.measurePreserving_swap
  have assoc := (measurePreserving_prodAssoc L A μ).symm MeasurableEquiv.prodAssoc
  exact (assoc.comp ((MeasurePreserving.id L).prod swap)).quasiMeasurePreserving.ae h

private lemma transfer_prior (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : ℝ} (hw : 0 ≤ w) (R : Env → Ω → Prop)
    (hp : ∀ y f g, EqOn (X f) (X g) (Icc 0 w) → (R y f ↔ R y g))
    (h : ∀ᵐ p ∂(envLaw μ).prod μ, R p.1 p.2) :
    ∀ᵐ p ∂(volume.restrict I_unit).prod
      ((μ.map (stopMap2 w.toNNReal)).prod ((gauss2D 1).prod μ)),
      R (p.1,p.2.2) p.2.1 := by
  let L := volume.restrict I_unit
  let A := (gauss2D 1).prod μ
  have hg : MeasurePreserving (stopMap2 w.toNNReal) μ (μ.map (stopMap2 w.toNNReal)) :=
    ⟨measurable_stopMap2 _, rfl⟩
  have hs := (MeasurePreserving.id L).prod (hg.prod (MeasurePreserving.id A))
  have : StandardBorelSpace Ω := inferInstance
  have : StandardBorelSpace (ℂ × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace (Ω × ℂ × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace (ℝ × Ω × ℂ × Ω) := StandardBorelSpace.prod
  rw [← hs.map_eq]
  apply transfer_map_ae hs.measurable
  filter_upwards [transfer_sort μ h] with p hR
  apply (hp (p.1, p.2.2) p.2.1 (stopMap2 w.toNNReal p.2.1) ?_).mp hR
  intro t ht
  exact (X_stopMap2_of_le _ _ (by rw [Real.coe_toNNReal _ hw]; exact ht.2)).symm

theorem change_law {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {w c : ℝ} (hw : 0 ≤ w) (hc : w < c) (R : Env → Ω → Prop)
    (hp : ∀ y f g, EqOn (X f) (X g) (Icc 0 w) → (R y f ↔ R y g))
    (h : ∀ᵐ p ∂(envLaw (P.prod P)).prod (P.prod P), R p.1 p.2) :
    ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂volume.restrict I_unit, R (readEnv c f s) f := by
  let μ := P.prod P
  let ν := μ.map (stopMap2 w.toNNReal)
  let L := volume.restrict I_unit
  let G := (volume : Measure ℂ)
  have hc0 := hw.trans hc.le
  have hlt := (Real.toNNReal_lt_toNNReal_iff (hw.trans_lt hc)).mpr hc
  have a1 : L.prod (ν.prod (G.prod μ)) ≪ L.prod (ν.prod ((gauss2D 1).prod μ)) :=
    Measure.AbsolutelyContinuous.rfl.prod (Measure.AbsolutelyContinuous.rfl.prod
      ((volume_ac_gauss2D one_ne_zero).prod Measure.AbsolutelyContinuous.rfl))
  have h0 := (transfer_prior μ hw R hp h).filter_mono a1.ae_le
  have h1 := ((MeasurePreserving.id L).prod
    (transfer_translate ν μ w)).quasiMeasurePreserving.ae h0
  have a2 : L.prod (ν.prod ((gauss2D (c.toNNReal-w.toNNReal)).prod μ)) ≪
      L.prod (ν.prod (G.prod μ)) :=
    Measure.AbsolutelyContinuous.rfl.prod (Measure.AbsolutelyContinuous.rfl.prod
      ((gauss2D_ac_volume (tsub_pos_of_lt hlt).ne').prod Measure.AbsolutelyContinuous.rfl))
  have h2 := h1.filter_mono a2.ae_le
  let U (f : Ω) :=
    (stopMap2 w.toNNReal f, X f c - X f w, shiftMap2 c.toNNReal f)
  have hu : MeasurePreserving U μ (ν.prod ((gauss2D (c.toNNReal-w.toNNReal)).prod μ)) := by
    refine ⟨(measurable_stopMap2 _).prodMk
      (((measurable_X_eval c).sub (measurable_X_eval w)).prodMk (measurable_shiftMap2 _)), ?_⟩
    have ht := map_triple_2d_general hB.toIsPreBrownianReal hlt.le
    rw [Real.coe_toNNReal _ hw, Real.coe_toNNReal _ hc0] at ht
    exact ht
  have hu' : MeasurePreserving (fun p : Ω × ℝ => (p.2, U p.1)) (μ.prod L)
      (L.prod (ν.prod ((gauss2D (c.toNNReal-w.toNNReal)).prod μ))) :=
    ((MeasurePreserving.id L).prod hu).comp Measure.measurePreserving_swap
  apply Measure.ae_ae_of_ae_prod (p := fun p => R (readEnv c p.1 p.2) p.1)
  filter_upwards [hu'.quasiMeasurePreserving.ae h2] with p hR
  change R (p.2, X (stopMap2 w.toNNReal p.1) w + (X p.1 c - X p.1 w),
    shiftMap2 c.toNNReal p.1) (stopMap2 w.toNNReal p.1) at hR
  have wh : w ≤ (w.toNNReal : ℝ) := (Real.coe_toNNReal _ hw).symm.le
  rw [X_stopMap2_of_le _ _ wh, add_sub_cancel] at hR
  exact (hp (readEnv c p.1 p.2) (stopMap2 w.toNNReal p.1) p.1
    (fun _ ht => X_stopMap2_of_le _ _ (ht.2.trans wh))).mp hR

end

section

open MarkedClosureAux MarkedClosureAux.Panel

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

private lemma dt_mark (a c : ℝ) :
    Measurable (fun p : Env × Ω => marker a c p.1 p.2) :=
  Measurable.ite (measurableSet_le measurable_fst.fst measurable_const)
    (measurable_X_uncurry.comp (measurable_snd.prodMk measurable_fst.fst))
    (measurable_fst.snd.fst.add (measurable_X_uncurry.comp
      (measurable_fst.snd.snd.prodMk (measurable_fst.fst.sub measurable_const))))

private lemma dt_past {c t : ℝ} (ht : 0 ≤ t) (htc : t < c) (hc : c ≤ 1) :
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

private theorem dt_stop (t : ℝ≥0) {f g : Ω} (he : EqOn (X f) (X g) (Icc 0 t)) :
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


private lemma dt_shade {a c t : ℝ} (ht : a ≤ t) (y : Env) (f : Ω) :
    shade a c t y (stopMap2 t.toNNReal f) = shade a c t y f := by
  have h (s : ℝ) (hs : s ≤ t) := X_stopMap2_of_le t.toNNReal f (hs.trans (Real.le_coe_toNNReal t))
  have hT : T (stopMap2 t.toNNReal f) t = T f t :=
    Set.EqOn.image_eq (fun _ hx => h _ hx.2)
  have hx : marker a c y (stopMap2 t.toNNReal f) = marker a c y f := by
    unfold marker
    split
    · exact h _ (le_trans ‹_› ht)
    · rfl
  rw [shade, shade, hx, past, past, hT]

private lemma dt_dry {H : Env × Ω → Set ℂ} (he : Effros H) (hc : ∀ p, IsCompact (H p))
    (a t : ℝ) : MeasurableSet {p | dry a t p.2 (H p)} := by
  have hs := he.graph (fun z => (hc z).isClosed)
  have h : MeasurableSet {z : (Env × Ω) × ℝ | z.2 ∈ Icc a t ∧ X z.1.2 z.2 ∈ H z.1} :=
    (measurable_snd measurableSet_Icc).inter
      ((measurable_fst.prodMk (measurable_X_uncurry.comp
        (measurable_fst.snd.prodMk measurable_snd))) hs)
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) h) measurable_const

private lemma dt_proxy (ν : Measure (Env × Ω)) [IsFiniteMeasure ν]
    {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (htc : t < c) (hc : c ≤ 1) :
    ∃ G : Env × Ω → Set ℂ, (∀ z, IsCompact (G z)) ∧ Effros G ∧
      ∀ᵐ z ∂ν, G z = shade a c t z.1 z.2 := by
  have : StandardBorelSpace Ω := inferInstance
  have : StandardBorelSpace (ℂ × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace Env := StandardBorelSpace.prod
  have : StandardBorelSpace (Env × Ω) := StandardBorelSpace.prod
  obtain ⟨e,k,p⟩ := dt_past (ha.trans ht) htc hc
  obtain ⟨G,hG,hg,h⟩ := restricted_version ν e e k k p (dt_mark a c)
  refine ⟨G,hG,hg,?_⟩
  filter_upwards [h] with z hz
  have sub : KSet (past c z.1 z.2 t) ⊆ past c z.1 z.2 t := sdiff_subset
  simpa only [inter_eq_self_of_subset_left sub, shade] using hz

theorem detect_versions {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (htc : t < c) (hc : c ≤ 1) :
    ∃ H : Env × Ω → Set ℂ,
      (∀ᵐ p ∂(envLaw (P.prod P)).prod (P.prod P), H p = shade a c t p.1 p.2) ∧
      (∀ y f g, EqOn (X f) (X g) (Icc 0 t) → H (y,f) = H (y,g)) ∧
      MeasurableSet {p | dry a t p.2 (H p)} ∧
      ∀ m n, MeasurableSet {p | probe a c t m n p.1 p.2 (H p)} := by
  have _ := hB.toIsPreBrownianReal
  let ν := (envLaw (P.prod P)).prod (P.prod P)
  have : IsFiniteMeasure ν := by unfold ν envLaw; infer_instance
  let g := fun p : Env × Ω => (p.1, stopMap2 t.toNNReal p.2)
  have mg : Measurable g := measurable_fst.prodMk ((measurable_stopMap2 _).comp measurable_snd)
  obtain ⟨G, hk, he, hh⟩ := dt_proxy (ν.map g) ha ht htc hc
  let H := fun p => G (g p)
  have e : Effros H := he.pull mg
  refine ⟨H, ?_, ?_, dt_dry e (fun _ => hk _) a t, ?_⟩
  · filter_upwards [ae_of_ae_map mg.aemeasurable hh] with p h
    exact h.trans (dt_shade ht _ _)
  · intro y f g' hf
    have e' : EqOn (X f) (X g') (Icc 0 (t.toNNReal : ℝ)) := by
      rwa [Real.coe_toNNReal _ (ha.trans ht)]
    exact congrArg (fun b => G (y,b)) (dt_stop _ e')
  · intro m n
    have hX : Measurable (fun p : Env × Ω => X p.2 t) := (measurable_X_eval t).comp measurable_snd
    exact (measurableSet_lt (measurable_const (a := eps m)) ((dt_mark a c).dist hX)).inter
      (e.moving hX (eps n))

end

section

private def sampleWindows (f : Ω) (s : ℝ) : Prop :=
  ∀ q : Grid 0 1,
    ((q.1 : ℝ) < s → X f s ∉ X f '' Icc 0 (q.1 : ℝ)) ∧
    (s < (q.1 : ℝ) → X f s ∉ X f '' Icc (q.1 : ℝ) 1)

private lemma sample_windows_meas :
    MeasurableSet {p : Ω × ℝ | sampleWindows p.1 p.2} := by
  have hmeas : Measurable (fun p : Ω × ℝ => (p.1, X p.1 p.2)) :=
    measurable_fst.prodMk measurable_X_uncurry
  unfold sampleWindows
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  have hl : MeasurableSet {p : Ω × ℝ | X p.1 p.2 ∈ X p.1 '' Icc 0 (q.1 : ℝ)} :=
    hmeas (measurableSet_trace_Icc _ _ q.2.1)
  have hr : MeasurableSet {p : Ω × ℝ | X p.1 p.2 ∈ X p.1 '' Icc (q.1 : ℝ) 1} :=
    hmeas (measurableSet_trace_Icc _ _ q.2.2)
  have hlt : MeasurableSet {p : Ω × ℝ | (q.1 : ℝ) < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hgt : MeasurableSet {p : Ω × ℝ | p.2 < (q.1 : ℝ)} :=
    measurableSet_lt measurable_snd measurable_const
  exact (hlt.imp hl.compl).inter (hgt.imp hr.compl)

private lemma sample_windows_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {s : ℝ} (hs : s ∈ I_unit) :
    ∀ᵐ f ∂P.prod P, sampleWindows f s := by
  unfold sampleWindows
  apply ae_all_iff.mpr
  intro q
  have hl : ∀ᵐ f ∂P.prod P, (q.1 : ℝ) < s → X f s ∉ X f '' Icc 0 (q.1 : ℝ) := by
    by_cases hq : (q.1 : ℝ) < s
    · filter_upwards [ae_point_notMem_past hB.toIsPreBrownianReal le_rfl q.2.1 hq] with f hf
      exact fun _ => hf
    · exact Eventually.of_forall fun _ h => (hq h).elim
  have hr : ∀ᵐ f ∂P.prod P, s < (q.1 : ℝ) → X f s ∉ X f '' Icc (q.1 : ℝ) 1 := by
    by_cases hq : s < (q.1 : ℝ)
    · filter_upwards [ae_point_notMem_future hB.toIsPreBrownianReal hs.1 hq q.2.2] with f hf
      exact fun _ => hf
    · exact Eventually.of_forall fun _ h => (hq h).elim
  exact hl.and hr

private lemma sample_once_of_windows {s : ℝ} (hs : s ∈ I_unit) {f : Ω}
    (h : sampleWindows f s) : once f s := by
  intro t ht he
  rcases lt_trichotomy t s with hlt | heq | hgt
  · obtain ⟨q, htq, hqs⟩ := exists_rat_btwn hlt
    let i : Grid 0 1 := ⟨q, ht.1.trans htq.le, hqs.le.trans hs.2⟩
    exact ((h i).1 hqs ⟨t, ⟨ht.1, htq.le⟩, he⟩).elim
  · exact heq
  · obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hgt
    let i : Grid 0 1 := ⟨q, hs.1.trans hsq.le, hqt.le.trans ht.2⟩
    exact ((h i).2 hsq ⟨t, ⟨hqt.le, ht.2⟩, he⟩).elim

theorem typical_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, typical f := by
  have hI : ∀ᵐ s ∂volume.restrict I_unit, s ∈ I_unit :=
    ae_restrict_mem measurableSet_Icc
  have hj : ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂volume.restrict I_unit, sampleWindows f s :=
    (Measure.ae_ae_comm (μ := P.prod P) (ν := volume.restrict I_unit)
      (p := sampleWindows) sample_windows_meas).mpr
      (hI.mono fun _ hs => sample_windows_ae hB hs)
  have h0 : (0 : ℝ) ∈ I_unit := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I_unit := ⟨zero_le_one, le_rfl⟩
  filter_upwards [sample_windows_ae hB h0, sample_windows_ae hB h1, hj] with f hf hg hh
  refine ⟨sample_once_of_windows h0 hf, sample_once_of_windows h1 hg, ?_⟩
  filter_upwards [hI, hh] with s hs hfs
  exact sample_once_of_windows hs hfs

end

section

private def finishTimes (f : Ω) (C : Set ℂ) : Set ℝ :=
  {u | u ∈ I_unit ∧ X f u ∈ C}

private lemma finish_facts {f : Ω} {C : Set ℂ} (hl : live f C) :
    C ⊆ KSet (T f 1) ∧ IsPreconnected C ∧ closure C ∩ KSet (T f 1) ⊆ C ∧
      ∀ x ∈ C, DComp f 1 x = C := by
  obtain ⟨⟨x, hx, rfl⟩, _⟩ := hl
  have hs : DComp f 1 x ⊆ KSet (T f 1) := connectedComponentIn_subset _ _
  have hp : IsPreconnected (DComp f 1 x) := isPreconnected_connectedComponentIn
  refine ⟨hs, hp, ?_, fun _ hy => (connectedComponentIn_eq hy).symm⟩
  have hpre : IsPreconnected (closure (DComp f 1 x) ∩ KSet (T f 1)) :=
    hp.subset_closure (subset_inter subset_closure hs) inter_subset_left
  exact hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩
    inter_subset_right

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

private lemma finish_marker {f : Ω} {s a c : ℝ} (hc : 0 ≤ c) (hs : s ∉ Icc a c) :
    marker a c (readEnv c f s) f = X f s := by
  dsimp only [marker, readEnv]
  by_cases hh : s ≤ a
  · rw [ite_eq_left hh]
  · have hsc : c ≤ s := le_of_not_ge fun he => hs ⟨(lt_of_not_ge hh).le, he⟩
    rw [ite_eq_right hh, X_shiftMap2 _ _ (sub_nonneg.mpr hsc),
      Real.coe_toNNReal _ hc, add_sub_cancel, add_sub_cancel]

private lemma finish_shade {f : Ω} {C : Set ℂ} (hl : live f C)
    {a b c s : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hs : s ∉ Icc a c) (hx : X f s ∈ C)
    (hd : Disjoint (X f '' Icc b c) (closure C)) :
    shade a c b (readEnv c f s) f = closure C := by
  obtain ⟨hC, hp, _, hm⟩ := finish_facts hl
  unfold shade
  rw [finish_marker (hb.trans hbc) hs, finish_past _ _ _ _ (hb.trans hbc)]
  have hsub : C ⊆ KSet (T f b ∪ X f '' Icc c 1) :=
    LocalAccessMain.subset_K_of_disjoint_closed (ExcursionsBrownianBase.continuous_X f)
      hb hbc hc hC hd
  have hu : T f b ∪ X f '' Icc c 1 ⊆ T f 1 := union_subset
    (image_mono (Icc_subset_Icc le_rfl (hbc.trans hc)))
    (image_mono (Icc_subset_Icc (hb.trans hbc) le_rfl))
  congr 1
  apply Set.Subset.antisymm
  · calc
      _ ⊆ DComp f 1 (X f s) := connectedComponentIn_mono _ (SpliceAux.K_mono hu)
      _ = C := hm _ hx
  · exact hp.subset_connectedComponentIn hx hsub

private lemma finish_dry {f : Ω} {C : Set ℂ} (hl : live f C)
    (hk : ∀ᵐ t ∂volume.restrict I_unit, X f t ∈ KSet (T f 1))
    {B : Set ℝ}
    (hn : (volume : Measure ℝ) (finishTimes f C ∩ B) = 0) :
    (volume : Measure ℝ) (finishTimes f (closure C) ∩ B) = 0 := by
  have hne := measure_eq_zero_iff_ae_notMem.mp hn
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hne, (ae_restrict_iff' measurableSet_Icc).mp hk] with t ht hkt
  rintro ⟨⟨hit, hcl⟩, hm⟩
  exact ht ⟨⟨hit, (finish_facts hl).2.2.1 ⟨hcl, hkt hit⟩⟩, hm⟩

private lemma finish_gap {f : Ω} {C : Set ℂ} {t r : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (htC : X f t ∈ closure C)
    (hn : (volume : Measure ℝ) (finishTimes f (closure C) ∩ ball t r) = 0) :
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

private lemma finish_alarm {f : Ω} {C : Set ℂ} (hl : live f C)
    {a c : ℚ} {τ s : ℝ} (ha : 0 ≤ (a:ℝ)) (hat : (a:ℝ) < τ) (htc : τ < (c:ℝ))
    (hc : (c:ℝ) ≤ 1) (hs : s ∉ Icc (a:ℝ) c) (hx : X f s ∈ C)
    (honce : once f s) (hclear : clearPath f s) (hτ : X f τ ∈ closure C)
    (hout : ∀ b : ℝ, τ < b → Disjoint (X f '' Icc b c) (closure C))
    (hd : dry a c f (closure C)) : False := by
  obtain ⟨v, htv, hvc⟩ := exists_rat_btwn htc
  obtain ⟨w, hvw, hwc⟩ := exists_rat_btwn hvc
  have hv := hat.trans htv
  have haw := hv.trans hvw
  have hzero : 0 ≤ (c:ℝ) := ha.trans (hat.le.trans htc.le)
  have hshade := finish_shade hl (ha.trans haw.le) hwc.le hc hs hx (hout _ (htv.trans hvw))
  have hdw : dry a w f (shade a c w (readEnv c f s) f) := by
    rw [hshade]
    unfold dry at hd ⊢
    refine measure_mono_null ?_ hd
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans hwc.le⟩, hz.2⟩
  have hne : X f s ≠ X f τ := by
    intro h
    have he := honce τ ⟨ha.trans hat.le, htc.le.trans hc⟩ h.symm
    exact hs (he ▸ (show τ ∈ Icc (a:ℝ) c from ⟨hat.le, htc.le⟩))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  change eps m < dist (X f s) (X f τ) at hm
  obtain ⟨n, hn⟩ := hclear a v w c (by exact_mod_cast ha) (by exact_mod_cast hv)
    (by exact_mod_cast hvw) (by exact_mod_cast hwc) (by exact_mod_cast hc) hdw m
  have hX := ExcursionsBrownianBase.continuous_X f
  have hmem : ∀ᶠ b in 𝓝 τ, eps m < dist (X f s) (X f b) ∧ dist (X f τ) (X f b) < eps n :=
    (show ∀ᶠ b in 𝓝 τ, eps m < dist (X f s) (X f b) from (continuous_const.dist hX).continuousAt.eventually (lt_mem_nhds hm)).and (by
      exact (continuous_const.dist hX).continuousAt.eventually
        (gt_mem_nhds (show dist (X f τ) (X f τ) < eps n by rw [dist_self]; unfold eps; positivity)))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (lt_min htv (lt_add_of_pos_right τ hδ))
  obtain ⟨hbv, hbδ⟩ := lt_min_iff.mp hb
  have hbb : (b:ℝ) ∈ ball τ δ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htb)]
    linarith only [hbδ]
  obtain ⟨h1,h2⟩ := hsub hbb
  apply hn ⟨b, (hat.trans htb).le, hbv.le⟩
  refine ⟨?_, ⟨X f τ, ?_, h2⟩⟩
  · rw [finish_marker hzero hs]
    exact h1
  · rw [finish_shade hl (ha.trans (hat.trans htb).le) (hbv.trans hvc).le hc hs hx (hout _ htb)]
    exact hτ

private lemma finish_inside {f : Ω} {C : Set ℂ} (hl : live f C) (hs : typical f)
    (hk : ∀ᵐ t ∂volume.restrict I_unit, X f t ∈ KSet (T f 1))
    (hc : ∀ᵐ s ∂volume.restrict I_unit, clearPath f s)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htC : X f t ∈ closure C) (r : ℝ) (hr : 0 < r) :
    0 < (volume : Measure ℝ) (finishTimes f C ∩ ball t r) := by
  by_contra! h
  have hz := le_antisymm h zero_le
  have hnull := finish_dry hl hk hz
  obtain ⟨a,c,τ,ha,hat,htc,hc1,hsub,hτ,hout⟩ := finish_gap ht hr htC hnull
  have hpos : (volume : Measure ℝ) (finishTimes f C) ≠ 0 := hl.2.ne'
  have hsubI : finishTimes f C ⊆ I_unit := fun _ h => h.1
  obtain ⟨s, hsC, ⟨hsu,hsc⟩, hsn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    ((ae_restrict_of_ae_restrict_of_subset hsubI (hs.2.2.and hc)).and
      (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hz)))
  have hsa : s ∉ Icc (a:ℝ) c := fun h => hsn ⟨hsC,hsub h⟩
  have hd : dry a c f (closure C) := by
    unfold dry
    refine measure_mono_null ?_ hnull
    intro u hu
    exact ⟨⟨Icc_subset_Icc ha hc1 hu.1,hu.2⟩,hsub hu.1⟩
  exact finish_alarm hl ha hat htc hc1 hsa hsC.2 hsu hsc hτ hout hd

private lemma finish_nontrivial {f : Ω} {C : Set ℂ} (hl : live f C) (hs : typical f) :
    C.Nontrivial := by
  have hpos : (volume : Measure ℝ) (finishTimes f C) ≠ 0 := hl.2.ne'
  have hsubI : finishTimes f C ⊆ I_unit := fun _ h => h.1
  obtain ⟨s, hsC, hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae_restrict_of_subset hsubI hs.2.2)
  by_contra hn
  have hsc := Set.not_nontrivial_iff.mp hn
  apply hpos
  refine measure_mono_null ?_ (show (volume : Measure ℝ) {s} = 0 from measure_singleton s)
  exact fun u h => hu u h.1 (hsc h.2 hsC.2)

private lemma finish_range {f : Ω} {C : Set ℂ} (hl : live f C) : closure C ⊆ T f 1 :=
  closure_minimal (fun _ h => ((finish_facts hl).1 h).1)
    (isCompact_Icc.image (ExcursionsBrownianBase.continuous_X f)).isClosed

private lemma finish_nearby {f : Ω} {C : Set ℂ} (hl : live f C) (hs : typical f)
    {t : ℝ} (ht : t ∈ I_unit) (htC : X f t ∈ closure C) {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ Ioo (0:ℝ) 1, X f u ∈ closure C ∧ dist u t < r := by
  by_cases hint : t ∈ Ioo (0:ℝ) 1
  · exact ⟨t,hint,htC,by simpa using hr⟩
  have he : t = 0 ∨ t = 1 := by
    by_contra! hn
    exact hint ⟨ht.1.lt_of_ne hn.1.symm, ht.2.lt_of_ne hn.2⟩
  have honce : once f t := by
    rcases he with rfl | rfl
    · exact hs.1
    · exact hs.2.1
  let d := min r (1/2:ℝ)
  have hd : 0 < d := lt_min hr (by norm_num)
  let M := X f '' (I_unit \ ball t d)
  have hclosed : IsClosed M :=
    ((isCompact_Icc.diff isOpen_ball).image (ExcursionsBrownianBase.continuous_X f)).isClosed
  have hnot : X f t ∉ M := by
    rintro ⟨u,hu,hut⟩
    exact hu.2 ((honce u hu.1 hut).symm ▸ mem_ball_self hd)
  have hp : Preperfect (closure C) :=
    ((finish_facts hl).2.1.closure).preperfect_of_nontrivial
      ((finish_nontrivial hl hs).mono subset_closure)
  obtain ⟨y,⟨hyM,hyC⟩,hne⟩ := preperfect_iff_nhds.mp hp _ htC _
    (hclosed.isOpen_compl.mem_nhds hnot)
  obtain ⟨u,hu,rfl⟩ := finish_range hl hyC
  have hdist : dist u t < d := by
    by_contra h
    exact hyM ⟨u, ⟨hu,h⟩,rfl⟩
  refine ⟨u, ?_, hyC, hdist.trans_le (min_le_left _ _)⟩
  have hut : u ≠ t := fun e => hne (congrArg (X f) e)
  have hb := hdist.trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt] at hb
  rcases he with rfl | rfl
  · exact ⟨hu.1.lt_of_ne hut.symm, by linarith only [hb.2]⟩
  · exact ⟨by linarith only [hb.1], hu.2.lt_of_ne hut⟩

private lemma finish_hot {f : Ω} {C : Set ℂ} (hl : live f C) (hs : typical f)
    (hk : ∀ᵐ t ∂volume.restrict I_unit, X f t ∈ KSet (T f 1))
    (hc : ∀ᵐ s ∂volume.restrict I_unit, clearPath f s)
    {t : ℝ} (ht : t ∈ I_unit) (htC : X f t ∈ closure C) (r : ℝ) (hr : 0 < r) :
    0 < (volume : Measure ℝ) (finishTimes f C ∩ ball t r) := by
  obtain ⟨u,hu,huC,hd⟩ := finish_nearby hl hs ht htC (half_pos hr)
  refine lt_of_lt_of_le (finish_inside hl hs hk hc hu huC _ (half_pos hr)) (measure_mono ?_)
  rintro z ⟨hC,hz⟩
  refine ⟨hC,mem_ball.mpr ((dist_triangle z u t).trans_lt ?_)⟩
  linarith only [mem_ball.mp hz, hd]

theorem supports_of_clear {f : Ω} (hs : typical f)
    (hk : ∀ᵐ t ∂volume.restrict I_unit, X f t ∈ KSet (T f 1))
    (hc : ∀ᵐ s ∂volume.restrict I_unit, clearPath f s) :
    supports f := by
  intro C hl
  let U := {u ∈ finishTimes f C | once f u}
  have hmaps : MapsTo (X f) U C := fun _ h => h.1.2
  have hX := ExcursionsBrownianBase.continuous_X f
  constructor
  · intro x
    constructor
    · intro hx r hr
      obtain ⟨t,ht,rfl⟩ := finish_range hl hx
      obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hX.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
      refine lt_of_lt_of_le (finish_hot hl hs hk hc ht hx _ hδ) (measure_mono ?_)
      exact fun _ h => ⟨h.1.1,h.1.2,hsub h.2⟩
    · intro h
      apply Metric.mem_closure_iff.mpr
      intro r hr
      obtain ⟨t,ht⟩ := nonempty_of_measure_ne_zero (h r hr).ne'
      exact ⟨X f t,ht.2.1,by rw [dist_comm]; exact ht.2.2⟩
  · intro t ht
    have hto : (∀ r : ℝ, 0 < r → 0 < (volume : Measure ℝ) (finishTimes f C ∩ ball t r)) →
        t ∈ closure U := by
      intro h
      apply Metric.mem_closure_iff.mpr
      intro r hr
      have hsub : finishTimes f C ∩ ball t r ⊆ I_unit := fun _ h => h.1.1
      obtain ⟨u,hu,hone⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (h r hr).ne'
        (ae_restrict_of_ae_restrict_of_subset hsub hs.2.2)
      exact ⟨u,⟨hu.1,hone⟩,by rw [dist_comm]; exact hu.2⟩
    have hback : t ∈ closure U → X f t ∈ closure C := fun h => hmaps.closure hX h
    exact ⟨⟨fun h => finish_hot hl hs hk hc ht h,fun h => hback (hto h)⟩,
      ⟨fun h => hto (finish_hot hl hs hk hc ht h), hback⟩⟩

end

section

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

theorem probe_seals {f g : Ω} {a b v w c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (hbv : b ≤ v) (hvw : v < w) (y : Env) {m n : ℕ} (hg : X g 0 = 0)
    (hp : probe a c b m n y f (shade a c b y f))
    (hfr : frame (w-v) (eps n) (eps m) g) :
    let h := paste b.toNNReal f g
    ¬ dry a w h (shade a c w y h) := by
  let h := paste b.toNNReal f g
  have h0 := ha.trans hb
  have he : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ h0
  have hold (s : ℝ) (hs : s ≤ b) : X h s = X f s :=
    X_paste_before (he.symm ▸ hs) f g
  have hnew (s : ℝ) (hs : 0 ≤ s) : X h (b+s) = X f b + X g s := by
    simpa only [he] using X_paste_after (t := b.toNNReal) hs f g hg
  have hmark : marker a c y h = marker a c y f := by
    unfold marker
    split
    · rename_i hs
      exact hold _ (hs.trans hb)
    · rfl
  have hsub : past c y f b ⊆ past c y h w := by
    refine union_subset_union_left _ ?_
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1, hs.2.trans (hbv.trans hvw.le)⟩, hold _ hs.2⟩
  have hmap : MapsTo (fun z => X f b+z) (T g (w-v)) (past c y h w) := by
    rintro _ ⟨s,hs,rfl⟩
    exact Or.inl ⟨b+s,⟨add_nonneg h0 hs.1,by linarith only [hs.2,hbv]⟩, hnew s hs.1⟩
  let D := connectedComponentIn (KSet (past c y f b)) (marker a c y f)
  have hne : D.Nonempty := closure_nonempty_iff.mp hp.2.left
  have hk : D ⊆ KSet (past c y h w) := by
    apply Subset.trans (connectedComponentIn_subset _ _)
    have hz : MapsTo (fun z => (0:ℂ)+z) (past c y f b) (past c y h w) :=
      fun _ hz => by simpa only [zero_add] using hsub hz
    intro z hzk
    simpa only [zero_add] using charge_buried hz hzk
  obtain ⟨C,hm,hC⟩ := charge_join (D := D) isPreconnected_connectedComponentIn hk
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)) hp.1 hp.2 hmap hfr
  have hpos : 0 < (volume : Measure ℝ)
      {u | u ∈ Icc a w ∧ X h u ∈ shade a c w y h} := by
    let A := {s | s ∈ Icc 0 (w-v) ∧ X g s ∈ C}
    have hs : 0 < (volume : Measure ℝ) ((fun s => b+s) '' A) := by
      rw [ClockAux.time_move]; exact hm
    apply lt_of_lt_of_le hs
    apply measure_mono
    rintro _ ⟨s,⟨hs,hsc⟩,rfl⟩
    refine ⟨⟨by linarith only [hs.1,hb],by linarith only [hs.2,hbv]⟩, ?_⟩
    rw [hnew s hs.1, shade, hmark]
    exact subset_closure (hC hsc)
  exact hpos.ne'

end

section

private lemma scan_past_mark {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (y : Env) (f g : Ω) (h : EqOn (X f) (X g) (Icc 0 t)) :
    marker a c y f = marker a c y g := by
  unfold marker
  split
  · rename_i hya
    by_cases hs : 0 ≤ y.1
    · exact h ⟨hs,hya.trans ht⟩
    · have he : X f 0 = X g 0 := h ⟨le_rfl, ha.trans ht⟩
      simpa only [X, Real.toNNReal_of_nonpos (le_of_not_ge hs), Real.toNNReal_zero] using he
  · rfl

private lemma scan_agree {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (y : Env) (f g : Ω) (h : EqOn (X f) (X g) (Icc 0 t)) :
    shade a c t y f = shade a c t y g := by
  have he : past c y f t = past c y g t := by
    unfold past T
    rw [h.image_eq]
  rw [shade,shade,he,scan_past_mark ha ht y f g h]

private lemma scan_same {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (y : Env) (f g : Ω) (h : EqOn (X f) (X g) (Icc 0 t)) (m n : ℕ) (H : Set ℂ) :
    probe a c t m n y f H ↔ probe a c t m n y g H := by
  have he : X f t = X g t := h ⟨ha.trans ht, le_rfl⟩
  rw [probe,probe,he,scan_past_mark ha ht y f g h]

theorem clears_pre {a v w c : ℝ} (ha : 0 ≤ a) (hav : a < v) (hvw : v < w)
    (y : Env) (f g : Ω) (h : EqOn (X f) (X g) (Icc 0 w)) :
    clears a v w c y f ↔ clears a v w c y g := by
  have hd (H : Set ℂ) : dry a w f H ↔ dry a w g H := by
    have e : {u | u ∈ Icc a w ∧ X f u ∈ H} = {u | u ∈ Icc a w ∧ X g u ∈ H} := by
      ext u
      simp only [mem_ofPred_eq]
      apply and_congr_right
      intro hu
      rw [h (show u ∈ Icc 0 w from ⟨ha.trans hu.1, hu.2⟩)]
    rw [dry, dry, e]
  have hs : shade a c w y f = shade a c w y g := scan_agree ha (hav.trans hvw).le y f g h
  unfold clears
  rw [hs, hd]
  refine imp_congr_right fun _ => forall_congr' fun m => exists_congr fun n =>
    forall_congr' fun b => not_congr ?_
  have h' := h.mono (Icc_subset_Icc_right (b.2.2.trans hvw.le))
  rw [scan_agree (c := c) ha b.2.1 y f g h']
  exact scan_same ha b.2.1 y f g h' m n _

private lemma scan_one {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hpl : plenty (P.prod P))
    {a v w c : ℝ} (ha : 0 ≤ a) (hw : v < w)
    (y : Env) (m : ℕ) (E : Set Ω) (A : ℕ → Grid a v → Set Ω)
    (he : MeasurableSet E) (hm : ∀ n b, MeasurableSet (A n b))
    (hp : ∀ n (b : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (b.1:ℝ)) →
      (f ∈ A n b ↔ g ∈ A n b))
    (heq : ∀ᵐ f ∂P.prod P, f ∈ E ↔ dry a w f (shade a c w y f))
    (haq : ∀ᵐ f ∂P.prod P, ∀ n (b : Grid a v),
      f ∈ A n b ↔ probe a c b.1 m n y f (shade a c b.1 y f)) :
    ∀ᵐ f ∂P.prod P, ¬(f ∈ E ∧ ∀ n, ∃ b, f ∈ A n b) := by
  let G (n : ℕ) := {g | frame (w-v) (eps n) (eps m) g}
  have hg : Tendsto (fun n => (P.prod P).real (G n)) atTop (𝓝 1) :=
    hpl (w-v) (eps m) (sub_pos.mpr hw) (by unfold eps; positivity)
  refine measure_eq_zero_iff_ae_notMem.mp (alarm_null hB ha A E G he hm hp hg ?_)
  intro n b
  have eqp := (paste_preserving hB.toIsPreBrownianReal (b.1:ℝ).toNNReal).quasiMeasurePreserving.ae heq
  filter_upwards [haq, Measure.ae_ae_of_ae_prod eqp] with f hf hfg
  intro hnf
  filter_upwards [hfg, ae_X_zero hB.toIsPreBrownianReal] with g he' hg'
  intro hgn hne
  exact probe_seals ha b.2.1 b.2.2 hw y hg' ((hf n b).mp hnf) hgn (he'.mp hne)

theorem scan_clear {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hpl : plenty (P.prod P))
    {a v w c : ℝ} (ha : 0 ≤ a) (hv : a < v) (hw : v < w) (hc : w < c) (hc1 : c ≤ 1) :
    ∀ᵐ p ∂(envLaw (P.prod P)).prod (P.prod P), clears a v w c p.1 p.2 := by
  let μ := P.prod P
  let ν := (envLaw μ).prod μ
  obtain ⟨H,hH,_,hE,_⟩ := detect_versions hB ha (hv.trans hw).le hc hc1
  choose L hL hpre _ hpr using fun b : Grid a v =>
    detect_versions hB ha b.2.1 (b.2.2.trans_lt (hw.trans hc)) hc1
  let E : Set (Env × Ω) := {p | dry a w p.2 (H p)}
  let A (m n : ℕ) (b : Grid a v) : Set (Env × Ω) :=
    {p | probe a c b.1 m n p.1 p.2 (L b p)}
  have he : ∀ᵐ p ∂ν, p ∈ E ↔ dry a w p.2 (shade a c w p.1 p.2) := by
    filter_upwards [hH] with p hp
    exact iff_of_eq (congrArg (dry a w p.2) hp)
  have ht : ∀ᵐ p ∂ν, ∀ m n b,
      p ∈ A m n b ↔ probe a c b.1 m n p.1 p.2 (shade a c b.1 p.1 p.2) := by
    filter_upwards [ae_all_iff.mpr hL] with p hp
    intro m n b
    exact iff_of_eq (congrArg (probe a c b.1 m n p.1 p.2) (hp b))
  have passed (m : ℕ) : ∀ᵐ p ∂ν, ¬ (p ∈ E ∧ ∀ n, ∃ b, p ∈ A m n b) := by
    have meas : MeasurableSet ({p | p ∈ E ∧ ∀ n, ∃ b, p ∈ A m n b} : Set (Env × Ω)) := by
      rw [Set.ofPred_and]
      exact MeasurableSet.inter hE (by
        simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_mem_eq]
        exact MeasurableSet.iInter (fun n => MeasurableSet.iUnion (fun b => hpr b m n)))
    refine (Measure.ae_prod_iff_ae_ae (p := fun p => ¬ (p ∈ E ∧ ∀ n, ∃ b, p ∈ A m n b))
      meas.compl).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod he, Measure.ae_ae_of_ae_prod ht] with y hey hty
    have my : Measurable (Prod.mk y : Ω → Env × Ω) :=
      measurable_const.prodMk measurable_id
    refine scan_one hB hpl ha hw (c := c) y m (Prod.mk y ⁻¹' E)
      (fun n b => Prod.mk y ⁻¹' A m n b) (hE.preimage my)
      (fun n b => (hpr b m n).preimage my) ?_ hey ?_
    · intro n b f g hfg
      change probe _ _ _ _ _ y f (L b (y,f)) ↔ probe _ _ _ _ _ y g (L b (y,g))
      rw [hpre b y f g hfg]
      exact scan_same ha b.2.1 y f g hfg m n _
    · filter_upwards [hty] with f hf
      exact hf m
  filter_upwards [he, ht, ae_all_iff.mpr passed] with p hpe hpt hp
  intro hd m
  by_contra! hn
  apply hp m
  refine ⟨hpe.mpr hd, fun n => ?_⟩
  obtain ⟨b,hb⟩ := hn n
  exact ⟨b,(hpt m n b).mpr hb⟩

end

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

private theorem clear_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : plenty (P.prod P)) :
    ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂volume.restrict I_unit, clearPath f s := by
  have h (a v w c : ℚ) : ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂volume.restrict I_unit,
      0 ≤ a → a < v → v < w → w < c → c ≤ 1 →
        clears a v w c (readEnv c f s) f := by
    by_cases h0 : 0 ≤ a ∧ a < v ∧ v < w ∧ w < c ∧ c ≤ 1
    · obtain ⟨ha,hv,hw,hc,hc1⟩ := h0
      have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
      have hv' : (a:ℝ) < v := by exact_mod_cast hv
      have hw' : (v:ℝ) < w := by exact_mod_cast hw
      have hc' : (w:ℝ) < c := by exact_mod_cast hc
      have hc1' : (c:ℝ) ≤ 1 := by exact_mod_cast hc1
      have hl := change_law hB ((ha'.trans hv'.le).trans hw'.le) hc' (clears a v w c)
        (clears_pre ha' hv' hw') (scan_clear hB hp ha' hv' hw' hc' hc1')
      filter_upwards [hl] with f hf
      filter_upwards [hf] with s hs
      exact fun _ _ _ _ _ => hs
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ ha hv hw hc hc1 =>
        (h0 ⟨ha,hv,hw,hc,hc1⟩).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun v =>
      ae_all_iff.mpr fun w => ae_all_iff.mpr fun c => h a v w c] with f hf
  exact ae_all_iff.mpr fun a => ae_all_iff.mpr fun v =>
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun c => hf a v w c

theorem support_main (P : Measure F) (hp : IsProbabilityMeasure P)
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, supports f := by
  obtain ⟨_, he | ⟨_, hroot, _⟩⟩ :=
    Conjectures.BrownianBuriedPoints.RootDichotomy P hp hB
  · have hz := measure_eq_zero_iff_ae_notMem.mp he
    filter_upwards [hz, ClockAux.diffuse_ae hB] with f hf hd
    intro C hC
    obtain ⟨⟨x, _, rfl⟩, hm⟩ := hC
    have hdisc : IsTotallyDisconnected (KSet (T f 1)) := not_not.mp hf
    have hsub := hdisc _ (connectedComponentIn_subset _ (x := x))
      isPreconnected_connectedComponentIn
    exact (hm.ne' (hd _ hsub.countable)).elim
  · have hs : ∀ᵐ f ∂P.prod P, ∃ C, seeds f C := by
      filter_upwards [hroot (1/2) (by constructor <;> norm_num)] with f h
      exact ⟨DComp f 1 (X f (1/2)), connectedComponentIn_subset _ _,
        isConnected_connectedComponentIn_iff.mpr h.1, h.2.1, h.2.2⟩
    have hpos : 0 < (P.prod P) {f | ∃ C, seeds f C} := by
      by_contra! hn
      obtain ⟨f, hf, hn'⟩ := (hs.and
        (measure_eq_zero_iff_ae_notMem.mp (le_antisymm hn zero_le))).exists
      exact hn' hf
    obtain ⟨l⟩ := crossing_exists hB hpos
    have hpl := amplify hB (make_frame hB l)
    filter_upwards [typical_ae hB, RootAux.buried_times hB.toIsPreBrownianReal,
      clear_ae hB hpl] with f ht hk hc
    exact supports_of_clear ht hk hc

end Conjectures.BrownianBuriedPoints.SupportAux

private abbrev supportStatement : Prop := (by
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
    ∀ᶠ f in MeasureTheory.ae μ, ∀ C : Set ℂ, live f C →
    let A := {u : ℝ | u ∈ I ∧ X f u ∈ C}
    let U := {u ∈ A | ∀ v ∈ I, X f v = X f u → v = u}
    (∀ x : ℂ, x ∈ closure C ↔ (∀ r : ℝ, 0 < r → 0 < mass f 1 (C ∩ Metric.ball x r))) ∧
    (∀ t ∈ I, (X f t ∈ closure C ↔ (∀ r : ℝ, 0 < r → 0 < L (A ∩ Metric.ball t r))) ∧
    (X f t ∈ closure C ↔ t ∈ closure U)))

theorem Conjectures.BrownianBuriedPoints.Support : supportStatement := by
  unfold supportStatement
  exact Conjectures.BrownianBuriedPoints.SupportAux.support_main
