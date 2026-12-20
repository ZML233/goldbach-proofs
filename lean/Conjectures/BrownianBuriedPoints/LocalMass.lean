import Mathlib
import Conjectures.BrownianBuriedPoints.Support
import Conjectures.BrownianBuriedPoints.Clock.Certain

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.RingsAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

open SupportAux
open ClockAux (dy Cell left right dy_pos dy_le dy_tends cell_len cell_lt left_nonneg right_le uni quiet tame)
open InfiniteArmsAux (barrier)

def massOn (f : Ω) (a b : ℝ) (C : Set ℂ) : ℝ :=
  (volume : Measure ℝ).real {t | t ∈ Icc a b ∧ X f t ∈ C}

def shield (z : ℂ) (f : Ω) (t r R m : ℝ) : Prop :=
  ∃ A : Set ℂ, barrier r R A ∧
    ∀ p ∈ A, ∃ C : Set ℂ, C ⊆ KSet (T f t) ∧ IsConnected C ∧
      m ≤ massOn f 0 t C ∧ p ∈ closure ((fun q => z+q) '' C)

def source (t L m : ℝ) : Set Ω :=
  {f | (∀ u ∈ Icc (0:ℝ) t, ‖X f u‖ ≤ L) ∧ shield 0 f t (1/2) 2 m}

def win (z : ℂ) (r R m : ℝ) : Set Ω :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ (∀ u ∈ Icc (0:ℝ) t, ‖z + X f u‖ < R) ∧ shield z f t r R m}

def factory (μ : Measure Ω) (B m p : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ z : ℂ, ‖z‖ ≤ k/8 →
    p ≤ μ.real (win z (k/8) (B*k/8) (m*k^2))

def spanT (K j : ℕ) : ℝ := dy j ^ (8*K)
def smallR (M j : ℕ) : ℝ := dy j ^ M / 8
def price (m : ℝ) (M j : ℕ) : ℝ := m * dy j ^ (2*M)
def loss (K j : ℕ) : ℝ := 3 * dy j ^ (8*K+16)

def rate (μ : Measure Ω) (m : ℝ) (K M : ℕ) : Prop :=
  ∀ j : ℕ, 1 - loss K j ≤
    μ.real {f | shield 0 f (spanT K j / 4) (smallR M j) (dy j/2) (price m M j)}

def loom (x o : ℂ) (r R : ℝ) (H : Set ℂ) : Prop :=
  R < dist x o ∧ (H ∩ ball o r).Nonempty

def sparse (a v w c r R m : ℝ) (y : Env) (f : Ω) : Prop :=
  massOn f a w (shade a c w y f) < m ∧
  ∃ b : Grid a v, loom (marker a c y f) (X f b.1) r R (shade a c b.1 y f)

def closeAt (f : Ω) (s : ℝ) : Set ℂ := closure (DComp f 1 (X f s))

def dense (u δ r R m : ℝ) (p : Ω × ℝ) : Prop :=
  massOn p.1 u (u+δ) (closeAt p.1 p.2) < m ∧
  loom (X p.1 p.2) (X p.1 u) r R (closeAt p.1 p.2)

def sporadic (u δ r R m : ℝ) : Set (Ω × ℝ) := {p | dense u δ r R m p}

def calibrated (μ : Measure Ω) (w q : ℝ) (R : Env → Ω → Prop) : Prop :=
  (∀ y f g, EqOn (X f) (X g) (Icc 0 w) → (R y f ↔ R y g)) ∧
  ∃ D : Set (Env × Ω), MeasurableSet D ∧
    (∀ᵐ p ∂(envLaw μ).prod μ, R p.1 p.2 ↔ p ∈ D) ∧
    (∀ᵐ y ∂envLaw μ, μ (Prod.mk y ⁻¹' D) ≤ ENNReal.ofReal q)

def observed (c N : ℝ) (R : Env → Ω → Prop) : Set (Ω × ℝ) :=
  {p | ‖X p.1 c‖ ≤ N ∧ R (readEnv c p.1 p.2) p.1}

def thinCell (m N : ℝ) (A B : ℕ) {j : ℕ} (i : Cell j) : Set (Ω × ℝ) :=
  let u := right i
  let h := spanT A j
  {p | u+h ≤ 1 ∧ p ∈ observed (u+h) N
    (sparse (left i) (u+h/4) (u+h/2) (u+h)
      (smallR B j) (dy j/2) (price m B j))}

def thickCell (m : ℝ) (A : ℕ) {j : ℕ} (i : Cell j) : Set (Ω × ℝ) :=
  {p | right i + spanT 1 j ≤ 1 ∧ p ∈ sporadic (right i) (spanT 1 j/4) (smallR A j) (dy j/2) (price m A j)}

def regular (m : ℝ) (A B : ℕ) (p : Ω × ℝ) : Prop :=
  (∀ᶠ j : ℕ in atTop, ∀ i : Cell j, p ∉ thickCell m A i) ∧
  (∀ N : ℕ, ∀ᶠ j : ℕ in atTop, ∀ i : Cell j, p ∉ thinCell m N A B i)

def lowerAt (f : Ω) (C : Set ℂ) (m : ℝ) (B j : ℕ) (x : ℂ) : Prop :=
  price m B j ≤ massOn f 0 1 (C ∩ ball x (dy j))

def target (m : ℝ) (B : ℕ) (f : Ω) : Prop :=
  ∀ C : Set ℂ, live f C →
    ∀ x ∈ closure C, x ≠ X f 0 → x ≠ X f 1 →
      IsPreconnected (T f 1 \ {x}) → ∃ n : ℕ, ∀ j ≥ n, lowerAt f C m B j x

-- This proof uses the verified Brownian results of Support,
-- RootDichotomy, MarkedClosure, FiniteContact, Clock, and Splice.
-- The two nested time grids distinguish a short return from an empty gap.
-- An occupied barrier can be obtained after either kind of observation.

section

private lemma stock_positive_mass {f : Ω} {t : ℝ} {C : Set ℂ} (h : rich f t C) :
    0 < massOn f 0 t C := by
  have hle : occMass f t C ≤ volume (Icc (0:ℝ) t) :=
    measure_mono (fun _ ht => ht.1)
  rw [Real.volume_Icc] at hle
  exact ENNReal.toReal_pos h.2.2.ne' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)

private lemma stock_seeds {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < (P.prod P) RootAux.event) : Nonempty (Crossing (P.prod P)) := by
  have hzero : (P.prod P) RootAux.event ≠ 0 := he.ne'
  have hroot := ((Conjectures.BrownianBuriedPoints.RootDichotomy P inferInstance hB).2.resolve_left
    hzero).2.1
  have hs : ∀ᵐ f ∂P.prod P, ∃ C, seeds f C := by
    filter_upwards [hroot (1/2) (by constructor <;> norm_num)] with f h
    exact ⟨DComp f 1 (X f (1/2)), connectedComponentIn_subset _ _,
      isConnected_connectedComponentIn_iff.mpr h.1, h.2.1, h.2.2⟩
  apply crossing_exists hB
  by_contra! hn
  obtain ⟨f,hf,hn'⟩ := (hs.and
    (measure_eq_zero_iff_ae_notMem.mp (le_antisymm hn zero_le))).exists
  exact hn' hf

private lemma stock_point {f : Ω} {t m : ℝ} {C : Set ℂ} (h : rich f t C)
    (hm : m ≤ massOn f 0 t C) {p : ℂ} (hp : p ∈ closure C) :
    ∃ D : Set ℂ, D ⊆ KSet (T f t) ∧ IsConnected D ∧ m ≤ massOn f 0 t D ∧
      p ∈ closure ((fun q : ℂ => 0+q) '' D) := by
  refine ⟨C,h.1,h.2.1,hm,?_⟩
  simpa only [zero_add, image_id'] using hp

private lemma stock_shield {f : Ω} {t : ℝ} {A B C D : Set ℂ}
    (hA : rich f t A) (hB : rich f t B) (hC : rich f t C) (hD : rich f t D)
    (wA : ClockFoundation.wall false (3/5) (closure A))
    (wB : ClockFoundation.wall false (-(3/5)) (closure B))
    (wC : ClockFoundation.wall true (3/5) (closure C))
    (wD : ClockFoundation.wall true (-(3/5)) (closure D)) :
    ∃ m : ℚ, (0:ℝ) < m ∧ shield 0 f t (1/2) 2 m := by
  have hpos := lt_min (lt_min (stock_positive_mass hA) (stock_positive_mass hB))
    (lt_min (stock_positive_mass hC) (stock_positive_mass hD))
  obtain ⟨m,hm,hsmall⟩ := exists_rat_btwn hpos
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall.le
  obtain ⟨ha,hb⟩ := le_min_iff.mp h₁
  obtain ⟨hc,hd⟩ := le_min_iff.mp h₂
  refine ⟨m,hm,_,ClockFoundation.four_sides wA wB wC wD,?_⟩
  rintro z ((hz|hz)|(hz|hz))
  · exact stock_point hA ha hz
  · exact stock_point hB hb hz
  · exact stock_point hC hc hz
  · exact stock_point hD hd hz

theorem stock_pos {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < (P.prod P) RootAux.event) :
    ∃ T₀ L m : ℝ, 0 < T₀ ∧ 0 < L ∧ 0 < m ∧ 0 < (P.prod P) (source T₀ L m) := by
  obtain ⟨l⟩ := stock_seeds hB he
  obtain ⟨a, ha⟩ := build_wall l false (c := 3/5) (by norm_num)
  obtain ⟨b, hb⟩ := build_wall l false (c := -(3/5)) (by norm_num)
  obtain ⟨c, hc⟩ := build_wall l true (c := 3/5) (by norm_num)
  obtain ⟨d, hd⟩ := build_wall l true (c := -(3/5)) (by norm_num)
  obtain ⟨t, ht, h⟩ := install hB (a ++ b ++ c ++ d)
  have hp : ∀ᵐ f ∂P.prod P, ∀ L m : ℚ, f ∈ source t L m → 0 < (P.prod P) (source t L m) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => typical_event (P.prod P) _
  obtain ⟨f,hf,hp'⟩ := sample_pos h hp
  change complete _ f t at hf
  obtain ⟨A, hA, wA⟩ := ha f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨B, hB', wB⟩ := hb f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨C, hC, wC⟩ := hc f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨D, hD, wD⟩ := hd f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨m,hm,hs⟩ := stock_shield hA hB' hC hD wA wB wC wD
  have hk : IsCompact (T f t) := isCompact_Icc.image (continuous_X f)
  obtain ⟨r,hr,hr'⟩ := hk.isBounded.subset_closedBall_lt 0 (0:ℂ)
  obtain ⟨L,hL⟩ := exists_rat_gt r
  refine ⟨t,L,m,ht,hr.trans hL,hm,hp' L m ⟨?_,hs⟩⟩
  intro u hu
  have hy := hr' (show X f u ∈ T f t from ⟨u,hu,rfl⟩)
  rw [mem_closedBall, dist_zero_right] at hy
  exact hy.trans hL.le

end

section

private lemma gn2_barrier {A : Set ℂ} (ha : barrier (1/2) 2 A)
    {B k : ℝ} (hb : 32 ≤ B) (hk : 0 < k) {z : ℂ} (hz : ‖z‖ ≤ k/8) :
    barrier (k/8) (B*k/8) ((fun x => z + (k:ℂ)*x) '' A) := by
  refine ⟨ha.1.image _ (by fun_prop), ?_⟩
  intro D hD x hx hxn y hy hyn
  let g := fun v : ℂ => (v-z)/(k:ℂ)
  have hk' : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hc : Continuous g := by unfold g; fun_prop
  have h1 : ‖g x‖ ≤ 1/2 := by
    rw [show g x = (x-z)/(k:ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, div_le_iff₀ hk]
    linarith only [hk, hz, hxn, norm_sub_le x z]
  have h2 : 2 ≤ ‖g y‖ := by
    rw [show g y = (y-z)/(k:ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, le_div_iff₀ hk]
    linarith only [hk, hz, hyn, norm_sub_norm_le y z, mul_le_mul_of_nonneg_right hb hk.le]
  obtain ⟨_, ⟨d, hd, rfl⟩, hdA⟩ := ha.2 _ (hD.image g hc.continuousOn)
    _ (mem_image_of_mem _ hx) h1 _ (mem_image_of_mem _ hy) h2
  refine ⟨d, hd, g d, hdA, ?_⟩
  change z + (k:ℂ) * ((d-z)/(k:ℂ)) = d
  rw [mul_div_cancel₀ _ hk', add_sub_cancel]

private lemma gn2_mass {f g : Ω} {t k m : ℝ} (hm : 0 < m)
    (hx : ∀ u : ℝ, 0 ≤ u → X g (k^2*u) = (k:ℂ)*X f u)
    {C : Set ℂ} (hc : m ≤ massOn f 0 t C) :
    m*k^2 ≤ massOn g 0 (k^2*t) ((fun x => (k:ℂ)*x) '' C) := by
  let A := {u : ℝ | u ∈ Icc 0 t ∧ X f u ∈ C}
  let D := {u : ℝ | u ∈ Icc 0 (k^2*t) ∧ X g u ∈ (fun x => (k:ℂ)*x) '' C}
  have hs : (fun u => k^2*u) '' A ⊆ D := by
    rintro _ ⟨u, ⟨⟨h0, ht⟩, hu⟩, rfl⟩
    exact ⟨⟨mul_nonneg (sq_nonneg k) h0, mul_le_mul_of_nonneg_left ht (sq_nonneg k)⟩,
      X f u, hu, (hx u h0).symm⟩
  have hf : (volume : Measure ℝ) D ≠ ∞ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
      (measure_mono (show D ⊆ Icc 0 (k^2*t) from fun _ hu => hu.1))
  have heq : (volume : Measure ℝ) ((fun u => k^2*u) '' A) =
      ENNReal.ofReal (k^2) * volume A := by
    have hh := Measure.addHaar_smul_of_nonneg (volume : Measure ℝ) (sq_nonneg k) A
    rw [Module.finrank_self, pow_one] at hh
    exact hh
  calc
    m*k^2 ≤ massOn f 0 t C * k^2 :=
      mul_le_mul hc le_rfl (sq_nonneg k) (hm.le.trans hc)
    _ = (volume : Measure ℝ).real ((fun u => k^2*u) '' A) := by
      rw [measureReal_def, heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        mul_comm]
      rfl
    _ ≤ massOn g 0 (k^2*t) ((fun x => (k:ℂ)*x) '' C) := measureReal_mono hs hf

private lemma gn2_scale {f g : Ω} {t k m B : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hb : 32 ≤ B) {z : ℂ} (hz : ‖z‖ ≤ k/8)
    (hx : ∀ u : ℝ, 0 ≤ u → X g (k^2*u) = (k:ℂ)*X f u)
    (hs : shield 0 f t (1/2) 2 m) :
    shield z g (k^2*t) (k/8) (B*k/8) (m*k^2) := by
  obtain ⟨A,hA,h⟩ := hs
  refine ⟨_, gn2_barrier hA hb hk hz, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨C, hc, hC, hmass, hpC⟩ := h p hp
  let φ := fun x : ℂ => (k:ℂ)*x
  have hφ : Continuous φ := by unfold φ; fun_prop
  have htrace : MapsTo (fun x => (0:ℂ) + (k:ℂ)*x) (T f t) (T g (k^2*t)) := by
    rintro _ ⟨u, ⟨hu,ht⟩, rfl⟩
    refine ⟨k^2*u, ⟨mul_nonneg (sq_nonneg k) hu, mul_le_mul_of_nonneg_left ht (sq_nonneg k)⟩,
      ?_⟩
    simp only [zero_add, hx u hu]
  refine ⟨φ '' C, ?_, hC.image φ hφ.continuousOn, gn2_mass hm hx hmass, ?_⟩
  · rintro _ ⟨x,hxc,rfl⟩
    have hbur := affine_buried (Complex.ofReal_ne_zero.mpr hk.ne') htrace (hc hxc)
    simpa only [zero_add] using hbur
  · let ψ := fun x : ℂ => z + (k:ℂ)*x
    have hψ : Continuous ψ := by unfold ψ; fun_prop
    have ht : MapsTo ψ ((fun q => (0:ℂ) + q) '' C) ((fun q => z+q) '' (φ '' C)) := by
      rintro _ ⟨x,hxC,rfl⟩
      simp only [zero_add]
      exact ⟨φ x, mem_image_of_mem _ hxC, rfl⟩
    exact ht.closure hψ hpC

private lemma gn2_win {f g : Ω} {t k m L : ℝ} (ht : 0 < t) (hl : 0 < L)
    (hk : 0 < k) (hm : 0 < m) {z : ℂ} (hz : ‖z‖ ≤ k/8)
    (hx : ∀ u : ℝ, 0 ≤ u → X g (k^2*u) = (k:ℂ)*X f u) (hf : f ∈ source t L m) :
    g ∈ win z (k/8) (8*(L+4)*k/8) (m*k^2) := by
  have hb : 32 ≤ 8*(L+4) := by linarith only [hl]
  refine ⟨k^2*t, mul_nonneg (sq_nonneg k) ht.le, ?_, gn2_scale hk hm hb hz hx hf.2⟩
  intro u hu
  have hk2 : 0 < k^2 := sq_pos_of_pos hk
  have hu' : u / k^2 ∈ Icc 0 t := by
    refine ⟨div_nonneg hu.1 hk2.le, (div_le_iff₀ hk2).mpr ?_⟩
    rw [mul_comm t]
    exact hu.2
  have he := hx _ hu'.1
  rw [mul_div_cancel₀ _ hk2.ne'] at he
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  linarith only [hz, hk, mul_le_mul_of_nonneg_left (hf.1 _ hu') hk.le]

theorem start_factory {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {T₀ L m : ℝ} (ht : 0 < T₀) (hl : 0 < L) (hm : 0 < m)
    (hs : 0 < (P.prod P) (source T₀ L m)) :
    ∃ B p : ℝ, 32 ≤ B ∧ 0 < p ∧ p ≤ 1 ∧ factory (P.prod P) B m p := by
  refine ⟨8*(L+4), (P.prod P).real (source T₀ L m), by linarith only [hl],
    ENNReal.toReal_pos hs.ne' (measure_ne_top _ _), measureReal_le_one, ?_⟩
  intro k hk z hz
  obtain ⟨τ, _, hτ, φ, hp, hx⟩ := ClockAux.zoom_timed hB.toIsPreBrownianReal
    (Complex.ofReal_ne_zero.mpr hk.ne')
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at hτ
  rw [hτ] at hx
  exact image_probability hp (fun {f} hf => gn2_win ht hl hk hm hz (hx f) hf)

end

section

private lemma repeat_shift_mass {f g : Ω} {s : ℝ≥0} {t : ℝ} {C : Set ℂ}
    (hg : X g 0 = 0) :
    massOn g 0 t C ≤ massOn (paste s f g) 0 (s+t) ((fun q => X f s + q) '' C) := by
  let D := {u : ℝ | u ∈ Icc (0:ℝ) (s+t) ∧
    X (paste s f g) u ∈ (fun q => X f s + q) '' C}
  have hd : volume D ≠ ∞ :=
    measure_ne_top_of_subset (fun _ h => h.1) isCompact_Icc.measure_ne_top
  change (volume {u : ℝ | u ∈ Icc (0:ℝ) t ∧ X g u ∈ C}).toReal ≤ (volume D).toReal
  apply ENNReal.toReal_mono hd
  rw [← measure_preimage_add volume (s:ℝ) D]
  apply measure_mono
  rintro u ⟨hu,hx⟩
  refine ⟨⟨add_nonneg s.property hu.1, add_le_add_right hu.2 _⟩,?_⟩
  exact ⟨X g u,hx,(X_paste_after hu.1 f g hg).symm⟩

private lemma repeat_shift_shield {f g : Ω} {s : ℝ≥0} {t r a R m M : ℝ} {z : ℂ}
    (hg : X g 0 = 0) (hra : r ≤ a) (hm : m ≤ M)
    (h : shield (z + X f s) g t a R M) :
    shield z (paste s f g) (s+t) r R m := by
  have hmove : MapsTo (fun q => X f s + (1:ℂ)*q) (T g t) (T (paste s f g) (s+t)) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(s:ℝ)+u,⟨add_nonneg s.property hu.1,add_le_add_right hu.2 _⟩,?_⟩
    simpa only [one_mul] using X_paste_after (t := s) hu.1 f g hg
  have hK : MapsTo (fun q => X f s + q) (KSet (T g t)) (KSet (T (paste s f g) (s+t))) := by
    simpa only [one_mul] using affine_buried (by norm_num : (1 : ℂ) ≠ 0) hmove
  obtain ⟨A,hA,hC⟩ := h
  refine ⟨A,⟨hA.1,?_⟩,?_⟩
  · exact fun D hD x hx hxr => hA.2 D hD x hx (hxr.trans hra)
  · intro p hp
    obtain ⟨C,hsub,hconn,hcost,hclose⟩ := hC p hp
    refine ⟨(fun q => X f s + q) '' C,?_,?_,?_,?_⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact hK (hsub hq)
    · exact hconn.image _ (continuous_const.add continuous_id).continuousOn
    · exact hm.trans (hcost.trans (repeat_shift_mass hg))
    · simpa only [image_image,add_assoc] using hclose

private lemma repeat_after {f g : Ω} {s : ℝ≥0} {r a R m M : ℝ} {z : ℂ}
    (hstay : ∀ u ∈ Icc (0:ℝ) s, ‖z + X f u‖ < R)
    (hg : X g 0 = 0) (hra : r ≤ a) (hm : m ≤ M)
    (hw : g ∈ win (z + X f s) a R M) :
    paste s f g ∈ win z r R m := by
  obtain ⟨t,ht,hinside,h⟩ := hw
  refine ⟨(s:ℝ)+t,add_nonneg s.property ht,?_,repeat_shift_shield hg hra hm h⟩
  intro u hu
  rcases le_total u (s:ℝ) with hs | hs
  · rw [X_paste_before hs]
    exact hstay u ⟨hu.1,hs⟩
  · have he : X (paste s f g) u = X f s + X g (u - s) := by
      simpa only [add_sub_cancel] using X_paste_after (t := s) (sub_nonneg.mpr hs) f g hg
    rw [he,← add_assoc]
    exact hinside _ ⟨sub_nonneg.mpr hs,by linarith only [hu.2]⟩

private lemma repeat_before {f : Ω} {s : ℝ≥0} {r a R m : ℝ} {z : ℂ}
    (ha : ‖z + X f s‖ = a) (hR : a ≤ R) (hw : f ∈ win z r a m) (g : Ω) :
    paste s f g ∈ win z r R m := by
  obtain ⟨t,ht,hinside,A,hA,hC⟩ := hw
  have hts : t < (s:ℝ) := lt_of_not_ge fun h =>
    (hinside s ⟨s.property,h⟩).ne ha
  have he : EqOn (X (paste s f g)) (X f) (Icc (0:ℝ) t) :=
    fun _ h => X_paste_before (h.2.trans hts.le) f g
  have ht' : T (paste s f g) t = T f t := image_congr he
  refine ⟨t,ht,?_,A,⟨hA.1,?_⟩,?_⟩
  · intro u hu
    rw [he hu]
    exact (hinside _ hu).trans_le hR
  · exact fun D hD x hx hxr y hy hyr => hA.2 D hD x hx hxr y hy (hR.trans hyr)
  · intro p hp
    obtain ⟨C,hsub,hconn,hcost,hclose⟩ := hC p hp
    refine ⟨C,ht' ▸ hsub,hconn,?_,hclose⟩
    have heq : massOn (paste s f g) 0 t C = massOn f 0 t C := by
      unfold massOn
      congr 1
      ext u
      simp only [mem_ofPred_eq]
      exact and_congr_right fun hu => by rw [he hu]
    rwa [heq]

private lemma repeat_step {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {z : ℂ} {r a R m M p q : ℝ} (hz : ‖z‖ < a) (har : a < R)
    (hra : r ≤ a) (hm : m ≤ M) (hp : p ∈ Ioc (0:ℝ) 1)
    (hA : q ≤ (P.prod P).real (win z r a m))
    (hnew : ∀ y : ℂ, ‖y‖ = a → p ≤ (P.prod P).real (win y a R M)) :
    p + q*(1-p) ≤ (P.prod P).real (win z r R m) := by
  refine InfiniteArmsAux.mixed_section (InfiniteArmsAux.law hB hz) _ _ hp.2 hA ?_
  filter_upwards [reach hB hz, ae_X_zero hB.toIsPreBrownianReal] with f hh hf
  let s := first (rim a) z f
  have ha : ‖z + X f s‖ = a := (first_mem (rim_closed _) hh).2
  have hstay : ∀ u ∈ Icc (0:ℝ) s, ‖z + X f u‖ < R :=
    fun u hu => (InfiniteArmsAux.early hf hz hh u hu).trans_lt har
  constructor
  · apply le_trans (hnew _ ha)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg using
      fun h => repeat_after hstay hg hra hm h
  · intro hw
    rw [← probReal_univ (μ := P.prod P)]
    exact measureReal_mono fun g _ => repeat_before ha har.le hw g

theorem roll_trials {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {B m p : ℝ} (hb : 32 ≤ B) (hm : 0 < m) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : factory (P.prod P) B m p) (n : ℕ)
    {k : ℝ} (hk : 0 < k) (z : ℂ) (hz : ‖z‖ ≤ k/8) :
    1-(1-p)^n ≤ (P.prod P).real (win z (k/8) (B^(n+1)*k) (m*k^2)) := by
  have hB₁ : 1 < B := by linarith
  induction n with
  | zero =>
    rw [pow_zero, sub_self]
    exact measureReal_nonneg
  | succ n ih =>
    let R := B^(n+1)*k
    have hkR : k ≤ R := le_mul_of_one_le_left hk.le (one_le_pow₀ hB₁.le)
    have hR : 0 < R := hk.trans_le hkR
    have hR' : R < B*R := lt_mul_of_one_lt_left hR hB₁
    have hr : k/8 < R := by linarith only [hkR,hk]
    have hm' : m*k^2 ≤ m*(8*R)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (by linarith only [hkR,hR]) 2) hm.le
    have hnew (y : ℂ) (hy : ‖y‖ = R) :
        p ≤ (P.prod P).real (win y R (B*R) (m*(8*R)^2)) := by
      have hy' : ‖y‖ ≤ 8*R/8 := by linarith only [hy]
      have h := hs (8*R) (by positivity) y hy'
      rwa [show 8*R/8 = R by ring, show B*(8*R)/8 = B*R by ring] at h
    rw [show B ^ (n+1+1) * k = B*R by unfold R; rw [pow_succ]; ring,
      show 1 - (1-p)^(n+1) = p + (1-(1-p)^n)*(1-p) by rw [pow_succ]; ring]
    exact repeat_step hB (hz.trans_lt hr) hR' hr.le hm' ⟨hp,hp'⟩ ih hnew

end

section

private lemma rate_mass_mono (f : Ω) (C : Set ℂ) {s t : ℝ} (hst : s ≤ t) :
    massOn f 0 s C ≤ massOn f 0 t C := by
  unfold massOn
  refine measureReal_mono (fun _ h => ⟨Icc_subset_Icc_right hst h.1, h.2⟩) ?_
  apply ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume) (a := (0:ℝ)) (b := t)).ne
  exact measure_mono (fun _ h => h.1)

private lemma rate_extend {f : Ω} {s t r R R' q : ℝ} (hst : s ≤ t) (hR : R ≤ R')
    (h : shield 0 f s r R q) : shield 0 f t r R' q := by
  obtain ⟨A, hA, hall⟩ := h
  refine ⟨A, ⟨hA.1, fun D hD x hx hx' y hy hy' =>
    hA.2 D hD x hx hx' y hy (hR.trans hy')⟩, ?_⟩
  intro p hp
  obtain ⟨C, hs, hc, hq, hcl⟩ := hall p hp
  have hT : T f s ⊆ T f t := image_mono (Icc_subset_Icc_right hst)
  exact ⟨C, hs.trans (SpliceAux.K_mono hT), hc, hq.trans (rate_mass_mono f C hst), hcl⟩

private lemma rate_wait {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (K j : ℕ) :
    (P.prod P).real {f | ‖X f (spanT K j / 4)‖ ≤ dy j ^ (8*K+8)} ≤
      2 * dy j ^ (8*K+16) := by
  have ht : 0 < spanT K j := pow_pos (dy_pos j) _
  have hr : 0 < dy j ^ (8*K+8) := pow_pos (dy_pos j) _
  have h := ClockAux.short_delay hB.toIsPreBrownianReal hr ht
  rw [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [div_eq_iff ht.ne', spanT, mul_assoc, ← pow_mul, ← pow_add]
  have he : (8*K+8)*2 = (8*K+16)+(8*K) := by omega
  rw [he]

private lemma rate_size {B : ℝ} (hB : 1 ≤ B) {l D : ℕ} (hd : B^(l+1) < (2:ℝ)^D)
    (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    B^(l*j+1) * dy j ^ (8*K+8+D) ≤ dy j ^ (8*K+8) := by
  have h₁ : B^(l*j+1) ≤ ((2:ℝ)^D)^j := by
    have hn : l*j+1 ≤ (l+1)*j := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left hj (l*j)
    calc
      _ ≤ B^((l+1)*j) := pow_le_pow_right₀ hB hn
      _ = (B^(l+1))^j := pow_mul B _ _
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by linarith only [hB]) _) hd.le _
  have h₂ : ((2:ℝ)^D)^j * dy j ^ D = 1 := by
    unfold dy
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j D, ← mul_pow]
    norm_num
  calc
    _ ≤ ((2:ℝ)^D)^j * dy j ^ (8*K+8+D) :=
      mul_le_mul_of_nonneg_right h₁ (pow_nonneg (dy_pos j).le _)
    _ = _ := by rw [pow_add (dy j) (8*K+8) D, mul_left_comm, h₂, mul_one]

private lemma rate_small {j : ℕ} (hj : 1 ≤ j) (K : ℕ) :
    dy j ^ (8*K+8) ≤ dy j / 2 := by
  have hr : dy j ≤ 1/2 := by
    simpa only [dy, pow_one] using
      (pow_le_pow_of_le_one (a := (1/2:ℝ)) (by norm_num) (by norm_num) hj)
  calc
    _ ≤ dy j ^ 2 := pow_le_pow_of_le_one (dy_pos j).le (dy_le j) (by omega)
    _ ≤ dy j * (1/2) := by rw [sq]; exact mul_le_mul_of_nonneg_left hr (dy_pos j).le
    _ = _ := by ring

private lemma rate_cut {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {m p R : ℝ} {K M j n : ℕ} (hj : 1 ≤ j)
    (hr : R ≤ dy j ^ (8*K+8))
    (hc : (1-p)^n ≤ dy j ^ (8*K+16))
    (hw : 1-(1-p)^n ≤ (P.prod P).real (win 0 (smallR M j) R (price m M j))) :
    1 - loss K j ≤
      (P.prod P).real {f | shield 0 f (spanT K j / 4) (smallR M j) (dy j/2) (price m M j)} := by
  let E := {f | shield 0 f (spanT K j / 4) (smallR M j) (dy j/2) (price m M j)}
  let A := {f | ‖X f (spanT K j / 4)‖ ≤ dy j ^ (8*K+8)}
  have he : win 0 (smallR M j) R (price m M j) ⊆ E ∪ A := by
    rintro f ⟨t, _, hbefore, hgoal⟩
    rcases le_total t (spanT K j / 4) with h | h
    · exact Or.inl (rate_extend h (hr.trans (rate_small hj K)) hgoal)
    · have ht : 0 < spanT K j := pow_pos (dy_pos j) _
      have hx := hbefore (spanT K j/4) ⟨by positivity, h⟩
      rw [zero_add] at hx
      exact Or.inr (hx.le.trans hr)
  have hb := hw.trans ((measureReal_mono he).trans (measureReal_union_le E A))
  have ha : (P.prod P).real A ≤ 2 * dy j ^ (8*K+16) := rate_wait hB K j
  change 1 - 3 * dy j ^ (8*K+16) ≤ (P.prod P).real E
  linarith only [hb, ha, hc]

theorem rate_exists {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {B m p : ℝ} (hb : 32 ≤ B) (hm : 0 < m) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : factory (P.prod P) B m p) (K : ℕ) (hK : 1 ≤ K) :
    ∃ M : ℕ, K ≤ M ∧ rate (P.prod P) m K M := by
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one
    (pow_pos (show (0:ℝ) < 1/2 by norm_num) (8*K+16)) (show 1-p < 1 by linarith only [hp])
  obtain ⟨D, hd⟩ := pow_unbounded_of_one_lt (B^(l+1)) (show (1:ℝ) < 2 by norm_num)
  let M := 8*K+8+D
  refine ⟨M, by unfold M; omega, ?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    refine le_trans ?_ measureReal_nonneg
    norm_num [loss, dy]
  have hfail : (1-p)^(l*j) ≤ dy j ^ (8*K+16) := by
    unfold dy
    rw [pow_mul, ← pow_mul (1/2:ℝ), Nat.mul_comm j, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hp') _) hl.le j
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have hsize : B^(l*j+1) * dy j ^ M ≤ dy j ^ (8*K+8) :=
    rate_size (by linarith only [hb]) hd K hj'
  have hk : 0 < dy j ^ M := pow_pos (dy_pos j) _
  have hw := roll_trials hB hb hm hp hp' hs (l*j) hk 0 (by rw [norm_zero]; positivity)
  rw [show (dy j ^ M)^2 = dy j ^ (2*M) by rw [← pow_mul, Nat.mul_comm]] at hw
  exact rate_cut hB hj' hsize hfail hw

end

section

private lemma er1_image_bound {A B : Type} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [TopologicalSpace B] [SecondCountableTopology B]
    [OpensMeasurableSpace B] [T2Space B] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → B} (hf : Measurable f) (U : Set B) :
    μ.map f U ≤ μ (f ⁻¹' U) := by
  let M := toMeasurable μ (f ⁻¹' U)
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hI := ClockAux.null_analytic (μ.map f) (hM.compl.analyticSet_image hf)
  have hu : U ⊆ (f '' Mᶜ)ᶜ := by
    rintro _ hb ⟨a, ha, rfl⟩
    exact ha (subset_toMeasurable μ (f ⁻¹' U) hb)
  refine (measure_mono hu).trans ?_
  rw [Measure.map_apply₀ hf.aemeasurable hI.compl]
  calc
    _ ≤ μ M := by
      apply measure_mono
      intro x hx
      by_contra h
      exact hx (mem_image_of_mem f h)
    _ = _ := measure_toMeasurable _

private abbrev er1_box (ν ρμ : Measure Ω) (ρ : Measure ℂ) :=
  uni.prod (ν.prod (ρ.prod ρμ))

private def er1_event (N : ℝ) (R : Env → Ω → Prop) : Set (ℝ × Ω × ℂ × Ω) :=
  {p | ‖p.2.2.1‖ ≤ N ∧ R (p.1, p.2.2) p.2.1}

private def er1_offset (w : ℝ) (p : ℝ × Ω × ℂ × Ω) : ℝ × Ω × ℂ × Ω :=
  (p.1, p.2.1, X p.2.1 w + p.2.2.1, p.2.2.2)

private lemma er1_translate (ν μ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (w : ℝ) :
    MeasurePreserving (er1_offset w) (er1_box ν μ volume) (er1_box ν μ volume) := by
  have h : MeasurePreserving (fun p : Ω × ℂ × Ω => (p.1, X p.1 w + p.2.1, p.2.2))
      (ν.prod ((volume : Measure ℂ).prod μ)) (ν.prod ((volume : Measure ℂ).prod μ)) := by
    refine (MeasurePreserving.id ν).skew_product
      (g := fun f : Ω => Prod.map (fun x : ℂ => X f w + x) (id : Ω → Ω)) ?_ ?_
    · exact (((measurable_X_eval w).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
    · exact Eventually.of_forall fun f =>
        ((measurePreserving_add_left (volume : Measure ℂ) (X f w)).prod
          (MeasurePreserving.id μ)).map_eq
  exact (MeasurePreserving.id uni).prod h

private lemma er1_mono (ν μ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    er1_box ν μ (gauss2D v) ≤
     ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) • er1_box ν μ volume := by
  have h0 := ClockFoundation.gauss2D_shift_le_smul_volume hv 0
  simp only [zero_add, Measure.map_id'] at h0
  unfold er1_box
  rw [← Measure.prod_smul_right, ← Measure.prod_smul_right, ← Measure.prod_smul_left]
  exact Measure.prod_mono le_rfl (Measure.prod_mono le_rfl (Measure.prod_mono h0 le_rfl))

private def er1_read (w c : ℝ) (p : Ω × ℝ) : ℝ × Ω × ℂ × Ω :=
  (p.2,stopMap2 w.toNNReal p.1,X p.1 c - X p.1 w,shiftMap2 c.toNNReal p.1)

private lemma er1_read_law {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {w c : ℝ} (hw : 0 ≤ w) (hc : w < c) :
    MeasurePreserving (er1_read w c) ((P.prod P).prod uni)
      (er1_box ((P.prod P).map (stopMap2 w.toNNReal)) (P.prod P)
        (gauss2D (c.toNNReal-w.toNNReal))) := by
  let μ := P.prod P
  let ν := μ.map (stopMap2 w.toNNReal)
  have hc0 := hw.trans hc.le
  have hlt := (Real.toNNReal_lt_toNNReal_iff (hw.trans_lt hc)).mpr hc
  let U (f : Ω) := (stopMap2 w.toNNReal f, X f c - X f w, shiftMap2 c.toNNReal f)
  have hu : MeasurePreserving U μ (ν.prod ((gauss2D (c.toNNReal-w.toNNReal)).prod μ)) := by
    refine ⟨(measurable_stopMap2 _).prodMk
      (((measurable_X_eval c).sub (measurable_X_eval w)).prodMk (measurable_shiftMap2 _)), ?_⟩
    have ht := map_triple_2d_general hB.toIsPreBrownianReal hlt.le
    rw [Real.coe_toNNReal _ hw, Real.coe_toNNReal _ hc0] at ht
    exact ht
  exact ((MeasurePreserving.id uni).prod hu).comp Measure.measurePreserving_swap

private lemma er1_first {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {w c N : ℝ} (hw : 0 ≤ w) (hc : w < c) {R : Env → Ω → Prop}
    (hp : ∀ y f g, EqOn (X f) (X g) (Icc 0 w) → (R y f ↔ R y g)) :
    ((P.prod P).prod uni) (observed c N R) ≤
      ENNReal.ofReal (1/(2 * Real.pi * (c-w))) *
        er1_box ((P.prod P).map (stopMap2 w.toNNReal)) (P.prod P) volume (er1_event N R) := by
  let μ := P.prod P
  let ν := μ.map (stopMap2 w.toNNReal)
  have hu := er1_read_law hB hw hc
  have hv := er1_translate ν μ w
  have hlt := (Real.toNNReal_lt_toNNReal_iff (hw.trans_lt hc)).mpr hc
  have hmon := er1_mono ν μ (tsub_pos_of_lt hlt).ne'
  rw [NNReal.coe_sub hlt.le, Real.coe_toNNReal _ (hw.trans hc.le),
    Real.coe_toNNReal _ hw] at hmon
  let S := er1_event N R
  let V := er1_offset w ⁻¹' S
  have hsub : observed c N R ⊆ er1_read w c ⁻¹' V := by
    intro p h
    change ‖X p.1 c‖ ≤ N ∧ R (readEnv c p.1 p.2) p.1 at h
    have wh : w ≤ (w.toNNReal : ℝ) := (Real.coe_toNNReal _ hw).symm.le
    change ‖X (stopMap2 w.toNNReal p.1) w + (X p.1 c - X p.1 w)‖ ≤ N ∧
      R (p.2, X (stopMap2 w.toNNReal p.1) w + (X p.1 c - X p.1 w),
        shiftMap2 c.toNNReal p.1) (stopMap2 w.toNNReal p.1)
    rw [X_stopMap2_of_le _ _ wh, add_sub_cancel]
    exact ⟨h.1, (hp (readEnv c p.1 p.2) (stopMap2 w.toNNReal p.1) p.1
      (fun _ ht => X_stopMap2_of_le _ _ (ht.2.trans wh))).mpr h.2⟩
  have hV : er1_box ν μ volume V ≤ er1_box ν μ volume S :=
    (Measure.le_map_apply hv.measurable.aemeasurable S).trans_eq (congrArg (· S) hv.map_eq)
  refine (measure_mono hsub).trans ((Measure.le_map_apply hu.measurable.aemeasurable V).trans ?_)
  rw [hu.map_eq]
  exact (hmon V).trans (mul_le_mul_right hV _)

private lemma er1_cut (ν μ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (N : ℝ) (R : Env → Ω → Prop) :
    er1_box ν μ volume (er1_event N R) =
      er1_box ν μ (ClockAux.diskLaw N) (er1_event N R) := by
  let C := closedBall (0:ℂ) N
  let S := (univ : Set ℝ) ×ˢ ((univ : Set Ω) ×ˢ (C ×ˢ (univ : Set Ω)))
  have hs : MeasurableSet S :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod
      (isClosed_closedBall.measurableSet.prod MeasurableSet.univ))
  have hm : er1_box ν μ (ClockAux.diskLaw N) = (er1_box ν μ volume).restrict S := by
    unfold er1_box ClockAux.diskLaw S C
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, ← Measure.prod_restrict]
    simp only [Measure.restrict_univ]
  have hsub : er1_event N R ⊆ S := by
    intro p hp
    exact ⟨mem_univ _,mem_univ _, by simpa [C, mem_closedBall] using hp.1,mem_univ _⟩
  rw [hm, Measure.restrict_apply' hs, inter_eq_self_of_subset_left hsub]

private def er1_sort (w : ℝ) (p : Env × Ω) : ℝ × Ω × ℂ × Ω :=
  (p.1.1, stopMap2 w.toNNReal p.2, p.1.2)

private lemma er1_sort_law (μ ρμ : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρμ] (w : ℝ) (N : ℝ) :
    MeasurePreserving (er1_sort w)
      ((uni.prod ((ClockAux.diskLaw N).prod ρμ)).prod μ)
      (er1_box (μ.map (stopMap2 w.toNNReal)) ρμ (ClockAux.diskLaw N)) := by
  let A := (ClockAux.diskLaw N).prod ρμ
  have hg : MeasurePreserving (stopMap2 w.toNNReal) μ (μ.map (stopMap2 w.toNNReal)) :=
    ⟨measurable_stopMap2 _, rfl⟩
  have ha : MeasurePreserving Prod.swap (A.prod μ) (μ.prod A) := Measure.measurePreserving_swap
  have hb := ((MeasurePreserving.id uni).prod (hg.prod (MeasurePreserving.id A))).comp
    (((MeasurePreserving.id uni).prod ha).comp (measurePreserving_prodAssoc uni A μ))
  exact hb

private lemma er1_prior (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : ℝ} (hw : 0 ≤ w) (N : ℝ) (R : Env → Ω → Prop)
    (hp : ∀ y f g, EqOn (X f) (X g) (Icc 0 w) → (R y f ↔ R y g)) :
    er1_box (μ.map (stopMap2 w.toNNReal)) μ (ClockAux.diskLaw N) (er1_event N R) ≤
     ((uni.prod ((ClockAux.diskLaw N).prod μ)).prod μ) {p | R p.1 p.2} := by
  have : IsProbabilityMeasure uni := ClockAux.uni_prob
  have : IsFiniteMeasure (ClockAux.diskLaw N) := ClockAux.finite_disk N
  have : StandardBorelSpace Ω := inferInstance
  have : StandardBorelSpace (ℂ × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace Env := StandardBorelSpace.prod
  have : StandardBorelSpace (Env × Ω) := StandardBorelSpace.prod
  have hm := er1_sort_law μ μ w N
  rw [← hm.map_eq]
  refine (er1_image_bound hm.measurable (er1_event N R)).trans (measure_mono ?_)
  intro p h
  have wh : w ≤ (w.toNNReal : ℝ) := (Real.coe_toNNReal _ hw).symm.le
  exact (hp p.1 (stopMap2 w.toNNReal p.2) p.2
    (fun _ ht => X_stopMap2_of_le _ _ (ht.2.trans wh))).mp h.2

private lemma er1_sections (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w N q : ℝ} {R : Env → Ω → Prop} (hn : 0 ≤ N) (h : calibrated μ w q R) :
    ((uni.prod ((ClockAux.diskLaw N).prod μ)).prod μ) {p | R p.1 p.2} ≤
      ENNReal.ofReal q * ENNReal.ofReal (N^2 * Real.pi) := by
  have : IsProbabilityMeasure uni := ClockAux.uni_prob
  let M := uni.prod ((ClockAux.diskLaw N).prod μ)
  have ha : ClockAux.diskLaw N ≪ gauss2D 1 :=
    Measure.absolutelyContinuous_restrict.trans (volume_ac_gauss2D one_ne_zero)
  have hb : M ≪ envLaw μ :=
    Measure.AbsolutelyContinuous.rfl.prod (ha.prod Measure.AbsolutelyContinuous.rfl)
  obtain ⟨_, D, hD, he, hq⟩ := h
  have ht : M.prod μ ≪ (envLaw μ).prod μ := hb.prod Measure.AbsolutelyContinuous.rfl
  have hj : (M.prod μ) {p | R p.1 p.2} = (M.prod μ) D := by
    apply measure_congr
    filter_upwards [he.filter_mono ht.ae_le] with p hp
    exact hp
  rw [hj, Measure.prod_apply hD]
  calc
    _ ≤ ∫⁻ _ : Env, ENNReal.ofReal q ∂M := lintegral_mono_ae (hq.filter_mono hb.ae_le)
    _ = ENNReal.ofReal q * ENNReal.ofReal (N^2 * Real.pi) := by
      rw [lintegral_const]
      have hm : M univ = ENNReal.ofReal (N^2 * Real.pi) := by
        unfold M ClockAux.diskLaw
        rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ (α := ℂ) (β := Ω),
          Measure.prod_prod, measure_univ (μ := uni), measure_univ (μ := μ),
          one_mul, mul_one, Measure.restrict_apply_univ, Complex.volume_closedBall,
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hn, ← NNReal.coe_real_pi,
          ENNReal.ofReal_coe_nnreal]
      rw [hm]

theorem calibrated_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {w c N q : ℝ} (hw : 0 ≤ w) (hc : w < c) (hn : 0 ≤ N) (hq : 0 ≤ q)
    (R : Env → Ω → Prop) (h : calibrated (P.prod P) w q R) :
    ((P.prod P).prod uni) (observed c N R) ≤ ENNReal.ofReal (N^2/(2*(c-w))*q) := by
  have hcw := sub_pos.mpr hc
  refine (er1_first hB hw hc h.1).trans ?_
  rw [er1_cut]
  refine le_trans (mul_le_mul_right ((er1_prior _ hw N R h.1).trans (er1_sections _ hn h)) _) ?_
  rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  field_simp

end

section

-- 本组 Support 的有理触发证明在此给出单一误差 q 的定量结论。
-- 在一个已确定的报警时刻拼接，只对新段的成功集使用外量。
private lemma ringsAlarmSlice {P : Measure F} [IsProbabilityMeasure P]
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

private def ringsAlarmAny {a v : ℝ} (A : Grid a v → Set Ω) (J : Finset (Grid a v)) : Set Ω :=
  {f | ∃ i ∈ J, f ∈ A i}

private lemma ringsAlarmMeas {a v : ℝ} {A : Grid a v → Set Ω}
    (hm : ∀ i, MeasurableSet (A i)) (J : Finset (Grid a v)) :
    MeasurableSet (ringsAlarmAny A J) := by
  have e : ringsAlarmAny A J = ⋃ i ∈ J, A i := by
    ext f
    rw [mem_iUnion₂]
    constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, hi, h⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i

private lemma ringsAlarmAdvance {a v : ℝ} (ha : 0 ≤ a) {A : Grid a v → Set Ω}
    (hp : ∀ (i : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (i.1:ℝ)) →
      (f ∈ A i ↔ g ∈ A i))
    {i : Grid a v} {J : Finset (Grid a v)}
    (hmax : ∀ j ∈ J, (j.1:ℝ) ≤ (i.1:ℝ)) :
    ∀ f ∈ A i \ ringsAlarmAny A J, ∀ g, paste (i.1:ℝ).toNNReal f g ∈ A i \ ringsAlarmAny A J := by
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
private lemma ringsAlarmFinite {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a v : ℝ} (ha : 0 ≤ a) (A : Grid a v → Set Ω) (E G : Set Ω)
    (he : MeasurableSet E) (hm : ∀ i, MeasurableSet (A i))
    (hp : ∀ (i : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (i.1:ℝ)) →
      (f ∈ A i ↔ g ∈ A i))
    (hs : ∀ i : Grid a v, ∀ᵐ f ∂P.prod P, f ∈ A i →
      ∀ᵐ g ∂P.prod P, g ∈ G → paste (i.1:ℝ).toNNReal f g ∉ E)
    (J : Finset (Grid a v)) :
    (P.prod P).real (ringsAlarmAny A J ∩ E) ≤
      (P.prod P).real (ringsAlarmAny A J) * (1 - (P.prod P).real G) := by
  classical
  induction J using Finset.induction_on_max_value (fun i : Grid a v => (i.1:ℝ)) with
  | empty => simp [ringsAlarmAny]
  | insert i S _ hmax ih =>
    let D := A i \ ringsAlarmAny A S
    have hnew : (P.prod P).real (D ∩ E) ≤
        (P.prod P).real D * (1 - (P.prod P).real G) := by
      apply ringsAlarmSlice hB (i.1:ℝ).toNNReal he (ringsAlarmAdvance ha hp hmax)
      filter_upwards [hs i] with f hf
      exact fun hd => hf hd.1
    have e : ringsAlarmAny A (insert i S) = ringsAlarmAny A S ∪ D := by
      ext f
      simp only [D, ringsAlarmAny, mem_ofPred_eq, Finset.mem_insert, mem_union, Set.mem_sdiff]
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
    have hd : Disjoint (ringsAlarmAny A S) D := disjoint_left.mpr fun _ hx hy => hy.2 hx
    have hud := measureReal_union_le (μ := P.prod P) (ringsAlarmAny A S ∩ E) (D ∩ E)
    rw [e, union_inter_distrib_right, measureReal_union' hd (ringsAlarmMeas hm S), add_mul]
    exact hud.trans (add_le_add ih hnew)

theorem alarm_estimate {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a v q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (A : Grid a v → Set Ω) (E G : Set Ω) (he : MeasurableSet E)
    (hm : ∀ i, MeasurableSet (A i))
    (hp : ∀ (i : Grid a v) (f g : Ω), EqOn (X f) (X g) (Icc (0:ℝ) (i.1:ℝ)) →
      (f ∈ A i ↔ g ∈ A i))
    (hg : 1-q ≤ (P.prod P).real G)
    (hs : ∀ i : Grid a v, ∀ᵐ f ∂P.prod P, f ∈ A i →
      ∀ᵐ g ∂P.prod P, g ∈ G → paste (i.1:ℝ).toNNReal f g ∉ E) :
    (P.prod P) {f | f ∈ E ∧ ∃ i, f ∈ A i} ≤ ENNReal.ofReal q := by
  classical
  let U (S : Finset (Grid a v)) := ringsAlarmAny A S ∩ E
  have hmono : Monotone U := by
    intro S J hSJ f hf
    obtain ⟨⟨i, hi, hx⟩, hy⟩ := hf
    exact ⟨⟨i, hSJ hi, hx⟩, hy⟩
  have hsub : {f | f ∈ E ∧ ∃ i, f ∈ A i} ⊆ ⋃ S, U S := by
    intro f hf
    obtain ⟨i, hi⟩ := hf.2
    exact mem_iUnion.mpr ⟨{i}, ⟨i, Finset.mem_singleton_self _, hi⟩, hf.1⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun S => ?_
  have hub : (P.prod P).real (U S) ≤ q := by
    refine (ringsAlarmFinite hB ha A E G he hm hp hs S).trans ?_
    have hq' : 1 - (P.prod P).real G ≤ q := by linarith only [hg]
    refine (mul_le_mul_of_nonneg_left hq' measureReal_nonneg).trans ?_
    exact mul_le_of_le_one_left hq measureReal_le_one
  exact (ofReal_measureReal (μ := P.prod P) (s := U S)).symm.trans_le (ENNReal.ofReal_le_ofReal hub)

end

section

open MarkedClosureAux MarkedClosureAux.Panel

private lemma read_interval (f : ℝ → ℂ) (hf : Continuous f)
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

private lemma read_union {A B : Set ℂ} (ha : LocalAccessMain.PropertyS A)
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

private lemma read_mark (a c : ℝ) :
    Measurable (fun p : Env × Ω => marker a c p.1 p.2) :=
  Measurable.ite (measurableSet_le measurable_fst.fst measurable_const)
    (measurable_X_uncurry.comp (measurable_snd.prodMk measurable_fst.fst))
    (measurable_fst.snd.fst.add (measurable_X_uncurry.comp
      (measurable_fst.snd.snd.prodMk (measurable_fst.fst.sub measurable_const))))

private lemma read_past {c t : ℝ} (ht : 0 ≤ t) (htc : t < c) (hc : c ≤ 1) :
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
    exact read_union (read_interval _ (continuous_X _) ht (htc.le.trans hc))
      (read_interval _ (hy p) (sub_nonneg.mpr hc) (by linarith))

private theorem read_stop (t : ℝ≥0) {f g : Ω} (he : EqOn (X f) (X g) (Icc 0 t)) :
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


private lemma read_shade {a c t : ℝ} (ht : a ≤ t) (y : Env) (f : Ω) :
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

private lemma read_mass {H : Env × Ω → Set ℂ} (he : Effros H) (hc : ∀ p, IsCompact (H p))
    (a t m : ℝ) : MeasurableSet {p | massOn p.2 a t (H p) < m} := by
  have hs := he.graph (fun z => (hc z).isClosed)
  have h : MeasurableSet {z : (Env × Ω) × ℝ | z.2 ∈ Icc a t ∧ X z.1.2 z.2 ∈ H z.1} :=
    (measurable_snd measurableSet_Icc).inter
      ((measurable_fst.prodMk (measurable_X_uncurry.comp
        (measurable_fst.snd.prodMk measurable_snd))) hs)
  exact measurableSet_lt (measurable_measure_prodMk_left (ν := volume) h).ennreal_toReal measurable_const

private lemma read_proxy (ν : Measure (Env × Ω)) [IsFiniteMeasure ν]
    {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (htc : t < c) (hc : c ≤ 1) :
    ∃ G : Env × Ω → Set ℂ, (∀ z, IsCompact (G z)) ∧ Effros G ∧
      ∀ᵐ z ∂ν, G z = shade a c t z.1 z.2 := by
  have : StandardBorelSpace Ω := inferInstance
  have : StandardBorelSpace (ℂ × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace Env := StandardBorelSpace.prod
  have : StandardBorelSpace (Env × Ω) := StandardBorelSpace.prod
  obtain ⟨e,k,p⟩ := read_past (ha.trans ht) htc hc
  obtain ⟨G,hG,hg,h⟩ := restricted_version ν e e k k p (read_mark a c)
  refine ⟨G,hG,hg,?_⟩
  filter_upwards [h] with z hz
  have sub : KSet (past c z.1 z.2 t) ⊆ past c z.1 z.2 t := sdiff_subset
  simpa only [inter_eq_self_of_subset_left sub, shade] using hz

theorem read_levels {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (htc : t < c) (hc : c ≤ 1)
    (r R m : ℝ) :
    ∃ H : Env × Ω → Set ℂ,
      (∀ᵐ p ∂(envLaw (P.prod P)).prod (P.prod P), H p = shade a c t p.1 p.2) ∧
      (∀ y f g, EqOn (X f) (X g) (Icc 0 t) → H (y,f) = H (y,g)) ∧
      MeasurableSet {p | massOn p.2 a t (H p) < m} ∧
      MeasurableSet {p | loom (marker a c p.1 p.2) (X p.2 t) r R (H p)} := by
  have _ := hB.toIsPreBrownianReal
  let ν := (envLaw (P.prod P)).prod (P.prod P)
  have : IsFiniteMeasure ν := by unfold ν envLaw; infer_instance
  let g := fun p : Env × Ω => (p.1, stopMap2 t.toNNReal p.2)
  have mg : Measurable g := measurable_fst.prodMk ((measurable_stopMap2 _).comp measurable_snd)
  obtain ⟨G, hk, he, hh⟩ := read_proxy (ν.map g) ha ht htc hc
  let H := fun p => G (g p)
  have e : Effros H := he.pull mg
  refine ⟨H, ?_, ?_, read_mass e (fun _ => hk _) a t m, ?_⟩
  · filter_upwards [ae_of_ae_map mg.aemeasurable hh] with p h
    exact h.trans (read_shade ht _ _)
  · intro y f g' hf
    have e' : EqOn (X f) (X g') (Icc 0 (t.toNNReal : ℝ)) := by
      rwa [Real.coe_toNNReal _ (ha.trans ht)]
    exact congrArg (fun b => G (y,b)) (read_stop _ e')
  · have hX : Measurable (fun p : Env × Ω => X p.2 t) := (measurable_X_eval t).comp measurable_snd
    exact (measurableSet_lt (measurable_const (a := R)) ((read_mark a c).dist hX)).inter
      (e.moving hX r)

end

section

private lemma papers_translate {S T' : Set ℂ} {o : ℂ}
    (h : MapsTo (fun z => o+z) T' S) :
    MapsTo (fun z => o+z) (KSet T') (KSet S) := by
  exact RootAux.map_buried (Homeomorph.addLeft o) h

private lemma papers_join {g : Ω} {δ r R m : ℝ}
    {x o : ℂ} {S D : Set ℂ} (hsub : D ⊆ KSet S) (hd : IsPreconnected D)
    (hx : x ∈ D) (hp : loom x o r R (closure D))
    (hr : shield 0 g δ r R m)
    (hmap : MapsTo (fun z => o+z) (T g δ) S) :
    ∃ C : Set ℂ, m ≤ massOn g 0 δ C ∧
      MapsTo (fun z => o+z) C (connectedComponentIn (KSet S) x) := by
  obtain ⟨A, hA, hpay⟩ := hr
  obtain ⟨hfar, p, hp', hball⟩ := hp
  obtain ⟨u, hu, huD⟩ := mem_closure_iff_nhds.mp hp' _ (isOpen_ball.mem_nhds hball)
  have hnu : ‖u-o‖ ≤ r := by simpa only [← dist_eq_norm] using (mem_ball.mp hu).le
  have hnx : R ≤ ‖x-o‖ := by simpa only [← dist_eq_norm] using hfar.le
  obtain ⟨_, ⟨v, hv, rfl⟩, hz⟩ := hA.2 _
    (hd.image (fun w => w-o) ((continuous_id.sub continuous_const).continuousOn))
    _ (mem_image_of_mem _ huD) hnu _ (mem_image_of_mem _ hx) hnx
  obtain ⟨C, hk, hc, hm, hcl⟩ := hpay _ hz
  have hzC : v-o ∈ closure C := by simpa only [zero_add, image_id'] using hcl
  let W := (fun z => o+z) '' C
  have ho : Continuous (fun z : ℂ => o+z) := continuous_const.add continuous_id
  have hw : v ∈ closure W := by
    have ht : MapsTo (fun z => o+z) C W := mapsTo_image _ _
    simpa only [add_sub_cancel] using ht.closure ho hzC
  have hwk : W ⊆ KSet S := ((papers_translate hmap).mono_left hk).image_subset
  have hconn : IsPreconnected (W ∪ D) :=
    RootAux.join_contact (hc.2.image _ ho.continuousOn) ⟨v, hw, hv⟩ hd
  have hall := hconn.subset_connectedComponentIn (Or.inr hx) (union_subset hwk hsub)
  exact ⟨C, hm, fun _ h => hall (Or.inl (mem_image_of_mem _ h))⟩

theorem spend {g h : Ω} {δ b r R m : ℝ} (hδ : 0 < δ)
    {x o : ℂ} {S D : Set ℂ} (hsub : D ⊆ KSet S) (hd : IsPreconnected D)
    (hx : x ∈ D) (hp : loom x o r R (closure D))
    (hr : shield 0 g δ r R m)
    (hmap : MapsTo (fun z => o+z) (T g δ) S)
    (hoff : ∀ s ∈ Icc (0:ℝ) δ, X h (b+s) = o + X g s)
    {a w : ℝ} (ha : a ≤ b) (hw : b+δ ≤ w) :
    m ≤ massOn h a w (closure (connectedComponentIn (KSet S) x)) := by
  obtain ⟨C, hm, hC⟩ := papers_join hsub hd hx hp hr hmap
  let V := {s | s ∈ Icc (0:ℝ) δ ∧ X g s ∈ C}
  let Z := {t | t ∈ Icc a w ∧ X h t ∈ closure (connectedComponentIn (KSet S) x)}
  have hb : b ∈ Icc a w := ⟨ha, (le_add_of_nonneg_right hδ.le).trans hw⟩
  have hs : (fun s => b+s) '' V ⊆ Z := by
    rintro _ ⟨s, ⟨ht, hxC⟩, rfl⟩
    refine ⟨⟨hb.1.trans (le_add_of_nonneg_right ht.1),
      (add_le_add_right ht.2 b).trans hw⟩, ?_⟩
    rw [hoff s ht]
    exact subset_closure (hC hxC)
  have hfin : volume Z ≠ ∞ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono (fun _ hh => hh.1))
  have he : volume.real ((fun s => b+s) '' V) = volume.real V := by
    rw [measureReal_def, measureReal_def, ClockAux.time_move]
  exact hm.trans (he.ge.trans (measureReal_mono hs hfin))

end

section

private lemma dense_mass_meas (a b : ℝ) {H : Ω × ℝ → Set ℂ}
    (hH : MarkedClosureAux.Panel.Effros H) (hC : ∀ p, IsClosed (H p)) :
    Measurable (fun p : Ω × ℝ => massOn p.1 a b (H p)) := by
  have hX : Measurable (fun z : (Ω × ℝ) × ℝ => X z.1.1 z.2) :=
    measurable_X_uncurry.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : MeasurableSet {z : (Ω × ℝ) × ℝ | z.2 ∈ Icc a b ∧ X z.1.1 z.2 ∈ H z.1} :=
    (measurable_snd measurableSet_Icc).inter
      ((measurable_fst.prodMk hX) (hH.graph hC))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

private lemma dense_null_meas {ν : Measure (Ω × ℝ)} [IsFiniteMeasure ν]
    (u δ r R m : ℝ) : NullMeasurableSet (sporadic u δ r R m) ν := by
  let J (p : Ω × ℝ) := (p.1, X p.1 p.2)
  have hJ : Measurable J := measurable_fst.prodMk measurable_X_uncurry
  obtain ⟨H, hcomp, hH, hv⟩ := MarkedClosureAux.marked_version (ν.map J)
  let K (p : Ω × ℝ) := H (J p)
  have hK : MarkedClosureAux.Panel.Effros K := hH.pull hJ
  have hcl (p : Ω × ℝ) : IsClosed (K p) := (hcomp (J p)).isClosed
  have he : ∀ᵐ p ∂ν, K p = closeAt p.1 p.2 := ae_of_ae_map hJ.aemeasurable hv
  have hX : Measurable (fun p : Ω × ℝ => X p.1 u) :=
    (measurable_X_eval u).comp measurable_fst
  have hd : Measurable (fun p : Ω × ℝ => dist (X p.1 p.2) (X p.1 u)) :=
    measurable_X_uncurry.dist hX
  have hm : MeasurableSet {p : Ω × ℝ | massOn p.1 u (u+δ) (K p) < m ∧
      loom (X p.1 p.2) (X p.1 u) r R (K p)} :=
    (measurableSet_lt (dense_mass_meas u (u+δ) hK hcl) measurable_const).inter
      ((measurableSet_lt measurable_const hd).inter (hK.moving hX r))
  apply hm.nullMeasurableSet.congr
  filter_upwards [he] with p hp
  rw [hp]
  rfl

private lemma dense_reject {u δ r R m : ℝ} (hu : 0 ≤ u) (hd : 0 < δ) (ht : u+δ ≤ 1)
    {g : Ω} (hg : X g 0 = 0) (hs : shield 0 g δ r R m) (f : Ω) (s : ℝ) :
    (paste u.toNNReal f g, s) ∉ sporadic u δ r R m := by
  let h := paste u.toNNReal f g
  have hbefore : X h u = X f u.toNNReal :=
    X_paste_before (show u ≤ (u.toNNReal:ℝ) by rw [Real.coe_toNNReal _ hu]) f g |>.trans
      (congrArg (X f) (Real.coe_toNNReal _ hu).symm)
  have hoff : ∀ t ∈ Icc (0:ℝ) δ, X h (u+t) = X h u + X g t := by
    intro t htime
    rw [hbefore]
    calc
      X h (u+t) = X h ((u.toNNReal:ℝ)+t) := by rw [Real.coe_toNNReal _ hu]
      _ = _ := X_paste_after htime.1 f g hg
  have hmap : MapsTo (fun z => X h u + z) (T g δ) (T h 1) := by
    rintro _ ⟨t,htime,rfl⟩
    exact ⟨u+t,⟨add_nonneg hu htime.1, (add_le_add_right htime.2 u).trans ht⟩,hoff t htime⟩
  rintro ⟨hlt,hl⟩
  have hn : (closure (DComp h 1 (X h s))).Nonempty := hl.2.left
  have hx : X h s ∈ KSet (T h 1) := connectedComponentIn_nonempty_iff.mp hn.of_closure
  have hle := spend hd (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hx) hl hs hmap hoff le_rfl le_rfl
  exact hlt.not_ge hle

theorem dense_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {u δ r R m q : ℝ} (hu : 0 ≤ u) (hd : 0 < δ) (ht : u+δ ≤ 1) (hq : 0 ≤ q)
    (h : 1-q ≤ (P.prod P).real {g | shield 0 g δ r R m}) :
    ((P.prod P).prod uni) (sporadic u δ r R m) ≤ ENNReal.ofReal q := by
  have huni := ClockAux.uni_prob
  let μ := P.prod P
  let ν := (μ.prod μ).prod uni
  let E := sporadic u δ r R m
  let G : Set Ω := {g | shield 0 g δ r R m}
  let J := Prod.map (fun a : Ω × Ω => paste u.toNNReal a.1 a.2) (id : ℝ → ℝ)
  have hp : MeasurePreserving J ν (μ.prod uni) :=
    (paste_preserving hB.toIsPreBrownianReal u.toNNReal).prod (MeasurePreserving.id uni)
  have he : NullMeasurableSet E (μ.prod uni) := dense_null_meas _ _ _ _ _
  have h0 : ∀ᵐ z ∂ν, X z.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB.toIsPreBrownianReal))
  have hmono : ((univ ×ˢ G) ×ˢ (univ : Set ℝ)) ≤ᵐ[ν] (J ⁻¹' Eᶜ) := by
    filter_upwards [h0] with z hz
    exact fun hG => dense_reject hu hd ht hz hG.1.2 z.1.1 z.2
  have hle : μ G ≤ (μ.prod uni) Eᶜ := by
    have hm := measure_mono_ae hmono
    rw [hp.measure_preimage he.compl] at hm
    simpa only [ν, Measure.prod_prod, measure_univ, one_mul, mul_one] using hm
  have hr : μ.real G ≤ (μ.prod uni).real Eᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [probReal_compl_eq_one_sub₀ he] at hr
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).mpr ?_
  change (μ.prod uni).real E ≤ q
  change 1-q ≤ μ.real G at h
  linarith only [hr,h]

end

section

private lemma motion_next {j : ℕ} (i : Cell j) (h : right i < 1) :
    ∃ k : Cell j, left k = right i ∧ right k = right i + dy j ^ 8 := by
  have hn : (i.val : ℝ) + 1 < (ClockAux.count j : ℝ) := by
    have hp : 0 < dy j ^ 8 := pow_pos (dy_pos j) _
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [ClockAux.grid_size]
    exact h
  let k : Cell j := ⟨i.val + 1, by exact_mod_cast hn⟩
  have hl : left k = right i := by
    simp only [left, right, k, Nat.cast_add, Nat.cast_one]
  exact ⟨k, hl, by linarith only [hl, cell_len k]⟩

private lemma motion_one {j : ℕ} {f : Ω} (hj : ∀ i : Cell j, quiet f (left i) (right i) (dy j))
    {s t : ℝ} (hs : s ∈ I_unit) (ht : t ∈ I_unit)
    (hst : s ≤ t) (hgap : t - s ≤ dy j ^ 8) :
    dist (X f s) (X f t) ≤ dy j / 32 := by
  obtain ⟨i, hi⟩ := ClockAux.cover_cell hs j
  by_cases h : t ≤ right i
  · exact (hj i s hi t ⟨hi.1.trans hst, h⟩).trans (by linarith only [dy_pos j])
  have h' := lt_of_not_ge h
  obtain ⟨k, hl, hr⟩ := motion_next i (h'.trans_le ht.2)
  have hk : right i ∈ Icc (left k) (right k) := hl ▸
    (show left k ∈ Icc (left k) (right k) from ⟨le_rfl, (cell_lt k).le⟩)
  have htk : t ∈ Icc (left k) (right k) :=
    ⟨hl.trans_le h'.le, by linarith only [hr, hi.2, hgap]⟩
  have hsi := hj i s hi (right i) ⟨(cell_lt i).le, le_rfl⟩
  have hit := hj k (right i) hk t htk
  exact (dist_triangle (X f s) (X f (right i)) (X f t)).trans
    (by linarith only [hsi, hit])

private lemma motion_ordered {j : ℕ} {f : Ω}
    (hj : ∀ i : Cell j, quiet f (left i) (right i) (dy j))
    {s t : ℝ} (hs : s ∈ I_unit) (ht : t ∈ I_unit) (hst : s ≤ t)
    (hd : dist s t ≤ 2 * dy j ^ 8) :
    dist (X f s) (X f t) ≤ dy j / 16 := by
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hd
  let u := (s+t)/2
  have hsu : s ≤ u := by unfold u; linarith only [hst]
  have hut : u ≤ t := by unfold u; linarith only [hst]
  have hu : u ∈ I_unit := ⟨hs.1.trans hsu, hut.trans ht.2⟩
  have h1 := motion_one hj hs hu hsu (by unfold u; linarith only [hd])
  have h2 := motion_one hj hu ht hut (by unfold u; linarith only [hd])
  exact (dist_triangle (X f s) (X f u) (X f t)).trans (by linarith only [h1, h2])

theorem two_cells {f : Ω} (hf : tame f) :
    ∀ᶠ j : ℕ in atTop, ∀ s ∈ I_unit, ∀ t ∈ I_unit, dist s t ≤ 2 * dy j ^ 8 →
      dist (X f s) (X f t) ≤ dy j / 16 := by
  filter_upwards [hf] with j hj
  intro s hs t ht hd
  rcases le_total s t with h | h
  · exact motion_ordered hj hs ht h hd
  · rw [dist_comm] at hd ⊢
    exact motion_ordered hj ht hs h hd

end

section

private lemma last_past (f : Ω) (s b c : ℝ) (hc : 0 ≤ c) :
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

private lemma last_marker {f : Ω} {s a c : ℝ} (hc : 0 ≤ c) (hi : s ∈ I_unit)
    (hs : s ∉ Icc a c) :
    marker a c (readEnv c f s) f = X f s := by
  dsimp only [marker, readEnv]
  by_cases hh : s ≤ a
  · rw [ite_eq_left hh]
  · have hsc : c ≤ s := le_of_not_ge fun he => hs ⟨(lt_of_not_ge hh).le, he⟩
    have ht : s-c ∈ Icc (0:ℝ) (1-c) := ⟨sub_nonneg.mpr hsc, by linarith only [hi.2]⟩
    rw [ite_eq_right hh, X_shiftMap2 _ _ ht.1,
      Real.coe_toNNReal _ hc, add_sub_cancel, add_sub_cancel]

private lemma last_shade {f : Ω} {C : Set ℂ} {s a b c : ℝ}
    (hC : C = DComp f 1 (X f s)) (hx : X f s ∈ C)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (he : marker a c (readEnv c f s) f = X f s)
    (hd : Disjoint (X f '' Icc b c) (closure C)) :
    shade a c b (readEnv c f s) f = closure C := by
  have hs : C ⊆ KSet (T f 1) := hC.symm ▸ connectedComponentIn_subset _ (X f s)
  have hp : IsPreconnected C := hC.symm ▸ isPreconnected_connectedComponentIn
  unfold shade
  rw [he, last_past _ _ _ _ (hb.trans hbc)]
  have hsub : C ⊆ KSet (T f b ∪ X f '' Icc c 1) :=
    LocalAccessMain.subset_K_of_disjoint_closed (ExcursionsBrownianBase.continuous_X f)
      hb hbc hc hs hd
  have hu : T f b ∪ X f '' Icc c 1 ⊆ T f 1 := union_subset
    (image_mono (Icc_subset_Icc le_rfl (hbc.trans hc)))
    (image_mono (Icc_subset_Icc (hb.trans hbc) le_rfl))
  congr 1
  apply Set.Subset.antisymm
  · calc
      _ ⊆ DComp f 1 (X f s) := connectedComponentIn_mono _ (SpliceAux.K_mono hu)
      _ = C := hC.symm
  · exact hp.subset_connectedComponentIn hx hsub

theorem last_contact {f : Ω} {s t a u v w c r R m : ℝ} {C : Set ℂ}
    (hs : s ∈ I_unit) (hso : s ∉ Icc a c) (hC : C = DComp f 1 (X f s))
    (hxs : X f s ∈ C) (ha : 0 ≤ a) (ht : t ∈ Icc a u) (huv : u < v)
    (hvw : v < w) (hwc : w < c) (hc : c ≤ 1) (hr : 0 < r)
    (hx : X f t ∈ closure C) (hmiss : Disjoint (X f '' Icc u c) (closure C))
    (hfar : ∀ b ∈ Icc a v, R < dist (X f s) (X f b))
    (hlow : massOn f a w (closure C) < m) :
    sparse a v w c r R m (readEnv c f s) f := by
  let K := Icc t c ∩ (X f ⁻¹' closure C)
  have hX := ExcursionsBrownianBase.continuous_X f
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_closure.preimage hX)
  have huc : u < c := huv.trans (hvw.trans hwc)
  obtain ⟨τ, hτ, hmax⟩ := hK.exists_isGreatest ⟨t, ⟨le_rfl, ht.2.trans huc.le⟩, hx⟩
  have hat : a ≤ τ := ht.1.trans hτ.1.1
  have hτu : τ < u := lt_of_not_ge fun hu =>
    Set.disjoint_left.mp hmiss ⟨τ, ⟨hu,hτ.1.2⟩, rfl⟩ hτ.2
  have hmarker := last_marker (f := f) (ha.trans (hat.trans hτ.1.2)) hs hso
  have he (b : ℝ) (hτb : τ < b) (hbc : b ≤ c) :
      shade a c b (readEnv c f s) f = closure C := by
    refine last_shade hC hxs (ha.trans (hat.trans hτb.le)) hbc hc hmarker ?_
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ h
    exact (hτb.trans_le hz.1).not_ge
      (hmax ⟨⟨hτ.1.1.trans (hτb.le.trans hz.1), hz.2⟩,h⟩)
  refine ⟨?_, ?_⟩
  · rw [he w (hτu.trans (huv.trans hvw)) hwc.le]
    exact hlow
  · obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
      (hX.continuousAt.preimage_mem_nhds (ball_mem_nhds (X f τ) hr))
    obtain ⟨b,hb,hbu⟩ := exists_rat_btwn (lt_min hτu (lt_add_of_pos_right τ hδ))
    have hbu' : (b:ℝ) < u := (lt_min_iff.mp hbu).1
    have hgrid : (b:ℝ) ∈ Icc a v := ⟨hat.trans hb.le,(hbu'.trans huv).le⟩
    have hbδ : (b:ℝ) ∈ ball τ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hb)]
      linarith only [(lt_min_iff.mp hbu).2]
    refine ⟨⟨b,hgrid⟩,?_⟩
    change loom (marker a c (readEnv c f s) f) (X f b) r R
      (shade a c b (readEnv c f s) f)
    rw [hmarker,he b hb (hbu'.trans huc).le]
    refine ⟨hfar b hgrid, X f τ, hτ.2, ?_⟩
    rw [mem_ball,dist_comm]
    exact hsub hbδ

end

section

private lemma watch_past_mark {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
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

private lemma watch_agree {a c t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (y : Env) (f g : Ω) (h : EqOn (X f) (X g) (Icc 0 t)) :
    shade a c t y f = shade a c t y g := by
  have he : past c y f t = past c y g t := by
    unfold past T
    rw [h.image_eq]
  rw [shade,shade,he,watch_past_mark ha ht y f g h]

private lemma watch_pre {a v w c r R m : ℝ} (ha : 0 ≤ a) (hav : a < v) (hvw : v < w)
    (y : Env) (f g : Ω) (h : EqOn (X f) (X g) (Icc 0 w)) :
    sparse a v w c r R m y f ↔ sparse a v w c r R m y g := by
  have hd (H : Set ℂ) : massOn f a w H = massOn g a w H := by
    have e : {u | u ∈ Icc a w ∧ X f u ∈ H} = {u | u ∈ Icc a w ∧ X g u ∈ H} := by
      ext u
      simp only [mem_ofPred_eq]
      apply and_congr_right
      intro hu
      rw [h (show u ∈ Icc 0 w from ⟨ha.trans hu.1, hu.2⟩)]
    rw [massOn, massOn, e]
  unfold sparse
  rw [watch_agree (c := c) ha (hav.trans hvw).le y f g h, hd,
    watch_past_mark ha (hav.trans hvw).le y f g h]
  refine and_congr_right fun _ => exists_congr fun b => ?_
  have h' := h.mono (Icc_subset_Icc_right (b.2.2.trans hvw.le))
  rw [watch_agree (c := c) ha b.2.1 y f g h', h' ⟨ha.trans b.2.1, le_rfl⟩]

private lemma watch_spend {a b w c r R m δ : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (hd : 0 < δ) (hw : b+δ ≤ w) (y : Env) {f g : Ω} (hg : X g 0 = 0)
    (hp : loom (marker a c y f) (X f b) r R (shade a c b y f))
    (hf : shield 0 g δ r R m) :
    let h := paste b.toNNReal f g
    m ≤ massOn h a w (shade a c w y h) := by
  let h := paste b.toNNReal f g
  have he := Real.coe_toNNReal b (ha.trans hb)
  have hold (s : ℝ) (hs : s ≤ b) : X h s = X f s :=
    X_paste_before (he.symm ▸ hs) f g
  have hnew (s : ℝ) (hs : s ∈ Icc 0 δ) : X h (b+s) = X f b + X g s := by
    simpa only [he] using X_paste_after (t := b.toNNReal) hs.1 f g hg
  have hmark : marker a c y h = marker a c y f :=
    watch_past_mark ha hb y h f (fun _ hs => hold _ hs.2)
  have hsub : past c y f b ⊆ past c y h w := by
    refine union_subset_union_left _ ?_
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1, hs.2.trans ((le_add_of_nonneg_right hd.le).trans hw)⟩, hold _ hs.2⟩
  have hmap : MapsTo (fun z => X f b+z) (T g δ) (past c y h w) := by
    rintro _ ⟨s,hs,rfl⟩
    exact Or.inl ⟨b+s,⟨add_nonneg (ha.trans hb) hs.1,by linarith only [hs.2,hw]⟩, hnew s hs⟩
  let D := connectedComponentIn (KSet (past c y f b)) (marker a c y f)
  have hne : D.Nonempty := closure_nonempty_iff.mp hp.2.left
  have hk : D ⊆ KSet (past c y h w) :=
    (connectedComponentIn_subset _ _).trans (SpliceAux.K_mono hsub)
  change m ≤ massOn h a w (shade a c w y h)
  rw [shade, hmark]
  exact spend hd hk isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)) hp hf hmap hnew hb hw

theorem monitor {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a v w c δ r R m q : ℝ} (ha : 0 ≤ a) (hv : a < v) (hd : 0 < δ)
    (hw : v+δ ≤ w) (hc : w < c) (hc1 : c ≤ 1) (hq : 0 ≤ q)
    (h : 1-q ≤ (P.prod P).real {g | shield 0 g δ r R m}) :
    calibrated (P.prod P) w q (sparse a v w c r R m) := by
  let μ := P.prod P
  let ν := (envLaw μ).prod μ
  have hvw : v < w := lt_of_lt_of_le (lt_add_of_pos_right _ hd) hw
  obtain ⟨H,hH,_,hE,_⟩ := read_levels hB ha (hv.trans hvw).le hc hc1 r R m
  choose L hL hpre _ hpr using fun b : Grid a v =>
    read_levels hB ha b.2.1 (b.2.2.trans_lt (hvw.trans hc)) hc1 r R m
  let E : Set (Env × Ω) := {p | massOn p.2 a w (H p) < m}
  let A (b : Grid a v) : Set (Env × Ω) :=
    {p | loom (marker a c p.1 p.2) (X p.2 b.1) r R (L b p)}
  let D : Set (Env × Ω) := {p | p ∈ E ∧ ∃ b, p ∈ A b}
  have hm : MeasurableSet D := by
    unfold D
    rw [Set.ofPred_and]
    exact MeasurableSet.inter hE (by
      simp only [Set.ofPred_exists, Set.ofPred_mem_eq]
      exact MeasurableSet.iUnion hpr)
  have hl : ∀ᵐ p ∂ν, ∀ b, L b p = shade a c b.1 p.1 p.2 :=
    ae_all_iff.mpr hL
  refine ⟨watch_pre ha hv hvw, D, hm, ?_, ?_⟩
  · filter_upwards [hH, hl] with p he ht
    simp only [D, E, A, sparse, mem_ofPred_eq, he, ht]
  · filter_upwards [Measure.ae_ae_of_ae_prod hH, Measure.ae_ae_of_ae_prod hl] with y hey hty
    have my : Measurable (Prod.mk y : Ω → Env × Ω) :=
      measurable_const.prodMk measurable_id
    refine alarm_estimate hB ha hq (fun b => Prod.mk y ⁻¹' A b) (Prod.mk y ⁻¹' E)
      {g | shield 0 g δ r R m} (hE.preimage my) (fun b => (hpr b).preimage my) ?_ h ?_
    · intro b f g hfg
      change loom (marker a c y f) (X f b.1) r R (L b (y,f)) ↔
        loom (marker a c y g) (X g b.1) r R (L b (y,g))
      rw [hpre b y f g hfg, watch_past_mark ha b.2.1 y f g hfg,
        hfg ⟨ha.trans b.2.1, le_rfl⟩]
    · intro b
      have eqp := (paste_preserving hB.toIsPreBrownianReal
        (b.1:ℝ).toNNReal).quasiMeasurePreserving.ae hey
      filter_upwards [hty, Measure.ae_ae_of_ae_prod eqp] with f hf hfg
      intro hnf
      filter_upwards [hfg, ae_X_zero hB.toIsPreBrownianReal] with g he' hg'
      intro hgn hne
      let u := paste (b.1:ℝ).toNNReal f g
      change massOn u a w (H (y,u)) < m at hne
      change loom (marker a c y f) (X f b.1) r R (L b (y,f)) at hnf
      have e : H (y,u) = shade a c w y u := he'
      rw [e] at hne
      rw [hf b] at hnf
      exact hne.not_ge (watch_spend ha b.2.1 hd
        ((add_le_add_left b.2.2 δ).trans hw) y hg' hnf hgn)

end

section

private lemma mesh_thick {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {m : ℝ} {A : ℕ} (hr : rate (P.prod P) m 1 A)
    (j : ℕ) (i : Cell j) :
    ((P.prod P).prod uni) (thickCell m A i) ≤ ENNReal.ofReal (3 * dy j ^ 12) := by
  by_cases hu : right i + spanT 1 j ≤ 1
  · have hd := dy_pos j
    have ht : 0 < spanT 1 j := pow_pos hd _
    have hq : 0 ≤ loss 1 j := by unfold loss; positivity
    refine le_trans (measure_mono (fun _ (h : _ ∈ thickCell m A i) => h.2)) ?_
    apply (dense_bound hB ((left_nonneg i).trans (cell_lt i).le)
      (show 0 < spanT 1 j / 4 by positivity) (by linarith) hq (hr j)).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd.le (dy_le j) (by decide : 12 ≤ 8*1+16)) (by norm_num))
  · have h : thickCell m A i = ∅ :=
      eq_empty_of_forall_notMem (fun _ x => hu x.1)
    rw [h, measure_empty]
    exact bot_le

private lemma mesh_budget (N : ℝ) (A j : ℕ) (u : ℝ) :
    N^2 / (2 * (u + spanT A j - (u + spanT A j / 2))) * loss A j ≤
      3 * N^2 * dy j ^ 12 := by
  have hd := dy_pos j
  have ht : 0 < spanT A j := pow_pos hd _
  have e : 2 * (u + spanT A j - (u + spanT A j / 2)) = spanT A j := by ring
  rw [e, show loss A j = 3 * (spanT A j * dy j ^ 16) by rw [loss, pow_add]; rfl]
  calc
    _ = 3 * N^2 * dy j ^ 16 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd.le (dy_le j) (by decide)) (by positivity)

private lemma mesh_thin {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {m : ℝ} {A B : ℕ} (hs : rate (P.prod P) m A B)
    (N j : ℕ) (i : Cell j) :
    ((P.prod P).prod uni) (thinCell m N A B i) ≤
      ENNReal.ofReal (3 * (N:ℝ)^2 * dy j ^ 12) := by
  by_cases hu : right i + spanT A j ≤ 1
  · have hd := dy_pos j
    have ht : 0 < spanT A j := pow_pos hd _
    have hq : 0 ≤ loss A j := by unfold loss; positivity
    have ha := left_nonneg i
    have hv := cell_lt i
    have hcal := monitor hB ha
      (show left i < right i + spanT A j / 4 by linarith)
      (show 0 < spanT A j / 4 by positivity)
      (show right i + spanT A j / 4 + spanT A j / 4 ≤ right i + spanT A j / 2 by linarith)
      (show right i + spanT A j / 2 < right i + spanT A j by linarith)
      hu hq (hs j)
    have h := calibrated_bound (c := right i + spanT A j) hB (by linarith) (by linarith) (Nat.cast_nonneg N) hq _ hcal
    exact (measure_mono (fun _ (hx : _ ∈ thinCell m N A B i) => hx.2)).trans
      (h.trans (ENNReal.ofReal_le_ofReal (mesh_budget N A j _)))
  · have h : thinCell m N A B i = ∅ :=
      eq_empty_of_forall_notMem (fun _ x => hu x.1)
    rw [h, measure_empty]
    exact bot_le

theorem regular_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {m : ℝ} {A B : ℕ} (hA : 1 ≤ A) (hr : rate (P.prod P) m 1 A)
    (hs : rate (P.prod P) m A B) :
    ∀ᵐ p ∂(P.prod P).prod uni, regular m A B p := by
  have _ := hA
  have : IsFiniteMeasure uni := by unfold uni; infer_instance
  exact (ClockAux.grid_ae (fun _ i => thickCell m A i) (by norm_num : (0:ℝ) ≤ 3)
    (mesh_thick hB hr)).and (ae_all_iff.mpr fun N =>
      ClockAux.grid_ae (fun _ i => thinCell m N A B i)
        (by positivity : (0:ℝ) ≤ 3 * (N:ℝ)^2) (mesh_thin hB hs N))

end

section

private lemma ring_mass {f : Ω} {C : Set ℂ} (hl : live f C)
    (hk : ∀ᵐ s ∂uni, X f s ∈ KSet (T f 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1)
    {x : ℂ} {r : ℝ} (h : ∀ u ∈ Icc a b, dist (X f u) x < r) :
    massOn f a b (closure C) ≤ massOn f 0 1 (C ∩ ball x r) := by
  have hrestore : closure C ∩ KSet (T f 1) ⊆ C := by
    obtain ⟨⟨z,hz,rfl⟩,_⟩ := hl
    have hp : IsPreconnected (DComp f 1 z) := isPreconnected_connectedComponentIn
    have hs : DComp f 1 z ⊆ KSet (T f 1) := connectedComponentIn_subset _ _
    exact (hp.subset_closure (subset_inter subset_closure hs) inter_subset_left).subset_connectedComponentIn
      ⟨subset_closure (mem_connectedComponentIn hz),hz⟩ inter_subset_right
  unfold massOn Measure.real
  refine ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono
    (show {t | t ∈ Icc (0:ℝ) 1 ∧ X f t ∈ C ∩ ball x r} ⊆ I_unit from fun _ ht => ht.1))
    measure_Icc_lt_top).ne (measure_mono_ae ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hk] with t ht
  intro hm
  have hi := Icc_subset_Icc ha hb hm.1
  exact ⟨hi,hrestore ⟨hm.2,ht hi⟩,mem_ball.mpr (h _ hm.1)⟩

private def ring_control (f : Ω) (j : ℕ) : Prop :=
  ∀ s ∈ I_unit, ∀ t ∈ I_unit, dist s t ≤ 2*dy j^8 →
    dist (X f s) (X f t) ≤ dy j/16

private lemma ring_cell {A B j : ℕ} {i : Cell j} {f : Ω} {s t m : ℝ} {C : Set ℂ}
    (hm : 0 < m) (hA : 1 ≤ A) (hB : A ≤ B)
    (hl : live f C) (hs : s ∈ I_unit) (hxs : X f s ∈ C)
    (hx : X f t ∈ closure C) (ht : t ∈ Icc (left i) (right i))
    (hk : ∀ᵐ s ∂uni, X f s ∈ KSet (T f 1))
    (hctl : ring_control f j) (hctl' : ring_control f (j*A))
    (hsep : dy j < dist (X f s) (X f t))
    (hend : t + 2 * dy j ^ 8 < 1)
    {N : ℕ} (hn : ∀ u ∈ I_unit, ‖X f u‖ ≤ N)
    (hdense : (f,s) ∉ thickCell m A i) (hsparse : (f,s) ∉ thinCell m N A B i) :
    lowerAt f C m B j (X f t) := by
  let a := left i
  let u := right i
  let h := spanT A j
  let L := dy j^8
  have hj := dy_pos j
  have hlen : u-a = L := cell_len i
  have ha : 0 ≤ a := left_nonneg i
  have ht1 : a ≤ t := ht.1
  have ht2 : t ≤ u := ht.2
  have hu : 0 ≤ u := ha.trans (ht1.trans ht2)
  have hL : 0 < L := pow_pos hj _
  have hh : 0 < h := pow_pos hj _
  have hsmall : h ≤ L := pow_le_pow_of_le_one hj.le (dy_le _) (by omega : 8 ≤ 8*A)
  have hbound : u+L ≤ 1 := by linarith only [hend,hlen,ht1]
  have htu : t ∈ I_unit := ⟨ha.trans ht1, ht2.trans (right_le _)⟩
  have hbox (z : ℝ) (hz : z ∈ Icc a (u+L)) :
      dist (X f z) (X f t) ≤ dy j/16 := by
    refine hctl z (Icc_subset_Icc ha hbound hz) t htu ?_
    rw [Real.dist_eq,abs_le]
    change - (2*L) ≤ z-t ∧ z-t ≤ 2*L
    constructor <;> linarith only [hz.1,hz.2,hlen,ht1,ht2,hL]
  have hfar (z : ℝ) (hz : z ∈ Icc a (u+L)) :
      dy j/2 < dist (X f s) (X f z) := by
    linarith only [hsep, hj, hbox z hz, dist_triangle (X f s) (X f z) (X f t)]
  have hroot : C = DComp f 1 (X f s) := by
    obtain ⟨⟨x,_,rfl⟩,_⟩ := hl
    exact connectedComponentIn_eq hxs
  have hweak (b d : ℝ) (hba : a ≤ b) (hdu : d ≤ u+L) :
      massOn f b d (closure C) ≤ massOn f 0 1 (C ∩ ball (X f t) (dy j)) := by
    refine ring_mass hl hk (ha.trans hba) (hdu.trans hbound) ?_
    intro z hz
    linarith only [hj, hbox z (Icc_subset_Icc hba hdu hz)]
  by_contra hlt
  change ¬ price m B j ≤ massOn f 0 1 (C ∩ ball (X f t) (dy j)) at hlt
  have hlt' := lt_of_not_ge hlt
  by_cases hit : Disjoint (X f '' Icc u (u+h)) (closure C)
  · have hc : u+h ≤ 1 := (add_le_add_right hsmall _).trans hbound
    have hso : s ∉ Icc a (u+h) := by
      intro hmem
      have bound := hfar s (Icc_subset_Icc_right (add_le_add_right hsmall _) hmem)
      rw [dist_self] at bound
      linarith only [bound,hj]
    have hev : 0 < smallR B j := div_pos (pow_pos hj _) (by norm_num)
    have hb' : u+h/2 ≤ u+L := by linarith only [hsmall,hh]
    have he := last_contact (r := smallR B j) (R := dy j/2) (m := price m B j)
      (a := a) (u := u) (v := u+h/4) (w := u+h/2) (c := u+h) hs hso hroot hxs ha ht
      (by linarith only [hh]) (by linarith only [hh]) (by linarith only [hh]) hc hev hx hit
      (fun z hz => hfar z (Icc_subset_Icc_right (by linarith only [hh,hsmall]) hz))
      (lt_of_le_of_lt (hweak _ _ le_rfl hb') hlt')
    exact hsparse ⟨hc,hn (u+h) ⟨add_nonneg hu hh.le,hc⟩,he⟩
  · obtain ⟨_,⟨z,hz,rfl⟩,hzC⟩ := not_disjoint_iff.mp hit
    have hscale : dy (j*A) = dy j ^ A := pow_mul _ _ _
    have hwidth : dy (j*A)^8 = h := by
      rw [hscale,← pow_mul, Nat.mul_comm A]
      rfl
    have hc : u+h ≤ 1 := (add_le_add_right hsmall _).trans hbound
    have hdist := hctl' z (Icc_subset_Icc hu hc hz) u ⟨hu,right_le _⟩ (by
      rw [hwidth,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      linarith only [hh,hz.2])
    rw [hscale] at hdist
    have hnear : X f z ∈ ball (X f u) (smallR A j) := by
      rw [mem_ball,smallR]
      linarith only [hdist, pow_pos hj A]
    have hcl : closeAt f s = closure C := congrArg closure hroot.symm
    have htime : spanT 1 j = L := by simp [spanT,L]
    have hth : price m B j ≤ price m A j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hj.le (dy_le _) (by omega)) hm.le
    apply hdense
    refine ⟨htime.symm ▸ hbound, ?_⟩
    change massOn f u (u+spanT 1 j/4) (closeAt f s) < price m A j ∧
      loom (X f s) (X f u) (smallR A j) (dy j/2) (closeAt f s)
    rw [htime,hcl]
    exact ⟨(lt_of_le_of_lt (hweak _ _ (ht1.trans ht2) (by linarith only [hL])) hlt').trans_le
      hth, hfar u ⟨ht1.trans ht2,le_add_of_nonneg_right hL.le⟩, X f z,hzC,hnear⟩

theorem regular_target {f : Ω} {m : ℝ} {A B : ℕ}
    (hm : 0 < m) (hA : 1 ≤ A) (hB : A ≤ B)
    (ht : tame f) (hd : ClockAux.diffuse f)
    (hk : ∀ᵐ s ∂uni, X f s ∈ KSet (T f 1))
    (hr : ∀ᵐ s ∂uni, regular m A B (f,s)) :
    target m B f := by
  intro C hl x hx _ hx1 _
  have hfull : closure C ⊆ T f 1 := by
    obtain ⟨⟨y, _, rfl⟩,_⟩ := hl
    exact RootAux.closure_trace (connectedComponentIn_subset _ _)
  obtain ⟨t, ht0, htx⟩ := hfull hx
  obtain ⟨s, hs, hreg, hsC, hne⟩ := ClockAux.sample hd
    ((ae_restrict_iff' measurableSet_Icc).mp hr) hl.2 (countable_singleton x)
  have hreg' := hreg hs
  have hx' : X f t ∈ closure C := htx.symm ▸ hx
  have hsep : 0 < dist (X f s) (X f t) := dist_pos.mpr fun e => hne (e.trans htx)
  have hlt : t < 1 := lt_of_le_of_ne ht0.2 fun e => hx1 (e ▸ htx.symm)
  obtain ⟨L,_,hL⟩ := (isCompact_Icc.image
    (ExcursionsBrownianBase.continuous_X f) : IsCompact (T f 1)).isBounded.subset_closedBall_lt 0
    (0:ℂ)
  obtain ⟨N,hN⟩ := exists_nat_gt L
  have hn : ∀ u ∈ I_unit, ‖X f u‖ ≤ N := by
    intro u hu
    have he := mem_closedBall.mp (hL ⟨u,hu,rfl⟩)
    rw [dist_zero_right] at he
    exact he.trans hN.le
  have hto : Tendsto (fun j : ℕ => j*A) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hA) tendsto_id
  have hterm : Tendsto (fun j : ℕ => t+2*dy j^8) atTop (𝓝 t) := by
    simpa using ((dy_tends.pow 8).const_mul (2:ℝ)).const_add t
  have hj : ∀ᶠ j : ℕ in atTop, lowerAt f C m B j (X f t) := by
    filter_upwards [hreg'.1, hreg'.2 N, two_cells ht, hto.eventually (two_cells ht),
      dy_tends.eventually (gt_mem_nhds hsep), hterm.eventually (gt_mem_nhds hlt)]
      with j h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨i, hti⟩ := ClockAux.cover_cell ht0 j
    exact ring_cell hm hA hB hl hs hsC hx' hti hk h₃ h₄ h₅ h₆ hn (h₁ i) (h₂ i)
  rw [htx] at hj
  exact eventually_atTop.mp hj

end

theorem local_main (P : Measure F) (hp : IsProbabilityMeasure P)
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ m : ℝ, 0 < m ∧ ∃ M : ℕ, 0 < M ∧ ∀ᵐ f ∂P.prod P, target m M f := by
  by_cases he : (P.prod P) RootAux.event = 0
  · refine ⟨1, one_pos, 1, Nat.one_pos, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp he, ClockAux.diffuse_ae hB] with f hf hd
    intro C hC
    obtain ⟨⟨x, _, rfl⟩, hm⟩ := hC
    have hdisc : IsTotallyDisconnected (KSet (T f 1)) := not_not.mp hf
    have hsub := hdisc _ (connectedComponentIn_subset _ (x := x))
      isPreconnected_connectedComponentIn
    exact (hm.ne' (hd _ hsub.countable)).elim
  obtain ⟨t,L,m,ht,hl,hm,hs⟩ := stock_pos hB (pos_of_ne_zero he)
  obtain ⟨B,p,hb,hp₀,hp₁,hf⟩ := start_factory hB ht hl hm hs
  obtain ⟨A,hA,hra⟩ := rate_exists hB hb hm hp₀ hp₁ hf 1 le_rfl
  obtain ⟨M,hM,hrm⟩ := rate_exists hB hb hm hp₀ hp₁ hf A hA
  refine ⟨m, hm, M, hA.trans hM, ?_⟩
  have hreg := Measure.ae_ae_of_ae_prod (regular_ae hB hA hra hrm)
  filter_upwards [ClockAux.ae_tame hB.toIsPreBrownianReal, ClockAux.diffuse_ae hB,
    RootAux.buried_times hB.toIsPreBrownianReal, hreg] with f ht' hd hk hr
  exact regular_target hm hA hM ht' hd hk hr

end Conjectures.BrownianBuriedPoints.RingsAux

private abbrev localMassStatement : Prop := (by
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
    let dy (n : ℕ) := (1/2:ℝ)^n
    let lb (f : Ω) (C : Set ℂ) (c : ℝ) (M n : ℕ) (x : ℂ) :=
    c * (dy n)^(2*M) ≤ (mass f 1 (C ∩ Metric.ball x (dy n))).toReal
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 0 < M ∧
    ∀ᶠ f in MeasureTheory.ae μ, ∀ C : Set ℂ, live f C →
    ∀ x ∈ closure C, x ≠ X f 0 → x ≠ X f 1 →
    IsPreconnected (T f 1 \ {x}) → ∃ n : ℕ, ∀ j ≥ n, lb f C c M j x)

theorem Conjectures.BrownianBuriedPoints.LocalMass : localMassStatement := by
  unfold localMassStatement
  exact Conjectures.BrownianBuriedPoints.RingsAux.local_main
