import Mathlib
import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.FiniteContact.Paste
import Conjectures.BrownianBuriedPoints.Avoidance.RotationalTube

section

/-
SPDX-License-Identifier: Apache-2.0

Dyadic approximations from the left. The length of a step in space can be
chosen as close to the square root of a step in time as desired.
-/

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase
noncomputable section

def grid (n j : ℕ) : ℝ := j / (2:ℝ)^n
def ix (n : ℕ) (t : ℝ) : ℕ := ⌊t * (2:ℝ)^n⌋₊
def snap (n : ℕ) (t : ℝ) : ℝ := grid n (ix n t)
def base : ℝ := Real.sqrt (1/2)

lemma base_pos : 0 < base := by unfold base; positivity
lemma base_sq : base ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

lemma grid_nonneg (n j : ℕ) : 0 ≤ grid n j := by unfold grid; positivity

lemma snap_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : snap n t ≤ t :=
  (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr (Nat.floor_le (by positivity))

lemma snap_lt {K : ℕ} {t : ℝ} (ht : t < K) (h0 : 0 ≤ t) (n : ℕ) :
    ix n t < K*2^n := by
  apply (Nat.floor_lt (by positivity : 0 ≤ t * (2:ℝ)^n)).mpr
  push_cast
  exact mul_lt_mul_of_pos_right ht (by positivity)

lemma snap_limit {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => snap n t) atTop (𝓝 t) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => t - ((1:ℝ)/2)^n) atTop (𝓝 t) by
      simpa using (tendsto_const_nhds (x := t)).sub hp)
    tendsto_const_nhds _ (fun n => snap_le n ht)
  intro n
  dsimp only [snap,grid,ix]
  rw [div_pow,one_pow,le_div_iff₀ (by positivity), sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [Nat.lt_floor_add_one (t*(2:ℝ)^n)]

lemma snap_succ (n : ℕ) (t : ℝ) :
    snap (n+1) t = grid (n+1) (2*ix n t) ∨
    snap (n+1) t = grid (n+1) (2*ix n t+1) := by
  have e : ix n t = ix (n+1) t / 2 := by
    unfold ix
    rw [← Nat.floor_div_natCast]
    push_cast
    rw [pow_succ,←mul_assoc,mul_div_cancel_right₀ _ (by norm_num)]
  rcases (show ix (n+1) t = 2 * ix n t ∨ ix (n+1) t = 2 * ix n t + 1 by omega) with h|h
  · exact Or.inl (congrArg (grid (n+1)) h)
  · exact Or.inr (congrArg (grid (n+1)) h)

lemma grid_double (n j : ℕ) : grid (n+1) (2*j) = grid n j := by
  unfold grid
  push_cast
  rw [pow_succ]
  field_simp

lemma geom_fin {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∑' n : ℕ, ENNReal.ofReal r ^ n ≠ ∞ := by
  rw [ENNReal.tsum_geometric]
  have h : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr hr'
  exact (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt h)).ne

def mom (p : ℕ) := ∫⁻ x : ℝ, ENNReal.ofReal (‖x‖ ^ p) ∂(gaussianReal 0 1)

lemma mom_finite (p : ℕ) (hp : p ≠ 0) : mom p ≠ ∞ := by
  have hm : MemLp (id : ℝ → ℝ) (p : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) (p:ℝ≥0))
  exact (hm.integrable_norm_pow hp).lintegral_lt_top.ne

variable {P : Measure F}

lemma grid_moment (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (n j p : ℕ) :
    ∫⁻ f, ENNReal.ofReal (‖f (grid n (j+1)).toNNReal - f (grid n j).toNNReal‖ ^ p) ∂P =
       ENNReal.ofReal ((base^n)^p) * mom p := by
  let v : ℝ≥0 := 1 / 2^n
  let s := (grid n (j+1)).toNNReal
  let t := (grid n j).toNNReal
  have he : nndist s.1 t.1 = v := by
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq]
    change |(s:ℝ) - (t:ℝ)| = (v:ℝ)
    unfold s t v
    rw [Real.coe_toNNReal _ (grid_nonneg _ _),Real.coe_toNNReal _ (grid_nonneg _ _)]
    unfold grid
    push_cast
    rw [← sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  have hl : HasLaw (fun f : F => f s - f t) (gaussianReal 0 v) P := by
    rw [← he]
    exact hb.hasLaw_sub s t
  have hh : gaussianReal 0 v = (gaussianReal 0 1).map (fun x : ℝ => base^n * x) := by
    rw [gaussianReal_map_const_mul]
    rw [mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    change (v:ℝ) = (base^n)^2
    rw [←pow_mul,Nat.mul_comm,pow_mul,base_sq,div_pow,one_pow]
    simp [v]
  rw [hl.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (‖x‖ ^ p)) (by fun_prop),
    hh, lintegral_map (by fun_prop) (by fun_prop)]
  have hp := base_pos
  simp_rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hp.le n),mul_pow,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (base^n)^p)]
  exact lintegral_const_mul _ (by fun_prop)


theorem finite_trials {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (E : (n : ℕ) → ι n → Set Z)
    {K B : ℕ} (card : ∀ n, Fintype.card (ι n) = K * B^n)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {q : ℝ} (hq : 0 ≤ q) (hB : B*q < 1)
    (cost : ∀ n j, μ (E n j) ≤ C * ENNReal.ofReal q ^ n) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, ∀ j, z ∉ E n j := by
  let S (n : ℕ) := ⋃ j, E n j
  have h : (∑' n, μ (S n)) ≤ ∑' n : ℕ, (K:ℝ≥0∞) * C * ENNReal.ofReal (B*q)^n := by
    apply tsum_le_tsum
    intro n
    refine (measure_iUnion_fintype_le μ (E n)).trans ?_
    calc
      _ ≤ ∑ _ : ι n, C * ENNReal.ofReal q ^ n :=
        Finset.sum_le_sum fun j _ => cost n j
      _ = _ := by
        dsimp only
        rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,mul_pow]
        push_cast
        ring
  rw [ENNReal.tsum_mul_left] at h
  have hf := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hC)
    (geom_fin (by positivity) hB)
  filter_upwards [ae_eventually_notMem (s := S) (μ := μ) (ne_top_of_le_ne_top hf h)] with z hz
  filter_upwards [hz] with n hn
  exact fun j hj => hn (mem_iUnion.mpr ⟨j,hj⟩)

def excess (ρ : ℝ) (n j : ℕ) : Set F :=
  {f | (1-ρ) * ρ ^ n < ‖f (grid n (j+1)).toNNReal - f (grid n j).toNNReal‖}

lemma over_cost (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (n j p : ℕ) :
    P (excess ρ n j) ≤ ENNReal.ofReal (((1-ρ)⁻¹)^p) * mom p *
      ENNReal.ofReal ((base/ρ)^p)^n := by
  let a := ((1-ρ)*ρ^n)^p
  have hp := base_pos
  have ha : 0 < a := by unfold a; positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top).mp
  let g (f : F) := ENNReal.ofReal (‖f (grid n (j+1)).toNNReal - f (grid n j).toNNReal‖^p)
  have hm : Measurable g := by unfold g; fun_prop
  calc
    _ ≤ ENNReal.ofReal a * P {f | ENNReal.ofReal a ≤ g f} :=
      mul_le_mul_right (measure_mono (fun f hf => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity : 0 ≤ (1-ρ)*ρ^n) (le_of_lt hf) p))) _
    _ ≤ ∫⁻ f, g f ∂P := mul_meas_ge_le_lintegral hm _
    _ = _ := by
      unfold g
      rw [grid_moment hb, ← ENNReal.ofReal_pow (by positivity)]
      have ee : (base^n)^p = a * ((1-ρ)⁻¹)^p * ((base/ρ)^p)^n := by
        unfold a
        rw [←mul_pow,←pow_mul (base/ρ),Nat.mul_comm p n,pow_mul (base/ρ),←mul_pow]
        congr 1
        rw [div_pow]
        field_simp
      rw [ee, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha.le]
      ring

lemma over_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {ρ : ℝ} (hρ : base < ρ) (hρ' : ρ < 1) (K : ℕ) :
    ∀ᵐ f ∂P, ∀ᶠ n in atTop, ∀ j : ℕ, j < K*2^n → f ∉ excess ρ n j := by
  have h0 := base_pos.trans hρ
  have hb0 := base_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ base / ρ)
    ((div_lt_one h0).mpr hρ)
  obtain ⟨p,hp,hp'⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (eventually_gt_atTop 0)).exists
  have hm : (↑(2:ℕ):ℝ) * (base/ρ)^p < 1 := by push_cast; linarith
  have hh := finite_trials P (ι := fun n => Fin (K*2^n)) (fun n j => excess ρ n j)
    (K := K) (B := 2) (fun _ => Fintype.card_fin _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mom_finite _ hp'.ne'))
    (by positivity) hm (fun n j => over_cost hb h0 hρ' n j p)
  filter_upwards [hh] with f hf
  filter_upwards [hf] with n hn
  exact fun j hj => hn ⟨j,hj⟩

def fine (ρ : ℝ) (f : Ω) : Prop :=
  ∀ K : ℕ, ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t < K →
    dist (X f (snap n t)) (X f t) ≤ 2 * ρ^n

lemma snap_path {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (K : ℕ) {f : F}
    (hf : ∀ᶠ n in atTop, ∀ j : ℕ, j < K*2^n → f ∉ excess ρ n j) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t < K →
      dist (f (snap n t).toNNReal) (f t.toNNReal) ≤ ρ^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t h0 hK
  let y (i : ℕ) := f (snap i t).toNNReal
  have hy : Tendsto y atTop (𝓝 (f t.toNNReal)) :=
    (f.continuous.tendsto _).comp (((show Continuous (fun x : ℝ => x.toNNReal) by fun_prop).tendsto _).comp (snap_limit h0))
  apply le_of_tendsto ((tendsto_const_nhds (x := y n)).dist hy)
  filter_upwards [eventually_ge_atTop n] with m hm
  suffices dist (y n) (y m) ≤ ρ ^ n - ρ ^ m from this.trans (sub_le_self _ (by positivity))
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : grid (m+1) (2 * ix m t) = snap m t := grid_double m _
    have hs : dist (y (m+1)) (y m) ≤ (1-ρ)*ρ^(m+1) := by
      unfold y
      rcases snap_succ m t with e|e
      · rw [e,he,dist_self]; positivity
      · have hj : 2*ix m t < K*2^(m+1) := by
          rw [pow_succ,←mul_assoc]
          have := snap_lt hK h0 m
          omega
        rw [e, ← he,dist_eq_norm]
        exact le_of_not_gt (hN (m+1) (by omega) (2*ix m t) hj)
    rw [dist_comm] at hs
    have step : (1-ρ)*ρ^(m+1) ≤ (1-ρ)*ρ^m := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hρ'.le) (by positivity)
    have tr := dist_triangle (y n) (y m) (y (m+1))
    rw [pow_succ] at step hs ⊢
    linarith

lemma fine_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {ρ : ℝ} (hρ : base < ρ) (hρ' : ρ < 1) :
    ∀ᵐ f ∂P.prod P, fine ρ f := by
  have hh := ae_all_iff.mpr (fun K => (over_ae hb hρ hρ' K).mono
    (fun _ => snap_path (base_pos.trans hρ) hρ' K))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
    Measure.quasiMeasurePreserving_snd.ae hh] with f hf hg
  intro K
  filter_upwards [hf K,hg K] with n hn hm
  intro t h0 hK
  have ha := hn t h0 hK
  have hb' := hm t h0 hK
  rw [Real.dist_eq] at ha hb'
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [X, Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im, Complex.ofReal_re,
    Complex.mul_re,Complex.I_re, mul_zero,Complex.ofReal_im,Complex.mul_im,
    Complex.I_im,mul_one,sub_zero,zero_add,add_zero]
  linarith

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

A separate path for the earlier visit, with two sides at that visit.
The two terminal paths have one arm each. The two offsets can be
integrated against planar area before pulling back over a Gaussian gap.
-/

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase FiniteContactAux AvoidanceRotationalTube
noncomputable section

abbrev Trio := Ω × Ω × Ω
abbrev W := Trio × ℂ × ℂ
abbrev Four := (Ω × Ω) × (Ω × Ω)
abbrev A := (volume : Measure ℂ)
def law (μ : Measure Ω) := (μ.prod (μ.prod μ)).prod (A.prod A)
def quad (μ : Measure Ω) := (μ.prod μ).prod (μ.prod μ)

def l (z : W) (s : ℝ) := X z.1.1 s
def m (z : W) (s : ℝ) := z.2.1 + X z.1.2.1 s
def y (z : W) (s : ℝ) := z.2.2 + X z.1.2.2 s

def meet (h r R : ℝ) (a b : ℝ → ℂ) : Prop :=
  ∃ s ∈ Icc 0 h, ∃ t ∈ Icc 0 h, a s = b t ∧ r ≤ ‖a s‖ ∧ ‖a s‖ ≤ R

def apart (h r R : ℝ) (a b c d : ℝ → ℂ) : Prop :=
  ¬ meet h r R a d ∧ ¬ meet h r R b d ∧ ¬ meet h r R c d

def packet (h r R : ℝ) (o : ℂ × ℂ) : Set Four :=
  {f | apart h r R (X f.1.1) (X f.1.2) (fun s => o.1 + X f.2.1 s) (fun s => o.2 + X f.2.2 s)}

def miss (v t u h r R : ℝ) : Set W :=
  {z | ‖m z t - l z v‖ ≤ r ∧ ‖y z u - l z v‖ ≤ r ∧
    apart h r R (fun s => l z (v-s) - l z v) (fun s => l z (v+s) - l z v)
      (fun s => m z (t-s) - l z v) (fun s => y z (u-s) - l z v)}

lemma meet_closed {Z : Type*} [TopologicalSpace Z] (h r R : ℝ) {a b : Z → ℝ → ℂ}
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) :
    IsClosed {z | meet h r R (a z) (b z)} := by
  let J := Icc 0 h
  let S : Set (Z × J × J) :=
    {p | a p.1 p.2.1 = b p.1 p.2.2 ∧ r ≤ ‖a p.1 p.2.1‖ ∧ ‖a p.1 p.2.1‖ ≤ R}
  have ha' : Continuous (fun p : Z × J × J => a p.1 p.2.1) :=
    ha.comp (show Continuous (fun p : Z × J × J => (p.1,(p.2.1:ℝ))) by fun_prop)
  have hb' : Continuous (fun p : Z × J × J => b p.1 p.2.2) :=
    hb.comp (show Continuous (fun p : Z × J × J => (p.1,(p.2.2:ℝ))) by fun_prop)
  have hc : IsClosed S := (isClosed_eq ha' hb').inter
    ((isClosed_le continuous_const ha'.norm).inter (isClosed_le ha'.norm continuous_const))
  have he : {z | meet h r R (a z) (b z)} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨s,hs,t,ht,he⟩
      exact ⟨(z,⟨s,hs⟩,⟨t,ht⟩),he,rfl⟩
    · rintro ⟨⟨w,s,t⟩,he,rfl⟩
      exact ⟨s,s.2,t,t.2,he⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hc

lemma apart_meas {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (h r R : ℝ) {a b c d : Z → ℝ → ℂ}
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b))
    (hc : Continuous (Function.uncurry c)) (hd : Continuous (Function.uncurry d)) :
    MeasurableSet {z | apart h r R (a z) (b z) (c z) (d z)} :=
  (meet_closed h r R ha hd).measurableSet.compl.inter
    ((meet_closed h r R hb hd).measurableSet.compl.inter
      (meet_closed h r R hc hd).measurableSet.compl)

lemma miss_meas (v t u h r R : ℝ) : MeasurableSet (miss v t u h r R) := by
  have ha : Continuous (fun z : W => ‖m z t - l z v‖) := by unfold m l X; fun_prop
  have hb : Continuous (fun z : W => ‖y z u - l z v‖) := by unfold y l X; fun_prop
  have hc := apart_meas h r R
    (a := fun z s => l z (v-s) - l z v) (b := fun z s => l z (v+s) - l z v)
    (c := fun z s => m z (t-s) - l z v) (d := fun z s => y z (u-s) - l z v)
    (by unfold Function.uncurry l X; fun_prop) (by unfold Function.uncurry l X; fun_prop)
    (by unfold Function.uncurry m l X; fun_prop) (by unfold Function.uncurry y l X; fun_prop)

  exact (measurableSet_le ha.measurable (measurable_const (a := r))).inter
    ((measurableSet_le hb.measurable (measurable_const (a := r))).inter hc)

def back (v : ℝ) (f : Ω) := revFull2 v.toNNReal (rotMap2 Real.pi f)

def form (v t u : ℝ) (f : Four) : Trio :=
  (paste v.toNNReal (back v f.1.1) f.1.2,back t f.2.1,back u f.2.2)

def offset (v t u : ℝ) (g : Trio) :=
  (X g.1 v - X g.2.1 t,X g.1 v - X g.2.2 u)

def sample (v t u : ℝ) (p : Four × ℂ × ℂ) : W :=
  (form v t u p.1, offset v t u (form v t u p.1) + p.2)

variable {P : Measure F} [IsProbabilityMeasure P]

lemma back_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P) (v : ℝ) :
    MeasurePreserving (back v) (P.prod P) (P.prod P) :=
  (measurePreserving_revFull2 hb v.toNNReal).comp (measurePreserving_rotMap2 hb Real.pi)

lemma sample_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P) (v t u : ℝ) :
    MeasurePreserving (sample v t u) ((quad (P.prod P)).prod (A.prod A)) (law (P.prod P)) := by
  let μ := P.prod P
  have hf : MeasurePreserving (form v t u) (quad μ) (μ.prod (μ.prod μ)) :=
    ((paste_preserving hb v.toNNReal).comp ((back_law hb v).prod (MeasurePreserving.id μ))).prod
      ((back_law hb t).prod (back_law hb u))
  have ho : Measurable (offset v t u) := by unfold offset X; fun_prop
  unfold quad at hf
  exact hf.skew_product (g := fun f o => offset v t u (form v t u f) + o)
    (((ho.comp hf.measurable).comp measurable_fst).add measurable_snd) (ae_of_all _ fun f =>
      (measurePreserving_add_left (A.prod A) (offset v t u (form v t u f))).map_eq)

lemma back_eq {v s : ℝ} (f : Ω) (hf : X f 0 = 0) (hs : 0 ≤ s) (hsv : s ≤ v) :
    X (back v f) (v-s) = X (back v f) v + X f s := by
  have hv := hs.trans hsv
  have e := Real.coe_toNNReal _ hv
  unfold back
  rw [X_revFull2_of_le _ _ (sub_nonneg.mpr hsv) (by linarith),
    X_revFull2_of_le _ _ hv (by linarith),e,sub_self,sub_sub_cancel,
    X_rotMap2,X_rotMap2,X_rotMap2,Complex.exp_pi_mul_I,hf]
  ring
def zeroAtStart (f : Four) :=
  X f.1.1 0 = 0 ∧ X f.1.2 0 = 0 ∧ X f.2.1 0 = 0 ∧ X f.2.2 0 = 0

lemma start_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂quad (P.prod P), zeroAtStart f := by
  let μ := P.prod P
  have h : ∀ᵐ f ∂μ.prod μ, X f.1 0 = 0 ∧ X f.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hb)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hb))
  unfold quad
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with f ha hb'
  exact ⟨ha.1,ha.2,hb'⟩

lemma sample_miss {f : Four} {o : ℂ × ℂ} {v t u h r R : ℝ} (hh : 0 ≤ h)
    (hv : h ≤ v) (ht : h ≤ t) (hu : h ≤ u) (hf : zeroAtStart f)
    (hw : sample v t u (f,o) ∈ miss v t u h r R) :
    o ∈ closedBall (0:ℂ) r ×ˢ closedBall (0:ℂ) r ∧ f ∈ packet h r R o := by
  let z := sample v t u (f,o)
  have ev := Real.coe_toNNReal v (hh.trans hv)
  have ep : l z v = X (back v f.1.1) v :=
    X_paste_before (t := v.toNNReal) ev.ge _ _
  have ea (s : ℝ) (hs : s ∈ Icc 0 h) : l z (v-s) - l z v = X f.1.1 s := by
    rw [ep]
    change X (paste v.toNNReal (back v f.1.1) f.1.2) (v-s) - _ = _
    rw [X_paste_before (by linarith [hs.1]), back_eq _ hf.1 hs.1 (hs.2.trans hv)]
    abel
  have eb (s : ℝ) (hs : s ∈ Icc 0 h) : l z (v+s) - l z v = X f.1.2 s := by
    rw [ep]
    have e := X_paste_after (t := v.toNNReal) hs.1 (back v f.1.1) f.1.2 hf.2.1
    rw [ev] at e
    change X (paste v.toNNReal (back v f.1.1) f.1.2) (v+s) - _ = _
    rw [e]
    abel
  have ec (s : ℝ) (hs : s ∈ Icc 0 h) : m z (t-s) - l z v = o.1 + X f.2.1 s := by
    change (l z v - X (back t f.2.1) t + o.1) + X (back t f.2.1) (t-s) - _ = _
    rw [back_eq _ hf.2.2.1 hs.1 (hs.2.trans ht)]
    abel
  have ed (s : ℝ) (hs : s ∈ Icc 0 h) : y z (u-s) - l z v = o.2 + X f.2.2 s := by
    change (l z v - X (back u f.2.2) u + o.2) + X (back u f.2.2) (u-s) - _ = _
    rw [back_eq _ hf.2.2.2 hs.1 (hs.2.trans hu)]
    abel
  have hm : m z t - l z v = o.1 := by simpa only [sub_zero,hf.2.2.1,add_zero] using ec 0 ⟨le_rfl,hh⟩
  have hy : y z u - l z v = o.2 := by simpa only [sub_zero,hf.2.2.2,add_zero] using ed 0 ⟨le_rfl,hh⟩
  change z ∈ miss v t u h r R at hw
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,← hm]
    exact hw.1
  · rw [mem_closedBall,dist_zero_right,← hy]
    exact hw.2.1
  · rintro ⟨s,hs,w,hw',e,h1,h2⟩
    apply hw.2.2.1
    refine ⟨s,hs,w,hw',?_⟩
    dsimp only
    rw [ea s hs,ed w hw']
    exact ⟨e,h1,h2⟩
  · rintro ⟨s,hs,w,hw',e,h1,h2⟩
    apply hw.2.2.2.1
    refine ⟨s,hs,w,hw',?_⟩
    dsimp only
    rw [eb s hs,ed w hw']
    exact ⟨e,h1,h2⟩
  · rintro ⟨s,hs,w,hw',e,h1,h2⟩
    apply hw.2.2.2.2
    refine ⟨s,hs,w,hw',?_⟩
    dsimp only
    rw [ec s hs,ed w hw']
    exact ⟨e,h1,h2⟩

theorem miss_cost (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {v t u h r R : ℝ} (hh : 0 ≤ h) (hv : h ≤ v) (ht : h ≤ t) (hu : h ≤ u)
    {D : ℝ≥0∞} (hp : ∀ o ∈ closedBall (0:ℂ) r ×ˢ closedBall (0:ℂ) r,
      quad (P.prod P) (packet h r R o) ≤ D) :
    law (P.prod P) (miss v t u h r R) ≤ D * (ENNReal.ofReal r ^ 2 * ↑NNReal.pi)^2 := by
  let S := closedBall (0:ℂ) r ×ˢ closedBall (0:ℂ) r
  let F' := sample v t u ⁻¹' miss v t u h r R
  have hs : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hm := sample_law hb v t u
  have ht' := miss_meas v t u h r R
  have hF : MeasurableSet F' := ht'.preimage hm.measurable
  have hvol : (A.prod A) S = (ENNReal.ofReal r ^ 2 * ↑NNReal.pi)^2 := by
    rw [Measure.prod_prod, Complex.volume_closedBall,sq (ENNReal.ofReal r ^ 2 * ↑NNReal.pi)]
  rw [← hm.measure_preimage ht'.nullMeasurableSet]
  change ((quad (P.prod P)).prod (A.prod A)) F' ≤ _
  unfold quad at *
  rw [Measure.prod_apply_symm hF, ← hvol, ← lintegral_indicator_const hs]
  apply lintegral_mono
  intro o
  by_cases ho : o ∈ S
  · rw [indicator_of_mem ho]
    refine le_trans (measure_mono_ae ?_) (hp o ho)
    filter_upwards [start_ae hb] with f hf
    exact fun hmiss => (sample_miss hh hv ht hu hf hmiss).2
  · rw [indicator_of_notMem ho, nonpos_iff_eq_zero]
    apply nonpos_iff_eq_zero.mp
    rw [← measure_empty (μ := ((P.prod P).prod (P.prod P)).prod ((P.prod P).prod (P.prod P)))]
    apply measure_mono_ae
    filter_upwards [start_ae hb] with f hf
    exact fun hmiss => (ho (sample_miss hh hv ht hu hf hmiss).1).elim
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Counting the triples of grid points loses six powers of spatial scale.
The two independent offsets give back four powers.
-/

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase
noncomputable section

def xi : ℝ := (78 + 6 * Real.sqrt 73)/48
def threshold : ℝ := 1 - 2 / xi

lemma xi_pos : 0 < xi := by unfold xi; positivity
lemma threshold_lt : threshold < 1 := sub_lt_self _ (div_pos two_pos xi_pos)

def PacketBound (μ : Measure Ω) : Prop :=
  ∀ h β γ : ℝ, 0 < h → 0 < β → β < 1 → 0 < γ → γ < (1-β)*xi →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ o ∈ closedBall (0:ℂ) (4*s) ×ˢ closedBall (0:ℂ) (4*s),
      quad μ (packet h (4*s) (s^β) o) ≤ C * ENNReal.ofReal (s^γ)

lemma choose_ratio {γ : ℝ} (hγ : 2 < γ) :
    ∃ ρ : ℝ, base < ρ ∧ ρ < 1 ∧ 8 * (ρ^γ * ρ^4) < 1 := by
  have hb := base_pos
  have he := base_sq
  have hb' : base < 1 := by nlinarith
  have hsmall : 8 * (base^γ * base^4) < 1 := by
    have ha := Real.rpow_lt_rpow_of_exponent_gt hb hb' hγ
    rw [Real.rpow_two,he] at ha
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul,he]
    linarith
  have ht : ContinuousAt (fun x : ℝ => 8 * (x^γ * x^4)) base :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hb.ne')).mul
      (continuousAt_id.pow 4))
  have h1 := (ht.continuousWithinAt (s := Ioi base)).eventually (gt_mem_nhds hsmall)
  have hx : ∀ᶠ x in 𝓝[>] base, base < x := self_mem_nhdsWithin
  have hy : ∀ᶠ x in 𝓝[>] base, x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb')
  obtain ⟨ρ,hρ,hρ',hc⟩ := (hx.and (hy.and h1)).exists
  exact ⟨ρ,hρ,hρ',hc⟩

lemma commute_pow {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (a : ℝ) :
    (ρ^n)^a = (ρ^a)^n := by
  rw [← Real.rpow_natCast_mul hρ.le, mul_comm, Real.rpow_mul_natCast hρ.le]

lemma lengthen {β b ρ : ℝ} (hbβ : b < β) (hβ : β < 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∀ᶠ n : ℕ in atTop, (ρ^n)^β + 2*ρ^n ≤ (ρ^(n+1))^b := by
  have h1 := Real.rpow_lt_rpow_of_exponent_gt hρ hρ' hbβ
  have h2 := Real.rpow_pos_of_pos hρ b
  have h3 := Real.rpow_pos_of_pos hρ β
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h3 h2).le
    ((div_lt_one h2).mpr h1)
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : 0 < ρ^b/3))] with n hn
  have hr : ρ^n ≤ (ρ^β)^n := by
    apply pow_le_pow_left₀ hρ.le
    simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_gt hρ hρ' hβ).le
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn
  rw [commute_pow hρ,commute_pow hρ, pow_succ]
  linarith

lemma all_scales {β ρ : ℝ} (hβ : β < 1) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {P : ℝ → ℝ → Prop} (mono : ∀ {a b c d}, a ≤ b → c ≤ d → P b c → P a d)
    (hg : ∀ᶠ n : ℕ in atTop, P (ρ^n) ((ρ^n)^β + 2*ρ^n)) :
    ∀ b : ℝ, 0 < b → b < β → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s < δ → P s (s^b) := by
  intro b hb hbβ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.and (lengthen hbβ hβ hρ hρ'))
  refine ⟨ρ^N, by positivity, ?_⟩
  intro s hs hs'
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hs
    (hs'.le.trans (pow_le_one₀ hρ.le hρ'.le)) hρ hρ'
  have hNn := (pow_lt_pow_iff_right_of_lt_one₀ hρ hρ').mp (hn.trans hs')
  have hc := hN n (Nat.le_of_lt_succ hNn)
  exact mono hn' (hc.2.trans (Real.rpow_le_rpow (by positivity) hn.le hb.le)) hc.1

abbrev Idx (K n : ℕ) := Fin (K*2^n) × Fin (K*2^n) × Fin (K*2^n)

lemma card_idx (K n : ℕ) : Fintype.card (Idx K n) = K^3*8^n := by
  simp only [Idx,Fintype.card_prod,Fintype.card_fin]
  rw [show (8:ℕ) = 2^3 by rfl, ←pow_mul,Nat.mul_comm 3 n,pow_mul]
  ring

def tested (h β ρ : ℝ) (n : ℕ) (v t u : ℝ) : Set W :=
  {z | h ≤ v ∧ h ≤ t ∧ h ≤ u ∧ z ∈ miss v t u h (4*ρ^n) ((ρ^n)^β)}

def recorded (z : W) (h β ρ : ℝ) :=
  ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i j k : ℕ,
    i < K*2^n → j < K*2^n → k < K*2^n →
    z ∉ tested h β ρ n (grid n i) (grid n j) (grid n k)

def fee (C : ℝ≥0∞) := C * ((4:ℝ≥0∞)^2 * ↑NNReal.pi)^2

lemma fee_finite {C : ℝ≥0∞} (hC : C ≠ ∞) : fee C ≠ ∞ :=
  ENNReal.mul_ne_top hC (ENNReal.pow_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))

variable {P : Measure F} [IsProbabilityMeasure P]

lemma tested_cost (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {h β ρ γ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {C : ℝ≥0∞} (hC : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ o ∈ closedBall (0:ℂ) (4*s) ×ˢ closedBall (0:ℂ) (4*s),
      quad (P.prod P) (packet h (4*s) (s^β) o) ≤ C * ENNReal.ofReal (s^γ))
    (n : ℕ) (v t u : ℝ) :
    law (P.prod P) (tested h β ρ n v t u) ≤ fee C * ENNReal.ofReal (ρ^γ * ρ^4)^n := by
  by_cases hw : h ≤ v ∧ h ≤ t ∧ h ≤ u
  · have hm := miss_cost hb hh.le hw.1 hw.2.1 hw.2.2
      (hC (ρ^n) (by positivity) (pow_le_one₀ hρ.le hρ'.le))
    refine (measure_mono (fun z hz => hz.2.2.2) : law (P.prod P) (tested h β ρ n v t u) ≤
      law (P.prod P) (miss v t u h (4*ρ^n) ((ρ^n)^β))).trans (hm.trans ?_)
    unfold fee
    rw [commute_pow hρ n γ,ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hρ.le,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hρ.le, mul_pow,
      mul_pow,mul_pow,mul_pow,mul_pow]
    exact le_of_eq (by ring)
  · have he : tested h β ρ n v t u = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hz => hw ⟨hz.1,hz.2.1,hz.2.2.1⟩
    rw [he,measure_empty]
    exact zero_le

lemma recorded_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : PacketBound (P.prod P)) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β < threshold) :
    ∃ ρ : ℝ, base < ρ ∧ ρ < 1 ∧ ∀ᵐ z ∂law (P.prod P), recorded z h β ρ := by
  have he : 2 < (1-β)*xi := (div_lt_iff₀ xi_pos).mp (by unfold threshold at hβ'; linarith)
  obtain ⟨γ,hγ,hγ'⟩ := exists_between he
  obtain ⟨ρ,hρ,hρ',ha⟩ := choose_ratio hγ
  obtain ⟨C,hC,hcost⟩ := hp h β γ hh hβ (hβ'.trans threshold_lt) (by linarith) hγ'
  have h0 := base_pos.trans hρ
  refine ⟨ρ,hρ,hρ',ae_all_iff.mpr ?_⟩
  intro K
  have ha' : (↑(8:ℕ):ℝ) * (ρ^γ * ρ^4) < 1 := by exact_mod_cast ha
  have ht := finite_trials (law (P.prod P)) (ι := Idx K)
    (fun n i => tested h β ρ n (grid n i.1) (grid n i.2.1) (grid n i.2.2)) (card_idx K)
    (fee_finite hC) (by positivity) ha'
    (fun n _ => tested_cost hb hh h0 hρ' hcost n _ _ _)
  filter_upwards [ht] with z hz
  filter_upwards [hz] with n hn
  exact fun i j k hi hj hk => hn (⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩)

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Passing from the grid to all continuous time triples. The outgoing arm
from the earlier visit is the only one that requires an extra window.
-/

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase
noncomputable section

def ann (S : Set ℂ) (p : ℂ) (r R : ℝ) :=
  ∃ q ∈ S, r ≤ dist q p ∧ dist q p ≤ R

def often (S : Set ℂ) (p : ℂ) (b : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ → ann S p s (s^b)

def both (z : W) (V t u : ℝ) :=
  (l z '' Icc 0 V ∪ m z '' Icc 0 t) ∩ y z '' Icc 0 u

def found (z : W) (h β : ℝ) :=
  ∀ v t u : ℝ, h < v → h < t → h < u → m z t = l z v → y z u = l z v →
    ∀ b : ℝ, 0 < b → b < β → often (both z (v+h) t u) (l z v) b

def simultaneous (z : W) :=
  ∀ V v t u : ℝ, 0 < v → v < V → 0 < t → 0 < u → m z t = l z v → y z u = l z v →
    ∀ b : ℝ, 0 < b → b < threshold → often (both z V t u) (l z v) b

lemma often_mono {S S' : Set ℂ} {p : ℂ} {b : ℝ} (hs : S ⊆ S') (hp : often S p b) :
    often S' p b := by
  obtain ⟨d,hd,h⟩ := hp
  refine ⟨d,hd,?_⟩
  intro s hs0 hsd
  obtain ⟨q,hq,he⟩ := h s hs0 hsd
  exact ⟨q,hs hq,he⟩

lemma near_snap {x p c : ℂ} {r : ℝ} (hx : dist x p ≤ 2*r) (hc : dist c p ≤ 2*r) :
    ‖x - c‖ ≤ 4*r := by
  rw [← dist_eq_norm_sub]
  linarith [dist_triangle_right x c p]

lemma to_hit {h r R : ℝ} {p c : ℂ} {S T : Set ℂ} {a d : ℝ → ℂ}
    (hc : dist c p ≤ 2*r) (ha : MapsTo a (Icc 0 h) S) (hd : MapsTo d (Icc 0 h) T)
    (hm : meet h (4*r) R (fun s => a s - c) (fun s => d s - c)) :
    ann (S ∩ T) p r (R + 2*r) := by
  obtain ⟨s,hs,w,hw,e,h1,h2⟩ := hm
  change a s - c = d w - c at e
  change 4*r ≤ ‖a s - c‖ at h1
  change ‖a s - c‖ ≤ R at h2
  rw [← dist_eq_norm_sub] at h1 h2
  refine ⟨a s,⟨ha hs,(sub_left_inj.mp e).symm ▸ hd hw⟩,?_,?_⟩
  · linarith [dist_triangle_right (a s) c p,(dist_nonneg : 0 ≤ dist c p)]
  · linarith [dist_triangle (a s) c p]

lemma window_hit {z : W} {h β ρ v t u a d e : ℝ} {n : ℕ}
    (hv : h ≤ a) (ht : h ≤ d) (hu : h ≤ e) (hav : a ≤ v) (hdt : d ≤ t) (heu : e ≤ u)
    (hv' : dist (l z a) (l z v) ≤ 2*ρ^n)
    (ht' : dist (m z d) (l z v) ≤ 2*ρ^n) (hu' : dist (y z e) (l z v) ≤ 2*ρ^n)
    (hn : z ∉ tested h β ρ n a d e) :
    ann (both z (v+h) t u) (l z v) (ρ^n) ((ρ^n)^β + 2*ρ^n) := by
  let S := l z '' Icc 0 (v+h) ∪ m z '' Icc 0 t
  let T := y z '' Icc 0 u
  have h1 : MapsTo (fun s => l z (a-s)) (Icc 0 h) S := by
    intro s hs
    exact Or.inl ⟨a-s,⟨by linarith [hs.2],by linarith [hs.1,hs.2]⟩,rfl⟩
  have h2 : MapsTo (fun s => l z (a+s)) (Icc 0 h) S := by
    intro s hs
    exact Or.inl ⟨a+s,⟨by linarith [hs.1,hs.2],by linarith [hs.2]⟩,rfl⟩
  have h3 : MapsTo (fun s => m z (d-s)) (Icc 0 h) S := by
    intro s hs
    exact Or.inr ⟨d-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl⟩
  have h4 : MapsTo (fun s => y z (e-s)) (Icc 0 h) T := by
    intro s hs
    exact ⟨e-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl⟩
  by_contra bad
  exact hn ⟨hv,ht,hu,near_snap ht' hv',near_snap hu' hv',
    fun hm => bad (to_hit hv' h1 h4 hm), fun hm => bad (to_hit hv' h2 h4 hm),
    fun hm => bad (to_hit hv' h3 h4 hm)⟩

lemma found_of_record {z : W} {h β ρ : ℝ} (hh : 0 < h) (hβ : β < threshold)
    (hρ : base < ρ) (hρ' : ρ < 1) (hr : recorded z h β ρ)
    (h1 : fine ρ z.1.1) (h2 : fine ρ z.1.2.1) (h3 : fine ρ z.1.2.2) :
    found z h β := by
  intro v t u hv ht hu he hy
  have hv0 := (hh.trans hv).le
  have ht0 := (hh.trans ht).le
  have hu0 := (hh.trans hu).le
  obtain ⟨K,hK⟩ := exists_nat_gt (max v (max t u))
  have hvK := (max_lt_iff.mp hK).1
  obtain ⟨htK,huK⟩ := max_lt_iff.mp (max_lt_iff.mp hK).2
  refine all_scales (P := ann (both z (v+h) t u) (l z v))
    (hβ.trans threshold_lt) (base_pos.trans hρ) hρ' ?_ ?_
  · rintro a b c d hab hcd ⟨q,hq,hq1,hq2⟩
    exact ⟨q,hq,hab.trans hq1,hq2.trans hcd⟩
  filter_upwards [hr K,h1 K,h2 K,h3 K, (snap_limit hv0).eventually (lt_mem_nhds hv),
    (snap_limit ht0).eventually (lt_mem_nhds ht), (snap_limit hu0).eventually (lt_mem_nhds hu)]
    with n hn hn1 hn2 hn3 hvn htn hun
  have hrec := hn _ _ _ (snap_lt hvK hv0 n) (snap_lt htK ht0 n) (snap_lt huK hu0 n)
  refine window_hit (le_of_lt hvn) (le_of_lt htn) (le_of_lt hun) (snap_le n hv0)
    (snap_le n ht0) (snap_le n hu0) (hn1 v hv0 hvK) ?_ ?_ hrec
  · rw [← he]
    unfold m
    rw [dist_add_left]
    exact hn2 _ ht0 htK
  · rw [← hy]
    unfold y
    rw [dist_add_left]
    exact hn3 _ hu0 huK

variable {P : Measure F} [IsProbabilityMeasure P]

lemma found_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : PacketBound (P.prod P)) {h β : ℝ} (hh : 0 < h) (hb0 : 0 < β) (hβ : β < threshold) :
    ∀ᵐ z ∂law (P.prod P), found z h β := by
  obtain ⟨ρ,hρ,hρ',hr⟩ := recorded_ae hb hp hh hb0 hβ
  have hi := fine_ae hb hρ hρ'
  let μ := P.prod P
  have hf : ∀ᵐ z ∂μ.prod (μ.prod μ), fine ρ z.1 ∧ fine ρ z.2.1 ∧ fine ρ z.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hi).and (Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_fst.ae hi).and (Measure.quasiMeasurePreserving_snd.ae hi)))
  unfold law at *
  filter_upwards [hr, Measure.quasiMeasurePreserving_fst.ae hf] with z hz hz'
  exact found_of_record hh hβ hρ hρ' hz hz'.1 hz'.2.1 hz'.2.2

theorem simultaneous_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : PacketBound (P.prod P)) : ∀ᵐ z ∂law (P.prod P), simultaneous z := by
  have ha : ∀ᵐ z ∂law (P.prod P), ∀ h β : ℚ, 0 < (h:ℝ) → 0 < (β:ℝ) →
      (β:ℝ) < threshold → found z h β := by
    simp only [ae_all_iff]
    intro h β hh h0 hβ
    exact found_ae hb hp hh h0 hβ
  filter_upwards [ha] with z hz
  intro V v t u hv hvV ht hu he hy b hb0 hb'
  obtain ⟨h,hh,hh'⟩ := exists_rat_btwn (show 0 < min (min v (V-v)) (min t u) by
    exact lt_min (lt_min hv (sub_pos.mpr hvV)) (lt_min ht hu))
  obtain ⟨β,hbβ,hβ⟩ := exists_rat_btwn hb'
  obtain ⟨hvh,hVh⟩ := lt_min_iff.mp (lt_min_iff.mp hh').1
  obtain ⟨hth,huh⟩ := lt_min_iff.mp (lt_min_iff.mp hh').2
  have hlt : v + h ≤ V := by linarith
  have hw := hz h β hh (hb0.trans hbβ) hβ v t u hvh hth huh he hy b hb0 hbβ
  exact often_mono (inter_subset_inter (union_subset_union
    (image_mono (Icc_subset_Icc_right hlt)) Subset.rfl) Subset.rfl) hw

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Separating the visits by an open interval. A fresh continuation extends
the initial window to an untruncated Brownian path. This allows us to
pull back conull sets without any measurable selection of time triples.
-/

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase FiniteContactAux
noncomputable section

abbrev Slice := Ω × ℂ × Ω
abbrev Env := Slice × Ω × ℂ
abbrev Rel := Ω × Ω × ℂ

def splitAtGap (b c : ℝ≥0) (p : Ω × Ω) : Slice :=
  (paste b (stopMap2 b p.2) p.1, X p.2 c - X p.2 b, shiftMap2 c p.2)

def readEnv (b : ℝ≥0) (p : Env) : W :=
  ((p.1.1, p.1.2.2, p.2.1), X p.1.1 b + p.1.2.1, p.2.2)

def enlarge (b c : ℝ≥0) (p : Ω × Rel) : Env :=
  (splitAtGap b c (p.1,p.2.1),p.2.2)

def envLaw (μ : Measure Ω) (ν : Measure ℂ) := (μ.prod (ν.prod μ)).prod (μ.prod A)

variable {P : Measure F} [IsProbabilityMeasure P]

lemma split_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {b c : ℝ≥0} (hbc : b < c) :
    let μ := P.prod P
    MeasurePreserving (splitAtGap b c) (μ.prod μ) (μ.prod ((gauss2D (c-b)).prod μ)) := by
  intro μ
  let τ := μ.map (stopMap2 b)
  let ν := (gauss2D (c-b)).prod μ
  let cut (f : Ω) := (stopMap2 b f, X f c - X f b, shiftMap2 c f)
  have hc : MeasurePreserving cut μ (τ.prod ν) :=
    ⟨(measurable_stopMap2 b).prodMk (((measurable_X_eval _).sub
      (measurable_X_eval _)).prodMk (measurable_shiftMap2 c)),map_triple_2d_general hb hbc.le⟩
  have hp : MeasurePreserving (fun p : Ω × Ω => paste b p.2 p.1) (μ.prod τ) μ := by
    have hs := (MeasurePreserving.id μ).prod
      (show MeasurePreserving (stopMap2 b) μ τ from ⟨measurable_stopMap2 _,rfl⟩)
    refine ⟨(paste_meas (t := fun _ => b) measurable_const).comp measurable_swap, ?_⟩
    have he : (fun p : Ω × Ω => paste b p.2 p.1) ∘ Prod.map id (stopMap2 b) =
        (fun p : Ω × Ω => paste b p.1 p.2) ∘ Prod.swap := by
      funext p
      apply Prod.ext <;> ext t <;> simp [paste,graft,stopMap2,stopMap]
    have hm : Measurable (fun p : Ω × Ω => paste b p.2 p.1) :=
      (paste_meas (t := fun _ => b) measurable_const).comp measurable_swap
    rw [← hs.map_eq, Measure.map_map hm hs.measurable, he]
    exact ((paste_preserving hb b).comp Measure.measurePreserving_swap).map_eq
  exact (hp.prod (MeasurePreserving.id ν)).comp
    ((measurePreserving_prodAssoc μ τ ν).symm.comp ((MeasurePreserving.id μ).prod hc))

lemma read_law (μ : Measure Ω) [IsProbabilityMeasure μ] (b : ℝ≥0) :
    MeasurePreserving (readEnv b) (envLaw μ A) (law μ) := by
  have hs : MeasurePreserving (fun p : Slice => ((p.1,p.2.2),p.2.1))
      (μ.prod (A.prod μ)) ((μ.prod μ).prod A) :=
    (measurePreserving_prodAssoc μ μ A).symm.comp
      ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)
  have hp : MeasurePreserving (fun p : Env => ((p.1.1,p.1.2.2,p.2.1),p.1.2.1,p.2.2))
      (envLaw μ A) (law μ) :=
    ((measurePreserving_prodAssoc μ μ μ).prod (MeasurePreserving.id (A.prod A))).comp
      ((measurePreserving_prod4 (μ.prod μ) A μ A).comp
        (hs.prod (MeasurePreserving.id _)))
  have ht : MeasurePreserving (fun w : W => (w.1, (X w.1.1 b, (0:ℂ)) + w.2))
      (law μ) (law μ) :=
    (MeasurePreserving.id (μ.prod (μ.prod μ))).skew_product
      (g := fun z o => (X z.1 b,(0:ℂ)) + o)
      (by unfold Function.uncurry X; fun_prop)
      (ae_of_all _ fun z => (measurePreserving_add_left (A.prod A) _).map_eq)
  have he : readEnv b = (fun w : W => (w.1,(X w.1.1 b,(0:ℂ)) + w.2)) ∘
      (fun p : Env => ((p.1.1,p.1.2.2,p.2.1),p.1.2.1,p.2.2)) := by
    funext p
    simp [readEnv,Prod.mk_add_mk]
  rw [he]
  exact ht.comp hp

lemma full_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {b c : ℝ≥0} (hbc : b < c) (hp : PacketBound (P.prod P)) :
    let μ := P.prod P
    ∀ᵐ z ∂μ.prod (μ.prod A), ∃ g : Ω, simultaneous (readEnv b (enlarge b c (g,z))) := by
  intro μ
  let ν := gauss2D (c-b)
  have hrel : envLaw μ ν ≪ envLaw μ A :=
    (Measure.AbsolutelyContinuous.rfl.prod
      ((gauss2D_ac_volume (tsub_pos_of_lt hbc).ne').prod Measure.AbsolutelyContinuous.rfl)).prod
        Measure.AbsolutelyContinuous.rfl
  have he : MeasurePreserving (enlarge b c) (μ.prod (μ.prod (μ.prod A))) (envLaw μ ν) :=
    ((split_law hb hbc).prod (MeasurePreserving.id (μ.prod A))).comp
      (measurePreserving_prodAssoc μ μ (μ.prod A)).symm
  have hw := (read_law μ b).quasiMeasurePreserving.ae (simultaneous_ae hb hp)
  have hh := he.quasiMeasurePreserving.ae (hw.filter_mono hrel.ae_le)
  have hs := (Measure.measurePreserving_swap (μ := μ.prod (μ.prod A))
    (ν := μ)).quasiMeasurePreserving.ae hh
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with z hz
  exact hz.exists

lemma early_eq {g : Ω} {z : Rel} {b c : ℝ≥0} {v : ℝ} (hv : v ≤ b) :
    l (readEnv b (enlarge b c (g,z))) v = X z.1 v := by
  change X (paste b (stopMap2 b z.1) g) v = _
  rw [X_paste_before hv, X_stopMap2_of_le _ _ hv]

lemma late_eq {g : Ω} {z : Rel} {b c : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) :
    m (readEnv b (enlarge b c (g,z))) t = X z.1 (c+t) := by
  change X (paste b (stopMap2 b z.1) g) b + (X z.1 c - X z.1 b) + X (shiftMap2 c z.1) t = _
  rw [X_paste_before le_rfl, X_stopMap2_of_le _ _ le_rfl, X_shiftMap2 _ _ ht]
  abel

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Removing the cutoffs and applying the two independent initial laws.
-/

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase
noncomputable section

abbrev Path := ℂ × Ω
abbrev Duo := Path × Path
def Y (x : Path) (t : ℝ) := x.1 + X x.2 t
def rel (p : Duo) : Rel := (p.1.2,p.2.2,p.2.1 - p.1.1)
def tracePair (p : Duo) (t u : ℝ) := (Y p.1 '' Icc 0 t) ∩ (Y p.2 '' Icc 0 u)
def traceRel (z : Rel) (t u : ℝ) :=
  (X z.1 '' Icc 0 t) ∩ ((fun w => z.2.2 + X z.2.1 w) '' Icc 0 u)

def relGood (z : Rel) : Prop :=
  ∀ t u : ℝ, 0 < t → 0 < u → z.2.2 + X z.2.1 u = X z.1 t →
    X z.1 t ∈ X z.1 '' Ico 0 t → ∀ β : ℝ, 0 < β → β < threshold →
      often (traceRel z t u) (X z.1 t) β

def side (p : Duo) : Prop :=
  ∀ t u : ℝ, 0 < t → 0 < u → Y p.2 u = Y p.1 t →
    Y p.1 t ∈ Y p.1 '' Ico 0 t → ∀ β : ℝ, 0 < β → β < threshold →
      often (tracePair p t u) (Y p.1 t) β

def answer (p : Duo) : Prop :=
  ∀ t u : ℝ, 0 < t → 0 < u → Y p.2 u = Y p.1 t →
    (Y p.1 t ∈ Y p.1 '' Ico 0 t ∨ Y p.1 t ∈ Y p.2 '' Ico 0 u) →
    ∀ β : ℝ, 0 < β → β < threshold → often (tracePair p t u) (Y p.1 t) β

variable {P : Measure F} [IsProbabilityMeasure P]

lemma starting_point (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, ∀ t : ℝ, 0 < t → X f t ≠ X f 0 := by
  have hg : ∀ᵐ f ∂P.prod P, ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) ≤ b →
      X f 0 ∉ X f '' Icc a b := by
    simp only [ae_all_iff]
    exact fun _ _ ha hb' => ae_point_notMem_future hb le_rfl ha hb'
  filter_upwards [hg] with f hf
  intro t ht he
  obtain ⟨a,ha,hat⟩ := exists_rat_btwn ht
  obtain ⟨b,hb'⟩ := exists_rat_gt t
  exact hf a b ha (hat.trans hb').le ⟨t,⟨hat.le,hb'.le⟩,he⟩

lemma both_sub {z : Rel} {b c : ℝ≥0} {t u : ℝ} (hb : (b:ℝ) ≤ t) (g : Ω) :
    both (readEnv b (enlarge b c (g,z))) b (t-c) u ⊆ traceRel z t u := by
  intro q hq
  refine ⟨?_,hq.2⟩
  rcases hq.1 with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
  · exact ⟨s,⟨hs.1,hs.2.trans hb⟩,(early_eq hs.2).symm⟩
  · exact ⟨c+s,⟨add_nonneg c.2 hs.1,by linarith [hs.2]⟩,(late_eq hs.1).symm⟩

lemma relative_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : PacketBound (P.prod P)) :
    let μ := P.prod P
    ∀ᵐ z ∂μ.prod (μ.prod A), relGood z := by
  intro μ
  have hf : ∀ᵐ z ∂μ.prod (μ.prod A), ∀ b c : ℚ, (b:ℝ).toNNReal < (c:ℝ).toNNReal →
      ∃ g : Ω, simultaneous
        (readEnv (b:ℝ).toNNReal (enlarge (b:ℝ).toNNReal (c:ℝ).toNNReal (g,z))) := by
    simp only [ae_all_iff]
    exact fun _ _ h => full_law hb h hp
  filter_upwards [hf,Measure.quasiMeasurePreserving_fst.ae (starting_point hb)] with z hz hz'
  rintro t u ht hu he ⟨v,hv,hev⟩ β hβ hβ'
  have hv' : 0 < v := lt_of_le_of_ne hv.1 (by
    intro heq
    subst v
    exact hz' t ht hev.symm)
  obtain ⟨b,hvb,hbt⟩ := exists_rat_btwn hv.2
  obtain ⟨c,hbc,hct⟩ := exists_rat_btwn hbt
  let B := (b:ℝ).toNNReal
  let C := (c:ℝ).toNNReal
  have hB : (B:ℝ) = b := Real.coe_toNNReal _ (hv'.trans hvb).le
  have hC : (C:ℝ) = c := Real.coe_toNNReal _ ((hv'.trans hvb).trans hbc).le
  have hBC : B < C := NNReal.coe_lt_coe.mp (by rw [hB,hC]; exact hbc)
  obtain ⟨g,hg⟩ := hz b c hBC
  have hvb' : v < (B:ℝ) := hvb.trans_eq hB.symm
  have hct' : 0 < t-C := sub_pos.mpr (hC.trans_lt hct)
  have el : l (readEnv B (enlarge B C (g,z))) v = X z.1 t := (early_eq hvb'.le).trans hev
  refine often_mono (both_sub (b := B) (c := C) (by rw [hB];exact hbt.le) g) ?_
  rw [← el]
  apply hg B v (t-C) u hv' hvb' hct' hu _ _ β hβ hβ'
  · rw [late_eq hct'.le,add_sub_cancel,el]
  · exact he.trans el.symm

lemma side_of_rel {p : Duo} (h : relGood (rel p)) : side p := by
  rintro t u ht hu he ⟨v,hv,hev⟩ β hβ hβ'
  have he' : (rel p).2.2 + X (rel p).2.1 u = X (rel p).1 t := by
    unfold rel
    unfold Y at he
    dsimp only
    linear_combination he
  have hev' : X (rel p).1 v = X (rel p).1 t := add_left_cancel hev
  obtain ⟨δ,hδ,hq⟩ := h t u ht hu he' ⟨v,hv,hev'⟩ β hβ hβ'
  refine ⟨δ,hδ,?_⟩
  intro s hs hs'
  obtain ⟨q,⟨⟨a,ha,heqa⟩,⟨b,hb,heqb⟩⟩,h1,h2⟩ := hq s hs hs'
  refine ⟨p.1.1 + q,⟨⟨a,ha,congrArg (p.1.1 + ·) heqa⟩,⟨b,hb,?_⟩⟩,?_⟩
  · change (p.2.1 - p.1.1) + X p.2.2 b = q at heqb
    unfold Y
    rw [← heqb]
    abel
  · unfold Y
    rw [dist_add_left]
    exact ⟨h1,h2⟩

lemma rel_law (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Measure ℂ) [IsProbabilityMeasure Q] :
    MeasurePreserving rel ((Q.prod μ).prod (A.prod μ)) (μ.prod (μ.prod A)) := by
  have hv : MeasurePreserving (fun z : ℂ × ℂ => (z.1,z.2-z.1)) (Q.prod A) (Q.prod A) := by
    refine (MeasurePreserving.id Q).skew_product (g := fun x y => y-x)
      (by unfold Function.uncurry; fun_prop) ?_
    filter_upwards with x
    simp_rw [sub_eq_add_neg]
    exact (measurePreserving_add_right A (-x)).map_eq
  have hd : MeasurePreserving (fun z : ℂ × ℂ => z.2 - z.1) (Q.prod A) A :=
    measurePreserving_snd.comp hv
  have he := (hd.prod (MeasurePreserving.id (μ.prod μ))).comp
    (measurePreserving_prod4 Q μ A μ)
  exact (measurePreserving_prodAssoc μ μ A).comp (Measure.measurePreserving_swap.comp he)

lemma side_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : PacketBound (P.prod P)) {Q Q' : Measure ℂ} [IsProbabilityMeasure Q]
    (hQ : Q' ≪ A) :
    ∀ᵐ p ∂(Q.prod (P.prod P)).prod (Q'.prod (P.prod P)), side p := by
  have hh := (rel_law (P.prod P) Q).quasiMeasurePreserving.ae (relative_ae hb hp)
  have hc := Measure.AbsolutelyContinuous.prod
    (Measure.AbsolutelyContinuous.rfl (μ := Q.prod (P.prod P)))
    (hQ.prod (Measure.AbsolutelyContinuous.rfl (μ := P.prod P)))
  filter_upwards [hh.filter_mono hc.ae_le] with z hz
  exact side_of_rel hz

lemma symmetry {p : Duo} (h : side p) (h' : side p.swap) : answer p := by
  intro t u ht hu he hx β hβ hβ'
  rcases hx with hx | hx
  · exact h t u ht hu he hx β hβ hβ'
  · rw [← he] at hx ⊢
    have hh := h' u t hu ht he.symm hx β hβ hβ'
    exact often_mono (S := tracePair p.swap u t) (fun _ hq => ⟨hq.2,hq.1⟩) hh

theorem reunion_of_packet (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : PacketBound (P.prod P)) {Q Q' : Measure ℂ} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] (hQ : Q ≪ A) (hQ' : Q' ≪ A) :
    ∀ᵐ p ∂(Q.prod (P.prod P)).prod (Q'.prod (P.prod P)), answer p := by
  filter_upwards [side_ae (Q := Q) hb hp hQ',
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (side_ae (Q := Q') hb hp hQ)]
    with p ha hc
  exact symmetry ha hc

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

The angular weight for a symmetric two-point increment. The argument
keeps the square of the increment as a free parameter.
-/
open Set Filter Real
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def power : ℝ := (1 + Real.sqrt 73) / 6
def coeff : ℝ := power * (power - 1) / 2

lemma power_bounds : 1.59 < power ∧ power < 1.6 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 73)
  have h' := Real.sqrt_nonneg 73
  unfold power
  constructor <;> nlinarith

lemma power_eq : 3*power^2 - power = 6 := by
  unfold power
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 73)]

lemma coeff_eq : 3*coeff = 3 - power := by
  unfold coeff
  linarith [power_eq]

lemma coeff_bounds : 0.46 < coeff ∧ coeff < 0.48 := by
  constructor <;> linarith [coeff_eq,power_bounds.1,power_bounds.2]

lemma xi_power : xi = 3/2 + 3*power/4 := by unfold xi power; ring

lemma increasing_test {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have ha := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (by
      rw [interior_Icc]
      exact fun x hx => (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,h'⟩ := hd x hx
      rwa [h.deriv])
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma low_log {t : ℝ} (ht : 1 ≤ t) : 2 * (t-1) / (t+1) ≤ Real.log t := by
  let f (x : ℝ) := Real.log x - 2*(x-1)/(x+1)
  have hc : ContinuousOn f (Icc 1 t) := by
    intro x hx
    have : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := positivity)
  have h := increasing_test ht hc (by
    intro x hx
    have h0 : 0 < x := by linarith [hx.1]
    have h1 : 0 < x+1 := by positivity
    have hg : HasDerivAt f _ x := ((hasDerivAt_id' x).log h0.ne').sub
      (((hasDerivAt_id' x).sub_const 1 |>.const_mul 2).div
        ((hasDerivAt_id' x).add_const 1) h1.ne')
    refine ⟨_,hg,?_⟩
    field_simp
    nlinarith [sq_nonneg (x-1)])
  simp [f] at h
  linarith

lemma high_log {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v^2)*(Real.log (1+v) - Real.log (1-v)) ≤ 2*v := by
  let f (x : ℝ) := 2*x - (1-x^2)*(Real.log (1+x) - Real.log (1-x))
  have hc : ContinuousOn f (Icc 0 v) := by
    intro x hx
    have h1 : 0 < 1+x := by linarith [hx.1]
    have h2 : 0 < 1-x := by linarith [hx.2]
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := positivity)
  have h := increasing_test hv hc (by
    intro x hx
    have h0 := hx.1
    have h1 : 0 < 1+x := by positivity
    have h2 : 0 < 1-x := by linarith [hx.2]
    have hg : HasDerivAt f _ x := ((hasDerivAt_id' x).const_mul 2).sub
      ((((hasDerivAt_id' x).pow 2).const_sub 1).mul
        ((((hasDerivAt_id' x).const_add 1).log h1.ne').sub
        (((hasDerivAt_id' x).const_sub 1).log h2.ne')))
    refine ⟨_,hg,?_⟩
    have hp := Real.log_le_log h2 (show 1-x ≤ 1+x by linarith)
    have he : (1-x^2)*(1/(1+x) - (-1)/(1-x)) = 2 := by field_simp; ring
    norm_num at he ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp h0.le])
  simp [f] at h
  linarith

lemma split_power {v q : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hq : 0 ≤ q) :
    (1-v^2)*((1+v)^q - (1-v)^q) ≤ q*v*((1+v)^q + (1-v)^q) := by
  have h1 : 0 < 1+v := by positivity
  have h2 : 0 < 1-v := by linarith
  have h3 : 0 < (1-v)^q := by positivity
  have h4 : (1-v)^q ≤ (1+v)^q := Real.rpow_le_rpow h2.le (by linarith) hq
  have hr := low_log ((one_le_div h3).mpr h4)
  rw [Real.log_div (by positivity) h3.ne',Real.log_rpow h1,Real.log_rpow h2] at hr
  have he : 2 * ((1+v)^q / (1-v)^q - 1) / ((1+v)^q / (1-v)^q + 1) =
      2 * ((1+v)^q - (1-v)^q) / ((1+v)^q + (1-v)^q) := by
    field_simp
  rw [he, ← mul_sub] at hr
  have hs : 0 ≤ 1-v^2 := by nlinarith
  have ha := (mul_le_mul_of_nonneg_left hr hs).trans
    (show _ ≤ q*(2*v) by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (high_log hv hv') hq)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at ha
  linarith only [ha]

lemma small_increment {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (1-coeff*v^2)*((1+v)^power + (1-v)^power) ≤ 2 := by
  let f (x : ℝ) := -((1-coeff*x^2)*((1+x)^power + (1-x)^power))
  have hp := power_bounds.1
  have hp0 : 0 < power := by linarith
  have hc : ContinuousOn f (Icc 0 v) := by
    unfold f
    fun_prop (disch := first | positivity | right; positivity)
  have h := increasing_test hv hc (by
    intro x hx
    have h0 := hx.1
    have hx1 := hx.2.trans_le hv'
    have h1 : 0 < 1+x := by positivity
    have h2 : 0 < 1-x := by linarith
    have hg : HasDerivAt f _ x :=
      (((((hasDerivAt_id' x).pow 2).const_mul coeff).const_sub 1).mul
        ((((hasDerivAt_id' x).const_add 1).rpow_const (Or.inl h1.ne')).add
         (((hasDerivAt_id' x).const_sub 1).rpow_const (Or.inl h2.ne')))).neg
    refine ⟨_,hg,?_⟩
    have he := split_power h0.le hx1 (by linarith : 0 ≤ power-1)
    have hm := Real.rpow_le_rpow h2.le (show 1-x ≤ 1+x by linarith)
      (show 0 ≤ power-1 by linarith)
    have hb : 1- (coeff + (power-1))*x^2 ≤ 1-x^2 := by
      nlinarith [coeff_bounds.1, mul_le_mul_of_nonneg_right
        (show 1 ≤ coeff + (power-1) by linarith [coeff_bounds.1]) (sq_nonneg x)]
    have hl := (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hm)).trans he
    have ha (y : ℝ) (hy : 0 < y) : y^power = y^(power-1)*y := by
      rw [← Real.rpow_add_one hy.ne',sub_add_cancel]
    simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,one_mul,mul_one,neg_mul]
    rw [ha _ h1,ha _ h2]
    unfold coeff at *
    linarith only [mul_le_mul_of_nonneg_left hl hp0.le])
  simp only [f,add_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Real.one_rpow,one_mul] at h
  linarith


lemma power_tangent {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    x^p ≤ 1+p*(x-1) := by
  simpa only [add_sub_cancel] using
    rpow_one_add_le_one_add_mul_self (show -1 ≤ x-1 by linarith) hp hp'

lemma inc_tangent (x : ℝ) : |x|^power ≤ 1+(power/2)*(x^2-1) := by
  have he : |x|^power = (x^2)^(power/2) := by
    rw [← sq_abs x,← Real.rpow_two,← Real.rpow_mul (abs_nonneg x)]
    congr 1
    ring
  rw [he]
  exact power_tangent (by linarith [power_bounds.1]) (by linarith [power_bounds.2]) (sq_nonneg _)

lemma symmetric_step {v : ℝ} (hv : 0 ≤ v) (hvm : v^2 ≤ 3/2) :
    (1-coeff*v^2)*(|1+v|^power + |1-v|^power) ≤ 2 := by
  rcases le_total v 1 with h|h
  · rw [abs_of_nonneg (by positivity : 0 ≤ 1+v), abs_of_nonneg (sub_nonneg.mpr h)]
    exact small_increment hv h
  have he : 1 ≤ v^2 := by nlinarith
  have hf : 0 ≤ 1-coeff*v^2 := by
    nlinarith [mul_le_mul_of_nonneg_right coeff_bounds.2.le (sq_nonneg v)]
  have hg : |1+v|^power + |1-v|^power ≤ 2+power*v^2 := by
    linarith only [inc_tangent (1+v),inc_tangent (1-v)]
  apply (mul_le_mul_of_nonneg_left hg hf).trans
  have hd : power - 2*coeff ≤ power*coeff*v^2 := by
    have h0 : 0 < power*coeff := mul_pos (by linarith [power_bounds.1]) (by linarith [coeff_bounds.1])
    nlinarith [power_bounds.2, coeff_bounds.1, mul_le_mul_of_nonneg_left he h0.le, power_eq, coeff_eq]
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

lemma attenuation {v : ℝ} (hv : 0 ≤ v) (hvm : v^2 ≤ 3/2) :
    (1-2*v^2/3)^((3-power)/2)*(|1+v|^power + |1-v|^power) ≤ 2 := by
  have ht := power_tangent (show 0 ≤ (3-power)/2 by linarith [power_bounds.2])
    (by linarith [power_bounds.1]) (show 0 ≤ 1-2*v^2/3 by linarith)
  have he : 1 + (3-power)/2*(1-2*v^2/3-1) = 1-coeff*v^2 := by
    rw [← coeff_eq]
    ring
  exact (mul_le_mul_of_nonneg_right (ht.trans_eq he) (by positivity)).trans (symmetric_step hv hvm)

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

For the normalized vertical slit the two possible driving points give the
same radial expansion. A strictly positive weight suffices at any rate
strictly below the characteristic exponent.
-/
open Set Filter Real
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def weight (ε x : ℝ) := ε + x^(power/2)
def contract (u : ℝ) := (1-u)^((3+power)/2) / (1+u/2)^(power/2)
def stretch (u x : ℝ) := x + (1-x)*u
def jac (u x : ℝ) := (1-u)*x / stretch u x
def speed (u x : ℝ) := Real.sqrt (3/2 * ((1-x)*u / stretch u x))
def step (u x v : ℝ) := ((1-u)/(1+u/2)*stretch u x) * (1+v)^2

lemma weight_range {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (ε : ℝ) :
    ε + x ≤ weight ε x ∧ weight ε x ≤ ε + 1 := by
  constructor
  · apply add_le_add_right
    rcases h0.eq_or_lt with rfl|h
    · exact Real.rpow_nonneg le_rfl _
    simpa using Real.rpow_le_rpow_of_exponent_ge h h1 (show power/2 ≤ 1 by linarith [power_bounds.2])
  · exact add_le_add_right (Real.rpow_le_one h0 h1 (by linarith [power_bounds.1])) _

lemma contract_deriv : HasDerivAt contract (-xi) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const
      (p := (3+power)/2) (Or.inl (by norm_num))).div
    ((((hasDerivAt_id' (0:ℝ)).div_const 2).const_add 1).rpow_const
      (p := power/2) (Or.inl (by norm_num))) (by norm_num)
  unfold contract
  convert h using 1
  norm_num
  rw [xi_power]
  ring

lemma contract_strict {a : ℝ} (ha : a < xi) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, contract u + (xi-a)/2*u ≤ (1-u)^a := by
  have h1 : HasDerivAt (fun x : ℝ => (1-x)^a) (-a) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const (p := a) (Or.inl (by norm_num)))
  have ht := (h1.sub contract_deriv).tendsto_slope_zero_right
  have hz : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  filter_upwards [hz,ht.eventually (lt_mem_nhds (show (xi-a)/2 < -a - -xi by linarith))]
    with u hu h
  have hc : contract 0 = 1 := by simp [contract]
  simp only [Pi.sub_apply,zero_add,sub_zero,hc,Real.one_rpow,sub_self,smul_eq_mul] at h
  linarith [(lt_inv_mul_iff₀ hu).mp h]

lemma stretch_range {u x : ℝ} (hu : 0 < u) (hu' : u < 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < stretch u x ∧ stretch u x ≤ 1 := by
  unfold stretch
  constructor <;> nlinarith

lemma jac_id {u x : ℝ} (hu : 0 < u) (hu' : u < 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 - jac u x = u / stretch u x := by
  have hp := (stretch_range hu hu' hx hx').1
  unfold jac
  field_simp
  unfold stretch
  ring

lemma speed_id {u x : ℝ} (hu : 0 < u) (hu' : u < 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 - 2*(speed u x)^2/3 = x / stretch u x := by
  have hp := (stretch_range hu hu' hx hx').1
  have hx0 := sub_nonneg.mpr hx'
  unfold speed
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  unfold stretch
  ring

lemma step_pow {u x : ℝ} (hu : 0 < u) (hu' : u < 1) (hx : 0 ≤ x) (hx' : x ≤ 1) (v : ℝ) :
    (step u x v)^(power/2) = ((1-u)^(power/2) / (1+u/2)^(power/2)) *
      (stretch u x)^(power/2) * |1+v|^power := by
  have hp := (stretch_range hu hu' hx hx').1
  have h1 := sub_pos.mpr hu'
  have he : ((1+v)^2)^(power/2) = |1+v|^power := by
    rw [← sq_abs (1+v),← Real.rpow_two,← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  unfold step
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),he,Real.mul_rpow (by positivity) hp.le,
    Real.div_rpow h1.le (by positivity)]

lemma decay {u x : ℝ} (hu : 0 < u) (hu' : u < 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (jac u x)^((3:ℝ)/2) *
      ((step u x (speed u x))^(power/2) + (step u x (-speed u x))^(power/2)) ≤
    2 * contract u * x^(power/2) := by
  have hp := (stretch_range hu hu' hx hx').1
  have h1 := sub_pos.mpr hu'
  let v := speed u x
  let a := x / stretch u x
  have ha : 0 ≤ a := by unfold a; positivity
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv' : 1-2*v^2/3 = a := speed_id hu hu' hx hx'
  have ht := attenuation hv (by linarith)
  rw [hv'] at ht
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ contract u * x^(power/2) by
    unfold contract; positivity)
  have hj : jac u x = (1-u)*a := by unfold jac a; ring
  have hc : (1-u)^((3+power)/2) = (1-u)^((3:ℝ)/2)*(1-u)^(power/2) := by
    rw [← Real.rpow_add h1]
    congr 1; ring
  have he : x^(power/2) = a^(power/2) * (stretch u x)^(power/2) := by
    rw [← Real.mul_rpow ha hp.le]
    unfold a
    rw [div_mul_cancel₀ _ hp.ne']
  have hj' : a^((3:ℝ)/2) = a^(power/2)*a^((3-power)/2) := by
    rw [← Real.rpow_add_of_nonneg ha (by linarith [power_bounds.1]) (by linarith [power_bounds.2])]
    congr 1; ring
  rw [step_pow hu hu' hx hx',step_pow hu hu' hx hx',hj,Real.mul_rpow h1.le ha,
    hj', show 1 + -speed u x = 1-v by rfl]
  rw [he] at hm ⊢
  unfold contract at hm ⊢
  rw [hc] at hm ⊢
  unfold v at *
  convert hm using 1 <;> ring

lemma xi_bounds : 1 < xi ∧ xi < 3 := by
  rw [xi_power]
  constructor <;> linarith [power_bounds.1,power_bounds.2]

theorem angular_estimate {a : ℝ} (ha : 1 ≤ a) (ha' : a < xi) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (0:ℝ) 1,
    (jac u x)^((3:ℝ)/2) * (weight ε (step u x (speed u x)) +
      weight ε (step u x (-speed u x))) ≤ 2 * (1-u)^a * weight ε x := by
  let ε := (xi-a)/64
  have hε : 0 < ε := by unfold ε; linarith
  refine ⟨ε,hε,?_⟩
  have hz : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have ht : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1/8 := mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num))
  filter_upwards [hz,ht,contract_strict ha'] with u hu hu' hd
  rintro x ⟨hx,hx'⟩
  have hu1 : u < 1 := by linarith
  have hh := decay hu hu1 hx hx'
  have hp := (stretch_range hu hu1 hx hx').1
  have hj := jac_id hu hu1 hx hx'
  have hj0 : 0 ≤ jac u x := div_nonneg (mul_nonneg (by linarith) hx) hp.le
  have hj1 : jac u x ≤ 1 := by linarith [div_pos hu hp]
  have hj' : (jac u x)^((3:ℝ)/2) ≤ jac u x := by
    rcases hj0.eq_or_lt with he|he
    · rw [← he,Real.zero_rpow (by norm_num)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge he hj1 (by norm_num : (1:ℝ) ≤ 3/2)
  have hh' : 1-3*u ≤ (1-u)^a := by
    have he := one_add_mul_self_le_rpow_one_add (show -1 ≤ -u by linarith) ha
    rw [← sub_eq_add_neg] at he
    nlinarith [xi_bounds.2]
  suffices ε * (jac u x)^((3:ℝ)/2) + contract u * x^(power/2) ≤
      (1-u)^a * (ε + x^(power/2)) by
    unfold weight
    linarith only [this,hh]
  have hm := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hx (power/2))
  rcases le_total x (1/8) with hs|hs
  · have hq : stretch u x ≤ 1/4 := by unfold stretch; nlinarith
    have he : 4*u ≤ u / stretch u x := (le_div_iff₀ hp).mpr (by nlinarith)
    have hg : (jac u x)^((3:ℝ)/2) ≤ (1-u)^a := by linarith
    have hi := mul_le_mul_of_nonneg_left hg hε.le
    have hd' : contract u ≤ (1-u)^a := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hd' (Real.rpow_nonneg hx (power/2))]
  · have hf : 1/8 ≤ x^(power/2) := hs.trans (by simpa [weight] using (weight_range hx hx' 0).1)
    have hg := mul_le_mul_of_nonneg_left
      (show (jac u x)^((3:ℝ)/2) ≤ (1-u)^a + 3*u by linarith) hε.le
    have he := mul_le_mul_of_nonneg_left hf (show 0 ≤ (xi-a)/2*u by
      have := sub_pos.mpr ha'; positivity)
    unfold ε at *
    linarith only [hm,hg,he,mul_pos (sub_pos.mpr ha') hu]

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

The two endpoints of the outer arc are represented by signed cotangents.
Track the cube of the boundary observable. All remainder terms below are
polynomials, so their bounds are uniform on compact sets of endpoints.
-/

open Set Filter Metric
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def variance : ℝ := Real.sqrt (3/2)
lemma variance_sq : variance ^ 2 = 3/2 := Real.sq_sqrt (by norm_num)
lemma variance_pos : 0 < variance := by unfold variance; positivity

def drag (x : ℝ) := -(x*(1+x^2))/2
def slide (x a s : ℝ) := x + a*s^2
def ratio (c d k : ℝ) := (c-d)*k/3
def pole (c d k s : ℝ) := (1+c*k*s)*(1-d*k*s)
def charge (x : ℝ) := 1+x^2
def response (c d k s δ : ℝ) := 1 + s*(ratio c d k-δ*s)
def qrem (x a s : ℝ) := a*(2*x+a*s^2)
def cremainder (L s δ : ℝ) := -3*δ+3*(L-δ*s)^2+s*(L-δ*s)^3
def jrem (c d a b r k s : ℝ) :=
  (qrem c a s * charge (slide d b s) + charge c*qrem d b s) *
    (1+r*s^2)^2*(1+(k*s)^2) +
  charge c*charge d*(qrem 1 r s * (1+(k*s)^2)+k^2)
def gain (c d a b k s : ℝ) :=
  (a+b)*pole (slide c a s) (slide d b s) k s +
    (c+d)*(s*(a-b)*k - slide c a s * slide d b s * k^2)
def surplus (c d a b r k s δ : ℝ) :=
  gain c d a b k s * (charge c * charge d) -
  (c+d)*(jrem c d a b r k s * (response c d k s δ)^3 +
    charge c*charge d*cremainder (ratio c d k) s δ)

lemma charge_pos (x : ℝ) : 0 < charge x := by unfold charge; positivity

lemma slide_charge (x a s : ℝ) :
    charge (slide x a s) = charge x + s^2*qrem x a s := by
  unfold charge slide qrem
  ring

lemma den_expand (c d a b r k s : ℝ) :
    charge (slide c a s) * charge (slide d b s) * (1+r*s^2)^2*(1+(k*s)^2) =
    charge c*charge d + s^2*jrem c d a b r k s := by
  have h1 : charge (slide c a s) * charge (slide d b s) =
      charge c*charge d + s^2*(qrem c a s * charge (slide d b s) +
        charge c*qrem d b s) := by
    rw [slide_charge,slide_charge]
    ring
  have h2 : (1+r*s^2)^2 = 1 + s^2*qrem 1 r s := by unfold qrem; ring
  rw [h1]
  unfold jrem
  rw [h2]
  ring

lemma gain_expand (c d a b k s : ℝ) :
    (slide c a s + slide d b s)*pole (slide c a s) (slide d b s) k s =
      (c+d)*(1+3*ratio c d k*s) + s^2 * gain c d a b k s := by
  unfold gain slide pole ratio
  ring

lemma response_cube (c d k s δ : ℝ) :
    response c d k s δ ^ 3 = 1 + 3*ratio c d k*s + s^2 * cremainder (ratio c d k) s δ := by
  unfold response cremainder
  ring

lemma compare_cube {c d a b r k s δ : ℝ} (hp : 0 ≤ surplus c d a b r k s δ) :
    (c+d)*(response c d k s δ)^3 *
      (charge (slide c a s) * charge (slide d b s)*(1+r*s^2)^2*(1+(k*s)^2)) ≤
      (slide c a s+slide d b s)*pole (slide c a s) (slide d b s) k s *
        (charge c * charge d) := by
  rw [den_expand,gain_expand]
  have hm := mul_nonneg (sq_nonneg s) hp
  unfold surplus at hm
  rw [response_cube] at hm ⊢
  linarith only [hm]

lemma surplus_zero (c d δ : ℝ) :
    surplus c d (drag c) (drag d) (-1) variance 0 δ =
      3*δ*(c+d)*(charge c * charge d) := by
  simp only [surplus,gain,jrem,slide,cremainder,response,pole,ratio,qrem,drag,charge,
    mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow, add_zero,sub_zero,
    variance_sq]
  have he : ((c-d)*variance/3)^2 = ((c-d)/3)^2*(3/2) := by
    rw [div_pow,mul_pow,variance_sq]
    ring
  rw [he]
  ring

abbrev Change := ℝ × ℝ × ℝ × ℝ × ℝ
def steady : Change := (0,0,0,variance,0)

def margin (δ : ℝ) (x : Change) (w : ℝ × ℝ) :=
  surplus w.1 w.2 (drag w.1+x.1) (drag w.2+x.2.1) (-1+x.2.2.1)
    x.2.2.2.1 x.2.2.2.2 δ

lemma margin_cont (δ : ℝ) : Continuous (Function.uncurry (margin δ)) := by
  unfold Function.uncurry margin surplus gain jrem slide cremainder response pole ratio
    qrem drag charge
  fun_prop

theorem channel_margin {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    (hK : ∀ w ∈ K, 0 < w.1 + w.2) :
    ∀ᶠ p in 𝓝 steady, ∀ w ∈ K, 0 < margin δ p w := by
  apply hk.eventually_forall_of_forall_eventually
  intro w hw
  have h0 : 0 < margin δ steady w := by
    simp only [margin,steady,add_zero,surplus_zero]
    exact mul_pos (mul_pos (by positivity) (hK _ hw)) (mul_pos (charge_pos _) (charge_pos _))
  exact ((margin_cont δ).tendsto (steady,w)).eventually (lt_mem_nhds h0)

lemma channel_uniform {δ η M : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ c d a b r k s : ℝ, |c| ≤ M → |d| ≤ M → η ≤ c+d →
      |a - drag c| < τ → |b - drag d| < τ → |r+1| < τ →
      |k-variance| < τ → |s| < τ → 0 ≤ surplus c d a b r k s δ := by
  let K : Set (ℝ × ℝ) := (Icc (-M) M ×ˢ Icc (-M) M) ∩ {w | η ≤ w.1+w.2}
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.add continuous_snd))
  have h := channel_margin hδ hk (fun _ hw => hη.trans_le hw.2)
  obtain ⟨τ,hτ,hst⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨τ,hτ,?_⟩
  intro c d a b r k s hc hd he ha hb hr hk' hs
  have hw : (c,d) ∈ K := ⟨⟨abs_le.mp hc,abs_le.mp hd⟩,he⟩
  have hm : (a-drag c,b-drag d,r+1,k,s) ∈ ball steady τ := by
    simp only [mem_ball, Prod.dist_eq,steady,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨ha,hb,hr,hk',hs⟩
  have hf : 0 < margin δ (a-drag c,b-drag d,r+1,k,s) (c,d) := hst hm (c,d) hw
  simpa only [margin, add_sub_cancel, neg_add_cancel_right,
    show (-1:ℝ)+(r+1) = r by ring] using hf.le


def strength (c d z : ℝ) := ((c+d)/(charge c*charge d*z^2))^((3:ℝ)⁻¹)

lemma strength_cube {c d z : ℝ} (hcd : 0 ≤ c+d) :
    strength c d z ^ 3 = (c+d)/(charge c*charge d*z^2) := by
  have h1 := charge_pos c
  have h2 := charge_pos d
  simpa only [strength,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (show 0 ≤ (c+d)/(charge c*charge d*z^2) by positivity)
      (by decide : (3:ℕ) ≠ 0)

lemma strength_nonneg {c d z : ℝ} (hcd : 0 ≤ c+d) : 0 ≤ strength c d z := by
  have h1 := charge_pos c
  have h2 := charge_pos d
  unfold strength
  positivity

lemma tilted_cube {c d e z : ℝ} (hs : 0 < c+d)
    (hc : 0 < 1+c*e) (hd : 0 < 1-d*e) (hz : 0 < z) :
    strength ((c-e)/(1+c*e)) ((d+e)/(1-d*e)) z ^ 3 =
    ((c+d)*(1+c*e)*(1-d*e))/(charge c*charge d*z^2*(1+e^2)) := by
  have he : (c-e)/(1+c*e) + (d+e)/(1-d*e) =
      (c+d)*(1+e^2)/((1+c*e)*(1-d*e)) := by rw [div_add_div _ _ hc.ne' hd.ne']; congr 1; ring
  rw [strength_cube (he.ge.trans' (by positivity)),he]
  have h1 : charge ((c-e)/(1+c*e)) = charge c*(1+e^2)/(1+c*e)^2 := by
    unfold charge; field_simp; ring
  have h2 : charge ((d+e)/(1-d*e)) = charge d*(1+e^2)/(1-d*e)^2 := by
    unfold charge; field_simp; ring
  rw [h1,h2]
  have h3 := charge_pos c
  have h4 := charge_pos d
  field_simp

lemma gain_bound {c d z a b r k s δ : ℝ}
    (hz : 0 < z) (hs : 0 < c+d) (hr : 0 < 1+r*s^2)
    (hs' : 0 < slide c a s + slide d b s)
    (hc : 0 < 1+slide c a s*(k*s)) (hd : 0 < 1-slide d b s*(k*s))
    (h : 0 ≤ surplus c d a b r k s δ) :
    strength c d z * response c d k s δ ≤
      strength ((slide c a s-k*s)/(1+slide c a s*(k*s)))
        ((slide d b s+k*s)/(1-slide d b s*(k*s))) (z*(1+r*s^2)) := by
  have h3 := charge_pos c
  have h4 := charge_pos d
  have h5 := charge_pos (slide c a s)
  have h6 := charge_pos (slide d b s)
  apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
  rw [mul_pow,strength_cube hs.le,tilted_cube hs' hc hd (mul_pos hz hr)]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul_of_nonneg_right (compare_cube h) (sq_nonneg z)
  unfold pole at ht
  linarith only [ht]

lemma symmetric_gain (c d k s δ : ℝ) :
    response c d k s δ + response c d k (-s) δ = 2*(1-δ*s^2) := by
  unfold response; ring

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
