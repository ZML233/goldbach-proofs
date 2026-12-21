import Mathlib

open MeasureTheory Filter Finset

namespace Am17

lemma windowBound {I : Type*} (s : Finset I) (f g : I → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) (hs : 0 < s.card)
    {a : ℝ} (ha : 0 ≤ a)
    (h : a ≤ ‖∑ i ∈ s, g i * f i‖ / s.card) :
    (s.card : ℝ) * a ^ 2 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have he : a * s.card ≤ ∑ i ∈ s, ‖f i‖ := by
    refine ((le_div_iff₀ hc).mp h).trans ((norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg i hi)
  have hb := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hb
  apply le_of_mul_le_mul_left _ hc
  convert (pow_le_pow_left₀ (by positivity) he 2).trans hb using 1
  ring

variable {X : Type*} [MeasurableSpace X]

lemma manyWindows (ν : Measure X) [IsProbabilityMeasure ν]
    (K : ℕ) (hK : 0 < K) (good : ℕ → Set X) (bad : Set X)
    (hm : ∀ j ∈ range K, MeasurableSet (good j)) (hb : MeasurableSet bad)
    {p : ℝ} (hp : 0 < p)
    (hprob : K * p ≤ ∑ j ∈ range K, ν.real (good j))
    (himp : ∀ x, K * (p / 2) < ∑ j ∈ range K, (good j).indicator (1 : X → ℝ) x →
      x ∈ bad) : p / 2 ≤ ν.real bad := by
  have hi (j) (hj : j ∈ range K) :
      Integrable ((good j).indicator (1 : X → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator (hm j hj)
  have hi' : Integrable (bad.indicator (1 : X → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hb
  have point (x : X) : (∑ j ∈ range K, (good j).indicator (1 : X → ℝ) x) ≤
      K * (p / 2) + K * bad.indicator (1 : X → ℝ) x := by
    by_cases hx : x ∈ bad
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have ht := sum_le_card_nsmul (range K)
        (fun j => (good j).indicator (1 : X → ℝ) x) 1 (by
          intro j hj
          simp only [Set.indicator, Pi.one_apply]
          split <;> norm_num)
      rw [card_range, nsmul_eq_mul, mul_one] at ht
      exact ht.trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      exact le_of_not_gt (fun h => hx (himp x h))
  have h := integral_mono (integrable_finsetSum _ hi)
    ((integrable_const _).add (hi'.const_mul (K : ℝ))) point
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ hi, integral_add (integrable_const _) (hi'.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_one hb] at h
  have hs := sum_congr (s₁ := range K) rfl (fun j hj => integral_indicator_one (μ := ν) (hm j hj))
  rw [hs] at h
  apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ) by positivity)
  linarith

noncomputable def energy (K : ℕ) (W : ℕ → ℕ → X → ℂ) (l : ℕ) (x : X) : ℝ :=
  ∑ j ∈ range K, ‖W l j x‖ ^ 2

omit [MeasurableSpace X] in
lemma energyEvent (K N : ℕ) (hN : 0 < N)
    (W : ℕ → ℕ → X → ℂ) (good : ℕ → Set X)
    {a p threshold : ℝ} (ha : threshold ≤ p / 2 * a ^ 2)
    (hpos : 0 < a)
    (hw : ∀ j ∈ range K, ∀ x ∈ good j, (N : ℝ) * a ^ 2 ≤
      ∑ l ∈ range N, ‖W l j x‖ ^ 2)
    (x : X) (hx : K * (p / 2) < ∑ j ∈ range K, (good j).indicator (1 : X → ℝ) x) :
    x ∈ ⋃ l ∈ range N, {y | K * threshold ≤ energy K W l y} := by
  have hl : (∑ j ∈ range K, (good j).indicator (1 : X → ℝ) x) * (N * a ^ 2) ≤
      ∑ l ∈ range N, energy K W l x := by
    unfold energy
    rw [sum_mul, sum_comm (s := range N)]
    apply sum_le_sum
    intro j hj
    by_cases h : x ∈ good j
    · rw [Set.indicator_of_mem h, Pi.one_apply, one_mul]
      exact hw j hj x h
    rw [Set.indicator_of_notMem h, zero_mul]
    exact sum_nonneg fun i _ => sq_nonneg _
  by_contra h
  have hu := sum_le_card_nsmul (range N) (fun l => energy K W l x) (K * threshold)
    (fun l hmem => le_of_not_gt fun hg => h (Set.mem_iUnion₂.mpr ⟨l,hmem,hg.le⟩))
  rw [card_range, nsmul_eq_mul] at hu
  have hlt := (mul_lt_mul_of_pos_right hx (show 0 < (N : ℝ) * a ^ 2 by positivity)).trans_le
    (hl.trans hu)
  have hle := mul_le_mul_of_nonneg_left ha (show 0 ≤ (N : ℝ) * K by positivity)
  linarith only [hlt, hle]

lemma frequencyUnion (μ ν : Measure X) [IsProbabilityMeasure ν]
    (K N : ℕ) (hK : 0 < K) (hN : 0 < N)
    (W : ℕ → ℕ → X → ℂ) (good : ℕ → Set X)
    {a p threshold D U : ℝ} (hD : 0 ≤ D)
    (hdensity : ∀ s : Set X, MeasurableSet s → ν.real s ≤ D * μ.real s)
    (ha : threshold ≤ p / 2 * a ^ 2) (hpos : 0 < a) (hp : 0 < p)
    (hm : ∀ j ∈ range K, MeasurableSet (good j))
    (hprob : K * p ≤ ∑ j ∈ range K, ν.real (good j))
    (hw : ∀ j ∈ range K, ∀ x ∈ good j, (N : ℝ) * a ^ 2 ≤
      ∑ l ∈ range N, ‖W l j x‖ ^ 2)
    (hbad : ∀ l ∈ range N, MeasurableSet {x | K * threshold ≤ energy K W l x} ∧
      μ.real {x | K * threshold ≤ energy K W l x} ≤ U) :
    p / 2 ≤ N * (D * U) := by
  let bad := fun l => {x | K * threshold ≤ energy K W l x}
  have hmeas : MeasurableSet (⋃ l ∈ range N, bad l) :=
    (range N).measurableSet_biUnion fun l hl => (hbad l hl).1
  have hu := manyWindows ν K hK good _ hm hmeas hp hprob
    (energyEvent K N hN W good ha hpos hw)
  refine (hu.trans (measureReal_biUnion_finset_le _ _)).trans ?_
  have hh := sum_le_card_nsmul (range N) (fun l => ν.real (bad l)) (D * U)
    (fun l hl => (hdensity _ (hbad l hl).1).trans
      (mul_le_mul_of_nonneg_left (hbad l hl).2 hD))
  rwa [card_range, nsmul_eq_mul] at hh

lemma eventualGap {m : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    {ε p q : ℝ} (he : 0 < ε) (hp : 0 < p) (hq : 0 < q) :
    ∀ᶠ K in atTop, m K ^ (2 - ε) ≤ p / 2 * (q * m K ^ (1 - ε / 4)) ^ 2 := by
  have ht := (tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).comp hm
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (1 / (p / 2 * q ^ 2)))] with K h hlarge
  change 1 / (p / 2 * q ^ 2) ≤ m K ^ (ε / 2) at hlarge
  have hl := (div_le_iff₀ (by positivity : 0 < p / 2 * q ^ 2)).mp hlarge
  calc
    _ ≤ m K ^ (2 - ε) * (m K ^ (ε / 2) * (p / 2 * q ^ 2)) :=
      le_mul_of_one_le_right (by positivity) hl
    _ = m K ^ ((2 - ε) + ε / 2) * (p / 2 * q ^ 2) := by
      rw [Real.rpow_add h, mul_assoc]
    _ = _ := by
      rw [show 2 - ε + ε / 2 = (1 - ε / 4) + (1 - ε / 4) by ring, Real.rpow_add h]
      ring

lemma eventualSmall {m : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    {C p : ℝ} (hC : 0 < C) (hp : 0 < p) :
    ∀ᶠ K : ℕ in atTop, (K : ℝ) * (Real.exp K * Real.exp (-C * K * Real.log (m K))) < p / 2 := by
  have ht := (Real.tendsto_log_atTop.comp hm).const_mul_atTop hC
  have hd : Tendsto (fun K : ℕ => Real.exp (-(K : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 3),
    hd.eventually (gt_mem_nhds (show 0 < p / 2 by positivity))] with K hk hsmall
  change 3 ≤ C * Real.log (m K) at hk
  have hbasic : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbasic (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hsmall
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ (K : ℝ) by positivity)]

noncomputable section

def start (K : ℕ) : ℝ := 2 * Real.pi * (K : ℝ)^2

def width (K : ℕ) : ℝ := 2 * Real.sqrt (start K)

def scale (K : ℕ) : ℝ := width K * Real.log K / Real.pi / K

lemma startLog (K : ℕ) :
    Real.log (start K / (2 * Real.pi)) / 2 = Real.log K := by
  unfold start
  rw [mul_div_cancel_left₀ _ (by positivity), Real.log_pow]
  push_cast
  ring

lemma widthEq (K : ℕ) : width K = 2 * Real.sqrt (2 * Real.pi) * K := by
  unfold width start
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

lemma timeInterval (K : ℕ) : start K + width K < 2 * Real.pi * ((K : ℝ) + 1)^2 := by
  have hs : Real.sqrt (2 * Real.pi) < 3 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    linarith [Real.pi_lt_four]
  rw [widthEq]
  unfold start
  have hp : Real.sqrt (2 * Real.pi) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right hp.le (show 0 ≤ (K : ℝ) by positivity), Real.pi_pos]

lemma scaleLimit : Tendsto scale atTop atTop := by
  have ht : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (ht.const_mul_atTop
    (show 0 < 2 * Real.sqrt (2 * Real.pi) / Real.pi by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with K hk
  unfold scale
  rw [widthEq]
  field_simp

lemma outsideBands {h u : ℝ} (hu : 0 < u) (hl : u < 2 * h - 4 * Real.log 16)
    (m : ℕ) (hm : 2 ≤ m) :
    u ∉ Set.Icc (2 * ((m : ℝ) - 1) * h - 2 * m * Real.log 16)
      (2 * ((m : ℝ) - 1) * h + m / 2) := by
  have hc : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 ≤ h - Real.log 16 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 16 by norm_num)]
  intro hs
  linarith only [hs.1, hl, mul_nonneg (sub_nonneg.mpr hc) hpos]

lemma thresholdEq {K : ℕ} (hk : 1 < K) (ε : ℝ) :
    width K * Real.log K / Real.pi * scale K ^ (1 - ε) = K * scale K ^ (2 - ε) := by
  have h₀ : 0 < scale K := by
    have hl := Real.log_pos (show 1 < (K : ℝ) by exact_mod_cast hk)
    unfold scale width start
    positivity
  rw [show (2 : ℝ) - ε = 1 + (1 - ε) by ring, Real.rpow_add h₀, Real.rpow_one, ← mul_assoc]
  unfold scale
  rw [mul_div_cancel₀ _ (by positivity)]

open scoped Classical

def IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

def window (G : ℂ → ℂ) (K : ℕ) (L : ℝ) (j : ℕ) (x : Fin (K+1) → ℝ) : ℂ :=
  let t := start K
  let ell := width K
  let th (G : ℂ → ℂ) : ℂ → ℂ :=
    fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
    - z*(Real.log Real.pi:ℂ)/2
  
  let Rr (K : ℕ) : ℂ → ℂ := fun z =>
    let y := z/(2*(Real.pi:ℂ))
    let p := y^(1/2:ℂ)-(K:ℂ)
    let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
      Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
    (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
  
  let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
    ∑ n ∈ Finset.Icc 1 K,
      2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
        (Real.sqrt n : ℂ)
  let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
    |L * z.im| ≤ 2 ∧ F a z = 0}
  let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
    if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
  let w := fun (j : ℕ) (z : ℂ) =>
    let lam := ell / K
    let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
    let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
    ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
  let a := fun n => 2 * Real.pi * x (Fin.ofNat (K+1) n)
  let m := fun z => analyticOrderNatAt (F a) z
  ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z

abbrev Cube (K : ℕ) := Fin (K+1) → ℝ

def cubeMeasure (K : ℕ) : Measure (Cube K) :=
  volume.restrict (Set.Icc (0 : Cube K) (fun _ => 1))

def LocalEstimate : Prop :=
  ∀ G : ℂ → ℂ, IsLogGamma G → ∀ ε : ℝ, 0 < ε → ε < 1/2 →
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∀ᶠ K : ℕ in atTop,
  ∃ (N : ℕ) (L : ℕ → ℝ) (ν : Measure (Cube K)) (good : ℕ → Set (Cube K)),
    0 < N ∧ N ≤ K ∧ IsProbabilityMeasure ν ∧
    (∀ l ∈ range N, 0 < L l - 2 * Real.log K ∧
      Real.log (2 * Real.pi) - 3/10 ≤ L l - 2 * Real.log K ∧
      L l - 2 * Real.log K < 2 * Real.log K - 4 * Real.log 16) ∧
    (∀ s : Set (Cube K), MeasurableSet s →
      ν.real s ≤ Real.exp K * (cubeMeasure K).real s) ∧
    (∀ j ∈ range K, MeasurableSet (good j)) ∧
    K * p ≤ ∑ j ∈ range K, ν.real (good j) ∧
    ∀ j ∈ range K, ∀ x ∈ good j, ∃ g : ℕ → ℂ,
      (∀ l ∈ range N, ‖g l‖ ≤ 1) ∧
      q * scale K ^ (1 - ε / 4) ≤
        ‖∑ l ∈ range N, g l * window G K (L l) j x‖ / N

lemma contradiction (hloc : LocalEstimate) (G : ℂ → ℂ) (hG : IsLogGamma G)
    (ε C : ℝ) (he : 0 < ε) (he' : ε < 1/2) (hC : 0 < C) (K₀ : ℕ)
    (h : ∀ K : ℕ, 2 ≤ K → K₀ ≤ K → ∀ L : ℝ,
      Real.log (2 * Real.pi) - 3/10 ≤ L - 2 * Real.log K →
      (∀ m : ℕ, 2 ≤ m →
        L - 2 * Real.log K ∉ Set.Icc (2*((m:ℝ)-1)*Real.log K - 2*(m:ℝ)*Real.log 16)
          (2*((m:ℝ)-1)*Real.log K + (m:ℝ)/2)) →
      let bad := {x : Cube K | K * scale K ^ (2 - ε) ≤
        ∑ j ∈ range K, ‖window G K L j x‖ ^ 2}
      MeasurableSet bad ∧ (cubeMeasure K).real bad ≤ Real.exp (-C * K * Real.log (scale K))) :
    False := by
  obtain ⟨p,q,hp,hq,hlocal⟩ := hloc G hG ε he he'
  have hev := hlocal.and ((eventualGap scaleLimit he hp hq).and
    ((eventualSmall scaleLimit hC hp).and ((eventually_ge_atTop K₀).and
    ((eventually_ge_atTop 2).and (scaleLimit.eventually (eventually_gt_atTop 0))))))
  obtain ⟨K, ⟨N,L,ν,good,hN,hNK,hν,hL,hd,hm,hp',hw⟩,hgap,hsmall,hK₀,hK,hsc⟩ := hev.exists
  let W := fun l => window G K (L l)
  have ha : 0 < q * scale K ^ (1 - ε / 4) := by positivity
  have hW (j : ℕ) (hj : j ∈ range K) (x) (hx : x ∈ good j) :
      (N : ℝ) * (q * scale K ^ (1 - ε / 4)) ^ 2 ≤ ∑ l ∈ range N, ‖W l j x‖ ^ 2 := by
    obtain ⟨g,hg,hg'⟩ := hw j hj x hx
    simpa only [card_range] using windowBound (range N) (fun l => W l j x) g hg (by simpa using hN) ha.le (by simpa only [card_range, W] using hg')
  have hu := frequencyUnion (cubeMeasure K) ν K N (by omega) hN W good (Real.exp_pos _).le
    hd hgap ha hp hm hp' hW (fun l hl =>
      h K hK hK₀ (L l) (hL l hl).2.1 (outsideBands (hL l hl).1 (hL l hl).2.2))
  exact (not_le.mpr hsmall) (hu.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hNK) (by positivity)))

set_option maxHeartbeats 800000 in
lemma reduction (hloc : LocalEstimate) : ¬ (
open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ ∃ N : ℕ,
∀ (K : ℕ) (t L : ℝ), 2 ≤ K → N ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let pe := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    ‖W‖^2
let n₀ := ell * h / Real.pi
(∀ a : ℕ → ℝ, (roots a).Finite ∧
  ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧ 0 < analyticOrderNatAt (F a) z) ∧
let m := n₀ / K
let bad := {x : X | n₀ * m ^ (1-ε) ≤
  pe (fun n => 2 * Real.pi * x (Fin.ofNat (K+1) n))}
MeasurableSet bad ∧ μ.real bad ≤ Real.exp (-C*K*Real.log m)) := by
  intro statement
  obtain ⟨G,hG,ε,C,he,he',hC,K₀,h⟩ := statement
  apply contradiction hloc G hG ε C he he' hC K₀
  intro K hk hk₀ L hL hbands
  have ht := h K (start K) L hk hk₀ le_rfl (timeInterval K)
  rw [startLog] at ht
  have hu := (ht hL hbands).2
  rw [← thresholdEq (by omega : 1 < K) ε]
  exact hu

end
end Am17

open Finset
namespace Am17

lemma invBetweenLogs {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n ∧
    Real.log ((n : ℝ) + 1) - Real.log n ≤ (n : ℝ)⁻¹ := by
  have h₁ := Real.log_le_sub_one_of_pos
    (show 0 < (n : ℝ) / (n + 1) by positivity)
  have h₂ := Real.log_le_sub_one_of_pos
    (show 0 < ((n : ℝ) + 1) / n by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h₁ h₂
  constructor
  · have he : (n : ℝ) / (n + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    linarith
  · have he : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by
      field_simp
      ring
    linarith

lemma harmonicUpper {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, (n : ℝ)⁻¹ ≤ 1 + Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, add_sub_cancel_right]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast ha)
  | succ b hb ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    linarith [(invBetweenLogs (show 0 < b by omega)).1]

lemma harmonicLower (b : ℕ) :
    Real.log ((b : ℝ) + 1) ≤ ∑ n ∈ Icc 1 b, (n : ℝ)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := (invBetweenLogs (Nat.succ_pos b)).2
    push_cast at *
    linarith

lemma logIntervalUpper (s : Finset ℕ) (D : ℝ) (hd : 0 ≤ D)
    (hs : ∀ n ∈ s, 0 < n)
    (hint : ∀ m ∈ s, ∀ n ∈ s, Real.log m - Real.log n ≤ D) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 1 + D := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  have hmin := s.min'_mem h
  have hmax := s.max'_mem h
  have hsub : s ⊆ Icc (s.min' h) (s.max' h) := by
    intro n hn
    exact mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
  refine (harmonicUpper (hs _ hmin) (min'_le _ _ hmax)).trans ?_
  linarith [hint _ hmax _ hmin]

lemma roughHarmonic (s : Finset ℕ) {D : ℝ} (hd : 1 ≤ D)
    (hs : ∀ n ∈ s, 0 < n)
    (hint : ∀ m ∈ s, ∀ n ∈ s, Real.log m - Real.log n ≤ D)
    (hrough : ∀ n ∈ s, ∀ k ∈ Icc 1 ⌊Real.exp D⌋₊, n.Coprime k) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 3 := by
  let t := Icc 1 ⌊Real.exp D⌋₊
  let f := fun v : ℕ × ℕ => v.1 * v.2
  have hpos (k) (hk : k ∈ t) : 0 < k := (mem_Icc.mp hk).1
  have hinj : Set.InjOn f ↑(s ×ˢ t) := by
    rintro ⟨m,i⟩ hx ⟨n,j⟩ hy he
    obtain ⟨hm,hi⟩ := mem_product.mp hx
    obtain ⟨hn,hj⟩ := mem_product.mp hy
    change m * i = n * j at he
    have hmn : m ∣ n := (hrough m hm j hj).dvd_of_dvd_mul_right ⟨i,he.symm⟩
    have hnm : n ∣ m := (hrough n hn i hi).dvd_of_dvd_mul_right ⟨j,he⟩
    have heq := Nat.dvd_antisymm hmn hnm
    subst n
    rw [Nat.eq_of_mul_eq_mul_left (hs _ hm) he]
  have hlog (i) (hi : i ∈ t) : Real.log i ≤ D := by
    have hh : (i : ℝ) ≤ Real.exp D :=
      (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (Real.exp_pos _).le)
    simpa using Real.log_le_log (by exact_mod_cast hpos i hi : (0:ℝ) < i) hh
  have hbound := logIntervalUpper ((s ×ˢ t).image f) (2*D) (by linarith) (by
    intro n hn
    obtain ⟨⟨m,i⟩,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hi⟩ := mem_product.mp hv
    exact Nat.mul_pos (hs _ hm) (hpos _ hi)) (by
    intro a ha b hb
    obtain ⟨⟨m,i⟩,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨n,j⟩,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨hm,hi⟩ := mem_product.mp hx
    obtain ⟨hn,hj⟩ := mem_product.mp hy
    have hm' : 0 < m := hs _ hm
    have hn' : 0 < n := hs _ hn
    have hi' : 0 < i := hpos _ hi
    have hj' : 0 < j := hpos _ hj
    simp only [f, Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith [hint _ hm _ hn, hlog i hi, Real.log_nonneg (show 1 ≤ (j:ℝ) by exact_mod_cast hj')])
  rw [sum_image hinj, sum_product] at hbound
  simp only [f, Nat.cast_mul, mul_inv, ← mul_sum, ← sum_mul] at hbound
  have hlo : D ≤ ∑ i ∈ t, (i : ℝ)⁻¹ := by
    apply le_trans _ (harmonicLower ⌊Real.exp D⌋₊)
    simpa using Real.log_le_log (Real.exp_pos D) (Nat.lt_floor_add_one (Real.exp D)).le
  have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ ∑ n ∈ s, (n : ℝ)⁻¹ by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < D by linarith)
  linarith only [hd, hmul, hbound]

end Am17
