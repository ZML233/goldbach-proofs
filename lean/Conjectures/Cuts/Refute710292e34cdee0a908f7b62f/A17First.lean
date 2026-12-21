import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Goal
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Base
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Anal
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Cell

section SourceEnd
open MeasureTheory Filter Finset Am17
open scoped Classical
namespace V17
section
variable {X : Type*} [MeasurableSpace X]
noncomputable def energy (K : ℕ) (W : (ℕ × ℕ) → ℕ → X → ℂ) (l : ℕ × ℕ) (x : X) : ℝ :=
  ∑ j ∈ range K, ‖W l j x‖ ^ 2

omit [MeasurableSpace X] in
lemma energyEvent (K : ℕ) (s : Finset (ℕ × ℕ)) (hN : 0 < s.card)
    (W : (ℕ × ℕ) → ℕ → X → ℂ) (good : ℕ → Set X)
    {a p threshold : ℝ} (ha : threshold ≤ p / 2 * a ^ 2)
    (hpos : 0 < a)
    (hw : ∀ j ∈ range K, ∀ x ∈ good j, (s.card : ℝ) * a ^ 2 ≤
      ∑ l ∈ s, ‖W l j x‖ ^ 2)
    (x : X) (hx : K * (p / 2) < ∑ j ∈ range K, (good j).indicator (1 : X → ℝ) x) :
    x ∈ ⋃ l ∈ s, {y | K * threshold ≤ energy K W l y} := by
  have hl : (∑ j ∈ range K, (good j).indicator (1 : X → ℝ) x) * ((s.card : ℝ) * a ^ 2) ≤
      ∑ l ∈ s, energy K W l x := by
    unfold energy
    rw [sum_mul, sum_comm (s := s)]
    apply sum_le_sum
    intro j hj
    by_cases h : x ∈ good j
    · rw [Set.indicator_of_mem h, Pi.one_apply, one_mul]
      exact hw j hj x h
    rw [Set.indicator_of_notMem h, zero_mul]
    exact sum_nonneg fun i _ => sq_nonneg _
  by_contra h
  have hu := sum_le_card_nsmul s (fun l => energy K W l x) (K * threshold)
    (fun l hmem => le_of_not_gt fun hg => h (Set.mem_iUnion₂.mpr ⟨l,hmem,hg.le⟩))
  rw [nsmul_eq_mul] at hu
  have hlt := (mul_lt_mul_of_pos_right hx (show 0 < (s.card : ℝ) * a ^ 2 by positivity)).trans_le
    (hl.trans hu)
  have hle := mul_le_mul_of_nonneg_left ha (show 0 ≤ (s.card : ℝ) * K by positivity)
  linarith only [hlt, hle]

end
noncomputable section

def LocalGoal (G : ℂ → ℂ) (ε p : ℝ) (K : ℕ) : Prop :=
  0 < M K ε ∧ (M K ε)^2 ≤ K ∧ 100 ≤ h K ∧
  (∀ l ∈ pairs K ε, 0 < u K ε l.1 l.2 ∧
    Real.log (2 * Real.pi) - 3/10 ≤ u K ε l.1 l.2 ∧
    u K ε l.1 l.2 < 2 * h K - 4 * Real.log 16) ∧
  1 / 100000 * scale K ^ (1 - ε / 4) ≤ (P K : ℝ) / (10000 * (M K ε : ℝ)) ∧
  IsProbabilityMeasure (law K) ∧ Measurable (draw K ε) ∧
  (∀ s : Set (X K), MeasurableSet s →
    (law K).real (draw K ε ⁻¹' s) ≤ Real.exp K * (μ K).real s) ∧
  ((∀ x, (roots G K x (baseL K)).Finite) →
  ∀ j, inner K j → ∃ good : Set (Ω K), MeasurableSet good ∧
    p ≤ (law K).real good ∧ ∀ x ∈ good, 1/10000 ≤ ‖post G K ε j (draw K ε x)‖)

def LocalProof : Prop :=
  ∀ G : ℂ → ℂ, LG G → ∀ ε : ℝ, 0 < ε → ε < 1/2 →
  ∃ p : ℝ, 0 < p ∧ ∀ᶠ K : ℕ in atTop, LocalGoal G ε p K

lemma collectGood {K : ℕ} {p : ℝ} (hk : 200 ≤ K) (hp : 0 < p)
    (Q : ℕ → Ω K → Prop) (hQ : ∀ j, inner K j → ∃ good : Set (Ω K),
      MeasurableSet good ∧ p ≤ (law K).real good ∧ ∀ x ∈ good, Q j x) :
    ∃ good : ℕ → Set (Ω K), (∀ j ∈ range K, MeasurableSet (good j)) ∧
      K * (p / 200) ≤ ∑ j ∈ range K, (law K).real (good j) ∧
      ∀ j ∈ range K, ∀ x ∈ good j, Q j x := by
  have hall (j : ℕ) : ∃ good : Set (Ω K), MeasurableSet good ∧
      (inner K j → p ≤ (law K).real good) ∧ ∀ x ∈ good, Q j x := by
    by_cases hi : inner K j
    · obtain ⟨s,hs,hp',hx⟩ := hQ j hi
      exact ⟨s,hs,fun _ => hp',hx⟩
    · exact ⟨∅,MeasurableSet.empty,fun h => (hi h).elim,fun x hx => hx.elim⟩
  choose g hg hgp hgQ using hall
  refine ⟨g,fun j _ => hg j,?_,fun j _ => hgQ j⟩
  calc
    _ ≤ ((K / 100 : ℕ) : ℝ) * p := by
      have h : (K : ℝ) ≤ 200 * ((K / 100 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ 200 * (K / 100) by omega)
      linarith [mul_le_mul_of_nonneg_right h hp.le]
    _ = ∑ _j ∈ Icc 1 (K / 100), p := by simp [Nat.card_Icc]
    _ ≤ ∑ j ∈ Icc 1 (K / 100), (law K).real (g j) := by
      refine sum_le_sum fun j hj => hgp j ?_
      rw [mem_Icc] at hj
      unfold inner
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => by rw [mem_Icc] at hj; rw [mem_range]; omega)
      (fun _ _ _ => measureReal_nonneg)

lemma pairBound (G : ℂ → ℂ) {K j : ℕ} {ε : ℝ} {x : X K}
    (hm : 0 < M K ε) (hm' : 1/100000 * scale K ^ (1 - ε / 4) ≤
      (P K : ℝ) / (10000 * (M K ε : ℝ))) (hsc : 0 < scale K)
    (hx : 1/10000 ≤ ‖post G K ε j x‖) :
    ((pairs K ε).card : ℝ) * (1/100000 * scale K ^ (1 - ε / 4)) ^ 2 ≤
    ∑ l ∈ pairs K ε, ‖window G K (L K ε l.1 l.2) j x‖ ^ 2 := by
  have hcard : (pairs K ε).card = (M K ε)^2 := by simp [pairs, sq]
  apply windowBound (pairs K ε) (fun l => window G K (L K ε l.1 l.2) j x)
    (fun l => e (-(u K ε l.1 l.2 * center K j))) _ (by rw [hcard]; positivity) (by positivity)
  · unfold post at hx
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hx
    have hm0 : 0 < (M K ε : ℝ) := by positivity
    have hp0 : 0 < (P K : ℝ) := by
      by_contra! hb
      have h0 := le_antisymm hb (Nat.cast_nonneg _)
      rw [h0, mul_zero, div_zero] at hx
      norm_num at hx
    rw [hcard, Nat.cast_pow]
    refine hm'.trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := (le_div_iff₀ (by positivity)).mp hx
    linarith only [mul_le_mul_of_nonneg_right hh hm0.le]
  · intro l _
    simp [e, Complex.norm_exp]

set_option maxHeartbeats 1000000 in
lemma contradiction (hloc : LocalProof) (G : ℂ → ℂ) (hG : IsLogGamma G)
    (ε C : ℝ) (he : 0 < ε) (he' : ε < 1/2) (hC : 0 < C) (K₀ : ℕ)
    (hmain : ∀ K : ℕ, 2 ≤ K → K₀ ≤ K → ∀ l : ℝ,
      Real.log (2 * Real.pi) - 3/10 ≤ l - 2 * Real.log K →
      (∀ m : ℕ, 2 ≤ m →
        l - 2 * Real.log K ∉ Set.Icc (2*((m:ℝ)-1)*Real.log K - 2*(m:ℝ)*Real.log 16)
          (2*((m:ℝ)-1)*Real.log K + (m:ℝ)/2)) →
      (∀ x, (roots G K x l).Finite) ∧
      let bad := {x : X K | K * scale K ^ (2 - ε) ≤
        ∑ j ∈ range K, ‖window G K l j x‖ ^ 2}
      MeasurableSet bad ∧ (μ K).real bad ≤ Real.exp (-C * K * Real.log (scale K))) :
    False := by
  obtain ⟨p,hp,hlocal⟩ := hloc G hG ε he he'
  have hp' : 0 < p / 200 := by positivity
  have hev := hlocal.and ((eventualGap scaleLimit he hp' (by norm_num : (0:ℝ) < 1/100000)).and
    ((eventualSmall scaleLimit hC hp').and ((eventually_ge_atTop K₀).and
    ((eventually_ge_atTop 200).and (scaleLimit.eventually (eventually_gt_atTop 0))))))
  obtain ⟨K, ⟨hm,hm2,hh,hu,hscale,hprob,hdraw,hd,hgood⟩,hgap,hsmall,hK₀,hK,hsc⟩ := hev.exists
  have base : ∀ x, (roots G K x (baseL K)).Finite := by
    have heq : baseL K - 2 * Real.log K = 10 := by unfold baseL h; ring
    apply (hmain K (by omega) hK₀ (baseL K) ?_ ?_).1
    · rw [heq]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi), Real.pi_lt_four]
    · rw [heq]
      apply outsideBands (by norm_num)
      unfold h at hh
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  obtain ⟨g,hg,hgp,hgw⟩ := collectGood hK hp _ (hgood base)
  let W := fun (l : ℕ × ℕ) j x => window G K (L K ε l.1 l.2) j (draw K ε x)
  let events := fun (l : ℕ × ℕ) => {x | K * scale K ^ (2 - ε) ≤ energy K W l x}
  have hbad (l) (hl : l ∈ pairs K ε) : MeasurableSet (events l) ∧
      (law K).real (events l) ≤ Real.exp K * Real.exp (-C*K*Real.log (scale K)) := by
    obtain ⟨ha,hb,hc⟩ := hu l hl
    have heq : L K ε l.1 l.2 - 2 * Real.log K = u K ε l.1 l.2 := by unfold L h; ring
    obtain ⟨hms,hup⟩ := (hmain K (by omega) hK₀ (L K ε l.1 l.2)
      (by rw [heq]; exact hb)
      (by rw [heq]; exact outsideBands ha hc)).2
    exact ⟨hms.preimage hdraw, (hd _ hms).trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)⟩
  have hc : (pairs K ε).card = (M K ε)^2 := by simp [pairs,sq]
  have hmeas : MeasurableSet (⋃ l ∈ pairs K ε, events l) :=
    (pairs K ε).measurableSet_biUnion fun l hl => (hbad l hl).1
  have lower := manyWindows (law K) K (by omega) g _ hg hmeas hp' hgp
    (energyEvent K (pairs K ε) (by rw [hc]; positivity) W g hgap (by positivity)
      (fun j hj x hx => pairBound G hm hscale hsc (hgw j hj x hx)))
  have upper := sum_le_card_nsmul (pairs K ε) (fun l => (law K).real (events l))
    (Real.exp K * Real.exp (-C*K*Real.log (scale K))) (fun l hl => (hbad l hl).2)
  rw [hc,nsmul_eq_mul] at upper
  exact (not_le.mpr hsmall) (((lower.trans (measureReal_biUnion_finset_le _ _)).trans upper).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm2) (by positivity)))

set_option maxHeartbeats 800000 in
lemma reduction (hloc : LocalProof) : ¬ (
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
  obtain ⟨hf,hu⟩ := ht hL hbands
  refine ⟨fun x => (hf (fun n => 2 * Real.pi * x (Fin.ofNat (K+1) n))).1, ?_⟩
  rw [← thresholdEq (by omega : 1 < K) ε]
  exact hu

end
end V17
end SourceEnd

section SourceJensen
noncomputable section
namespace V17
open Metric MeromorphicOn

/-- Compare a finite sum of multiplicities with the full divisor on a closed disc. -/
lemma jensen_sum_le_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) {s : Finset ℂ}
    (hs : ∀ z ∈ s, z ∈ closedBall c r) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℤ)) ≤
      ∑ᶠ z, MeromorphicOn.divisor f (closedBall c r) z := by
  classical
  let D := MeromorphicOn.divisor f (closedBall c r)
  have hd := D.finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hd.toFinset)
    (fun z hz => Finset.mem_union_right _ (hd.mem_toFinset.mpr hz))]
  calc
    _ = ∑ z ∈ s, D z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      dsimp only [D]
      rw [hf.divisor_apply (hs z hz)]
      by_cases ht : analyticOrderAt f z = ⊤
      · simp [analyticOrderNatAt, ht]
      · rw [← Nat.cast_analyticOrderNatAt ht]
        simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun z _ _ => hf.divisor_nonneg z)

/-- Jensen's inequality for finite subsets of an inner closed disc. -/
theorem jensen_sum_le {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} {s : Finset ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : 0 < ‖f c‖)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (hs : ∀ z ∈ s, z ∈ closedBall c r) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) ≤
      (Real.log M - Real.log ‖f c‖) / Real.log (R / r) := by
  have hR := hr.trans hrR
  have hM : 0 < M := by
    refine hc.trans_le (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) ?_
      (subset_closure (mem_ball_self hR)))
    rwa [frontier_ball c hR.ne']
  let g : ℂ → ℂ := fun z => f z * (M : ℂ)⁻¹
  have hi := inv_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')
  have hg : AnalyticOnNhd ℂ g (closedBall c R) :=
    fun z hz => (hf z hz).mul analyticAt_const
  have hn (z : ℂ) : ‖g z‖ = ‖f z‖ / M := by
    simp [g, norm_inv, Real.norm_eq_abs, abs_of_pos hM, div_eq_mul_inv]
  have hb' : ∀ z ∈ sphere c R, ‖g z‖ ≤ 1 := by
    intro z hz
    rw [hn, div_le_iff₀ hM, one_mul]
    exact hb z hz
  have hgc : g c ≠ 0 := mul_ne_zero (norm_pos_iff.mp hc) hi
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (f := g) (r := r) (R := R) (M := 1)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR]) le_rfl
    (by rwa [abs_of_pos hR]) hgc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr, hn, one_div, inv_div, Real.log_div hM.ne' hc.ne'] at hJ
  refine le_trans ?_ hJ
  have hsub := closedBall_subset_closedBall (x := c) hrR.le
  have hsum := jensen_sum_le_divisor (hg.mono hsub) hs
  have heq : (∑ z ∈ s, (analyticOrderNatAt f z : ℤ)) =
      ∑ z ∈ s, (analyticOrderNatAt g z : ℤ) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [show analyticOrderNatAt g z = analyticOrderNatAt f z from
      analyticOrderNatAt_fun_mul_const (hf z (hsub (hs z hz))) hi]
  exact_mod_cast heq.le.trans hsum

lemma jensen_rect_mem {a h : ℝ} {z : ℂ} (hh : 0 < h)
    (hx : |h * (z.re - a)| ≤ Real.pi) (hy : |h * z.im| ≤ 1) :
    z ∈ closedBall (a : ℂ) (4 / h) := by
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hh, mul_comm]
  have hx' : (h * (z.re - a)) ^ 2 ≤ (3.15 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hx.trans Real.pi_lt_d2.le) 2
  have hy' : (h * z.im) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have he := Complex.sq_norm_sub_sq_re (z - (a : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at he
  have hsq : (h * ‖z - (a : ℂ)‖) ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [mul_pow, show ‖z - (a : ℂ)‖ ^ 2 = z.im ^ 2 + (z.re - a) ^ 2 from
      sub_eq_iff_eq_add.mp he]
    linarith
  exact le_of_sq_le_sq hsq (by norm_num)

/-- A local multiplicity bound uniform in the finite choice of roots. -/
theorem jensen_rect_le {f : ℂ → ℂ} {a h M : ℝ} {s : Finset ℂ}
    (hh : 1 ≤ h) (hf : AnalyticOnNhd ℂ f (closedBall (a : ℂ) (6 / h)))
    (ha : 0 < ‖f (a : ℂ)‖) (hb : ∀ z ∈ sphere (a : ℂ) (5 / h), ‖f z‖ ≤ M)
    (hs : ∀ z ∈ s, |h * (z.re - a)| ≤ Real.pi ∧ |h * z.im| ≤ 1) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) ≤
      (Real.log (5 / 4))⁻¹ * (Real.log M - Real.log ‖f (a : ℂ)‖) := by
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have h45 : 4 / h < 5 / h := div_lt_div_of_pos_right (by norm_num) hp
  have h56 : 5 / h ≤ 6 / h := div_le_div_of_nonneg_right (by norm_num) hp.le
  have hJ := jensen_sum_le (by positivity) h45 (hf.mono (closedBall_subset_closedBall h56))
    ha hb (s := s) (fun z hz => jensen_rect_mem hp (hs z hz).1 (hs z hz).2)
  rwa [div_div_div_cancel_right₀ hp.ne', div_eq_inv_mul] at hJ

lemma jensen_rect_const_pos : 0 < (Real.log (5 / 4))⁻¹ :=
  inv_pos.mpr (Real.log_pos (by norm_num))

/-- Closed-disc version with the root-set hypotheses in the original coordinates. -/
theorem jensen_rect_roots_le {f : ℂ → ℂ} {a h M : ℝ} {s : Finset ℂ}
    (hh : 1 ≤ h) (hf : AnalyticOnNhd ℂ f (closedBall (a : ℂ) (6 / h)))
    (ha : 0 < ‖f (a : ℂ)‖) (hb : ∀ z ∈ closedBall (a : ℂ) (5 / h), ‖f z‖ ≤ M)
    (hs : (s : Set ℂ) ⊆ {z : ℂ | |h * (z.re - a)| ≤ Real.pi ∧ |h * z.im| ≤ 1 ∧ f z = 0}) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) ≤
      (Real.log (5 / 4))⁻¹ * (Real.log M - Real.log ‖f (a : ℂ)‖) := by
  apply jensen_rect_le hh hf ha (fun z hz => hb z (sphere_subset_closedBall hz))
  intro z hz
  exact ⟨(hs hz).1, (hs hz).2.1⟩

/-- Majorant with separate nonnegative logarithmic terms for moment estimates. -/
theorem jensen_rect_logParts_le {f : ℂ → ℂ} {a h M : ℝ} {s : Finset ℂ}
    (hh : 1 ≤ h) (hf : AnalyticOnNhd ℂ f (closedBall (a : ℂ) (6 / h)))
    (ha : 0 < ‖f (a : ℂ)‖) (hb : ∀ z ∈ sphere (a : ℂ) (5 / h), ‖f z‖ ≤ M)
    (hs : ∀ z ∈ s, |h * (z.re - a)| ≤ Real.pi ∧ |h * z.im| ≤ 1) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) ≤
      (Real.log (5 / 4))⁻¹ *
        (Real.log (max 1 M) + max 0 (-Real.log ‖f (a : ℂ)‖)) := by
  have hb' : ∀ z ∈ sphere (a : ℂ) (5 / h), ‖f z‖ ≤ max 1 M :=
    fun z hz => (hb z hz).trans (le_max_right _ _)
  refine (jensen_rect_le hh hf ha hb' hs).trans ?_
  rw [sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_right _ _))
    jensen_rect_const_pos.le

end V17
end
end SourceJensen

section SourceJControl
open MeasureTheory Filter Finset Metric
open scoped Classical
noncomputable section
namespace V17

lemma covers_im {G : ℂ → ℂ} {K : ℕ} {x : X K} {s : Finset ℂ}
    (hh : 1 ≤ h K) (hs : covers G K x s) {z : ℂ} (hz : z ∈ s) :
    |h K * z.im| ≤ 1 := by
  have ha := ((hs z).mp hz).2.2.1
  rw [baseL, abs_mul,abs_of_pos (by linarith : 0 < 2 * h K + 10)] at ha
  rw [abs_mul,abs_of_pos (by linarith : 0 < h K)]
  linarith [abs_nonneg z.im]

lemma logMax_le {a v : ℝ} (ha : 1 ≤ a) (hv : 0 ≤ v) :
    Real.log (max 1 v) ≤ Real.log a + v / a := by
  have hp : 0 < a := by linarith
  rcases le_total v 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact add_nonneg (Real.log_nonneg ha) (div_nonneg hv hp.le)
  · rw [max_eq_right h]
    have hv' : 0 < v := by linarith
    have ht := Real.log_le_sub_one_of_pos (show 0 < v / a by positivity)
    rw [Real.log_div hv'.ne' hp.ne'] at ht
    linarith

lemma countZ_le {G : ℂ → ℂ} {K : ℕ} {x : X K} {s : Finset ℂ} {b V : ℝ}
    (hh : 1 ≤ h K) (hs : covers G K x s)
    (hf : AnalyticOnNhd ℂ (F G K x) (closedBall (b : ℂ) (6 / h K)))
    (ha : 0 < ‖F G K x b‖) (hV : 0 ≤ V)
    (hb : ∀ z ∈ sphere (b : ℂ) (5 / h K), ‖F G K x z‖ ≤ V) :
    countZ G K x s b ≤ (Real.log (5/4))⁻¹ *
      (Real.log (h K) + V / h K + max 0 (-Real.log ‖F G K x b‖)) := by
  refine (jensen_rect_logParts_le (s := cell s K b) hh hf ha hb ?_).trans ?_
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact ⟨h2,covers_im hh hs h1⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (logMax_le hh hV) le_rfl) jensen_rect_const_pos.le

def jBound (a : ℝ) (v n : ℝ) := 1 + (Real.log (5/4))⁻¹ * (Real.log a + v / a + n)

lemma jBound_one {a v n : ℝ} (ha : 1 ≤ a) (hv : 0 ≤ v) (hn : 0 ≤ n) :
    1 ≤ jBound a v n := by
  have hp := Real.log_nonneg ha
  have hpos := jensen_rect_const_pos
  have ha' : 0 < a := by linarith
  unfold jBound
  exact le_add_of_nonneg_right (by positivity)

lemma jBound_int {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {a C : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ C) {v n : Y → ℝ}
    (hv : Measurable v) (hn : Measurable n)
    (hvi : Integrable (fun y => v y ^ 2) ν) (hni : Integrable (fun y => n y ^ 2) ν)
    (hv2 : ∫ y, v y ^ 2 ∂ν ≤ C * a) (hn2 : ∫ y, n y ^ 2 ∂ν ≤ C) :
    Measurable (fun y => jBound a (v y) (n y)) ∧
    Integrable (fun y => jBound a (v y) (n y) ^ 2) ν ∧
    ∫ y, jBound a (v y) (n y) ^ 2 ∂ν ≤
      4 * (1 + (Real.log (5/4))⁻¹ ^ 2 * ((Real.log a) ^ 2 + C + C)) := by
  have hm : Measurable (fun y => jBound a (v y) (n y)) := by unfold jBound; fun_prop
  let c := (Real.log (5/4))⁻¹
  let U := fun y => 4 * (1 + c ^ 2 * ((Real.log a) ^ 2 + v y ^ 2 / a ^ 2 + n y ^ 2))
  have hi1 : Integrable (fun y => (Real.log a) ^ 2 + v y ^ 2 / a ^ 2) ν :=
    (integrable_const _).add (hvi.div_const _)
  have hi2 : Integrable (fun y => (Real.log a) ^ 2 + v y ^ 2 / a ^ 2 + n y ^ 2) ν :=
    hi1.add hni
  have hi3 : Integrable (fun y => c ^ 2 * ((Real.log a) ^ 2 + v y ^ 2 / a ^ 2 + n y ^ 2)) ν :=
    hi2.const_mul _
  have hu : Integrable U ν := ((integrable_const 1).add hi3).const_mul 4
  have point (y : Y) : jBound a (v y) (n y) ^ 2 ≤ U y := by
    have four (r s t u : ℝ) : (r+s+t+u)^2 ≤ 4*(r^2+s^2+t^2+u^2) := by
      linarith [sq_nonneg (r-s),sq_nonneg (t-u),sq_nonneg (r+s-t-u)]
    dsimp [U, jBound, c]
    convert four 1 ((Real.log (5/4))⁻¹ * Real.log a)
      ((Real.log (5/4))⁻¹ * (v y/a)) ((Real.log (5/4))⁻¹ * n y) using 1 <;> ring
  have hi : Integrable (fun y => jBound a (v y) (n y) ^ 2) ν :=
    hu.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact point y)
  refine ⟨hm,hi,(integral_mono hi hu point).trans ?_⟩
  have h0 : 0 < a := by linarith
  have he : (∫ y, v y ^ 2 ∂ν) / a ^ 2 ≤ C := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact hv2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc)
  unfold U
  rw [integral_const_mul, integral_add (integrable_const _) hi3, integral_const_mul,
    integral_add hi1 hni, integral_add (integrable_const _) (hvi.div_const _), integral_div,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  dsimp [c]
  gcongr

end V17
end
end SourceJControl

section SourceHat
noncomputable section
open Finset
namespace V17

theorem hat_pos_iff_abs_lt_pi (z : ℝ) : 0 < hat z ↔ |z| < Real.pi := by
  simp [hat, lt_max_iff, sub_pos, div_lt_iff₀ Real.pi_pos]

theorem hat_support (K : ℕ) (c x : ℝ) (r : ℤ)
    (hw : 0 < hat (h K * (x - a K c r))) :
    |h K * (x - a K c r)| ≤ Real.pi :=
  ((hat_pos_iff_abs_lt_pi _).mp hw).le

theorem hat_grid_normalize (K : ℕ) (c x : ℝ) (r : ℤ) (hh : 0 < h K) :
    hat (h K * (x - a K c r)) = max 0 (1 - |h K * (x-c) / Real.pi - r|) := by
  have he : h K * (x - a K c r) / Real.pi = h K * (x-c) / Real.pi - r := by
    unfold a
    field_simp [hh.ne', Real.pi_pos.ne']
    ring
  rw [hat, ← he, abs_div, abs_of_pos Real.pi_pos]

theorem hat_unit_partition (s : Finset ℤ) (y : ℝ)
    (hn : ⌊y⌋ ∈ s) (hn' : ⌊y⌋ + 1 ∈ s) :
    ∑ r ∈ s, max 0 (1 - |y - (r : ℝ)|) = 1 := by
  let n := ⌊y⌋
  have hl : (n : ℝ) ≤ y := Int.floor_le y
  have hu : y < (n : ℝ) + 1 := Int.lt_floor_add_one y
  have hs : ({n, n+1} : Finset ℤ) ⊆ s := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · exact h.symm ▸ hn
    · exact (Finset.mem_singleton.mp h).symm ▸ hn'
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_pair (show n ≠ n+1 by omega), Int.cast_add, Int.cast_one,
        abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonpos (sub_nonpos.mpr hu.le),
        max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro r _ hr
    simp only [mem_insert, mem_singleton, not_or] at hr
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases (show r + 1 ≤ n ∨ n + 2 ≤ r by omega) with h | h
    · have ht : (r : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact le_trans (by linarith : 1 ≤ y - (r : ℝ)) (le_abs_self _)
    · have ht : (n : ℝ) + 2 ≤ r := by exact_mod_cast h
      exact le_trans (by linarith : 1 ≤ -(y - (r : ℝ))) (neg_le_abs _)

theorem hat_grid_neighbors (K : ℕ) (y : ℝ) (hh : 10 ≤ h K) (hy : |y| ≤ 2*h K) :
    ⌊y⌋ ∈ grid (P K) ∧ ⌊y⌋ + 1 ∈ grid (P K) := by
  have hceil := Nat.le_ceil (10 * h K)
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  have hlo : -((⌈10*h K⌉₊ : ℕ) : ℤ) ≤ ⌊y⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have hhi : ⌊y⌋ + 1 < ((⌈10*h K⌉₊ : ℕ) : ℤ) := by
    have hh' : (⌊y⌋ : ℝ) + 1 < (⌈10*h K⌉₊ : ℝ) := by
      linarith [Int.floor_le y]
    exact_mod_cast hh'
  simp only [grid, P, Finset.mem_Ico]
  omega

theorem hat_partition (K : ℕ) (c x : ℝ) (hh : 10 ≤ h K) (hx : |x-c| ≤ 6) :
    ∑ r ∈ grid (P K), hat (h K * (x - a K c r)) = 1 := by
  have hp : 0 < h K := by linarith
  have hy : |h K * (x-c) / Real.pi| ≤ 2*h K := by
    rw [abs_div, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos hp,
        div_le_iff₀ Real.pi_pos]
    calc
      _ ≤ h K * 6 := mul_le_mul_of_nonneg_left hx hp.le
      _ ≤ 2*h K * Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨hl, hu⟩ := hat_grid_neighbors K _ hh hy
  simp_rw [hat_grid_normalize K c x _ hp]
  exact hat_unit_partition _ _ hl hu

theorem a_center_bound (K : ℕ) (ε c : ℝ) (r : ℤ) (hh : 0 < h K)
    (hp : (P K : ℝ) ≤ 22*h K)
    (hr : |(r : ℝ)| ≤ R K ε * (P K : ℝ) / M K ε) :
    |a K c r - c| ≤ 100 * R K ε / M K ε := by
  have hR : 0 ≤ R K ε := Real.rpow_nonneg hh.le _
  have hM : 0 ≤ (M K ε : ℝ) := Nat.cast_nonneg _
  rw [a, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]
  calc
    _ ≤ (R K ε * (22*h K) / M K ε) * Real.pi / h K := by
      apply div_le_div_of_nonneg_right _ hh.le
      apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
      exact hr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hR) hM)
    _ = (22 * Real.pi) * R K ε / M K ε := by
      rw [div_mul_eq_mul_div, div_right_comm]
      congr 1
      rw [div_eq_iff hh.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hR) hM

end V17
end
end SourceHat

section SourceExpand
open Finset
open scoped Classical
noncomputable section
namespace V17

def atom (G : ℂ → ℂ) (K j : ℕ) (x : X K) (l : ℝ) (z : ℂ) : ℂ :=
  (ordZ G K x z : ℂ) * (((bump K j z * cut (l*z.im) : ℝ) : ℂ) *
    Complex.exp (Complex.I * l * z))

lemma window_eq {G : ℂ → ℂ} {K j : ℕ} {x : X K} {s : Finset ℂ} {l : ℝ}
    (hh : 1 ≤ h K) (hs : covers G K x s) (hl : baseL K ≤ l) :
    Am17.window G K l j x = ∑ z ∈ s, atom G K j x l z := by
  change ∑ᶠ z ∈ roots G K x l, atom G K j x l z = _
  apply finsum_cond_eq_sum_of_cond_iff
  intro z hz
  rw [hs z]
  have h₁ : 0 < baseL K := by unfold baseL; linarith
  have h₂ : 0 < l := h₁.trans_le hl
  have hc : |l*z.im| ≤ 2 := by
    by_contra! h
    have h0 : cut (l*z.im) = 0 := by
      rw [cut,ite_eq_right (by linarith : ¬ |l*z.im| ≤ 1),ite_eq_right (by linarith : ¬ |l*z.im| < 2)]
    exact hz (by simp [atom,h0])
  have hc' : |baseL K*z.im| ≤ 2 := by
    refine le_trans ?_ hc
    rw [abs_mul,abs_mul,abs_of_pos h₁,abs_of_pos h₂]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  simp only [roots,Set.mem_ofPred_eq,hc,hc',true_and]

lemma exp_decompose (l : ℝ) (z : ℂ) :
    Complex.exp (Complex.I*l*z) = (Real.exp (-(l*z.im)) : ℂ) * e (l*z.re) := by
  rw [e,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  conv_lhs => rw [← Complex.re_add_im z]
  linear_combination ((l:ℂ)*z.im) * Complex.I_sq

lemma hat_sum_atom {K j : ℕ} (hh : 10 ≤ h K) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 6)
    (G : ℂ → ℂ) (x : X K) (l : ℝ) (z : ℂ) :
    atom G K j x l z = ∑ r ∈ grid (P K),
      (hw K (a K (center K j) r) z : ℂ) * atom G K j x l z := by
  by_cases hz : |z.re - center K j| ≤ 6
  · rw [← sum_mul,← Complex.ofReal_sum]
    unfold hw
    rw [hat_partition K (center K j) z.re hh hz,Complex.ofReal_one,one_mul]
  · have hzero : bump K j z = 0 := by
      unfold bump
      dsimp only
      rw [ite_eq_right]
      rw [abs_div,abs_of_pos (by linarith : 0 < lam K),div_lt_iff₀ (by linarith : 0 < lam K)]
      linarith
    simp [atom,hzero]

lemma sum_atom {K j : ℕ} (hh : 10 ≤ h K) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 6)
    (G : ℂ → ℂ) (x : X K) (l : ℝ) (s : Finset ℂ) :
    ∑ z ∈ s, atom G K j x l z = ∑ r ∈ grid (P K),
      ∑ z ∈ cell s K (a K (center K j) r),
        (hw K (a K (center K j) r) z : ℂ) * atom G K j x l z := by
  conv_lhs => arg 2; ext z; rw [hat_sum_atom hh hlo hhi G x l z]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hnot
  have ha : hw K (a K (center K j) r) z = 0 := by
    apply le_antisymm _ (le_max_left _ _)
    by_contra! hd
    exact hnot (mem_filter.mpr ⟨hz, hat_support K (center K j) z.re r hd⟩)
  rw [ha,Complex.ofReal_zero,zero_mul]

end V17
end
end SourceExpand

section SourceAverage
open Finset
open scoped Classical
noncomputable section
namespace V17

def mass (G : ℂ → ℂ) (K j : ℕ) (x : X K) (b : ℝ) (z : ℂ) : ℝ :=
  ordZ G K x z * hw K b z * bump K j z

def rotated (K j : ℕ) (v : ℝ) (z : ℂ) : ℂ :=
  (damp ((2*h K+v)*z.im) : ℂ) * e ((2*h K+v)*z.re) * e (-(v*center K j))

def frozen (K j : ℕ) (v b : ℝ) (z : ℂ) : ℂ :=
  (damp (2*h K*z.im) : ℂ) * e (2*h K*z.re) * e (v*(b-center K j))

def avg (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (x : X K) (s : Finset ℂ)
    (f : ℝ → ℝ → ℂ → ℂ) : ℂ :=
  (∑ r ∈ grid (P K),
    let b := a K (center K j) r
    ∑ z ∈ cell s K b, ∑ l ∈ pairs K ε,
      (mass G K j x b z : ℂ) * f (u K ε l.1 l.2) b z) /
    ((M K ε:ℂ)*P K)

lemma rotated_eq (G : ℂ → ℂ) (K j : ℕ) (x : X K) (v b : ℝ) (z : ℂ) :
    e (-(v*center K j)) * ((hw K b z : ℂ) * atom G K j x (2*h K+v) z) =
      (mass G K j x b z : ℂ) * rotated K j v z := by
  unfold mass rotated atom damp
  rw [exp_decompose]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma post_eq_avg {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {x : X K} {s : Finset ℂ}
    (hh : 10 ≤ h K) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 6) (hs : covers G K x s)
    (hu : ∀ l ∈ pairs K ε, 10 ≤ u K ε l.1 l.2) :
    post G K ε j x = avg G K ε j x s (fun v _ => rotated K j v) := by
  have hpart (l : ℕ × ℕ) (hl : l ∈ pairs K ε) :
      e (-(u K ε l.1 l.2 * center K j)) * Am17.window G K (L K ε l.1 l.2) j x =
        ∑ r ∈ grid (P K), ∑ z ∈ cell s K (a K (center K j) r),
          (mass G K j x (a K (center K j) r) z : ℂ) * rotated K j (u K ε l.1 l.2) z := by
    rw [window_eq (by linarith : 1 ≤ h K) hs (by unfold baseL L; linarith [hu l hl]),
      sum_atom hh hlo hhi, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z hz => rotated_eq G K j x _ _ z
  unfold post avg
  rw [sum_congr rfl hpart, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

lemma avg_factor (m p : ℕ) (d u : ℝ) (x : ℂ) (f : ℕ → ℕ → ℂ) :
    (∑ l ∈ range m ×ˢ range m, (d:ℂ)*((u:ℂ)*x*f l.1 l.2)) / ((m:ℂ)*p) =
      (∑ i ∈ range m, ∑ k ∈ range m, f i k) / ((p:ℂ)*m) * (((d*u:ℝ):ℂ)*x) := by
  rw [← mul_sum,← mul_sum,sum_product,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 500000 in
lemma avg_frozen {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {x : X K} {s : Finset ℂ}
    (hker : ∀ r, (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r =
      (∑ i ∈ range (M K ε), ∑ k ∈ range (M K ε),
        e (u K ε i k * (a K (center K j) r - center K j))) / ((P K : ℂ) * M K ε)) :
    avg G K ε j x s (frozen K j) =
      ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r *
        wave G K j x s (a K (center K j) r) := by
  unfold avg
  rw [sum_div]
  refine sum_congr rfl fun r hr => ?_
  dsimp only
  rw [hker r, wave, mul_sum, sum_div]
  refine sum_congr rfl fun z hz => ?_
  exact avg_factor (M K ε) (P K) (mass G K j x (a K (center K j) r) z)
    (damp (2*h K*z.im)) (e (2*h K*z.re))
    (fun i k => e (u K ε i k * (a K (center K j) r - center K j)))

lemma mass_abs {G : ℂ → ℂ} {K j : ℕ} {x : X K} {b : ℝ} {z : ℂ}
    (hb : bump K j z ∈ Set.Icc (0:ℝ) 1) :
    ‖(mass G K j x b z : ℂ)‖ ≤ (ordZ G K x z : ℝ) := by
  have hw0 : 0 ≤ hw K b z := le_max_left _ _
  have hw1 : hw K b z ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) Real.pi_pos.le))
  have hb0 := hb.1
  rw [Complex.norm_real,Real.norm_eq_abs,mass,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hb.2).trans
    (mul_le_of_le_one_right (by positivity) hw1)

set_option maxHeartbeats 1000000 in
lemma avg_dist {G : ℂ → ℂ} {K j : ℕ} {ε D : ℝ} {x : X K} {s : Finset ℂ}
    (hb : ∀ z, bump K j z ∈ Set.Icc (0:ℝ) 1)
    (_hD : 0 ≤ D) {f g : ℝ → ℝ → ℂ → ℂ}
    (hd : ∀ r ∈ grid (P K), ∀ z ∈ cell s K (a K (center K j) r), ∀ l ∈ pairs K ε,
      ‖f (u K ε l.1 l.2) (a K (center K j) r) z -
        g (u K ε l.1 l.2) (a K (center K j) r) z‖ ≤ D) :
    ‖avg G K ε j x s f - avg G K ε j x s g‖ ≤
      (((M K ε:ℝ)^2 * D) * (∑ r ∈ grid (P K), countZ G K x s (a K (center K j) r))) /
        ((M K ε:ℝ) * P K) := by
  unfold avg
  rw [← sub_div,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  dsimp only
  rw [countZ,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ pairs K ε, (ordZ G K x z : ℝ)*D := by
      refine sum_le_sum fun l hl => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (mass_abs (hb z)) (hd r hr z hz l hl) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, pairs, card_product,card_range]
      push_cast
      ring

end V17
end
end SourceAverage

section SourceCount
open MeasureTheory Filter Metric
open scoped Classical

namespace V17

lemma jBound_eventually (C : ℝ) :
    ∀ᶠ K in atTop,
    4 * (1 + (Real.log (5/4))⁻¹ ^ 2 * ((Real.log (h K)) ^ 2 + C + C)) ≤
      cellScale K ^ 2 := by
  have ht : Tendsto cellScale atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp h_tendsto)
  filter_upwards [ht.eventually_ge_atTop (4*(1+3*(Real.log (5/4))⁻¹ ^ 2)),
    ht.eventually_ge_atTop C, ht.eventually_ge_atTop 1] with K h₁ h₂ h₃
  change 4 * (1 + (Real.log (5/4))⁻¹ ^ 2 * (cellScale K + C + C)) ≤ _
  calc
    _ ≤ 4 * (cellScale K + (Real.log (5/4))⁻¹ ^ 2 * (cellScale K + cellScale K + cellScale K)) := by
      gcongr
    _ = (4*(1+3*(Real.log (5/4))⁻¹ ^ 2)) * cellScale K := by ring
    _ ≤ _ := by rw [sq (cellScale K)]; exact mul_le_mul_of_nonneg_right h₁ (by linarith)

lemma shift_rescale {b : ℝ} {z : ℂ} {a r : ℝ} (ha : 0 < a)
    (hz : z ∈ closedBall (b:ℂ) (r/a)) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ (b:ℂ) + w / (a:ℂ) = z := by
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ ha] at hz
  refine ⟨(z-b)*(a:ℂ),?_,?_⟩
  · simpa [norm_mul,Real.norm_eq_abs, abs_of_pos ha] using hz
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast ha.ne')]; ring

set_option maxHeartbeats 1000000 in
lemma countGoal_eventually {G : ℂ → ℂ} (hG : LG G) (ε C : ℝ) (hC : 0 < C) :
    ∀ᶠ K in atTop, ∀ b, inZone K b → WholeGoal G K ε C b → CountGoal G K ε b := by
  let A := C * 10000 + 32
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [F_local, theta_local G hG, eventually_ge_atTop 1, h_tendsto.eventually_ge_atTop 1,
    jBound_eventually A] with K hF hθ hK hh hJ
  intro b hb hwhole
  let f : Ω K → ℂ → ℂ := fun y w => F G K (draw K ε y) ((b:ℂ) + w/(h K:ℂ))
  have hf (y : Ω K) (w : ℂ) (hw : ‖w‖ ≤ 7) :
      AnalyticAt ℂ (F G K (draw K ε y)) ((b:ℂ) + w/(h K:ℂ)) ∧ AnalyticAt ℂ (f y) w :=
    (hF b hb.1 hb.2 w hw G (draw K ε y)).1 (hθ b hb.1 hb.2 w hw).1
  obtain ⟨V,hm,hv,hbound,hi,hv2⟩ := exists_disk_majorant (law K) f (C := C*h K)
    (fun w _ => jsF_measurable G K ε _) (fun y w hw => (hf y w hw).2)
    (fun w hw => (hwhole w hw).1) (fun w hw => (hwhole w hw).2)
  let n := fun y => max 0 (-Real.log ‖F G K (draw K ε y) b‖)
  have hn : Measurable n := measurable_const.max (jsF_measurable G K ε b).norm.log.neg
  obtain ⟨hni,hn2⟩ := jsF_logNeg_sq G K ε b hK
  have hh0 : 0 < h K := by linarith
  obtain ⟨hjm,hji,hj2⟩ := jBound_int (a := h K) (C := A) hh hA hm hn hi hni
    (hv2.trans (by unfold A; linarith)) (hn2.trans (by unfold A; linarith))
  refine ⟨_,hjm,fun y => jBound_one hh (hv y) (le_max_left _ _),hji,hj2.trans hJ,?_⟩
  filter_upwards [jsF_ae_ne_zero G K ε b hK] with y hy
  intro s hs
  have han : AnalyticOnNhd ℂ (F G K (draw K ε y)) (closedBall (b:ℂ) (6/h K)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := shift_rescale hh0 hz
    exact (hf y w (by linarith)).1
  have hbu : ∀ z ∈ sphere (b:ℂ) (5/h K), ‖F G K (draw K ε y) z‖ ≤ V y := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := shift_rescale hh0 (sphere_subset_closedBall hz)
    exact hbound y w (by linarith)
  exact (countZ_le hh hs han (norm_pos_iff.mpr hy) (hv y) hbu).trans
    (le_add_of_nonneg_left zero_le_one)

end V17
end SourceCount

section SourceDet
noncomputable section
open Finset
open scoped Classical
namespace V17

def weightSum (K : ℕ) (ε : ℝ) (f : ℤ → ℂ) :=
  ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r * f r

lemma ideal_norm_le (G : ℂ → ℂ) (K : ℕ) (c : ℝ) (v : ℂ) :
    ‖ideal G K c v‖ ≤ 1 := by
  rw [ideal,norm_mul,norm_neg,e,Complex.norm_exp_I_mul_ofReal,norm_div,norm_star,one_mul]
  by_cases hv : v = 0
  · simp [hv]
  rw [div_self (norm_ne_zero_iff.mpr hv)]

lemma wave_norm_le (G : ℂ → ℂ) (K j : ℕ) (x : X K) (s : Finset ℂ) (b : ℝ) :
    ‖wave G K j x s b‖ ≤ 10 * countZ G K x s b := by
  unfold wave countZ
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  change ‖((mass G K j x b z * damp (2*h K*z.im) : ℝ):ℂ)*e (2*h K*z.re)‖ ≤ _
  rw [norm_mul,e,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.ofReal_mul,norm_mul,
    Complex.norm_real (damp _),Real.norm_eq_abs,mul_comm 10]
  exact mul_le_mul (mass_abs (bump_mem K j z)) (damp_abs_le _) (abs_nonneg _) (by positivity)

lemma weightSum_error {K : ℕ} {ε : ℝ} (p : ParamBounds K ε)
    {f g : ℤ → ℂ} (S : Finset ℤ) (J : ℤ → ℝ)
    (hgood : ∀ r ∈ grid (P K), r ∉ S → ‖f r - g r‖ ≤ 1/100000)
    (hbad : ∀ r ∈ grid (P K), r ∈ S → ‖f r - g r‖ ≤ 11*J r) :
    ‖weightSum K ε f - weightSum K ε g‖ ≤
      1/100000 + 11 * ∑ r ∈ (grid (P K)).filter (· ∈ S), wt (P K) (M K ε) r * J r := by
  let w := wt (P K) (M K ε)
  have hsum : (∑ r ∈ grid (P K), w r * (1/100000)) = 1/100000 := by
    rw [← sum_mul, sum_wt p.M_pos p.grid_lt,one_mul]
  unfold weightSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ grid (P K), (w r * (1/100000) + 11 * (if r ∈ S then w r * J r else 0)) := by
      refine sum_le_sum fun r hr => ?_
      have hw : 0 ≤ w r := grid_wt_nonneg _ _ _
      rw [← mul_sub, norm_mul, norm_mul, grid_zed_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hw]
      by_cases h : r ∈ S
      · rw [ite_eq_left h]
        have hm := mul_le_mul_of_nonneg_left (hbad r hr h) hw
        change w r * _ ≤ _
        linarith
      rw [ite_eq_right h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (hgood r hr h) hw
    _ = _ := by rw [sum_add_distrib, hsum,← mul_sum, sum_filter]

lemma post_close {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {x : X K} {s : Finset ℂ}
    (p : ParamBounds K ε) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 6)
    (hu : ∀ l ∈ pairs K ε, 10 ≤ u K ε l.1 l.2 ∧ u K ε l.1 l.2 ≤ M K ε)
    (hs : covers G K x s) (J : ℤ → ℝ)
    (hJ : ∀ r ∈ grid (P K), countZ G K x s (loc K j r) ≤ J r) :
    ‖post G K ε j x - weightSum K ε (fun r => wave G K j x s (loc K j r))‖ ≤
      loss K ε * ∑ r ∈ grid (P K), J r := by
  have hh : 10 ≤ h K := by linarith [p.h_ge]
  have h0 : 0 < h K := by linarith
  rw [post_eq_avg hh hlo hhi hs (fun l hl => (hu l hl).1)]
  have hf := avg_frozen (G := G) (j := j) (x := x) (s := s)
    (grid_wt_mul_zed_eq_sum_u h0.ne' ε (center K j))
  change ‖_ - ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r *
    wave G K j x s (a K (center K j) r)‖ ≤ _
  rw [← hf]
  refine (avg_dist (bump_mem K j) (D := 200 * M K ε / h K) (by positivity) ?_).trans ?_
  · intro r hr z hz l hl
    obtain ⟨hzs,hzb⟩ := mem_filter.mp hz
    exact freeze_root hh (hu l hl).1 (hu l hl).2 p.M_le_h (((hs z).mp hzs).2.2.1) hzb
  have hm : 0 < (M K ε : ℝ) := by exact_mod_cast p.M_pos
  have hp : 0 < (P K : ℝ) := by linarith [p.P_lo]
  calc
    _ = loss K ε * (∑ r ∈ grid (P K), countZ G K x s (loc K j r)) := by
      unfold loss loc
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hJ) (by unfold loss; positivity)

set_option maxHeartbeats 1000000 in
lemma post_large {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {y : Ω K} {s : Finset ℂ}
    (p : ParamBounds K ε) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 6)
    (hu : ∀ l ∈ pairs K ε, 10 ≤ u K ε l.1 l.2 ∧ u K ε l.1 l.2 ≤ M K ε)
    (hs : covers G K (draw K ε y) s) (hy : y ∈ bandEvent K ε (center K j))
    (S : Finset ℤ) (J : ℤ → ℝ) (h1 : ∀ r ∈ grid (P K), 1 ≤ J r)
    (hJ : ∀ r ∈ grid (P K), countZ G K (draw K ε y) s (loc K j r) ≤ J r)
    (hgood : ∀ r ∈ grid (P K), r ∉ S → central K ε r ∧
      near G K (draw K ε y) (loc K j r) (bandValue K ε (center K j) r y) tol)
    (hwave : ∀ r ∈ grid (P K), central K ε r → WaveGoal G K ε j r)
    (hloss : (∑ r ∈ (grid (P K)).filter (· ∈ S), wt (P K) (M K ε) r * J r) +
      loss K ε * (∑ r ∈ grid (P K), J r) ≤ 1/100000) :
    1/10000 ≤ ‖post G K ε j (draw K ε y)‖ := by
  let f := fun r => wave G K j (draw K ε y) s (loc K j r)
  let g := fun r => ideal G K (center K j) (bandValue K ε (center K j) r y)
  have hB : 0 < B K ε := by
    have hR : 0 < R K ε := by linarith [p.R_ge]
    unfold B
    positivity
  have hmain : 1/3200 ≤ ‖weightSum K ε g‖ :=
    ideal_phase_lower G K ε (center K j) _ _ hB hy (fun _ _ => grid_wt_nonneg _ _ _)
      (fun _ _ => grid_zed_norm _ _ _) (sum_wt p.M_pos p.grid_lt)
      (sum_wt_mul_zed p.M_pos p.grid_lt) (sum_wt_mul_zed_sq p.M_pos p.grid_lt)
  have hfail (r) (hr : r ∈ grid (P K)) (_ : r ∈ S) : ‖f r - g r‖ ≤ 11*J r := by
    have hff : ‖f r‖ ≤ 10 * J r :=
      (wave_norm_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hJ r hr) (by norm_num))
    have hgg : ‖g r‖ ≤ 1 := ideal_norm_le _ _ _ _
    exact (norm_sub_le _ _).trans (by linarith [h1 r hr])
  have hg := weightSum_error (f := f) (g := g) p S J (fun r hr h =>
    hwave r hr (hgood r hr h).1 y hy s hs (hgood r hr h).2) hfail
  have hpost := post_close p hlo hhi hu hs J hJ
  have hfg := (abs_le.mp (abs_norm_sub_norm_le (weightSum K ε f) (weightSum K ε g))).1
  have hpf := (abs_le.mp (abs_norm_sub_norm_le (post G K ε j (draw K ε y)) (weightSum K ε f))).1
  have hnn : 0 ≤ loss K ε * (∑ r ∈ grid (P K), J r) := by
    have hh : 0 < h K := by linarith [p.h_ge]
    refine mul_nonneg (by unfold loss; positivity) (sum_nonneg fun r hr => ?_)
    exact zero_le_one.trans (h1 r hr)
  change ‖_ - weightSum K ε f‖ ≤ _ at hpost
  linarith only [hmain,hg,hpost,hfg,hpf,hnn,hloss]

end V17
end
end SourceDet

section Sourcegeo
-- BEGIN AVGeo
noncomputable section
open Filter Finset
namespace V17

variable {K j : ℕ} {ε : ℝ} {r : ℤ}

lemma geo_lam_eq (hk : 0 < K) : lam K = 2 * Real.sqrt (2 * Real.pi) := by
  unfold lam len t
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity)]

lemma geo_lam_bounds (hk : 0 < K) : 4 ≤ lam K ∧ lam K ≤ 6 := by
  rw [geo_lam_eq hk]
  have hlo : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc
      _ = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hhi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    calc
      _ ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      _ = _ := Real.sqrt_sq (by norm_num)
  constructor <;> linarith

lemma geo_center_bounds (hk : 1000 ≤ K) (hj : inner K j) :
    t K + 6 ≤ center K j ∧ center K j ≤ t K + (K : ℝ) / 10 := by
  obtain ⟨hl, hu⟩ := geo_lam_bounds (K := K) (by omega)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have hj2 : 100 * (j : ℝ) ≤ K := by exact_mod_cast hj.2
  have hk' : (1000 : ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 ≤ (j : ℝ) + 1 / 2 := by positivity
  unfold center
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hp]
  · linarith [mul_le_mul_of_nonneg_left hu hp]

lemma geo_grid_shift {c : ℝ} (hk : 1000 ≤ K) (hr : r ∈ grid (P K)) :
    |a K c r - c| ≤ 50 := by
  have hk' : (1000 : ℝ) ≤ K := by exact_mod_cast hk
  have hh : 1 ≤ h K := (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < K)).mpr
    (by linarith [Real.exp_one_lt_three])
  have hh0 : 0 < h K := by linarith
  have hp := (params_P_delta hh).2.1
  have hr' : |(r : ℝ)| ≤ 11 * h K := by
    simp only [grid, mem_Ico, P] at hr
    have hlo : -((P K : ℤ)) ≤ 2 * r := by unfold P; omega
    have hhi : 2 * r ≤ (P K : ℤ) := by unfold P; omega
    have hlo' : -((P K : ℝ)) ≤ 2 * (r : ℝ) := by exact_mod_cast hlo
    have hhi' : 2 * (r : ℝ) ≤ (P K : ℝ) := by exact_mod_cast hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [a, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos hh0, div_le_iff₀ hh0]
  calc
    _ ≤ 11 * h K * 4 :=
      mul_le_mul hr' Real.pi_lt_four.le Real.pi_pos.le (by positivity)
    _ ≤ _ := by linarith

lemma geo_grid_bounds (hk : 1000 ≤ K) (hj : inner K j) (hr : r ∈ grid (P K)) :
    center K j ∈ Set.Icc (t K - 100) (t K + (K : ℝ) / 4) ∧
    a K (center K j) r ∈ Set.Icc (t K - 100) (t K + (K : ℝ) / 4) ∧
    |a K (center K j) r - center K j| ≤ 50 := by
  obtain ⟨hl, hu⟩ := geo_center_bounds hk hj
  have hd := geo_grid_shift (c := center K j) hk hr
  obtain ⟨hdl, hdu⟩ := abs_le.mp hd
  have hk' : (1000 : ℝ) ≤ K := by exact_mod_cast hk
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hd⟩

lemma ParamBounds.geo_K_ge (p : ParamBounds K ε) : 1000 ≤ K := by
  have hm : 100 ≤ M K ε := by exact_mod_cast (params_M_floor p.R_ge).1
  calc
    1000 ≤ 100 ^ 2 := by norm_num
    _ ≤ M K ε ^ 2 := Nat.pow_le_pow_left hm 2
    _ ≤ K := p.M_sq

lemma ParamBounds.geo_lam (p : ParamBounds K ε) : 4 ≤ lam K ∧ lam K ≤ 6 :=
  geo_lam_bounds (lt_of_lt_of_le (by norm_num) p.geo_K_ge)

lemma ParamBounds.geo_grid (p : ParamBounds K ε) (hj : inner K j) (hr : r ∈ grid (P K)) :
    center K j ∈ Set.Icc (t K - 100) (t K + (K : ℝ) / 4) ∧
    a K (center K j) r ∈ Set.Icc (t K - 100) (t K + (K : ℝ) / 4) ∧
    |a K (center K j) r - center K j| ≤ 50 :=
  geo_grid_bounds p.geo_K_ge hj hr

lemma ParamBounds.geo_u (p : ParamBounds K ε) {i k : ℕ}
    (hi : i < M K ε) (hk : k < M K ε) :
    10 ≤ u K ε i k ∧ u K ε i k ≤ (M K ε : ℝ) := by
  have hm := (params_M_floor p.R_ge).1
  have hi' : (i : ℝ) < M K ε := by exact_mod_cast hi
  have hk' : (k : ℝ) < M K ε := by exact_mod_cast hk
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hf : 0 ≤ 4 * (M K ε : ℝ) + i - k := by linarith
  unfold u
  constructor
  · linarith [mul_le_mul_of_nonneg_left p.delta_lo hf]
  · linarith [mul_le_mul_of_nonneg_left p.delta_hi hf]

lemma ParamBounds.geo_pair (p : ParamBounds K ε) {l : ℕ × ℕ} (hl : l ∈ pairs K ε) :
    10 ≤ u K ε l.1 l.2 ∧ u K ε l.1 l.2 ≤ (M K ε : ℝ) := by
  simp only [pairs, mem_product, mem_range] at hl
  exact p.geo_u hl.1 hl.2

lemma geo_central_shift {c : ℝ} (hh : 1 ≤ h K) (hR : 2 ≤ R K ε)
    (hc : central K ε r) : |a K c r - c| ≤ 200 / R K ε ^ 19 := by
  have hm := params_M_floor hR
  have hm0 : 0 < (M K ε : ℝ) := by linarith only [hm.1]
  have hr0 : 0 < R K ε := by linarith
  have hh0 : 0 < h K := by linarith
  have hrad : |(r : ℝ)| * (R K ε ^ 20 / 2) ≤ R K ε * (22 * h K) := by
    calc
      _ ≤ |(r : ℝ)| * (M K ε : ℝ) := mul_le_mul_of_nonneg_left hm.2.1 (abs_nonneg _)
      _ ≤ R K ε * P K := (le_div_iff₀ hm0).mp hc
      _ ≤ _ := mul_le_mul_of_nonneg_left (params_P_delta hh).2.1 hr0.le
  have hrad' : |(r : ℝ)| * R K ε ^ 19 ≤ 44 * h K := by
    apply le_of_mul_le_mul_left _ hr0
    linear_combination 2 * hrad
  rw [a, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos hh0, div_le_div_iff₀ hh0 (pow_pos hr0 19), mul_right_comm]
  calc
    _ ≤ 44 * h K * 4 :=
      mul_le_mul hrad' Real.pi_lt_four.le Real.pi_pos.le (by positivity)
    _ ≤ _ := by linarith

lemma ParamBounds.geo_central (p : ParamBounds K ε) {c : ℝ} (hc : central K ε r) :
    |a K c r - c| ≤ 200 / R K ε ^ 19 :=
  geo_central_shift (by linarith only [p.h_ge]) p.R_ge hc

lemma geo_inside_of_close {b : ℝ} (hk : 1000 ≤ K) (hj : inner K j)
    (hb : |b - center K j| ≤ 1) :
    t K + 1 ≤ b ∧ b ≤ t K + len K - 1 := by
  have hk' : (1000 : ℝ) ≤ K := by exact_mod_cast hk
  have hlam := (geo_lam_bounds (K := K) (by omega)).1
  have hlen : 4 * (K : ℝ) ≤ len K :=
    (le_div_iff₀ (by linarith : 0 < (K : ℝ))).mp hlam
  obtain ⟨hl, hu⟩ := geo_center_bounds hk hj
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  constructor <;> linarith

lemma eventually_geo_small (he : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ K in atTop, 4 / h K ≤ d ∧
      ∀ (c : ℝ) (r : ℤ), central K ε r → |a K c r - c| ≤ d := by
  filter_upwards [h_tendsto.eventually_ge_atTop 1, h_tendsto.eventually_ge_atTop (4 / d),
    (R_tendsto he).eventually_ge_atTop 2, (R_tendsto he).eventually_ge_atTop (200 / d)]
    with K hh hh' hR hR'
  have h0 : 0 < h K := by linarith
  have hr0 : 0 < R K ε := by linarith
  constructor
  · rw [div_le_iff₀ h0, mul_comm]
    exact (div_le_iff₀ hd).mp hh'
  intro c r hc
  refine (geo_central_shift hh hR hc).trans ?_
  have hr19 : R K ε ≤ R K ε ^ 19 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ R K ε by linarith)
      (show 1 ≤ (19 : ℕ) by decide)
  rw [div_le_iff₀ (pow_pos hr0 19), mul_comm]
  exact (div_le_iff₀ hd).mp (hR'.trans hr19)

lemma eventually_geo_central (he : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ K in atTop, ∀ j : ℕ, inner K j → ∀ r : ℤ, central K ε r →
      |a K (center K j) r - center K j| ≤ d ∧ 4 / h K ≤ d ∧
      t K + 1 ≤ a K (center K j) r ∧ a K (center K j) r ≤ t K + len K - 1 := by
  filter_upwards [eventually_ge_atTop 1000, eventually_geo_small he (lt_min hd zero_lt_one)]
    with K hk hs
  intro j hj r hc
  have hshift := hs.2 (center K j) r hc
  exact ⟨hshift.trans (min_le_left _ _), hs.1.trans (min_le_left _ _),
    geo_inside_of_close hk hj (hshift.trans (min_le_right _ _))⟩

end V17
end
end Sourcegeo
