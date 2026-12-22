import Mathlib

-- Adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2),
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Source modules: OAI/NumberTheory/RankCircuits/Window/Echo/{Approx,Angle,Sparse,Pair}.lean;
-- adapted to standalone Mathlib 4.36 and target theorem Conjectures.Bsd.ClosureSupRcExistsPair.

noncomputable section

namespace ClosureSupRcExistsPairAux

open Filter MeasureTheory Real UnitAddTorus
open scoped Topology

/-! ### Quantitative Kronecker approximation on `UnitAddTorus d` -/

section Approx

variable {d : Type*} [Fintype d]

private lemma mFourier_apply_add (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private lemma coboundary {p : C(UnitAddTorus d, ℂ)}
    (hp : p ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∃ F : Finset (d → ℤ), ∀ x y : UnitAddTorus d,
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ g : C(UnitAddTorus d, ℂ), ∀ z, p (z + y) - p z = g (z + x) - g z := by
  classical
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨n, rfl⟩ := h
    refine ⟨{n}, fun x y h => ?_⟩
    by_cases hx : mFourier n x = 1
    · exact ⟨0, by simp [mFourier_apply_add, h n (by simp) hx]⟩
    refine ⟨((mFourier n y - 1) / (mFourier n x - 1)) • mFourier n, fun z => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mFourier_apply_add]
    field_simp [sub_ne_zero.mpr hx]
  | zero => exact ⟨∅, fun _ _ _ => ⟨0, by simp⟩⟩
  | add p q _ _ ih jh =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨H, hH⟩ := jh
    refine ⟨F ∪ H, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y (fun n hn => h n (Finset.mem_union_left _ hn))
    obtain ⟨g, hg⟩ := hH x y (fun n hn => h n (Finset.mem_union_right _ hn))
    refine ⟨f + g, fun z => ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination hf z + hg z
  | smul a p _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y h
    exact ⟨a • f, fun z => by simp only [ContinuousMap.smul_apply, ← smul_sub, hf]⟩

private lemma some_step (f : C(UnitAddTorus d, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : UnitAddTorus d,
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, (f (k • x + y)).re < (f (k • x)).re + ε := by
  have hmem : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  have herr (z : UnitAddTorus d) : |(f z).re - (p z).re| < ε / 3 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt
      (by rw [← dist_eq_norm]
          exact (ContinuousMap.dist_apply_le_dist z).trans_lt hp')
  obtain ⟨F, hF⟩ := coboundary hp
  refine ⟨F, fun x y h => ?_⟩
  obtain ⟨g, hg⟩ := hF x y h
  let r (k : ℤ) := (g (k • x)).re
  have hr : BddAbove (Set.range r) :=
    ⟨‖g‖, Set.forall_mem_range.mpr fun k =>
      (Complex.re_le_norm _).trans (g.norm_coe_le_norm _)⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty r)
    (sub_lt_self _ (show 0 < ε / 3 by positivity))
  refine ⟨k, ?_⟩
  have hk' := le_csSup hr (Set.mem_range_self (k + 1))
  simp only [r, add_smul, one_smul] at hk hk'
  have hstep := congrArg Complex.re (hg (k • x))
  simp only [Complex.sub_re] at hstep
  linarith only [hk, hk', hstep, abs_lt.mp (herr (k • x)), abs_lt.mp (herr (k • x + y))]

private lemma approx_gen {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : UnitAddTorus d,
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, dist (k • x) y < ε := by
  classical
  obtain ⟨s, -, hs, hcov⟩ := (isCompact_univ (X := UnitAddTorus d)).finite_cover_balls
    (show 0 < ε / 3 by positivity)
  let f (t : Finset (UnitAddTorus d)) : C(UnitAddTorus d, ℂ) :=
    ⟨fun z => Metric.infDist z ↑t,
     Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  choose F hF using fun t => some_step (f t) (show 0 < ε / 3 by positivity)
  refine ⟨hs.toFinset.powerset.biUnion F, fun x y h => ?_⟩
  let t := hs.toFinset.filter fun z => ∃ k : ℤ, dist (k • x) z < ε / 3
  have ht := Finset.mem_powerset.mpr (show t ⊆ hs.toFinset from Finset.filter_subset _ _)
  obtain ⟨k, hk⟩ := hF t x y (fun n hn => h n (Finset.mem_biUnion.mpr ⟨t, ht, hn⟩))
  change Metric.infDist (k • x + y) ↑t < Metric.infDist (k • x) ↑t + ε / 3 at hk
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (k • x)))
  have hz'' : z ∈ (t : Set (UnitAddTorus d)) :=
    Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hz, k, hz'⟩
  have hlt : Metric.infDist (k • x + y) ↑t < ε / 3 + ε / 3 :=
    hk.trans (add_lt_add_left ((Metric.infDist_le_dist_of_mem hz'').trans_lt hz') _)
  obtain ⟨w, hw, hw'⟩ := (Metric.infDist_lt_iff ⟨z, hz''⟩).mp hlt
  obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨l - k, ?_⟩
  rw [← dist_add_left (k • x), sub_smul, add_sub_cancel]
  linarith only [hl, hw', dist_triangle_right (l • x) (k • x + y) w]

end Approx

/-! ### Prime logarithms and Niven trace-angle irrationality -/

private def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

private lemma logp_pos (p : Nat.Primes) : 0 < logp p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private lemma half_le_logp (p : Nat.Primes) : (1 / 2 : ℝ) ≤ logp p := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  exact hlog2.trans (Real.log_le_log (by norm_num) hp2)

private lemma finite_logp_le (T : ℝ) : {p : Nat.Primes | logp p ≤ T}.Finite := by
  refine ((Set.finite_le_nat ⌊Real.exp T⌋₊).preimage
    (fun _ _ _ _ h => Subtype.ext h)).subset ?_
  intro p hp
  change p.val ≤ ⌊Real.exp T⌋₊
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hle : (p.val : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log hp_pos]
    exact Real.exp_le_exp.mpr hp
  exact Nat.le_floor hle

private structure TraceAngle (p : Nat.Primes) (θ : ℝ) : Prop where
  large : 4 < p.val
  mem : θ ∈ Set.Icc 0 π
  integral : ∃ a : ℤ, 2 * √(p.val : ℝ) * cos θ = a

private lemma TraceAngle.irrational {p : Nat.Primes} {θ : ℝ}
    (h : TraceAngle p θ) (hn : θ ≠ π / 2) : Irrational (θ / π) := by
  rintro ⟨q, hq⟩
  have hi := (isIntegral_two_mul_cos_rat_mul_pi q).pow 2
  rw [hq, div_mul_cancel₀ _ pi_ne_zero] at hi
  have hp : (4 : ℝ) < p.val := by exact_mod_cast h.large
  have hp' : (0 : ℝ) < p.val := by linarith
  obtain ⟨a, ha⟩ := h.integral
  have heq : (2 * cos θ) ^ 2 * p.val = (a : ℝ) ^ 2 := by
    rw [← ha, mul_pow, mul_pow, mul_pow, sq_sqrt hp'.le]
    ring
  obtain ⟨k, hk⟩ := hi.mem_range_ratCast_iff.mp ⟨(a : ℚ) ^ 2 / p.val, by
    push_cast; exact ((eq_div_iff hp'.ne').mpr heq).symm⟩
  rw [← hk, mul_comm] at heq
  have hd : (p.val : ℤ) ∣ a :=
    (Nat.prime_iff_prime_int.mp p.property).dvd_of_dvd_pow (n := 2)
      ⟨k, by exact_mod_cast heq.symm⟩
  have hb : |(a : ℝ)| < p.val :=
    calc
      |(a : ℝ)| ≤ 2 * √(p.val : ℝ) := by
        rw [← ha, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      _ < p.val := by nlinarith [sq_sqrt hp'.le]
  have hd' : (p.val : ℤ) ∣ |a| := by
    rcases abs_cases a with h' | h' <;> simp [h'.1, hd]
  have ha0 : a = 0 := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg a) (by exact_mod_cast hb) hd')
  rw [ha0, Int.cast_zero] at ha
  apply hn
  apply injOn_cos h.mem ⟨by positivity, by linarith [pi_pos]⟩
  rw [cos_pi_div_two]
  exact (mul_eq_zero.mp ha).resolve_left (by positivity)

private lemma TraceAngle.even_of_relation {p : Nat.Primes} {θ : ℝ}
    (h : TraceAngle p θ) {j k : ℤ} (he : (j : ℝ) + (k : ℝ) * (θ / π) = 0) : Even k := by
  by_cases hk : k = 0
  · simp [hk]
  have hθ : θ = π / 2 := by
    by_contra hn
    refine h.irrational hn ⟨-(j : ℚ) / k, ?_⟩
    push_cast
    exact (div_eq_iff (by exact_mod_cast hk)).mpr (by linarith)
  rw [hθ, show π / 2 / π = 1 / 2 by field_simp] at he
  exact ⟨-j, by exact_mod_cast (show (k : ℝ) = -j + -j by linarith)⟩

/-! ### Rolle separation and reciprocal-summable resonance filter -/

private def tag (A x : ℝ) : Bool := by
  classical
  exact decide (∃ u, 0 < u ∧ u < x ∧ sin u = A * cos u)

private lemma tag_sep {A B x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (hlt : x < y)
    (ht : tag A x = tag A y)
    (he : exp (A * x + B) * cos x = exp (A * y + B) * cos y) : False := by
  have hd (z : ℝ) : HasDerivAt (fun z => exp (A * z + B) * cos z)
      (exp (A * z + B) * (A * cos z - sin z)) z := by
    convert! ((((hasDerivAt_id' z).const_mul A).add_const B).exp.mul (hasDerivAt_cos z)) using 1
    ring
  obtain ⟨v, ⟨hv, hv'⟩, he'⟩ := exists_hasDerivAt_eq_zero hlt
    (fun z _ => (hd z).continuousAt.continuousWithinAt) he (fun z _ => hd z)
  have h₁ := (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (exp_ne_zero _))).symm
  simp only [tag, decide_eq_decide] at ht
  obtain ⟨u, _hu, hu', h₂⟩ := ht.mpr ⟨v, hx.trans_lt hv, hv', h₁⟩
  have hsin := sin_pos_of_pos_of_lt_pi (x := v - u) (by linarith) (by linarith)
  rw [sin_sub, h₁, h₂] at hsin
  linarith

private def coverWeight (A b : ℝ) (i : ℤ × ℤ × Bool) : ℝ :=
  ((|(i.1 : ℝ)| + 1) / 3) ^ (-(3 : ℝ) / 2) * (exp ((|A| * π - |b| * |(i.2.1 : ℝ)|) / 2) * 1)

private lemma summable_coverWeight {A b : ℝ} (hb : b ≠ 0) : Summable (coverWeight A b) := by
  have h₁ : Summable (fun k : ℤ => ((|(k : ℝ)| + 1) / 3) ^ (-(3 : ℝ) / 2)) := by
    simp_rw [show ∀ k : ℝ, ((|k| + 1) / 3) ^ (-(3 : ℝ) / 2) =
        (|k| + 1) ^ (-(3 : ℝ) / 2) / (3 : ℝ) ^ (-(3 : ℝ) / 2) from
      fun _ => Real.div_rpow (by positivity) (by norm_num) _]
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat := (summable_nat_add_iff 1).mpr
      (summable_nat_rpow.mpr (by norm_num : -(3 : ℝ) / 2 < -1))
    constructor <;> simpa using hnat
  have h₂ : Summable (fun k : ℤ => exp ((|A| * π - |b| * |(k : ℝ)|) / 2)) := by
    have h : Summable (fun n : ℕ => exp ((|A| * π - |b| * n) / 2)) := by
      have ht : exp (-|b| / 2) < 1 := exp_lt_one_iff.mpr (by linarith [abs_pos.mpr hb])
      refine ((summable_geometric_of_lt_one (exp_pos _).le ht).mul_left (exp (|A| * π / 2))).congr ?_
      intro n
      rw [← exp_nat_mul, ← exp_add]
      ring_nf
    simpa [summable_int_iff_summable_nat_and_neg] using h
  have h₃ : Summable (fun _ : Bool => (1 : ℝ)) := (hasSum_fintype _).summable
  have h₄ := h₂.mul_of_nonneg h₃ (fun _ => (exp_pos _).le) (fun _ => zero_le_one)
  have h₅ := h₁.mul_of_nonneg h₄
  apply h₅ <;> intro x <;> simp only [Pi.zero_apply] <;> positivity

private lemma exp_half_logp (p : Nat.Primes) :
    exp (logp p / 2) = √(p.val : ℝ) := by
  rw [Real.exp_half, logp, exp_log (by exact_mod_cast p.property.pos)]

private lemma cover_le {A b x : ℝ} {p : Nat.Primes} {a m : ℤ} (t : Bool)
    (hx : x ∈ Set.Icc 0 π) (ha : 2 * √(p.val : ℝ) * cos x = a)
    (hm : logp p / 2 = A * x + b * m) :
    1 / (p.val : ℝ) ≤ coverWeight A b (a, m, t) := by
  let y := logp p / 2
  have hy : 0 ≤ y := by unfold y; linarith [logp_pos p]
  have h₁ : (|(a : ℝ)| + 1) / 3 ≤ exp y := by
    have habs : |(a : ℝ)| ≤ 2 * exp y := by
      rw [← ha, ← exp_half_logp, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    linarith [one_le_exp_iff.mpr hy]
  have h₂ : |b| * |(m : ℝ)| ≤ y + |A| * π := calc
    |b| * |(m : ℝ)| = |y - A * x| := by rw [← abs_mul]; congr 1; unfold y; linarith
    _ ≤ |y| + |A * x| := abs_sub _ _
    _ ≤ y + |A| * π := by rw [abs_of_nonneg hy, abs_mul, abs_of_nonneg hx.1]; gcongr; exact hx.2
  simp only [coverWeight, mul_one]
  calc
    1 / (p.val : ℝ) = exp (-logp p) := by
      rw [exp_neg, logp, exp_log, one_div]; exact_mod_cast p.property.pos
    _ = exp y ^ (-(3 : ℝ) / 2) * exp (-y / 2) := by
      rw [← exp_mul, ← exp_add]; unfold y; ring_nf
    _ ≤ ((|(a : ℝ)| + 1) / 3) ^ (-(3 : ℝ) / 2) * exp ((|A| * π - |b| * |(m : ℝ)|) / 2) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num))
        (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

private def reciproc (p : Nat.Primes) : ℝ := 1 / (p.val : ℝ)

private lemma recip_nonneg (p : Nat.Primes) : 0 ≤ reciproc p := by unfold reciproc; positivity

private lemma resonant_sparse (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    {A b : ℝ} (hb : b ≠ 0)
    (hr : ∀ p ∈ S, ∃ m : ℤ, logp p / 2 = A * θ p + b * m) :
    Summable (S.indicator reciproc) := by
  choose a ha using fun p : S => (ht p p.property).integral
  choose m hm using fun p : S => hr p p.property
  have he (p : S) :
      exp (A * θ p + b * (m p : ℝ)) * cos (θ p) = (a p : ℝ) / 2 := by
    rw [← hm, exp_half_logp]
    linarith only [ha p]
  let f (p : S) := (a p, m p, tag A (θ p))
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq] at h
    have hx := (ht p p.property).mem
    have hy := (ht q q.property).mem
    have he' := he p
    rw [h.1, h.2.1, ← he] at he'
    rcases lt_trichotomy (θ p) (θ q) with hlt | heq | hgt
    · exact (tag_sep hx.1 hy.2 hlt h.2.2 he').elim
    · have hlog := hm p
      rw [heq, h.2.1, ← hm] at hlog
      have hlog' : exp (logp p) = exp (logp q) := congrArg exp (by linarith only [hlog])
      rw [logp, logp, exp_log (by exact_mod_cast p.val.property.pos),
        exp_log (by exact_mod_cast q.val.property.pos)] at hlog'
      exact Subtype.ext (Subtype.ext (by exact_mod_cast hlog'))
    · exact (tag_sep hy.1 hx.2 hgt h.2.2.symm he'.symm).elim
  rw [← summable_subtype_iff_indicator]
  refine ((summable_coverWeight (A := A) hb).comp_injective hf).of_nonneg_of_le
    (fun p => recip_nonneg p) (fun p => ?_)
  exact cover_le (tag A (θ p)) (ht p p.property).mem (ha p) (hm p)

private def abundant : Filter Nat.Primes where
  sets := {s | Summable (sᶜ.indicator reciproc)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs h
    change Summable (sᶜ.indicator reciproc) at hs
    exact hs.of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p))
      (Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr h) recip_nonneg)
  inter_sets := by
    intro s t hs ht
    change Summable (sᶜ.indicator reciproc) at hs
    refine (hs.add ht).of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p)) ?_
    intro p
    by_cases h : p ∈ s <;> by_cases h' : p ∈ t <;>
      simp [Set.indicator, h, h', recip_nonneg]

private instance : abundant.NeBot := by
  constructor
  intro h
  have hemp : (∅ : Set Nat.Primes) ∈ abundant := by rw [h]; trivial
  change Summable ((∅ : Set Nat.Primes)ᶜ.indicator reciproc) at hemp
  rw [Set.compl_empty, Set.indicator_univ] at hemp
  exact Nat.Primes.not_summable_one_div hemp

private lemma abundant_le_cofinite : abundant ≤ cofinite := by
  intro s (hs : sᶜ.Finite)
  change Summable (sᶜ.indicator reciproc)
  exact summable_of_ne_finset_zero (s := hs.toFinset) (fun p h =>
    Set.indicator_of_notMem (mt hs.mem_toFinset.mpr h) _)

private lemma no_resonance (θ : Nat.Primes → ℝ) {l β : ℝ} (hb : β ≠ 0) :
    ∀ᶠ p in abundant, TraceAngle p (θ p) →
      ∀ m : ℤ, β * logp p + l * (θ p / π) ≠ m := by
  apply resonant_sparse _ θ _ (A := -l / (π * 2 * β))
    (b := 1 / (2 * β)) (by simp [hb])
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rintro p ⟨_, m, hm⟩
    refine ⟨m, ?_⟩
    rw [← hm]
    field_simp; ring
  · intro p h
    exact (Classical.not_imp.mp h).1

/-! ### Pair selection in dimension 3 -/

private def triple (a b c : ℝ) : UnitAddTorus (Fin 3) :=
  ![(a : UnitAddCircle), (b : UnitAddCircle), (c : UnitAddCircle)]

private lemma criterion (k : Fin 3 → ℤ) (a b c : ℝ) :
    mFourier k (triple a b c) = 1 ↔ ∃ m : ℤ, k 0 * a + k 1 * b + k 2 * c = m := by
  simp [mFourier, triple, Fin.prod_univ_succ, ← Complex.exp_add,
    Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  let s := k 0 * a + k 1 * b + k 2 * c
  calc
    _ ↔ (s : ℂ) * (2 * π * Complex.I) = m * (2 * π * Complex.I) := by
      unfold s; push_cast; ring_nf
    _ ↔ (s : ℂ) = m := mul_left_inj' (by simp [pi_ne_zero])
    _ ↔ s = m := by exact_mod_cast Iff.rfl

private lemma resonance {θ : Nat.Primes → ℝ} (k : Fin 3 → ℤ) {p : Nat.Primes}
    (hp : TraceAngle p (θ p)) :
    ∀ᶠ q in abundant, TraceAngle q (θ q) →
      mFourier k (triple (logp q / logp p) (logp q / logp p * (θ p / π)) (θ q / π)) = 1 →
      mFourier k (triple 0 (1 / 2) 0) = 1 := by
  simp_rw [criterion]
  by_cases hz : (k 0 : ℝ) + (k 1 : ℝ) * (θ p / π) = 0
  · obtain ⟨n, hn⟩ := hp.even_of_relation hz
    exact Eventually.of_forall fun _ _ _ => ⟨n, by rw [hn]; push_cast; ring⟩
  · filter_upwards [no_resonance θ (l := k 2)
      (div_ne_zero hz (logp_pos p).ne')] with q hq ht h
    obtain ⟨m, hm⟩ := h
    exact (hq ht m (by rw [← hm]; ring)).elim

private lemma round_lift {n : ℤ} {a b δ : ℝ}
    (h : dist (n • (a : UnitAddCircle)) (b : UnitAddCircle) < δ) :
    ∃ m : ℤ, |n * a - b - m| < δ := by
  rw [← AddCircle.coe_zsmul, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq,
    mul_one, zsmul_eq_mul] at h
  exact ⟨_, h⟩

private lemma cos_close {n j : ℤ} {a b δ : ℝ}
    (h : |n * (a / π) - b - j| < δ) :
    |cos (2 * n.natAbs * a) - cos (2 * π * b)| < 2 * π * δ := by
  have hev : cos (2 * n.natAbs * a) = cos (2 * n * a) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_cases (n : ℝ) with h' | h' <;> simp [h'.1]
  rw [hev, ← cos_add_int_mul_two_pi (2 * π * b) j]
  apply (abs_cos_sub_cos_le _ _).trans_lt
  convert! mul_lt_mul_of_pos_left h (show 0 < 2 * π by positivity) using 1
  nth_rw 3 [← abs_of_pos (show 0 < 2 * π by positivity)]
  rw [← abs_mul]
  congr 1
  field_simp; ring

private lemma gap_close {n m : ℤ} {p q : Nat.Primes} {δ : ℝ}
    (h : |n * (logp q / logp p) - 0 - m| < δ) :
    |2 * m.natAbs * logp p - 2 * n.natAbs * logp q| < 2 * logp p * δ := by
  have heq (a : ℤ) (b : Nat.Primes) : 2 * a.natAbs * logp b = |2 * a * logp b| := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_mul,
      abs_of_pos (logp_pos b), abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [heq, heq, abs_sub_comm]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans_lt
  have hp := logp_pos p
  have hz : 0 < 2 * logp p := by positivity
  convert! mul_lt_mul_of_pos_left h hz using 1
  rw [← abs_of_pos hz, ← abs_mul]
  congr 1
  field_simp; ring

theorem exists_pair {θ : Nat.Primes → ℝ} {S : Set Nat.Primes} (hs : Sᶜ.Finite)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      T < logp p ∧ T < logp q ∧
      |2 * (m : ℝ) * logp p - 2 * (n : ℝ) * logp q| < ε ∧
      |cos (2 * (m : ℝ) * θ p) - (-1)| < ε ∧ |cos (2 * (n : ℝ) * θ q) - 1| < ε := by
  have hlarge : ∀ᶠ p in abundant, p ∈ S ∧ T < logp p := by
    apply abundant_le_cofinite
    filter_upwards [hs, (finite_logp_le T).eventually_cofinite_notMem] with p hp hT
    exact ⟨hp, lt_of_not_ge (show ¬ logp p ≤ T from hT)⟩
  obtain ⟨p, hp, hp'⟩ := hlarge.exists
  obtain ⟨δ, hd, hd₁, hd₂⟩ : ∃ δ : ℝ, 0 < δ ∧
      2 * logp p * δ < min ε 1 ∧ 2 * π * (δ + δ) < min ε 1 := by
    have h₁ : ContinuousAt (fun δ => 2 * logp p * δ) 0 := by fun_prop
    have h₂ : ContinuousAt (fun δ => 2 * π * (δ + δ)) 0 := by fun_prop
    have hnhds : ∀ᶠ δ : ℝ in 𝓝 0, 2 * logp p * δ < min ε 1 ∧ 2 * π * (δ + δ) < min ε 1 :=
      (h₁.eventually (gt_mem_nhds (by simp [he]))).and
        (h₂.eventually (gt_mem_nhds (by simp [he])))
    exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
      (hnhds.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨F, hF⟩ := approx_gen (d := Fin 3) hd
  obtain ⟨q, ⟨hq, hq'⟩, hr⟩ := (hlarge.and
    ((eventually_all_finset F).mpr (fun k _ => resonance k (ht p hp)))).exists
  let t := logp q / logp p
  obtain ⟨n, hn⟩ := hF (triple t (t * (θ p / π)) (θ q / π)) (triple 0 (1 / 2) 0)
    (fun k hk => hr k hk (ht q hq))
  have hn' (i : Fin 3) := (dist_le_pi_dist _ _ i).trans_lt hn
  obtain ⟨m, hm⟩ := round_lift (n := n) (a := t) (b := 0) (hn' 0)
  obtain ⟨j, hj⟩ := round_lift (n := n) (a := t * (θ p / π)) (b := 1 / 2) (hn' 1)
  obtain ⟨k, hk⟩ := round_lift (n := n) (a := θ q / π) (b := 0) (hn' 2)
  have hj' : |m * (θ p / π) - 1 / 2 - j| < δ + δ := by
    rw [show (m : ℝ) * (θ p / π) - 1 / 2 - j =
      (n * (t * (θ p / π)) - 1 / 2 - j) - (n * t - 0 - m) * (θ p / π) by ring]
    refine (abs_sub _ _).trans_lt (add_lt_add hj ?_)
    rw [abs_mul, abs_div, abs_of_nonneg (ht p hp).mem.1, abs_of_pos pi_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one pi_pos).mpr (ht p hp).mem.2)).trans_lt hm
  have hg := lt_min_iff.mp ((gap_close hm).trans hd₁)
  have hc := lt_min_iff.mp ((cos_close hj').trans hd₂)
  rw [show 2 * π * (1 / 2 : ℝ) = π by ring, cos_pi] at hc
  have hc' := lt_min_iff.mp ((cos_close (hk.trans (lt_add_of_pos_right _ hd))).trans hd₂)
  rw [mul_zero, cos_zero] at hc'
  have hmpos : 0 < m.natAbs := by
    by_contra! h
    have h2 := hc.2
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul, cos_zero] at h2
    norm_num at h2
  refine ⟨p, hp, q, hq, m.natAbs, n.natAbs, hmpos, ?_, hp', hq', hg.1, hc.1, hc'.1⟩
  by_contra! h
  have hlt := (abs_lt.mp hg.2).2
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul] at hlt
  have h1 : (1 : ℝ) ≤ m.natAbs := by exact_mod_cast hmpos
  nlinarith only [h1, hlt, half_le_logp p]

end ClosureSupRcExistsPairAux

end

theorem Conjectures.Bsd.ClosureSupRcExistsPair : (by classical exact ∀ {θ : Nat.Primes → ℝ} (S : Set Nat.Primes), Sᶜ.Finite → (∀ p ∈ S, 4 < p.val ∧ θ p ∈ Set.Icc 0 Real.pi ∧ ∃ a : ℤ, 2 * Real.sqrt (p.val : ℝ) * Real.cos (θ p) = a) → ∀ (T : ℝ) {ε : ℝ}, 0 < ε → ∃ p ∈ S, ∃ q ∈ S, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ T < Real.log (p.val : ℝ) ∧ T < Real.log (q.val : ℝ) ∧ |2 * (m : ℝ) * Real.log (p.val : ℝ) - 2 * (n : ℝ) * Real.log (q.val : ℝ)| < ε ∧ |Real.cos (2 * (m : ℝ) * θ p) - (-1)| < ε ∧ |Real.cos (2 * (n : ℝ) * θ q) - 1| < ε) := by
  classical
  intro θ S hs ht T ε hε
  exact ClosureSupRcExistsPairAux.exists_pair hs
    (fun p hp => ⟨(ht p hp).1, (ht p hp).2.1, (ht p hp).2.2⟩) T hε
