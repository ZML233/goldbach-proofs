import Mathlib

theorem Conjectures.Bsd.ClosureTraCoreUltralimitClosure : (by
  classical
  exact
    ∀ {X : Type*} [MetricSpace X]
          (flow : ℝ → X → X) (ray : ℝ → X) (U : Ultrafilter ℝ)
          (lim : (ℝ → X) → X → Prop),
          (∀ t : ℝ, 0 ≤ t → ∀ x y : X, dist (flow t x) (flow t y) ≤ dist x y) →
          (∀ s t : ℝ, s ≤ t → flow (t - s) (ray s) = ray t) →
          (U : Filter ℝ) ≤ Filter.atTop →
          (∀ p : ℝ → X, (∃ C : ℝ, ∀ᶠ t in Filter.atTop, dist (p t) (ray t) ≤ C) →
            ∃ z : X, lim p z) →
          (∀ (p q : ℝ → X) (y z : X), lim p y → lim q z →
            Filter.Tendsto (fun t : ℝ => dist (p t) (q t)) (U : Filter ℝ) (nhds (dist y z))) →
          (∀ p : ℝ → X,
            (∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ t ≥ s, dist (flow (t - s) (p s)) (p t) < ε) →
            ∃ z : X, lim p z) ∧
          (∀ (p q : ℝ → X) {c : ℝ},
            (∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ t ≥ s, dist (flow (t - s) (p s)) (p t) < ε) →
            (∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ t ≥ s, dist (flow (t - s) (q s)) (q t) < ε) →
            Filter.Tendsto (fun t : ℝ => dist (p t) (q t)) (U : Filter ℝ) (nhds c) →
            Filter.Tendsto (fun t : ℝ => dist (p t) (q t)) Filter.atTop (nhds c)) ∧
          IsClosed {x : X | ∃ p : ℝ → X,
            (∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ t ≥ s, dist (flow (t - s) (p s)) (p t) < ε) ∧ lim p x}) := by
  classical
  intro X _ flow ray U lim contract tray hU existsLim metricLim
  let coh (p : ℝ → X) := ∀ ε > 0, ∀ᶠ s in Filter.atTop,
    ∀ t ≥ s, dist (flow (t - s) (p s)) (p t) < ε
  have lift (p : ℝ → X) (hp : coh p) : ∃ z, lim p z := by
    obtain ⟨s, hs⟩ := (hp 1 zero_lt_one).exists
    refine existsLim p ⟨1 + dist (p s) (ray s), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop s] with t ht
    calc
      _ ≤ dist (p t) (flow (t-s) (p s)) + dist (flow (t-s) (p s)) (ray t) :=
        dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact (hs t ht).le)
        (by simpa only [tray s t ht] using contract (t-s) (sub_nonneg.mpr ht) (p s) (ray s))
  have transfer (p q : ℝ → X) {c : ℝ} (hp : coh p) (hq : coh q)
      (h : Filter.Tendsto (fun t => dist (p t) (q t)) (U : Filter ℝ) (nhds c)) :
      Filter.Tendsto (fun t => dist (p t) (q t)) Filter.atTop (nhds c) := by
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    have ep : 0 < ε / 4 := by positivity
    have good : ∀ᶠ s in Filter.atTop, ∀ t ≥ s,
        dist (p t) (q t) ≤ dist (p s) (q s) + ε / 2 := by
      filter_upwards [hp _ ep, hq _ ep] with s hs hs'
      intro t ht
      have a := hs t ht
      have b := hs' t ht
      rw [dist_comm] at a b
      linarith only [dist_triangle4_right (p t) (q t) (flow (t-s) (p s)) (flow (t-s) (q s)),
        a, b, contract (t-s) (sub_nonneg.mpr ht) (p s) (q s)]
    obtain ⟨r, hr, hr'⟩ := ((good.filter_mono hU).and (h _ ep)).exists
    filter_upwards [Filter.eventually_ge_atTop r, good] with t hrt ht
    obtain ⟨v, hv, hv'⟩ := (((Filter.eventually_ge_atTop t).filter_mono hU).and (h _ ep)).exists
    rw [Real.dist_eq, abs_lt] at hr' hv' ⊢
    constructor <;> linarith only [hr t hrt, ht v hv, hr'.1, hr'.2, hv'.1, hv'.2, hε]
  refine ⟨lift, transfer, IsSeqClosed.isClosed ?_⟩
  intro x a hx ha
  change ∀ j : ℕ, ∃ p : ℝ → X, coh p ∧ lim p (x j) at hx
  choose p hp hl using hx
  let Q (t : ℝ) (j : ℕ) := ∀ i ∈ Finset.range (j + 1),
    dist (p j t) (p i t) < dist (x j) (x i) + 1 / ((j : ℝ) + 1)
  have good (j : ℕ) : ∀ᶠ t in Filter.atTop, Q t j := by
    refine (Filter.eventually_all_finset _).mpr ?_
    intro i _
    have h := transfer _ _ (hp j) (hp i) (metricLim _ _ _ _ (hl j) (hl i))
    exact h.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  let N (t : ℝ) := Nat.findGreatest (Q t) ⌊t⌋₊
  let q : ℝ → X := fun t => p (N t) t
  have step (i : ℕ) : ∀ᶠ t in Filter.atTop, i ≤ N t ∧ Q t (N t) := by
    filter_upwards [tendsto_nat_floor_atTop.eventually (Filter.eventually_ge_atTop i), good i]
      with t ht hi
    exact ⟨Nat.le_findGreatest ht hi, Nat.findGreatest_spec ht hi⟩
  have close (ε : ℝ) (hε : 0 < ε) : ∃ i, dist (x i) a < ε ∧
      ∀ᶠ t in Filter.atTop, dist (q t) (p i t) < ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp ha) (ε / 3) (by positivity))
    let i := max k j
    have hi := hj i (le_max_right _ _)
    refine ⟨i, by linarith, ?_⟩
    filter_upwards [step i] with t ht
    have hb := ht.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1))
    have hk' : 1 / ((N t : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : k ≤ N t := (le_max_left k j).trans ht.1
        gcongr)
    have hj' := hj (N t) ((le_max_right k j).trans ht.1)
    unfold q
    linarith only [hk, hk', hi, hb, hj', dist_triangle_right (x (N t)) (x i) a]
  have hq : coh q := by
    intro ε hε
    have he : 0 < ε / 3 := by positivity
    obtain ⟨i, _, h⟩ := close _ he
    obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp h
    filter_upwards [Filter.eventually_ge_atTop r, hp i _ he] with s hs hs'
    intro t ht
    have h' := (contract _ (sub_nonneg.mpr ht) (q s) (p i s)).trans_lt (hr s hs)
    have h'' := hr t (hs.trans ht)
    rw [dist_comm] at h''
    linarith only [h', h'', hs' t ht, dist_triangle4 (flow (t-s) (q s))
      (flow (t-s) (p i s)) (p i t) (q t)]
  obtain ⟨b, hb⟩ := lift q hq
  have hba : b = a := by
    by_contra hne
    have hd := dist_pos.mpr hne
    obtain ⟨i, hi, h⟩ := close (dist b a / 2) (by positivity)
    have hi' := le_of_tendsto (metricLim _ _ _ _ hb (hl i))
      ((h.filter_mono hU).mono (fun t ht => ht.le))
    linarith only [hi, hi', dist_triangle b (x i) a]
  exact ⟨q, hq, hba ▸ hb⟩
