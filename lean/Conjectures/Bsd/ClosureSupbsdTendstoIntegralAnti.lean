import Mathlib
open MeasureTheory Set Filter Topology

theorem Conjectures.Bsd.ClosureSupbsdTendstoIntegralAnti : (by classical exact ∀ {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ι} [l.NeBot] {C : ℝ}, 0 ≤ C → (∀ᶠ i in l, AntitoneOn (f i) (Set.Ici 0) ∧ ∀ x, C ≤ x → f i x = 0) → (∀ x, 0 ≤ x → Filter.Tendsto (fun i => f i x) l (nhds (g x))) → Filter.Tendsto (fun i => ∫ x in Set.Ioi (0:ℝ), f i x) l (nhds (∫ x in Set.Ioi (0:ℝ), g x))) := by
  classical
  intro ι f g l _ C hc hm ht

  have gm : AntitoneOn g (Ici 0) :=
    fun _ hx _ hy h => le_of_tendsto_of_tendsto (ht _ hy) (ht _ hx)
      (hm.mono (fun _ hm => hm.1 hx hy h))
  have gz (x) (hx : C ≤ x) : g x = 0 :=
    tendsto_nhds_unique (ht x (hc.trans hx)) (tendsto_const_nhds.congr'
      (hm.mono (fun _ hm => (hm.2 x hx).symm)))
  have int {f : ℝ → ℝ} (h : AntitoneOn f (Ici 0)) {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    (h.mono (by rw [uIcc_of_le hab]; exact fun _ hx => ha.trans hx.1)).intervalIntegrable
  have bounds {f : ℝ → ℝ} (h : AntitoneOn f (Ici 0)) {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
      (∫ x in a..b, f x) ∈ Icc ((b-a)*f b) ((b-a)*f a) := by
    constructor
    · simpa using intervalIntegral.integral_mono_on hab intervalIntegrable_const (int h ha hab)
        (fun x hx => h (ha.trans hx.1) (ha.trans hab) hx.2)
    · simpa using intervalIntegral.integral_mono_on hab (int h ha hab) intervalIntegrable_const
        (fun x hx => h ha (ha.trans hx.1) hx.1)
  have mid (n : ℕ) {a b} (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (hp : 0 < ε) :
      ∀ᶠ i in l, |(∫ x in a..b, f i x) - ∫ x in a..b, g x| <
        ((b-a) / 2^n) * (g a - g b) + ε := by
    induction n generalizing a b ε with
    | zero =>
      filter_upwards [hm, ((ht a ha).const_mul (b-a)).eventually_lt_const (lt_add_of_pos_right _ hp),
        ((ht b (ha.trans hab)).const_mul (b-a)).eventually_const_lt (sub_lt_self _ hp)] with i h u v
      rw [abs_lt, pow_zero, div_one]
      obtain ⟨_,_⟩ := bounds h.1 ha hab
      obtain ⟨_,_⟩ := bounds gm ha hab
      constructor <;> linarith
    | succ n ih =>
      let c := (a+b)/2
      have h₁ : a ≤ c := by dsimp [c]; linarith
      have h₂ : c ≤ b := by dsimp [c]; linarith
      filter_upwards [hm, ih ha h₁ (half_pos hp), ih (ha.trans h₁) h₂ (half_pos hp)] with i h u v
      rw [← intervalIntegral.integral_add_adjacent_intervals (int h.1 ha h₁) (int h.1 (ha.trans h₁) h₂),
        ← intervalIntegral.integral_add_adjacent_intervals (int gm ha h₁) (int gm (ha.trans h₁) h₂)]
      have rearrange :
          ((∫ x in a..c, f i x) + ∫ x in c..b, f i x) -
              ((∫ x in a..c, g x) + ∫ x in c..b, g x) =
            ((∫ x in a..c, f i x) - ∫ x in a..c, g x) +
              ((∫ x in c..b, f i x) - ∫ x in c..b, g x) := by ring
      rw [rearrange]
      refine (abs_add_le ..).trans_lt ((add_lt_add u v).trans_eq ?_)
      dsimp only [c]
      rw [pow_succ, div_mul_eq_div_div]
      ring
  have eq {f : ℝ → ℝ} (h : ∀ x, C ≤ x → f x = 0) :
      (∫ x in Ioi (0:ℝ), f x) = ∫ x in 0..C, f x := by
    rw [intervalIntegral.integral_of_le hc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun x hx => h _ (le_of_not_ge (fun e => hx.2 ⟨hx.1,e⟩)))
  refine Metric.tendsto_nhds.mpr (fun ε hp => ?_)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C-0)*(g 0-g C)/(ε/2)) one_lt_two
  filter_upwards [hm, mid n le_rfl hc (half_pos hp)] with i h hi
  rw [Real.dist_eq, eq h.2, eq gz]
  apply hi.trans
  rw [← lt_sub_iff_add_lt, sub_half, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (ε/2)]
  exact (div_lt_iff₀ (half_pos hp)).mp hn

