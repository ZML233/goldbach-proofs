import Mathlib

section Helpers

open Complex Filter Topology Metric

/-- Factoring out a single root `z₀` from an entire function `f` via `dslope`. -/
private lemma dslope_entire_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ : ℂ) (hz₀ : f z₀ = 0) :
    let g := dslope f z₀
    Differentiable ℂ g ∧
    (∀ z, f z = (z - z₀) * g z) ∧
    (∀ z, z ≠ z₀ → analyticOrderNatAt g z = analyticOrderNatAt f z) ∧
    (analyticOrderNatAt f z₀ ≠ 0 → analyticOrderNatAt g z₀ + 1 = analyticOrderNatAt f z₀) := by
  intro g
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr hf.differentiableOn
  have hfac : ∀ z, f z = (z - z₀) * g z := fun z => by
    have h1 := sub_smul_dslope f z₀ z
    rw [hz₀, sub_zero, smul_eq_mul] at h1
    exact h1.symm
  have hord_ne : ∀ z, z ≠ z₀ → analyticOrderNatAt g z = analyticOrderNatAt f z := by
    intro z hne
    have hfa : AnalyticAt ℂ f z := hf.analyticAt z
    have hga : AnalyticAt ℂ g z := hg_diff.analyticAt z
    have hlin : AnalyticAt ℂ (fun w : ℂ => w - z₀) z := analyticAt_id.sub analyticAt_const
    have heq : f = (fun w => w - z₀) * g := funext hfac
    have hlin_ne : (z - z₀) ≠ 0 := sub_ne_zero.mpr hne
    have hlin_ord : analyticOrderAt (fun w : ℂ => w - z₀) z = 0 :=
      (hlin.analyticOrderAt_eq_zero).mpr hlin_ne
    have hmul : analyticOrderAt f z = analyticOrderAt (fun w : ℂ => w - z₀) z + analyticOrderAt g z := by
      rw [heq]
      exact analyticOrderAt_mul hlin hga
    rw [hlin_ord, zero_add] at hmul
    simp only [analyticOrderNatAt, hmul]
  have hord_eq : analyticOrderNatAt f z₀ ≠ 0 → analyticOrderNatAt g z₀ + 1 = analyticOrderNatAt f z₀ := by
    intro hne0
    have hfa : AnalyticAt ℂ f z₀ := hf.analyticAt z₀
    have hga : AnalyticAt ℂ g z₀ := hg_diff.analyticAt z₀
    have hlin : AnalyticAt ℂ (fun w : ℂ => w - z₀) z₀ := analyticAt_id.sub analyticAt_const
    have heq : f = (fun w => w - z₀) * g := funext hfac
    have hlin_ord : analyticOrderAt (fun w : ℂ => w - z₀) z₀ = 1 := by
      simpa using analyticOrderAt_id_sub z₀
    have hmul : analyticOrderAt f z₀ = 1 + analyticOrderAt g z₀ := by
      rw [heq, analyticOrderAt_mul hlin hga, hlin_ord]
    have hfin_f : analyticOrderAt f z₀ ≠ ⊤ := by
      intro htop
      apply hne0
      simp [analyticOrderNatAt, htop]
    have hfin_g : analyticOrderAt g z₀ ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hmul
      exact hfin_f hmul
    have hnat_f : (analyticOrderNatAt f z₀ : ℕ∞) = analyticOrderAt f z₀ :=
      ENat.coe_toNat hfin_f
    have hnat_g : (analyticOrderNatAt g z₀ : ℕ∞) = analyticOrderAt g z₀ :=
      ENat.coe_toNat hfin_g
    have hcast : ((analyticOrderNatAt g z₀ + 1 : ℕ) : ℕ∞) = (analyticOrderNatAt f z₀ : ℕ∞) := by
      rw [hnat_f, hmul, ← hnat_g]
      push_cast; ring
    exact Nat.cast_injective hcast
  exact ⟨hg_diff, hfac, hord_ne, hord_eq⟩

/-- Factor out all zeros of `f` (with multiplicity) in a finite set `Z` from an entire non-identically-zero `f`. -/
private lemma entire_factor_finset {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    (S : Finset (Σ z : ℂ, Fin (analyticOrderNatAt f z)))
    (hS : ∀ z₀, (∃ r ∈ S, r.1 = z₀) → ∀ k : Fin (analyticOrderNatAt f z₀), (⟨z₀, k⟩ : Σ z : ℂ, Fin (analyticOrderNatAt f z)) ∈ S) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z, f z = (∏ r ∈ S, (z - r.1)) * g z) ∧
      (∀ z₀, (∀ k : Fin (analyticOrderNatAt f z₀), (⟨z₀, k⟩ : Σ z : ℂ, Fin (analyticOrderNatAt f z)) ∈ S) → g z₀ ≠ 0) := by
  classical
  -- Prove by induction on a finite set of base points `Z : Finset ℂ`!
  let Z : Finset ℂ := S.image Sigma.fst
  have hfactor_pts : ∀ (T : Finset ℂ) (h : ℂ → ℂ), Differentiable ℂ h → (∃ z, h z ≠ 0) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        (∀ z, h z = (∏ z₀ ∈ T, (z - z₀) ^ analyticOrderNatAt h z₀) * g z) ∧
        (∀ z₀ ∈ T, g z₀ ≠ 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro h hh _
      exact ⟨h, hh, fun z => by simp, fun z₀ hz₀ => absurd hz₀ (Finset.notMem_empty z₀)⟩
    | insert a s ha ih =>
      intro h hh hne_h
      -- Factor out `a` `m = analyticOrderNatAt h a` times
      have hfactor_one : ∀ (m : ℕ) (h₁ : ℂ → ℂ), Differentiable ℂ h₁ → (∃ z, h₁ z ≠ 0) →
          analyticOrderNatAt h₁ a = m →
          ∃ g₁ : ℂ → ℂ, Differentiable ℂ g₁ ∧
            (∀ z, h₁ z = (z - a) ^ m * g₁ z) ∧
            g₁ a ≠ 0 ∧
            (∀ z, z ≠ a → analyticOrderNatAt g₁ z = analyticOrderNatAt h₁ z) := by
        intro m
        induction m with
        | zero =>
          intro h₁ hh₁ hne₁ hord0
          refine ⟨h₁, hh₁, fun z => by simp, ?_, fun _ _ => rfl⟩
          intro h0
          have hfin : analyticOrderAt h₁ a ≠ ⊤ := by
            intro htop
            have hzero : h₁ = 0 := by
              have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                (fun z _ => hh₁.analyticAt z) isPreconnected_univ (Set.mem_univ a)
                (analyticOrderAt_eq_top.mp htop)
              ext z; exact hEq (Set.mem_univ z)
            obtain ⟨z, hz⟩ := hne₁
            exact hz (by simp [hzero])
          have hord_zero : analyticOrderAt h₁ a = 0 := by
            rw [← ENat.natCast_toNat hfin]
            exact_mod_cast hord0
          exact ((hh₁.analyticAt a).analyticOrderAt_eq_zero.mp hord_zero) h0
        | succ m ihm =>
          intro h₁ hh₁ hne₁ hord
          have ha0 : h₁ a = 0 := by
            by_contra hne0
            have h0 : analyticOrderAt h₁ a = 0 :=
              (hh₁.analyticAt a).analyticOrderAt_eq_zero.mpr hne0
            have : analyticOrderNatAt h₁ a = 0 := by simp [analyticOrderNatAt, h0]
            omega
          obtain ⟨hg1_diff, hfac1, hord_ne1, hord_eq1⟩ := dslope_entire_factor hh₁ a ha0
          have hne_g1 : ∃ z, dslope h₁ a z ≠ 0 := by
            obtain ⟨z, hz⟩ := hne₁
            exact ⟨z, fun h0 => hz (by rw [hfac1 z, h0, mul_zero])⟩
          have hord_g1 : analyticOrderNatAt (dslope h₁ a) a = m := by
            have h1 := hord_eq1 (by omega)
            omega
          obtain ⟨g₂, hg2_diff, hfac2, hga2, hord_ne2⟩ := ihm (dslope h₁ a) hg1_diff hne_g1 hord_g1
          refine ⟨g₂, hg2_diff, fun z => ?_, hga2, fun z hz => ?_⟩
          · rw [hfac1 z, hfac2 z, pow_succ']; ring
          · rw [hord_ne2 z hz, hord_ne1 z hz]
      obtain ⟨g₁, hg1_diff, hfac1, hga1, hord_ne1⟩ := hfactor_one (analyticOrderNatAt h a) h hh hne_h rfl
      have hne_g1 : ∃ z, g₁ z ≠ 0 := ⟨a, hga1⟩
      obtain ⟨g₂, hg2_diff, hfac2, hgs2⟩ := ih g₁ hg1_diff hne_g1
      refine ⟨g₂, hg2_diff, fun z => ?_, fun z₀ hz₀ => ?_⟩
      · rw [Finset.prod_insert ha, hfac1 z, hfac2 z]
        have hprod_eq : ∏ z₀ ∈ s, (z - z₀) ^ analyticOrderNatAt g₁ z₀ =
            ∏ z₀ ∈ s, (z - z₀) ^ analyticOrderNatAt h z₀ := by
          refine Finset.prod_congr rfl fun z₀ hz₀ => ?_
          rw [hord_ne1 z₀ (fun h => ha (h ▸ hz₀))]
        rw [hprod_eq]; ring
      · rw [Finset.mem_insert] at hz₀
        rcases hz₀ with hza | hz₀s
        · subst hza
          intro h0
          have h1 := hfac2 z₀
          rw [h0, mul_zero] at h1
          exact hga1 h1
        · exact hgs2 z₀ hz₀s
  obtain ⟨g, hg_diff, hfac, hg_ne⟩ := hfactor_pts Z f hf hne
  have hprod_S : ∀ z, (∏ r ∈ S, (z - r.1)) = ∏ z₀ ∈ Z, (z - z₀) ^ analyticOrderNatAt f z₀ := by
    intro z
    rw [← Finset.prod_fiberwise_of_maps_to (g := Sigma.fst) (t := Z) (fun r hr => Finset.mem_image_of_mem _ hr)]
    refine Finset.prod_congr rfl fun z₀ hz₀ => ?_
    obtain ⟨r₀, hr₀S, rfl⟩ := Finset.mem_image.mp hz₀
    have hconst : ∀ r ∈ S.filter (fun r => r.1 = r₀.1), (z - r.1) = z - r₀.1 := fun r hr => by
      rw [(Finset.mem_filter.mp hr).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [← Fintype.card_fin (analyticOrderNatAt f r₀.1), ← Finset.card_univ]
    symm
    refine Finset.card_nbij (fun k : Fin (analyticOrderNatAt f r₀.1) => (⟨r₀.1, k⟩ : Σ z : ℂ, Fin (analyticOrderNatAt f z)))
      (fun k _ => Finset.mem_filter.mpr ⟨hS r₀.1 ⟨r₀, hr₀S, rfl⟩ k, rfl⟩)
      (fun _ _ _ _ hab => eq_of_heq (Sigma.mk.inj hab).2)
      (fun r hr => by
        obtain ⟨_, hr1⟩ := Finset.mem_filter.mp hr
        rcases r with ⟨w, k⟩
        dsimp only at hr1; subst hr1
        exact ⟨k, Finset.mem_univ k, rfl⟩)
  refine ⟨g, hg_diff, fun z => by rw [hprod_S z]; exact hfac z, fun z₀ hall => ?_⟩
  by_cases h0 : analyticOrderNatAt f z₀ = 0
  · intro hg0
    have hf0 : f z₀ = 0 := by rw [hfac z₀, hg0, mul_zero]
    have hfin : analyticOrderAt f z₀ ≠ ⊤ := by
      intro htop
      have hzero : f = 0 := by
        have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ => hf.analyticAt z) isPreconnected_univ (Set.mem_univ z₀)
          (analyticOrderAt_eq_top.mp htop)
        ext z; exact hEq (Set.mem_univ z)
      obtain ⟨z, hz⟩ := hne
      exact hz (by simp [hzero])
    have hord_zero : analyticOrderAt f z₀ = 0 := by
      rw [← ENat.natCast_toNat hfin]
      exact_mod_cast h0
    exact ((hf.analyticAt z₀).analyticOrderAt_eq_zero.mp hord_zero) hf0
  · have hk : Fin (analyticOrderNatAt f z₀) := ⟨0, Nat.pos_of_ne_zero h0⟩
    have hmemZ : z₀ ∈ Z := Finset.mem_image.mpr ⟨⟨z₀, hk⟩, hall hk, rfl⟩
    exact hg_ne z₀ hmemZ

/-- Existence of a holomorphic primitive on an open ball `Metric.ball a r` via Taylor series. -/
private lemma exists_primitive_on_ball {F : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball a r)) :
    ∃ L : ℂ → ℂ, L a = 0 ∧ ∀ z ∈ Metric.ball a r, HasDerivAt L (F z) z := by
  let c : ℕ → ℂ := fun n => (iteratedDeriv n F a) / (n.factorial : ℂ)
  let L : ℂ → ℂ := fun z => ∑' n : ℕ, (c n / ((n + 1 : ℕ) : ℂ)) * (z - a) ^ (n + 1)
  have hLa : L a = 0 := by simp [L]
  refine ⟨L, hLa, fun z hz => ?_⟩
  have hz_lt : dist z a < r := mem_ball.mp hz
  -- Pick ρ₁, ρ₂ with dist z a < ρ₁ < ρ₂ < r
  obtain ⟨ρ₁, hρ₁_gt, hρ₁_lt⟩ := exists_between hz_lt
  obtain ⟨ρ₂, hρ₂_gt, hρ₂_lt⟩ := exists_between hρ₁_lt
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt dist_nonneg hρ₁_gt
  have hρ₂_pos : 0 < ρ₂ := lt_trans hρ₁_pos hρ₂_gt
  -- On closedBall a ρ₂ ⊆ ball a r, F is bounded by some M
  have hsub : Metric.closedBall a ρ₂ ⊆ Metric.ball a r := Metric.closedBall_subset_ball hρ₂_lt
  have hcont : ContinuousOn F (Metric.closedBall a ρ₂) := (hF.mono hsub).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall a ρ₂).exists_bound_of_continuousOn hcont
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM'_bd : ∀ w ∈ Metric.sphere a ρ₂, ‖F w‖ ≤ M' := fun w hw =>
    (hM w (Metric.sphere_subset_closedBall hw)).trans (le_max_left M 0)
  -- Cauchy bound: ‖c n‖ ≤ M' / ρ₂ ^ n
  have hdiff_cb : DiffContOnCl ℂ F (Metric.ball a ρ₂) :=
    ⟨hF.mono (Metric.ball_subset_ball hρ₂_lt.le), hcont.mono closure_ball_subset_closedBall⟩
  have hc_bd : ∀ n : ℕ, ‖c n‖ ≤ M' / ρ₂ ^ n := by
    intro n
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ₂_pos hdiff_cb hM'_bd
    dsimp only [c]
    rw [norm_div, Complex.norm_natCast]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_iff₀ hfac_pos]
    calc ‖iteratedDeriv n F a‖ ≤ (n.factorial : ℝ) * M' / ρ₂ ^ n := by simpa [mul_comm] using h1
      _ = M' / ρ₂ ^ n * (n.factorial : ℝ) := by ring
  -- Summability of ‖c n‖ * ρ₁ ^ n
  have hq_lt : ρ₁ / ρ₂ < 1 := (div_lt_one hρ₂_pos).mpr hρ₂_gt
  have hq_nn : 0 ≤ ρ₁ / ρ₂ := div_nonneg hρ₁_pos.le hρ₂_pos.le
  have hsum_bd : Summable (fun n : ℕ => M' * (ρ₁ / ρ₂) ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left M'
  have hsum_c : Summable (fun n : ℕ => ‖c n‖ * ρ₁ ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ₁_pos.le n))
      (fun n => ?_) hsum_bd
    calc ‖c n‖ * ρ₁ ^ n ≤ (M' / ρ₂ ^ n) * ρ₁ ^ n :=
          mul_le_mul_of_nonneg_right (hc_bd n) (pow_nonneg hρ₁_pos.le n)
      _ = M' * (ρ₁ / ρ₂) ^ n := by rw [div_pow]; ring
  -- Term-by-term derivative on Metric.ball a ρ₁
  have hderiv_term : ∀ (n : ℕ) (w : ℂ),
      HasDerivAt (fun u : ℂ => (c n / ((n + 1 : ℕ) : ℂ)) * (u - a) ^ (n + 1))
        (c n * (w - a) ^ n) w := by
    intro n w
    have h1 : HasDerivAt (fun u : ℂ => (u - a) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (w - a) ^ n) w := by
      have h0 : HasDerivAt (fun u : ℂ => (u - a) ^ (n + 1)) ((↑(n + 1 : ℕ) : ℂ) * (w - a) ^ (n + 1 - 1) * 1) w :=
        ((hasDerivAt_id' w).sub_const a).pow (n + 1)
      simpa using h0
    have h2 := h1.const_mul (c n / ((n + 1 : ℕ) : ℂ))
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    convert h2 using 1
    field_simp [hn1]
  have hsum_L0 : Summable (fun n : ℕ => (c n / ((n + 1 : ℕ) : ℂ)) * (a - a) ^ (n + 1)) := by
    simp
  have hL_deriv : HasDerivAt L (∑' n : ℕ, c n * (z - a) ^ n) z := by
    have h1 := hasDerivAt_tsum_of_isPreconnected
      (g := fun n (u : ℂ) => (c n / ((n + 1 : ℕ) : ℂ)) * (u - a) ^ (n + 1))
      (g' := fun n (u : ℂ) => c n * (u - a) ^ n)
      (u := fun n => ‖c n‖ * ρ₁ ^ n)
      (t := Metric.ball a ρ₁)
      (y₀ := a)
      hsum_c isOpen_ball (convex_ball a ρ₁).isPreconnected
      (fun n w _ => hderiv_term n w)
      (fun n w hw => by
        rw [norm_mul, norm_pow]
        have hw' : ‖w - a‖ ≤ ρ₁ := by
          rw [mem_ball, dist_eq_norm] at hw; exact hw.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' n) (norm_nonneg _))
      (Metric.mem_ball_self hρ₁_pos) hsum_L0
      (Metric.mem_ball.mpr hρ₁_gt)
    exact h1
  -- Taylor series of F on ball a r equals F z
  have hF_taylor : (∑' n : ℕ, c n * (z - a) ^ n) = F z := by
    have hts := Complex.hasSum_taylorSeries_on_ball (hF.mono (Metric.ball_subset_ball hρ₂_lt.le))
      (Metric.mem_ball.mpr (lt_trans hρ₁_gt hρ₂_gt))
    have hts' : HasSum (fun n : ℕ => c n * (z - a) ^ n) (F z) := by
      refine hts.congr_fun fun n => ?_
      simp only [c, smul_eq_mul, div_eq_inv_mul]
      ring
    exact hts'.tsum_eq
  rwa [hF_taylor] at hL_deriv

/-- Borel-Carathéodory + Cauchy estimate: if `g` is holomorphic and nonzero on `ball a (4R)`
with `‖g z / g a‖ ≤ exp M` on `ball a (4R)` (`M ≥ 0`), then `‖logDeriv g b - logDeriv g a‖ ≤ 8 * (M + 1) / R^2 * ‖b - a‖`
whenever `‖b - a‖ ≤ R / 2` and `R > 0`. -/
private lemma borel_caratheodory_logDeriv_diff {g : ℂ → ℂ} {a b : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hba : ‖b - a‖ ≤ R / 2)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball a (4 * R)))
    (hg_ne : ∀ z ∈ Metric.ball a (4 * R), g z ≠ 0)
    (hg_bd : ∀ z ∈ Metric.ball a (4 * R), ‖g z / g a‖ ≤ Real.exp M) :
    ‖logDeriv g b - logDeriv g a‖ ≤ 8 * (M + 1) / R ^ 2 * ‖b - a‖ := by
  have h4R : 0 < 4 * R := by linarith
  have hlog_diff : DifferentiableOn ℂ (logDeriv g) (Metric.ball a (4 * R)) := by
    intro z hz
    have h1 : DifferentiableAt ℂ g z := hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 : DifferentiableAt ℂ (deriv g) z :=
      (hg_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (h2.div h1 (hg_ne z hz)).differentiableWithinAt
  obtain ⟨L, hLa, hL_deriv⟩ := exists_primitive_on_ball h4R hlog_diff
  have hL_diff : DifferentiableOn ℂ L (Metric.ball a (4 * R)) :=
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hL_deriv_eq : ∀ z ∈ Metric.ball a (4 * R), deriv L z = logDeriv g z :=
    fun z hz => (hL_deriv z hz).deriv
  -- Prove exp (L z) = g z / g a on ball a (4R)
  have hexp_L : ∀ z ∈ Metric.ball a (4 * R), Complex.exp (L z) = g z / g a := by
    let H : ℂ → ℂ := fun z => Complex.exp (-L z) * g z
    have hH_deriv : ∀ z ∈ Metric.ball a (4 * R), deriv H z = 0 := by
      intro z hz
      have h1 : HasDerivAt (fun w => Complex.exp (-L w)) (Complex.exp (-L z) * -(logDeriv g z)) z := by
        simpa using (hL_deriv z hz).neg.cexp
      have h2 : HasDerivAt g (deriv g z) z :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h3 : HasDerivAt H (Complex.exp (-L z) * -(logDeriv g z) * g z +
          Complex.exp (-L z) * deriv g z) z := h1.mul h2
      rw [h3.deriv, logDeriv_apply]
      have hgz : g z ≠ 0 := hg_ne z hz
      field_simp [hgz]
      ring
    have hH_diff : DifferentiableOn ℂ H (Metric.ball a (4 * R)) :=
      fun z hz => ((hL_deriv z hz).neg.cexp.mul
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt
    intro z hz
    have hconst : H z = H a := by
      have h0 := Convex.norm_image_sub_le_of_norm_deriv_le (C := 0)
        (fun w hw => hH_diff.differentiableAt (isOpen_ball.mem_nhds hw))
        (fun w hw => by rw [hH_deriv w hw, norm_zero])
        (convex_ball a (4 * R)) (Metric.mem_ball_self h4R) hz
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    have hga : g a ≠ 0 := hg_ne a (Metric.mem_ball_self h4R)
    have hHa : H a = g a := by simp [H, hLa]
    rw [hHa] at hconst
    have hmul : Complex.exp (L z) * H z = g z := by
      dsimp only [H]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hconst] at hmul
    exact (eq_div_iff hga).mpr hmul
  -- Re (L z) ≤ M on ball a (4R)
  have hL_re : ∀ z ∈ Metric.ball a (4 * R), (L z).re ≤ M := by
    intro z hz
    have h1 : Real.exp (L z).re = ‖g z / g a‖ := by
      rw [← Complex.norm_exp, hexp_L z hz]
    exact Real.exp_le_exp.mp (h1.symm ▸ hg_bd z hz)
  -- Borel-Carathéodory on closedBall a (3R) with M₁ = M + 1 > 0
  let M₁ : ℝ := M + 1
  have hM₁_pos : 0 < M₁ := by linarith
  let φ : ℂ → ℂ := fun z => L z / ((2 * M₁ : ℂ) - L z)
  have hden_ne : ∀ z ∈ Metric.ball a (4 * R), (2 * M₁ : ℂ) - L z ≠ 0 := by
    intro z hz h0
    have hre := congr_arg Complex.re h0
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      zero_re] at hre
    have := hL_re z hz
    linarith
  have hφ_norm_le : ∀ z ∈ Metric.ball a (4 * R), ‖φ z‖ ≤ 1 := by
    intro z hz
    dsimp only [φ]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq1 : ‖L z‖ ^ 2 = (L z).re ^ 2 + (L z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq2 : ‖(2 * M₁ : ℂ) - L z‖ ^ 2 = (2 * M₁ - (L z).re) ^ 2 + (L z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im]
      ring
    rw [hsq1, hsq2]
    have := hL_re z hz
    nlinarith
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball a (4 * R)) :=
    fun z hz => ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).div
      ((differentiableAt_const _).sub (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)))
      (hden_ne z hz)).differentiableWithinAt
  have hφa : φ a = 0 := by simp [φ, hLa]
  -- Schwarz lemma on closedBall a (3R): ‖dslope φ a z‖ ≤ 1 / (3R)
  have hschwarz : ∀ z ∈ Metric.closedBall a (3 * R), ‖φ z‖ ≤ ‖z - a‖ / (3 * R) := by
    have h3R_sub : Metric.closedBall a (3 * R) ⊆ Metric.ball a (4 * R) :=
      Metric.closedBall_subset_ball (by linarith)
    have hdsl_diff : DifferentiableOn ℂ (dslope φ a) (Metric.ball a (4 * R)) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds (Metric.mem_ball_self h4R))).mpr hφ_diff
    have hdsl_bd : ∀ z ∈ Metric.closedBall a (3 * R), ‖dslope φ a z‖ ≤ 1 / (3 * R) := by
      have hcb_diff : DiffContOnCl ℂ (dslope φ a) (Metric.ball a (3 * R)) :=
        ⟨hdsl_diff.mono (Metric.ball_subset_ball (by linarith)),
          (hdsl_diff.mono h3R_sub).continuousOn.mono closure_ball_subset_closedBall⟩
      intro z hz
      rw [← closure_ball a (by linarith : (3 * R : ℝ) ≠ 0)] at hz
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hcb_diff ?_ hz
      intro w hw
      rw [frontier_ball a (by linarith : (3 * R : ℝ) ≠ 0), mem_sphere_iff_norm] at hw
      have hwa : w ≠ a := fun h => by rw [h, sub_self, norm_zero] at hw; linarith
      rw [dslope_of_ne _ hwa, slope_def_field, hφa, sub_zero, norm_div, hw]
      have hw_ball : w ∈ Metric.ball a (4 * R) := by
        rw [mem_ball, dist_eq_norm, hw]; linarith
      exact div_le_div_of_nonneg_right (hφ_norm_le w hw_ball) (by linarith)
    intro z hz
    have h1 := sub_smul_dslope φ a z
    rw [hφa, sub_zero, smul_eq_mul] at h1
    rw [← h1, norm_mul]
    calc ‖z - a‖ * ‖dslope φ a z‖ ≤ ‖z - a‖ * (1 / (3 * R)) :=
          mul_le_mul_of_nonneg_left (hdsl_bd z hz) (norm_nonneg _)
      _ = ‖z - a‖ / (3 * R) := by ring
  -- On closedBall a (2R): ‖L z‖ ≤ 4 * M₁
  have hL_bd2 : ∀ z ∈ Metric.closedBall a (2 * R), ‖L z‖ ≤ 4 * M₁ := by
    intro z hz
    have hz3 : z ∈ Metric.closedBall a (3 * R) := Metric.closedBall_subset_closedBall (by linarith) hz
    have hz4 : z ∈ Metric.ball a (4 * R) := Metric.closedBall_subset_ball (by linarith) hz
    have hφz : ‖φ z‖ ≤ 2 / 3 := by
      calc ‖φ z‖ ≤ ‖z - a‖ / (3 * R) := hschwarz z hz3
        _ ≤ (2 * R) / (3 * R) := div_le_div_of_nonneg_right (mem_closedBall_iff_norm.mp hz) (by linarith)
        _ = 2 / 3 := by field_simp [hR.ne']
    have h1 : 1 + φ z ≠ 0 := by
      intro h0
      have h2 : ‖φ z‖ = 1 := by
        have : φ z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      linarith
    have hL_eq : L z = (2 * M₁ : ℂ) * φ z / (1 + φ z) := by
      have hd := hden_ne z hz4
      have hM₁_ne : (M₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₁_pos.ne'
      dsimp only [φ] at h1 ⊢
      field_simp [hd, h1, hM₁_ne]
      ring
    have hden_ge : (1 / 3 : ℝ) ≤ ‖1 + φ z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 + φ z‖ + ‖φ z‖ := by
        have := norm_sub_le (1 + φ z) (φ z)
        simpa using this
      rw [norm_one] at htri
      linarith
    rw [hL_eq, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hM₁_pos.le]
    calc 2 * M₁ * ‖φ z‖ / ‖1 + φ z‖ ≤ 2 * M₁ * (2 / 3) / (1 / 3) := by
          gcongr
      _ = 4 * M₁ := by ring
  -- Cauchy bound on deriv L on closedBall a R: ‖deriv L z‖ ≤ 4 * M₁ / R
  have hdL_bd1 : ∀ z ∈ Metric.closedBall a R, ‖deriv L z‖ ≤ 4 * M₁ / R := by
    intro z hz
    have hsub2 : Metric.closedBall z R ⊆ Metric.closedBall a (2 * R) := by
      intro w hw
      rw [mem_closedBall] at hz hw ⊢
      calc dist w a ≤ dist w z + dist z a := dist_triangle w z a
        _ ≤ R + R := add_le_add hw hz
        _ = 2 * R := by ring
    have hcb : DiffContOnCl ℂ L (Metric.ball z R) :=
      ⟨hL_diff.mono (Metric.ball_subset_closedBall.trans (hsub2.trans (Metric.closedBall_subset_ball (by linarith)))),
        (hL_diff.mono (hsub2.trans (Metric.closedBall_subset_ball (by linarith)))).continuousOn.mono closure_ball_subset_closedBall⟩
    have hbd_sph : ∀ w ∈ Metric.sphere z R, ‖L w‖ ≤ 4 * M₁ :=
      fun w hw => hL_bd2 w (hsub2 (Metric.sphere_subset_closedBall hw))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hcb hbd_sph
  -- Cauchy bound on deriv (deriv L) on closedBall a (R/2): ‖deriv (deriv L) z‖ ≤ 8 * M₁ / R^2
  have hddL_bd : ∀ z ∈ Metric.closedBall a (R / 2), ‖deriv (deriv L) z‖ ≤ 8 * M₁ / R ^ 2 := by
    intro z hz
    have hR2 : 0 < R / 2 := half_pos hR
    have hsub1 : Metric.closedBall z (R / 2) ⊆ Metric.closedBall a R := by
      intro w hw
      rw [mem_closedBall] at hz hw ⊢
      calc dist w a ≤ dist w z + dist z a := dist_triangle w z a
        _ ≤ R / 2 + R / 2 := add_le_add hw hz
        _ = R := by ring
    have hdL_diff : DifferentiableOn ℂ (deriv L) (Metric.ball a (4 * R)) :=
      hL_diff.deriv isOpen_ball
    have hcb : DiffContOnCl ℂ (deriv L) (Metric.ball z (R / 2)) :=
      ⟨hdL_diff.mono (Metric.ball_subset_closedBall.trans (hsub1.trans (Metric.closedBall_subset_ball (by linarith)))),
        (hdL_diff.mono (hsub1.trans (Metric.closedBall_subset_ball (by linarith)))).continuousOn.mono closure_ball_subset_closedBall⟩
    have hbd_sph : ∀ w ∈ Metric.sphere z (R / 2), ‖deriv L w‖ ≤ 4 * M₁ / R :=
      fun w hw => hdL_bd1 w (hsub1 (Metric.sphere_subset_closedBall hw))
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR2 hcb hbd_sph
    calc ‖deriv (deriv L) z‖ ≤ (4 * M₁ / R) / (R / 2) := h1
      _ = 8 * M₁ / R ^ 2 := by field_simp [hR.ne']; ring
  -- Mean Value Theorem on closedBall a (R/2)
  have ha_mem : a ∈ Metric.closedBall a (R / 2) := Metric.mem_closedBall_self (by linarith)
  have hb_mem : b ∈ Metric.closedBall a (R / 2) := mem_closedBall_iff_norm.mpr hba
  have hdL_diff_ball : DifferentiableOn ℂ (deriv L) (Metric.ball a (4 * R)) :=
    hL_diff.deriv isOpen_ball
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hdL_diff_ball.differentiableAt (isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith : R / 2 < 4 * R) hz)))
    hddL_bd (convex_closedBall a (R / 2)) ha_mem hb_mem
  rw [hL_deriv_eq b (Metric.closedBall_subset_ball (by linarith) hb_mem),
    hL_deriv_eq a (Metric.mem_ball_self h4R)] at hmvt
  exact hmvt

end Helpers

theorem Conjectures.Bsd.ClosureHwEntireHadamardDiff : (by classical exact (∀ (f : ℂ → ℂ) (a b : ℂ), Differentiable ℂ f → (∃ z, f z ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2)) →
    f a ≠ 0 → f b ≠ 0 →
    ∀ (hfin : ∀ R : ℝ, Set.Finite {r : Σ z : ℂ, Fin (analyticOrderNatAt f z) | dist r.1 a ≤ 4 * R}),
      Filter.Tendsto (fun R : ℝ => ∑ r ∈ (hfin R).toFinset, ((a - r.1)⁻¹ - (b - r.1)⁻¹))
        Filter.atTop (nhds (logDeriv f a - logDeriv f b)))) := by
  classical
  intro f a b hf hne hgrowth hfa hfb hfin
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℝ := ‖b - a‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  -- Choose growth exponent η > 0 so that for large R, ‖f z / f a‖ ≤ exp(δ R^2) on |z - a| ≤ 8R
  let δ : ℝ := ε / (16 * (d + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let η : ℝ := δ / 256
  have hη_pos : 0 < η := div_pos hδ_pos (by norm_num)
  obtain ⟨C, hC⟩ := hgrowth η hη_pos
  have hfa_pos : 0 < ‖f a‖ := norm_pos_iff.mpr hfa
  -- Choose R₀ large enough
  let C' : ℝ := max (C - Real.log ‖f a‖ + 2 * η * ‖a‖ ^ 2) 0
  let R₀ : ℝ := max (2 * d + 1) (max (Real.sqrt (2 * C' / δ) + 1) (Real.sqrt (16 * (d + 1) / ε) + 1))
  refine ⟨R₀, fun R hR => ?_⟩
  have hR_gt_2d : 2 * d + 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hba_le : ‖b - a‖ ≤ R / 2 := by linarith
  have hR_sq1 : 2 * C' / δ ≤ R ^ 2 := by
    have h1 : Real.sqrt (2 * C' / δ) ≤ R := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
      linarith
    have h2 : 0 ≤ 2 * C' / δ := by
      have : 0 ≤ C' := le_max_right _ _
      positivity
    calc 2 * C' / δ = (Real.sqrt (2 * C' / δ)) ^ 2 := (Real.sq_sqrt h2).symm
      _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * C' / δ)]) h1
  have hR_sq2 : 16 * (d + 1) / ε < R ^ 2 := by
    have h1 : Real.sqrt (16 * (d + 1) / ε) < R := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
      linarith
    have h2 : 0 ≤ 16 * (d + 1) / ε := by positivity
    calc 16 * (d + 1) / ε = (Real.sqrt (16 * (d + 1) / ε)) ^ 2 := (Real.sq_sqrt h2).symm
      _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (16 * (d + 1) / ε)]) h1
  -- Factor f = P * g on S = (hfin R).toFinset
  let S := (hfin R).toFinset
  have hS_full : ∀ z₀, (∃ r ∈ S, r.1 = z₀) →
      ∀ k : Fin (analyticOrderNatAt f z₀), (⟨z₀, k⟩ : Σ z : ℂ, Fin (analyticOrderNatAt f z)) ∈ S := by
    rintro z₀ ⟨r, hr, rfl⟩ k
    rw [Set.Finite.mem_toFinset] at hr ⊢
    exact hr
  obtain ⟨g, hg_diff, hfac, hg_ne_S⟩ := entire_factor_finset hf hne S hS_full
  have hg_ne_ball : ∀ z ∈ Metric.ball a (4 * R), g z ≠ 0 := by
    intro z hz
    refine hg_ne_S z fun k => ?_
    rw [Set.Finite.mem_toFinset]
    exact (Metric.mem_ball.mp hz).le
  have hga_ne : g a ≠ 0 := hg_ne_ball a (Metric.mem_ball_self (by linarith))
  have hgb_ne : g b ≠ 0 := hg_ne_ball b (by
    rw [Metric.mem_ball, dist_eq_norm]; linarith)
  -- Growth bound on ‖f z / f a‖ for ‖z - a‖ = 8R
  have hf_sph : ∀ z ∈ Metric.sphere a (8 * R), ‖f z / f a‖ ≤ Real.exp (δ * R ^ 2) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hzn : ‖z‖ ^ 2 ≤ 2 * ‖z - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
        simpa using norm_add_le (z - a) a
      nlinarith [sq_nonneg (‖z - a‖ - ‖a‖), norm_nonneg z, norm_nonneg (z - a), norm_nonneg a]
    have hfz : ‖f z‖ ≤ Real.exp (C + η * (2 * (8 * R) ^ 2 + 2 * ‖a‖ ^ 2)) := by
      refine (hC z).trans (Real.exp_le_exp.mpr ?_)
      have : ‖z‖ ^ 2 ≤ 2 * (8 * R) ^ 2 + 2 * ‖a‖ ^ 2 := by rw [← hz]; exact hzn
      nlinarith
    rw [norm_div, div_le_iff₀ hfa_pos, ← Real.exp_log hfa_pos, ← Real.exp_add]
    refine hfz.trans (Real.exp_le_exp.mpr ?_)
    have hC'_ge : C - Real.log ‖f a‖ + 2 * η * ‖a‖ ^ 2 ≤ C' := le_max_left _ _
    have hC'_le : C' ≤ δ * R ^ 2 / 2 := by
      have := (div_le_iff₀ hδ_pos).mp hR_sq1
      linarith
    have hη_eq : η * (2 * (8 * R) ^ 2) = δ * R ^ 2 / 2 := by
      dsimp only [η]; ring
    linarith
  -- On |z - a| = 8R, each factor satisfies ‖z - r.1‖ ≥ ‖a - r.1‖
  have hP_ge : ∀ z ∈ Metric.sphere a (8 * R),
      ‖∏ r ∈ S, (a - r.1)‖ ≤ ‖∏ r ∈ S, (z - r.1)‖ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    rw [norm_prod, norm_prod]
    gcongr with r hr
    have hr_le : ‖a - r.1‖ ≤ 4 * R := by
      have h1 : dist r.1 a ≤ 4 * R := (Set.Finite.mem_toFinset _).mp hr
      rw [dist_comm, dist_eq_norm] at h1
      exact h1
    have hz_ge : 4 * R ≤ ‖z - r.1‖ := by
      have htri : ‖z - a‖ ≤ ‖z - r.1‖ + ‖r.1 - a‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - r.1) (r.1 - a)
      have hsym : ‖r.1 - a‖ = ‖a - r.1‖ := norm_sub_rev r.1 a
      linarith
    exact hr_le.trans hz_ge
  -- Therefore ‖g z / g a‖ ≤ exp(δ R^2) on |z - a| = 8R, hence on closedBall a (8R) by max modulus
  have hg_bd : ∀ z ∈ Metric.ball a (4 * R), ‖g z / g a‖ ≤ Real.exp (δ * R ^ 2) := by
    have hcb : DiffContOnCl ℂ (fun z => g z / g a) (Metric.ball a (8 * R)) :=
      (hg_diff.div_const (g a)).diffContOnCl
    have hmax : ∀ z ∈ closure (Metric.ball a (8 * R)), ‖g z / g a‖ ≤ Real.exp (δ * R ^ 2) := by
      intro z hz
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hcb (fun w hw => ?_) hz
      rw [frontier_ball a (by linarith : (8 * R : ℝ) ≠ 0)] at hw
      have hPa_ne : (∏ r ∈ S, (a - r.1)) ≠ 0 := by
        intro h0
        have := hfac a
        rw [h0, zero_mul] at this
        exact hfa this
      have hPa_pos : 0 < ‖∏ r ∈ S, (a - r.1)‖ := norm_pos_iff.mpr hPa_ne
      have hPw_pos : 0 < ‖∏ r ∈ S, (w - r.1)‖ := lt_of_lt_of_le hPa_pos (hP_ge w hw)
      have hrel : ‖g w / g a‖ * ‖∏ r ∈ S, (w - r.1)‖ = ‖f w / f a‖ * ‖∏ r ∈ S, (a - r.1)‖ := by
        rw [← norm_mul, ← norm_mul]
        congr 1
        rw [hfac w, hfac a]
        have hga' : g a ≠ 0 := hga_ne
        field_simp [hPa_ne, hga']
      have hle1 : ‖g w / g a‖ * ‖∏ r ∈ S, (a - r.1)‖ ≤ ‖f w / f a‖ * ‖∏ r ∈ S, (a - r.1)‖ := by
        calc ‖g w / g a‖ * ‖∏ r ∈ S, (a - r.1)‖
            ≤ ‖g w / g a‖ * ‖∏ r ∈ S, (w - r.1)‖ :=
              mul_le_mul_of_nonneg_left (hP_ge w hw) (norm_nonneg _)
          _ = ‖f w / f a‖ * ‖∏ r ∈ S, (a - r.1)‖ := hrel
      exact (le_of_mul_le_mul_right hle1 hPa_pos).trans (hf_sph w hw)
    intro z hz
    exact hmax z (subset_closure (Metric.ball_subset_ball (by linarith) hz))
  -- Apply Borel-Carathéodory
  have hbc := borel_caratheodory_logDeriv_diff hR_pos (by positivity) hba_le
    hg_diff.differentiableOn hg_ne_ball hg_bd
  -- Relate logDeriv f to sum + logDeriv g at a and b
  have hlogDeriv_fac : ∀ z : ℂ, f z ≠ 0 → g z ≠ 0 →
      logDeriv f z = (∑ r ∈ S, (z - r.1)⁻¹) + logDeriv g z := by
    intro z hfz hgz
    have hP_ne : (∏ r ∈ S, (z - r.1)) ≠ 0 := by
      intro h0; rw [hfac z, h0, zero_mul] at hfz; exact hfz rfl
    have hP_diff_and_log : ∀ (T : Finset (Σ z : ℂ, Fin (analyticOrderNatAt f z))),
        (∏ r ∈ T, (z - r.1)) ≠ 0 →
        DifferentiableAt ℂ (fun w => ∏ r ∈ T, (w - r.1)) z ∧
        logDeriv (fun w => ∏ r ∈ T, (w - r.1)) z = ∑ r ∈ T, (z - r.1)⁻¹ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨differentiableAt_const _, ?_⟩
        simp [logDeriv_apply]
      | insert r T hr ih =>
        intro hneT
        rw [Finset.prod_insert hr] at hneT
        have hr_ne : z - r.1 ≠ 0 := left_ne_zero_of_mul hneT
        have hT_ne : (∏ x ∈ T, (z - x.1)) ≠ 0 := right_ne_zero_of_mul hneT
        obtain ⟨hT_diff, hT_log⟩ := ih hT_ne
        have hfun : (fun w => ∏ x ∈ insert r T, (w - x.1)) =
            (fun w => w - r.1) * (fun w => ∏ x ∈ T, (w - x.1)) := by
          ext w; simp [Finset.prod_insert hr]
        have hr_diff : DifferentiableAt ℂ (fun w : ℂ => w - r.1) z :=
          differentiableAt_id.sub (differentiableAt_const _)
        rw [hfun]
        refine ⟨hr_diff.mul hT_diff, ?_⟩
        rw [logDeriv_mul z hr_ne hT_ne hr_diff hT_diff, hT_log, Finset.sum_insert hr]
        congr 1
        rw [logDeriv_apply]
        have hd : deriv (fun w : ℂ => w - r.1) z = 1 := by
          simpa using ((hasDerivAt_id z).sub_const r.1).deriv
        rw [hd, one_div]
    obtain ⟨hP_diff, hP_log⟩ := hP_diff_and_log S hP_ne
    have hmul : logDeriv f z = logDeriv (fun w => ∏ r ∈ S, (w - r.1)) z + logDeriv g z := by
      have heq : f = (fun w => ∏ r ∈ S, (w - r.1)) * g := funext hfac
      conv_lhs => rw [heq]
      exact logDeriv_mul z hP_ne hgz hP_diff (hg_diff z)
    rw [hmul, hP_log]
  have hdiff_eq : (∑ r ∈ S, ((a - r.1)⁻¹ - (b - r.1)⁻¹)) - (logDeriv f a - logDeriv f b) =
      logDeriv g b - logDeriv g a := by
    rw [hlogDeriv_fac a hfa hga_ne, hlogDeriv_fac b hfb hgb_ne, Finset.sum_sub_distrib]
    ring
  rw [dist_eq_norm, hdiff_eq]
  calc ‖logDeriv g b - logDeriv g a‖
      ≤ 8 * (δ * R ^ 2 + 1) / R ^ 2 * d := hbc
    _ = 8 * δ * d + 8 * d / R ^ 2 := by field_simp [hR_pos.ne']
    _ < ε / 2 + ε / 2 := by
        have h1 : 8 * δ * d < ε / 2 := by
          dsimp only [δ]
          have hdp : 0 < d + 1 := by linarith
          calc 8 * (ε / (16 * (d + 1))) * d = ε / 2 * (d / (d + 1)) := by field_simp [hdp.ne']; ring
            _ < ε / 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one hdp).mpr (by linarith)) (half_pos hε)
            _ = ε / 2 := mul_one _
        have h2 : 8 * d / R ^ 2 < ε / 2 := by
          have hR2 : 16 * (d + 1) < R ^ 2 * ε := (div_lt_iff₀ hε).mp hR_sq2
          rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
          nlinarith
        linarith
    _ = ε := add_halves ε
