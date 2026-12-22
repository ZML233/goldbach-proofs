import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Defs
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.PrimeDistributionChebyshev

-- Uses lixiang90's PrimeDistributionChebyshev first Mertens estimate.
noncomputable section
open Finset Filter MeasureTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical
namespace Lay

private def wtQ (N p : ℕ) : ℝ := X N p / p

private lemma xord {N p q : ℕ} (hL : 0 < L N) (hp : p.Prime) (hq : q.Prime) :
    X N p ≤ X N q ↔ p ≤ q := by
  unfold X
  rw [div_le_div_iff_of_pos_right hL, Real.log_le_log_iff
    (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos), Nat.cast_le]

private lemma atomQ {N p : ℕ} (hL : 0 < L N) (hp : p.Prime) :
    0 ≤ wtQ N p ∧ wtQ N p ≤ 1 / L N := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp.one_le)
  unfold wtQ X
  rw [div_right_comm]
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hL.le⟩
  rw [div_le_iff₀ hp']
  linarith [Real.log_le_sub_one_of_pos hp']

private def cumQ (N : ℕ) (t : ℝ) :=
  (Nat.primesLE N).filter fun p => X N p ≤ t

private lemma mQ {N : ℕ} (hN : 2 ≤ N) (hL : 0 < L N) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(∑ p ∈ cumQ N t, wtQ N p) - t| ≤ mertensOneBound / L N := by
  have e : Real.exp (t * L N) ≤ N := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by exact_mod_cast (show 0 < N by omega)), Real.log_exp]
    exact mul_le_of_le_one_left hL.le ht'
  have heq : cumQ N t = Nat.primesLE ⌊Real.exp (t * L N)⌋₊ := by
    ext p
    simp only [cumQ, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (Real.exp_pos _).le]
    by_cases hp : p.Prime
    · have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      rw [X, div_le_iff₀ hL, Real.log_le_iff_le_exp hp']
      exact ⟨fun h => ⟨h.2, hp⟩, fun h => ⟨⟨by exact_mod_cast h.1.trans e, hp⟩, h.1⟩⟩
    · simp [hp]
  have h := abs_mertens_one_sub_log_le (Real.one_le_exp (mul_nonneg ht hL.le))
  rw [Real.log_exp] at h
  rw [heq]
  have hw : ∀ p, wtQ N p = Real.log p / p / L N := fun p => div_right_comm _ _ _
  simp_rw [hw]
  rw [← Finset.sum_div]
  have hh := div_le_div_of_nonneg_right h hL.le
  have hh' := abs_div ((∑ p ∈ Nat.primesLE ⌊Real.exp (t * L N)⌋₊, Real.log p / p) - t * L N) (L N)
  rw [abs_of_pos hL] at hh'
  rwa [← hh', sub_div, mul_div_cancel_right₀ _ hL.ne'] at hh

private def errQ : ℝ := 2 * mertensOneBound + 2

private lemma massQ {N : ℕ} (hN : 2 ≤ N) (hL : 0 < L N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |a + (∑ p ∈ box N a b, wtQ N p) - b| ≤ (2*mertensOneBound+1) / L N := by
  have h := abs_le.mp (mQ hN hL ha (hab.trans hb))
  have k := abs_le.mp (mQ hN hL (ha.trans hab) hb)
  let s := (Nat.primesLE N).filter fun p => X N p < a
  have split (t : ℝ) (ht : a ≤ t) :
      (∑ p ∈ box N a t, wtQ N p) + (∑ p ∈ s, wtQ N p) =
        ∑ p ∈ cumQ N t, wtQ N p := by
    have hu : box N a t ∪ s = cumQ N t := by
      ext p
      simp only [box, s, cumQ, mem_union, mem_filter]
      grind
    have hd : Disjoint (box N a t) s := by
      simp only [disjoint_left, box, s, mem_filter]
      grind
    rw [← sum_union hd, hu]
  have h0 : 0 ≤ ∑ p ∈ box N a a, wtQ N p :=
    sum_nonneg fun p hp => (atomQ hL (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).1
  have h1 : (∑ p ∈ box N a a, wtQ N p) ≤ 1 / L N := by
    rcases (box N a a).eq_empty_or_nonempty with he|⟨p,hp⟩
    · rw [he, sum_empty]
      positivity
    have pp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    rw [sum_eq_single_of_mem p hp]
    · exact (atomQ hL pp).2
    intro q hq hne
    have pq := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
    exact (hne (le_antisymm ((xord hL pq pp).mp
      ((mem_filter.mp hq).2.2.trans (mem_filter.mp hp).2.1))
      ((xord hL pp pq).mp ((mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.1)))).elim
  rw [add_div, mul_div_assoc]
  exact abs_le.mpr ⟨by linarith [split a le_rfl, split b hab],
    by linarith [split a le_rfl, split b hab, one_div_pos.mpr hL]⟩

private lemma cellQ {g : ℝ → ℝ} {D E u w t : ℝ} (hg : Continuous g)
    (hl : ∀ x y, |g x - g y| ≤ D * |x-y|) (hd : 0 ≤ D)
    (hw : 0 ≤ w) (h₁ : t - E ≤ u) (h₂ : u + w ≤ t + E) :
    |w * g t - (∫ x in u..u+w, g x)| ≤ D * E * w := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := u+w) (C := D*E) (f := fun x => g t - g x) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [Real.norm_eq_abs]
      exact (hl t x).trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩) hd))
  rwa [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, abs_of_nonneg hw,
    Real.norm_eq_abs] at h

private lemma transportQ {N : ℕ} (hN : 2 ≤ N) (hL : 0 < L N) {a b D : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) {g : ℝ → ℝ} (hg : Continuous g)
    (hl : ∀ x y, |g x - g y| ≤ D * |x-y|) (hd : 0 ≤ D)
    (s : Finset ℕ) (hs : s ⊆ box N a b)
    (hc : ∀ p ∈ s, box N a (X N p) ⊆ s) :
    |(∑ p ∈ s, wtQ N p * g (X N p)) - (∫ x in a..a+(∑ p ∈ s, wtQ N p), g x)| ≤
      D * (errQ / L N) * (∑ p ∈ s, wtQ N p) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hlt ih =>
    have hp := mem_filter.mp (hs (mem_insert_self p s))
    have pp := Nat.prime_of_mem_primesLE hp.1
    have hs' : s ⊆ box N a b := fun q hq => hs (mem_insert_of_mem hq)
    have hq' (q : ℕ) (hq : q ∈ s) := Nat.prime_of_mem_primesLE (mem_filter.mp (hs' hq)).1
    have hi := ih hs' (by
      intro q hq r hr
      rcases mem_insert.mp (hc q (mem_insert_of_mem hq) hr) with rfl|hr'
      · exact False.elim ((hlt q hq).not_ge
          ((xord hL pp (hq' q hq)).mp (mem_filter.mp hr).2.2))
      · exact hr')
    have eq : box N a (X N p) = insert p s := by
      refine Subset.antisymm (hc p (mem_insert_self _ _)) ?_
      intro q hq
      refine mem_filter.mpr ⟨(mem_filter.mp (hs hq)).1, (mem_filter.mp (hs hq)).2.1, ?_⟩
      rcases mem_insert.mp hq with rfl|hq
      · exact le_rfl
      · exact (xord hL (hq' q hq) pp).mpr (hlt q hq).le
    have pn : p ∉ s := fun h => (hlt p h).false
    have hm := abs_le.mp (massQ hN hL ha hp.2.1 (hp.2.2.trans hb))
    rw [eq, sum_insert pn, add_div, mul_div_assoc] at hm
    obtain ⟨hw,hw'⟩ := atomQ hL pp
    let u := a + ∑ q ∈ s, wtQ N q
    have he : errQ / L N = 2 * (mertensOneBound / L N) + 2 * (1 / L N) := by
      unfold errQ
      ring
    have hj := cellQ (u := u) (E := errQ / L N) (t := X N p) hg hl hd hw
      (by rw [he]; unfold u; linarith)
      (by rw [he]; unfold u; linarith)
    rw [sum_insert pn, sum_insert pn, show a + (wtQ N p + ∑ q ∈ s, wtQ N q) =
      u + wtQ N p by unfold u; ring, ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable a u) (hg.intervalIntegrable u (u + wtQ N p))]
    rw [add_comm (wtQ N p * _), add_sub_add_comm, mul_add, add_comm (_ * wtQ N p)]
    exact (abs_add_le _ _).trans (add_le_add hi hj)

theorem quadrature : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, 2 ≤ N →
    ∀ (a b M D : ℝ) (f : ℝ → ℝ), 0 ≤ a → b ≤ 1 → 0 ≤ M → 0 ≤ D →
    peak a b f M → ls a b f D →
    |(∑ p ∈ box N a b, X N p / p * f (X N p)) - (∫ x in Set.Icc a b, f x)| ≤
      C * (M + D) / L N := by
  have hE : 1 ≤ errQ := by unfold errQ; linarith [mertensOneBound_pos]
  refine ⟨2 * errQ, by linarith, ?_⟩
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop errQ)] with N hN'
  intro hN a b M D f ha hb hM hD hpeak hls
  have hL : 0 < L N := by linarith
  have hE' : 0 < errQ := by linarith
  by_cases hab : a ≤ b
  swap
  · have he : box N a b = ∅ := by
      ext p
      simp only [box, mem_filter, notMem_empty, iff_false]
      exact fun h => hab (h.2.1.trans h.2.2)
    rw [he, sum_empty, Set.Icc_eq_empty_of_lt (lt_of_not_ge hab),
      setIntegral_empty, sub_zero, abs_zero]
    positivity
  let c := fun x : ℝ => min (max x a) b
  let g := fun x => f (c x)
  have hc (x : ℝ) : c x ∈ Set.Icc a b :=
    ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
  have hgf (x : ℝ) (hx : x ∈ Set.Icc a b) : g x = f x := by
    simp only [g, c, max_eq_left hx.1, min_eq_left hx.2]
  have hgl (x y : ℝ) : |g x - g y| ≤ D * |x-y| := by
    apply (hls _ (hc x) _ (hc y)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    exact (abs_min_sub_min_le_max (max x a) b (max y a) b).trans
      (max_le (abs_max_sub_max_le_abs x y a) (by rw [sub_self, abs_zero]; exact abs_nonneg _))
  have hgc : Continuous g := by
    have h : LipschitzWith ⟨D,hD⟩ g := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      exact hgl x y
    exact h.continuous
  let s := box N a b
  let w := ∑ p ∈ s, wtQ N p
  have ht := transportQ hN hL ha hb hgc hgl hD s (Subset.refl _) (by
    intro p hp q hq
    obtain ⟨hq', hqa, hqp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq', hqa, hqp.trans (mem_filter.mp hp).2.2⟩)
  have hm : |a + w - b| ≤ errQ / L N :=
    (massQ hN hL ha hab hb).trans (div_le_div_of_nonneg_right
      (by unfold errQ; linarith) hL.le)
  have hw : w ≤ 2 := by
    have h1 := div_le_one_of_le₀ hN' hL.le
    linarith [(abs_le.mp hm).2]
  have hI : (∫ x in Set.Icc a b, f x) = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun x hx => (hgf x hx).symm)
  have hS : (∑ p ∈ box N a b, X N p / p * f (X N p)) =
      ∑ p ∈ s, wtQ N p * g (X N p) := by
    refine sum_congr rfl fun p hp => ?_
    rw [hgf _ (mem_filter.mp hp).2]
    rfl
  have htail : |(∫ x in a..a+w, g x) - (∫ x in a..b, g x)| ≤ M * (errQ / L N) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable a b) (hgc.intervalIntegrable b (a+w)), add_sub_cancel_left,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
      (mul_le_mul_of_nonneg_left hm hM)
    intro x _
    rw [Real.norm_eq_abs]
    exact hpeak _ (hc x)
  rw [hS, hI]
  refine (abs_sub_le _ (∫ x in a..a+w, g x) _).trans ((add_le_add ht htail).trans ?_)
  calc
    _ ≤ D * (errQ / L N) * 2 + M * (errQ / L N) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl
    _ ≤ D * (errQ / L N) * 2 + M * (errQ / L N) * 2 := by
      linarith [show 0 ≤ M * (errQ / L N) by positivity]
    _ = _ := by ring

end Lay
