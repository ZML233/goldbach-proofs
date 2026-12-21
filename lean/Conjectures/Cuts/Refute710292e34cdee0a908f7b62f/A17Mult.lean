import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Window

section Sourcesmooth
open Finset

noncomputable section

namespace Am17Audit

/-- A coefficient after multiplication by the finite inverse Euler product. -/
def coeff (step : ℕ → ℝ) (s : Finset ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * f (x + ∑ i ∈ t, step i)

theorem coeff_insert (step : ℕ → ℝ) {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (f : ℝ → ℂ) (x : ℝ) :
    coeff step (insert a s) f x = coeff step s f x - coeff step s f (x + step a) := by
  unfold coeff
  rw [sum_powerset_insert ha, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro t ht
  have h : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  rw [card_insert_of_notMem h, sum_insert h, pow_succ, ← add_assoc]
  ring

theorem coeff_deriv (step : ℕ → ℝ) (s : Finset ℕ) {f g : ℝ → ℂ}
    (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (coeff step s f) (coeff step s g x) x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [show coeff step ∅ f = f from by funext y; simp [coeff]]
    simpa [coeff] using hd x
  | @insert a s ha ih =>
    simp only [show coeff step (insert a s) f =
      fun y => coeff step s f y - coeff step s f (y + step a) from
      funext (coeff_insert step ha f), coeff_insert step ha g]
    exact (ih x).sub ((ih (x + step a)).comp_add_const x (step a))

/-- Use a derivative for up to l factors, then use the triangle inequality. -/
theorem coeff_bound (step : ℕ → ℝ) (s : Finset ℕ) (F : ℕ → ℝ → ℂ)
    (l : ℕ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hs : ∀ i ∈ s, ‖step i‖ ≤ r)
    (hb : ∀ j ≤ l, ∀ x, ‖F j x‖ ≤ C)
    (hd : ∀ j < l, ∀ x, HasDerivAt (F j) (F (j+1) x) x)
    (x : ℝ) :
    ‖coeff step s (F 0) x‖ ≤ C * r ^ (min s.card l) * 2 ^ (s.card - l) := by
  induction s using Finset.induction_on generalizing F l x with
  | empty => simpa [coeff] using hb 0 (Nat.zero_le l) x
  | @insert a s ha ih =>
    rw [coeff_insert step ha, card_insert_of_notMem ha]
    have hs' : ∀ i ∈ s, ‖step i‖ ≤ r := fun i hi => hs i (mem_insert_of_mem hi)
    cases l with
    | zero =>
      have h := fun y => ih F 0 hs' hb hd y
      refine (norm_sub_le _ _).trans ((add_le_add (h x) (h (x + step a))).trans ?_)
      simp only [Nat.min_zero, pow_zero, mul_one, Nat.sub_zero, pow_succ]
      exact le_of_eq (by ring)
    | succ l =>
      have hd' := coeff_deriv step s (hd 0 (Nat.succ_pos l))
      have hder : ∀ y ∈ Set.univ, ‖deriv (coeff step s (F 0)) y‖ ≤
          C * r ^ (min s.card l) * 2 ^ (s.card - l) := by
        intro y _
        rw [(hd' y).deriv]
        exact ih (fun j => F (j+1)) l hs'
          (fun j hj => hb (j+1) (Nat.succ_le_succ hj))
          (fun j hj => hd (j+1) (Nat.succ_lt_succ hj)) y
      rw [norm_sub_rev]
      have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => (hd' y).differentiableAt) hder (Set.mem_univ x) (Set.mem_univ (x + step a))
      rw [add_sub_cancel_left] at hmv
      refine hmv.trans ((mul_le_mul_of_nonneg_left (hs a (mem_insert_self a s))
        (by positivity)).trans ?_)
      rw [Nat.succ_sub_succ_eq_sub, show min (s.card + 1) (l+1) = min s.card l + 1 by omega,
        pow_succ]
      exact le_of_eq (by ring)

end Am17Audit

open scoped ContDiff Topology
namespace V17

def χ (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

theorem χ_contDiff : ContDiff ℝ ∞ χ := by
  unfold χ
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem χ_one {x : ℝ} (hx : x ≤ 1) : χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem χ_zero {x : ℝ} (hx : 2 ≤ x) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem χ_mem (x : ℝ) : χ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem χ_antitone : Antitone χ :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_left h _)

def dyadicWeight (H D h : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  ((χ (x/2) - χ x : ℝ) : ℂ) *
    Complex.exp (-Complex.I * w * ((H - D*x : ℝ) : ℂ) / (h : ℂ))

theorem dyadicWeight_zero (H D h : ℝ) (w : ℂ) {x : ℝ} (hx : x ≤ 1 ∨ 4 ≤ x) :
    dyadicWeight H D h w x = 0 := by
  rcases hx with hx | hx
  · simp [dyadicWeight, χ_one hx, χ_one (show x / 2 ≤ 1 by linarith)]
  · simp [dyadicWeight, χ_zero (show 2 ≤ x by linarith), χ_zero (show 2 ≤ x/2 by linarith)]

theorem dyadicWeight_support (H D h : ℝ) (w : ℂ) :
    Function.support (dyadicWeight H D h w) ⊆ Set.Ioo 1 4 := by
  intro x hx
  exact ⟨lt_of_not_ge (fun h₁ => hx (dyadicWeight_zero H D h w (Or.inl h₁))),
    lt_of_not_ge (fun h₂ => hx (dyadicWeight_zero H D h w (Or.inr h₂)))⟩

theorem dyadicWeight_iteratedDeriv_zero (H D h : ℝ) (w : ℂ) (j : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (1 : ℝ) 4) : iteratedDeriv j (dyadicWeight H D h w) x = 0 := by
  have he : dyadicWeight H D h w =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact by
      change dyadicWeight H D h w y = 0
      by_contra hn
      exact hy (Set.Ioo_subset_Icc_self (dyadicWeight_support H D h w hn))
  rw [he.iteratedDeriv_eq j, iteratedDeriv_const_zero]

private abbrev WeightParam := ℝ × ℝ × ℂ

private def normalizedWeight (p : WeightParam) (x : ℝ) : ℂ :=
  ((χ (x/2) - χ x : ℝ) : ℂ) *
    Complex.exp (-Complex.I * p.2.2 * ((p.1 - p.2.1*x : ℝ) : ℂ))

private theorem dyadicWeight_normalized (H D h : ℝ) (w : ℂ) :
    dyadicWeight H D h w = normalizedWeight (H/h,D/h,w) := by
  funext x
  unfold dyadicWeight normalizedWeight
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
  congr 2
  ring

private theorem normalizedWeight_smooth :
    ContDiff ℝ ∞ (fun q : WeightParam × ℝ => normalizedWeight q.1 q.2) := by
  unfold normalizedWeight
  refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) (ContDiff.cexp ?_)
  · exact (χ_contDiff.comp (contDiff_snd.div_const _)).sub (χ_contDiff.comp contDiff_snd)
  · exact (contDiff_const.mul contDiff_fst.snd.snd).mul
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.fst.sub (contDiff_fst.snd.fst.mul contDiff_snd)))

private theorem normalizedWeight_iteratedDeriv_smooth (j : ℕ) :
    ContDiff ℝ ∞ (fun q : WeightParam × ℝ => iteratedDeriv j (normalizedWeight q.1) q.2) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using normalizedWeight_smooth
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    apply ContDiff.fderiv_apply
      (f := fun q : WeightParam × ℝ => iteratedDeriv j (normalizedWeight q.1))
      (m := ∞) (g := Prod.snd) (k := fun _ => (1 : ℝ))
    · exact ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    · exact contDiff_snd
    · exact contDiff_const
    · simp


theorem dyadicWeight_contDiff (H D h : ℝ) (w : ℂ) :
    ContDiff ℝ ∞ (dyadicWeight H D h w) := by
  rw [dyadicWeight_normalized]
  have hpair : ContDiff ℝ ∞ (fun x : ℝ => ((H/h,D/h,w), x)) :=
    contDiff_const.prodMk contDiff_id
  have hs := normalizedWeight_smooth.comp hpair
  exact hs

theorem dyadicWeight_hasDerivAt (H D h : ℝ) (w : ℂ) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j (dyadicWeight H D h w))
      (iteratedDeriv (j+1) (dyadicWeight H D h w) x) x := by
  rw [iteratedDeriv_succ]
  have hlt := ENat.natCast_lt_of_coe_top_le_withTop (N := ∞) le_rfl j
  exact ((dyadicWeight_contDiff H D h w).differentiable_iteratedDeriv j hlt x).hasDerivAt

theorem dyadicWeight_tsupport (H D h : ℝ) (w : ℂ) :
    tsupport (dyadicWeight H D h w) ⊆ Set.Icc 1 4 :=
  closure_minimal ((dyadicWeight_support H D h w).trans Set.Ioo_subset_Icc_self) isClosed_Icc

theorem dyadicWeight_hasCompactSupport (H D h : ℝ) (w : ℂ) :
    HasCompactSupport (dyadicWeight H D h w) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (dyadicWeight_tsupport H D h w)

theorem dyadicWeight_deriv_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H D h : ℝ) (w : ℂ), 1 ≤ D → D ≤ H → H ≤ h → ‖w‖ ≤ 7 →
      ∀ j ≤ l, ∀ x, ‖iteratedDeriv j (dyadicWeight H D h w) x‖ ≤ C := by
  let S : Set (WeightParam × ℝ) :=
    (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Metric.closedBall 0 7) ×ˢ Set.Icc 1 4
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).prod isCompact_Icc
  let A (q : WeightParam × ℝ) (j : ℕ) := ‖iteratedDeriv j (normalizedWeight q.1) q.2‖
  have hA : Continuous (fun q => ∑ j ∈ range (l+1), A q j) :=
    continuous_finsetSum _ (fun j _ => (normalizedWeight_iteratedDeriv_smooth j).continuous.norm)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro H D h w hD hDH hH hw j hj x
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 4
  · have dpos : 0 < D := zero_lt_one.trans_le hD
    have Hpos := dpos.trans_le hDH
    have hpos := Hpos.trans_le hH
    let q : WeightParam × ℝ := ((H/h,D/h,w),x)
    have hq : q ∈ S :=
      ⟨⟨⟨div_nonneg Hpos.le hpos.le, (div_le_one hpos).mpr hH⟩,
        ⟨div_nonneg dpos.le hpos.le, (div_le_one hpos).mpr (hDH.trans hH)⟩,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩, hx⟩
    rw [dyadicWeight_normalized]
    change A q j ≤ max 1 C
    calc
      A q j ≤ ∑ i ∈ range (l+1), A q i :=
        single_le_sum (f := A q) (fun i _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ ‖∑ i ∈ range (l+1), A q i‖ := Real.le_norm_self _
      _ ≤ C := hC q hq
      _ ≤ max 1 C := le_max_right _ _
  · rw [dyadicWeight_iteratedDeriv_zero H D h w j hx, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

theorem dyadicWeight_coeff_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H D h : ℝ) (w : ℂ), 1 ≤ D → D ≤ H → H ≤ h → ‖w‖ ≤ 7 →
      ∀ (step : ℕ → ℝ) (s : Finset ℕ) (r : ℝ), 0 ≤ r → (∀ i ∈ s, ‖step i‖ ≤ r) →
      ∀ x, ‖Am17Audit.coeff step s (dyadicWeight H D h w) x‖ ≤
        C * r ^ (min s.card l) * 2 ^ (s.card - l) := by
  obtain ⟨C, hC, hb⟩ := dyadicWeight_deriv_bound l
  refine ⟨C, hC, ?_⟩
  intro H D h w hD hDH hH hw step s r hr hs x
  simpa only [iteratedDeriv_zero] using
    Am17Audit.coeff_bound step s (fun j => iteratedDeriv j (dyadicWeight H D h w)) l hC.le hr hs
      (hb H D h w hD hDH hH hw) (fun j _ => dyadicWeight_hasDerivAt H D h w j) x

theorem dyadicWeight_log_coeff_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H D h : ℝ) (w : ℂ), 1 ≤ D → D ≤ H → H ≤ h → ‖w‖ ≤ 7 →
      ∀ (s : Finset ℕ) (r : ℝ), 0 ≤ r → (∀ i ∈ s, Real.log i ≤ D*r) →
      ∀ x, ‖Am17Audit.coeff (fun i => Real.log i / D) s (dyadicWeight H D h w) x‖ ≤
        C * r ^ (min s.card l) * 2 ^ (s.card - l) := by
  obtain ⟨C, hC, hb⟩ := dyadicWeight_coeff_bound l
  refine ⟨C, hC, ?_⟩
  intro H D h w hD hDH hH hw s r hr hs
  refine hb H D h w hD hDH hH hw _ s r hr ?_
  intro i hi
  have hd : 0 < D := zero_lt_one.trans_le hD
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg i) hd.le), div_le_iff₀ hd,
    mul_comm r D]
  exact hs i hi

/-- Logarithmic location of every nonzero coefficient with at most l differences. -/
theorem dyadicWeight_log_coeff_support {H D h y : ℝ} {w : ℂ} {s : Finset ℕ} {l : ℕ}
    (hD : 0 < D) (hs : ∀ i ∈ s, Real.log i ≤ D) (hl : s.card ≤ l)
    (hn : Am17Audit.coeff (fun i => Real.log i / D) s (dyadicWeight H D h w)
      ((H-y)/D) ≠ 0) :
    y ∈ Set.Ioo (H-4*D) (H-D+(l:ℝ)*D) := by
  unfold Am17Audit.coeff at hn
  obtain ⟨t, ht, htne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hts := mem_powerset.mp ht
  have hloc := dyadicWeight_support H D h w (Function.mem_support.mpr (right_ne_zero_of_mul htne))
  rw [← sum_div, ← add_div] at hloc
  have hlo := (lt_div_iff₀ hD).mp hloc.1
  have hhi := (div_lt_iff₀ hD).mp hloc.2
  have hsum : 0 ≤ ∑ i ∈ t, Real.log i := sum_nonneg fun i _ => Real.log_natCast_nonneg i
  have hupper : ∑ i ∈ t, Real.log i ≤ (l:ℝ)*D := by
    calc
      _ ≤ ∑ _i ∈ t, D := sum_le_sum fun i hi => hs i (hts hi)
      _ = (t.card:ℝ)*D := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (l:ℝ)*D := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card hts).trans hl)) hD.le
  exact ⟨by linarith, by linarith⟩

theorem dyadicWeight_eval (H D h y : ℝ) (w : ℂ) (hD : D ≠ 0) :
    dyadicWeight H D h w ((H-y)/D) =
      ((χ ((H-y)/(2*D)) - χ ((H-y)/D) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * w * (y:ℂ) / (h:ℂ)) := by
  have he : H - D * ((H-y)/D) = y := by rw [mul_div_cancel₀ _ hD, sub_sub_cancel]
  rw [dyadicWeight, he, div_div, mul_comm D (2 : ℝ)]

end V17
end
end Sourcesmooth

section Sourcecoeff
open Finset
open scoped Classical
noncomputable section



namespace V17

private theorem qc_prod_pos {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    0 < ∏ p ∈ A, p :=
  Finset.prod_pos fun p hp => (hA p hp).pos

private theorem qc_shift (H D : ℝ) {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    {m : ℕ} (hm : 0 < m) :
    (H - Real.log (↑(m * ∏ p ∈ A, p) : ℝ)) / D + (∑ p ∈ A, Real.log p / D) =
      (H - Real.log m) / D := by
  have hprod : (↑(∏ p ∈ A, p) : ℝ) ≠ 0 := by exact_mod_cast (qc_prod_pos hA).ne'
  rw [Nat.cast_mul, Real.log_mul (by positivity) hprod, Nat.cast_prod,
    Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hA p hp).ne_zero),
    ← sum_div, ← add_div]
  ring

private theorem qc_preimage {K n : ℕ} {H D : ℝ} {A : Finset ℕ} {f : ℝ → ℂ}
    (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hf : ∀ x < 0, f x = 0) (hn : 0 < n)
    (hA : ∀ p ∈ A, Nat.Prime p) (ha : ∀ p ∈ A, p ∣ n)
    (hne : f ((H - Real.log n) / D + ∑ p ∈ A, Real.log p / D) ≠ 0) :
    ∃ m ∈ Icc 1 K, n = m * ∏ p ∈ A, p := by
  have hs : A ⊆ n.primeFactors :=
    fun p hp => Nat.mem_primeFactors.mpr ⟨hA p hp, ha p hp, hn.ne'⟩
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs)
    (Nat.prod_primeFactors_dvd n)
  obtain ⟨m, hm⟩ := hd
  rw [mul_comm] at hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun he => by
    rw [he, zero_mul] at hm
    exact hn.ne' hm
  rw [hm, qc_shift H D hA hm0] at hne
  refine ⟨m, mem_Icc.mpr ⟨hm0, ?_⟩, hm⟩
  by_contra! h
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr hK) (Nat.cast_lt.mpr h : (K:ℝ) < m)
  exact hne (hf _ (div_neg_of_neg_of_pos (sub_neg.mpr (hH.trans_lt hlog)) hD))

theorem quotient_coeff_preimage {K n : ℕ} {H D : ℝ} {S : Finset ℕ} {f : ℝ → ℂ}
    (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hS : ∀ p ∈ S, Nat.Prime p) (hf : ∀ x < 0, f x = 0) (hn : 0 < n)
    (hc : Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n)) f
      ((H - Real.log n) / D) ≠ 0) :
    ∃ A ⊆ S, ∃ m ∈ Icc 1 K, n = m * ∏ p ∈ A, p := by
  unfold Am17Audit.coeff at hc
  obtain ⟨A, hA, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have ha := mem_powerset.mp hA
  have hs : A ⊆ S := ha.trans (filter_subset _ _)
  exact ⟨A, hs, qc_preimage hK hH hD hf hn (fun p hp => hS p (hs hp))
    (fun p hp => (mem_filter.mp (ha hp)).2) (right_ne_zero_of_mul hne)⟩

theorem quotient_coeff_mem {K m : ℕ} {A S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ K) (hA : A ⊆ S) (hm : m ∈ Icc 1 K) :
    (m * ∏ p ∈ A, p) ∈ (Icc 1 (K * ∏ p ∈ S, p)).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K) := by
  have hm' := mem_Icc.mp hm
  have hd := qc_prod_pos (fun p hp => (hS p (hA hp)).1)
  have he := qc_prod_pos (fun p hp => (hS p hp).1)
  have hle := Nat.le_of_dvd he (prod_dvd_prod_of_subset _ _ (fun p => p) hA)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm'.1 hd, Nat.mul_le_mul hm'.2 hle⟩, ?_⟩
  intro p hp hpn
  rcases hp.dvd_mul.mp hpn with h | h
  · exact (Nat.le_of_dvd hm'.1 h).trans hm'.2
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun i => i)).mp h
    exact (Nat.le_of_dvd (hS q (hA hq)).1.pos hpq).trans (hS q (hA hq)).2


private theorem qc_mul_prod {W : ℕ → ℂ}
    (hW : ∀ m n, 0 < m → 0 < n → W (m * n) = W m * W n)
    {m : ℕ} (hm : 0 < m) {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    W (m * ∏ p ∈ A, p) = W m * ∏ p ∈ A, W p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have hA' : ∀ q ∈ A, Nat.Prime q := fun q hq => hA q (mem_insert_of_mem hq)
    rw [prod_insert hp, prod_insert hp, mul_left_comm m p,
      hW p _ (hA p (mem_insert_self ..)).pos (Nat.mul_pos hm (qc_prod_pos hA')),
      ih hA', mul_left_comm]

private theorem qc_reindex {K : ℕ} {H D : ℝ} {S A U : Finset ℕ} {f : ℝ → ℂ}
    {W : ℕ → ℂ} (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hf : ∀ x < 0, f x = 0)
    (hW : ∀ m n, 0 < m → 0 < n → W (m * n) = W m * W n)
    (hA : ∀ p ∈ A, Nat.Prime p) (ha : A ⊆ S)
    (hU : ∀ n ∈ U, 0 < n) (hmem : ∀ m ∈ Icc 1 K, (m * ∏ p ∈ A, p) ∈ U) :
    (∑ m ∈ Icc 1 K, W m * f ((H - Real.log m) / D)) * (∏ p ∈ A, -W p) =
      ∑ n ∈ U, if A ⊆ S.filter (· ∣ n) then
        W n * ((-1 : ℂ) ^ A.card * f ((H - Real.log n) / D + ∑ p ∈ A, Real.log p / D))
        else 0 := by
  let d := ∏ p ∈ A, p
  have hd : 0 < d := qc_prod_pos hA
  have hsub : (Icc 1 K).image (fun m => m * d) ⊆ U := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    exact hmem m hm
  have hinj : Set.InjOn (fun m => m * d) (↑(Icc 1 K) : Set ℕ) :=
    fun _ _ _ _ he => mul_right_cancel₀ hd.ne' he
  rw [← sum_subset hsub, sum_image hinj, sum_mul, prod_neg]
  · refine sum_congr rfl ?_
    intro m hm
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hinc : A ⊆ S.filter (· ∣ m * d) := by
      intro p hp
      exact mem_filter.mpr ⟨ha hp, dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun i => i) hp) m⟩
    rw [ite_eq_left hinc]
    dsimp only [d]
    rw [qc_shift H D hA hm0, qc_mul_prod hW hm0 hA]
    ring
  · intro n hn hout
    split
    next h =>
      have hz : f ((H - Real.log n) / D + ∑ p ∈ A, Real.log p / D) = 0 := by
        by_contra hne
        obtain ⟨m, hm, he⟩ := qc_preimage hK hH hD hf (hU n hn) hA
          (fun p hp => (mem_filter.mp (h hp)).2) hne
        exact hout (mem_image.mpr ⟨m, hm, he.symm⟩)
      rw [hz, mul_zero, mul_zero]
    next => rfl

theorem quotient_coeff_on {K : ℕ} {H D : ℝ} {S U : Finset ℕ}
    {χ : ℕ → ℂ} {f : ℝ → ℂ}
    (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hχ : ∀ m n, 0 < m → 0 < n → χ (m * n) = χ m * χ n)
    (hf : ∀ x < 0, f x = 0)
    (hU : ∀ n ∈ U, 0 < n)
    (hmem : ∀ A ⊆ S, ∀ m ∈ Icc 1 K, (m * ∏ p ∈ A, p) ∈ U) :
    (∑ m ∈ Icc 1 K, χ m / (Real.sqrt m : ℂ) * f ((H - Real.log m) / D)) *
      (∏ p ∈ S, (1 - χ p / (Real.sqrt p : ℂ))) =
    ∑ n ∈ U, χ n / (Real.sqrt n : ℂ) *
      Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n)) f
        ((H - Real.log n) / D) := by
  let W (m : ℕ) := χ m / (Real.sqrt m : ℂ)
  have hW : ∀ m n, 0 < m → 0 < n → W (m * n) = W m * W n := by
    intro m n hm hn
    unfold W
    rw [hχ m n hm hn, Nat.cast_mul, Real.sqrt_mul (by positivity),
      Complex.ofReal_mul, div_mul_div_comm]
  have hprod : (∏ p ∈ S, (1 - χ p / (Real.sqrt p : ℂ))) =
      ∑ A ∈ S.powerset, ∏ p ∈ A, -W p := by
    simp only [sub_eq_add_neg, prod_one_add, W]
  rw [hprod, mul_sum]
  calc
    _ = ∑ A ∈ S.powerset, ∑ n ∈ U, if A ⊆ S.filter (· ∣ n) then
          W n * ((-1 : ℂ) ^ A.card * f ((H - Real.log n) / D + ∑ p ∈ A, Real.log p / D))
          else 0 := by
      refine sum_congr rfl ?_
      intro A hA
      have ha := mem_powerset.mp hA
      exact qc_reindex hK hH hD hf hW (fun p hp => hS p (ha hp)) ha hU (hmem A ha)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro n hn
      have he : S.powerset.filter (fun A => A ⊆ S.filter (· ∣ n)) =
          (S.filter (· ∣ n)).powerset := by
        ext A
        rw [mem_filter, mem_powerset, mem_powerset]
        exact and_iff_right_of_imp fun ha => ha.trans (filter_subset _ _)
      rw [← sum_filter, he, Am17Audit.coeff, mul_sum]

theorem quotient_coeff {K : ℕ} {H D : ℝ} {S : Finset ℕ}
    {χ : ℕ → ℂ} {f : ℝ → ℂ}
    (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ K)
    (hχ : ∀ m n, 0 < m → 0 < n → χ (m * n) = χ m * χ n)
    (hf : ∀ x < 0, f x = 0) :
    (∑ m ∈ Icc 1 K, χ m / (Real.sqrt m : ℂ) * f ((H - Real.log m) / D)) *
      (∏ p ∈ S, (1 - χ p / (Real.sqrt p : ℂ))) =
    ∑ n ∈ (Icc 1 (K * ∏ p ∈ S, p)).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K),
      χ n / (Real.sqrt n : ℂ) *
        Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n)) f
          ((H - Real.log n) / D) :=
  quotient_coeff_on hK hH hD (fun p hp => (hS p hp).1) hχ hf
    (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1)
    (fun _ ha _ hm => quotient_coeff_mem hS ha hm)

theorem quotient_coeff_support {K n : ℕ} {H D : ℝ} {S : Finset ℕ} {f : ℝ → ℂ}
    (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ K) (hf : ∀ x < 0, f x = 0) (hn : 0 < n)
    (hc : Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n)) f
      ((H - Real.log n) / D) ≠ 0) :
    n ∈ (Icc 1 (K * ∏ p ∈ S, p)).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K) := by
  obtain ⟨A, ha, m, hm, rfl⟩ :=
    quotient_coeff_preimage hK hH hD (fun p hp => (hS p hp).1) hf hn hc
  exact quotient_coeff_mem hS ha hm

theorem quotient_coeff_Icc {K : ℕ} {H D : ℝ} {S : Finset ℕ}
    {χ : ℕ → ℂ} {f : ℝ → ℂ}
    (hK : 0 < K) (hH : H ≤ Real.log K) (hD : 0 < D)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ K)
    (hχ : ∀ m n, 0 < m → 0 < n → χ (m * n) = χ m * χ n)
    (hf : ∀ x < 0, f x = 0) :
    (∑ m ∈ Icc 1 K, χ m / (Real.sqrt m : ℂ) * f ((H - Real.log m) / D)) *
      (∏ p ∈ S, (1 - χ p / (Real.sqrt p : ℂ))) =
    ∑ n ∈ Icc 1 (K * ∏ p ∈ S, p), χ n / (Real.sqrt n : ℂ) *
        Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n)) f
          ((H - Real.log n) / D) :=
  quotient_coeff_on hK hH hD (fun p hp => (hS p hp).1) hχ hf
    (fun _ hn => (mem_Icc.mp hn).1)
    (fun _ ha _ hm => (mem_filter.mp (quotient_coeff_mem hS ha hm)).1)

end V17
end
end Sourcecoeff

section Sourceorth
noncomputable section
open MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace V17

theorem norm_mult (K : ℕ) (x : X K) (n : ℕ) : ‖mult K x n‖ = 1 := by
  simp [mult, e, Complex.norm_exp]

theorem continuous_mult (K n : ℕ) : Continuous (fun x : X K => mult K x n) := by
  unfold mult e arg
  fun_prop

theorem mult_one (K : ℕ) (x : X K) : mult K x 1 = 1 := by
  simp [mult, arg, e]

theorem mult_mul (K : ℕ) (x : X K) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mult K x (m * n) = mult K x m * mult K x n := by
  have harg : arg K x (m * n) = arg K x m + arg K x n := by
    simp only [arg, Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply,
      Nat.cast_add, add_mul, sum_add_distrib]
  simp only [mult, harg, mul_add, e, Complex.ofReal_add, Complex.exp_add]

theorem mult_mu_pi (K : ℕ) :
    μ K = Measure.pi (fun _ : Fin (K+1) => volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  unfold μ
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

theorem mult_coord_integral (j : ℤ) :
    (∫ y in Set.Icc (0 : ℝ) 1,
      Complex.exp (j * (2 * (Real.pi : ℂ) * Complex.I) * y)) =
      if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj, Measure.real, Real.volume_Icc]
  have hc : (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hj)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I, hj]

theorem mult_pair_prod (K : ℕ) (x : X K) (m n : ℕ) :
    mult K x m * star (mult K x n) =
      ∏ i : Fin (K+1), Complex.exp
        (((((m.factorization i.val : ℤ) - n.factorization i.val) : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) * x i) := by
  rw [mult, mult, e, e, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_sum, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  simp only [arg, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem mult_integral_pair (K m n : ℕ) :
    (∫ x, mult K x m * star (mult K x n) ∂μ K) =
      if ∀ i : Fin (K+1), m.factorization i.val = n.factorization i.val then 1 else 0 := by
  let d : Fin (K+1) → ℤ := fun i => (m.factorization i.val : ℤ) - n.factorization i.val
  let f : Fin (K+1) → ℝ → ℂ := fun i y =>
    Complex.exp (d i * (2 * (Real.pi : ℂ) * Complex.I) * y)
  simp_rw [mult_pair_prod]
  rw [mult_mu_pi, integral_fintype_prod_eq_prod (E := fun _ => ℝ) f]
  have hf (i : Fin (K+1)) : (∫ y in Set.Icc (0 : ℝ) 1, f i y) =
      if m.factorization i.val = n.factorization i.val then 1 else 0 := by
    simpa only [d, sub_eq_zero, Int.natCast_inj] using mult_coord_integral (d i)
  simp_rw [hf]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem mult_orthogonal (K : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hpm : ∀ p ∈ m.primeFactors, p ≤ K) (hpn : ∀ p ∈ n.primeFactors, p ≤ K) :
    (∫ x, mult K x m * star (mult K x n) ∂μ K) = if m = n then 1 else 0 := by
  have hiff : (∀ i : Fin (K+1), m.factorization i.val = n.factorization i.val) ↔ m = n := by
    refine ⟨fun he => Nat.eq_of_factorization_eq hm.ne' hn.ne' fun p => ?_, ?_⟩
    · by_cases hp : p ≤ K
      · exact he ⟨p, Nat.lt_succ_of_le hp⟩
      · have em : m.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (fun h => hp (hpm p h))
        have en : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (fun h => hp (hpn p h))
        rw [em, en]
    · rintro rfl _
      rfl
  simp only [mult_integral_pair, hiff]

theorem continuous_mult_sum (K : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (fun x : X K => ∑ n ∈ s, a n * mult K x n) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_mult K n)

theorem integrable_mult_sum_norm_sq (K : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :
    Integrable (fun x => ‖∑ n ∈ s, a n * mult K x n‖ ^ 2) (μ K) :=
  ((continuous_mult_sum K s a).norm.pow 2).integrableOn_Icc


theorem mult_orthogonal_of_le (K : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmK : m ≤ K) (hnK : n ≤ K) :
    (∫ x, mult K x m * star (mult K x n) ∂μ K) = if m = n then 1 else 0 :=
  mult_orthogonal K hm hn (fun _ hp => (Nat.le_of_mem_primeFactors hp).trans hmK)
    (fun _ hp => (Nat.le_of_mem_primeFactors hp).trans hnK)

theorem mult_integral_sum_pair (K : ℕ) (s : Finset ℕ) (a b : ℕ → ℂ)
    (hs : ∀ n ∈ s, 0 < n) (hp : ∀ n ∈ s, ∀ p ∈ n.primeFactors, p ≤ K) :
    (∫ x, (∑ m ∈ s, a m * mult K x m) * star (∑ n ∈ s, b n * mult K x n) ∂μ K) =
      ∑ n ∈ s, a n * star (b n) := by
  let g (m n : ℕ) (x : X K) :=
    a m * star (b n) * (mult K x m * star (mult K x n))
  have hg (m n : ℕ) : Integrable (g m n) (μ K) := by
    have hc : Continuous (g m n) :=
      continuous_const.mul ((continuous_mult K m).mul (continuous_mult K n).star)
    exact hc.integrableOn_Icc
  have he (x : X K) :
      (∑ m ∈ s, a m * mult K x m) * star (∑ n ∈ s, b n * mult K x n) =
        ∑ m ∈ s, ∑ n ∈ s, g m n x := by
    rw [star_sum, Finset.sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold g
    rw [star_mul]
    ring
  simp_rw [he]
  rw [integral_finsetSum s (f := fun m x => ∑ n ∈ s, g m n x)
    (fun m _ => integrable_finsetSum s (f := g m) (fun n _ => hg m n))]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum s (f := g m) (fun n _ => hg m n), sum_eq_single_of_mem m hm]
  · unfold g
    rw [integral_const_mul, mult_orthogonal K (hs m hm) (hs m hm) (hp m hm) (hp m hm),
      ite_eq_left rfl, mul_one]
  · intro n hn hne
    unfold g
    rw [integral_const_mul, mult_orthogonal K (hs m hm) (hs n hn) (hp m hm) (hp n hn),
      ite_eq_right (Ne.symm hne), mul_zero]

theorem mult_parseval (K : ℕ) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : ∀ n ∈ s, 0 < n) (hp : ∀ n ∈ s, ∀ p ∈ n.primeFactors, p ≤ K) :
    (∫ x, ‖∑ n ∈ s, a n * mult K x n‖ ^ 2 ∂μ K) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    mult_integral_sum_pair K s a a hs hp

theorem mult_parseval_of_subset (K : ℕ) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : s ⊆ Icc 1 K) :
    (∫ x, ‖∑ n ∈ s, a n * mult K x n‖ ^ 2 ∂μ K) = ∑ n ∈ s, ‖a n‖ ^ 2 :=
  mult_parseval K s a (fun _ hn => (mem_Icc.mp (hs hn)).1)
    (fun _ hn _ hp => (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (hs hn)).2)

end V17
end
end Sourceorth

section Sourcerough
noncomputable section
open Finset
open scoped Classical
namespace V17

lemma lowKRough (s : Finset ℕ) (l : ℕ) {D r : ℝ} (hd : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hs : ∀ n ∈ s, 0 < n)
    (hint : ∀ m ∈ s, ∀ n ∈ s, Real.log m - Real.log n ≤ (3 + (l:ℝ))*D)
    (hrough : ∀ n ∈ s, ∀ p : ℕ, p.Prime → Real.log p ≤ D*r → p ∣ n → False) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ (10 + (l:ℝ))/r := by
  let Y := D*r
  have hD : 0 < D := by linarith
  have hY : 0 < Y := mul_pos hD hr
  let t := Icc 1 ⌊Real.exp Y⌋₊
  let f := fun v : ℕ × ℕ => v.1 * v.2
  have hpos (k) (hk : k ∈ t) : 0 < k := (mem_Icc.mp hk).1
  have hlog (i) (hi : i ∈ t) : Real.log i ≤ Y := by
    have hh : (i : ℝ) ≤ Real.exp Y :=
      (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (Real.exp_pos _).le)
    simpa using Real.log_le_log (by exact_mod_cast hpos i hi : (0:ℝ) < i) hh
  have hcop (n) (hn : n ∈ s) (i) (hi : i ∈ t) : n.Coprime i := by
    refine Nat.coprime_of_dvd fun p hp hpn hpi => hrough n hn p hp ?_ hpn
    exact (Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
      (Nat.cast_le.mpr (Nat.le_of_dvd (hpos i hi) hpi))).trans (hlog i hi)
  have hinj : Set.InjOn f ↑(s ×ˢ t) := by
    rintro ⟨m,i⟩ hx ⟨n,j⟩ hy he
    obtain ⟨hm,hi⟩ := mem_product.mp hx
    obtain ⟨hn,hj⟩ := mem_product.mp hy
    change m * i = n * j at he
    have hmn : m ∣ n := (hcop m hm j hj).dvd_of_dvd_mul_right ⟨i,he.symm⟩
    have hnm : n ∣ m := (hcop n hn i hi).dvd_of_dvd_mul_right ⟨j,he⟩
    have heq := Nat.dvd_antisymm hmn hnm
    subst n
    rw [Nat.eq_of_mul_eq_mul_left (hs _ hm) he]
  have hbound := Am17.logIntervalUpper ((s ×ˢ t).image f)
    ((3 + (l:ℝ))*D + Y) (by positivity) (by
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
  have hlo : Y ≤ ∑ i ∈ t, (i : ℝ)⁻¹ := by
    apply le_trans _ (Am17.harmonicLower ⌊Real.exp Y⌋₊)
    simpa using Real.log_le_log (Real.exp_pos Y) (Nat.lt_floor_add_one (Real.exp Y)).le
  have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ ∑ n ∈ s, (n : ℝ)⁻¹ by positivity)
  apply le_of_mul_le_mul_right _ hY
  refine hmul.trans (hbound.trans ?_)
  rw [show Y = D*r from rfl, mul_comm D r, ← mul_assoc, div_mul_cancel₀ _ hr.ne', mul_comm r D]
  linarith [mul_le_of_le_one_right hD.le hr']

/-- Removing one copy of p at a time gives the geometric factor for positive exponents. -/
lemma lowKPeel {p : ℕ} (hp : p.Prime) (Q : ℕ → Prop) (hQ : ∀ n, Q (p*n) → Q n)
    (w : ℕ → ℝ) (hw : ∀ n, w (p*n) = w n / p) (W C : ℝ)
    (hC : 0 ≤ C)
    (hfree : ∀ B : Finset ℕ, (∀ n ∈ B, 0 < n) →
      (∀ m ∈ B, ∀ n ∈ B, Real.log m - Real.log n ≤ W) →
      (∀ n ∈ B, Q n) → (∀ n ∈ B, ¬ p ∣ n) → ∑ n ∈ B, w n ≤ C)
    (A : Finset ℕ) (hpos : ∀ n ∈ A, 0 < n)
    (hlog : ∀ m ∈ A, ∀ n ∈ A, Real.log m - Real.log n ≤ W)
    (hA : ∀ n ∈ A, Q n) (hdiv : ∀ n ∈ A, p ∣ n) :
    ∑ n ∈ A, w n ≤ C / ((p:ℝ) - 1) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpr : 0 < (p:ℝ) := by linarith
  have hpm : 0 < (p:ℝ) - 1 := by linarith
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ n ∈ A, n ≤ N :=
    ⟨A.sup id, fun _ hn => le_sup (f := id) hn⟩
  induction N generalizing A with
  | zero =>
    have h0 : A = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
      (Nat.not_lt_of_le (hN n hn)) (hpos n hn)
    rw [h0, sum_empty]
    positivity
  | succ N ih =>
    let B := A.image (fun n => n / p)
    have hmem (n) (hn : n ∈ B) : p*n ∈ A := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
      rwa [Nat.mul_div_cancel' (hdiv a ha)]
    have hBpos (n) (hn : n ∈ B) : 0 < n :=
      Nat.pos_of_mul_pos_left (hpos _ (hmem _ hn))
    have hBQ (n) (hn : n ∈ B) : Q n := hQ n (hA _ (hmem _ hn))
    have hBlog (m) (hm : m ∈ B) (n) (hn : n ∈ B) : Real.log m - Real.log n ≤ W := by
      have hh := hlog _ (hmem _ hm) _ (hmem _ hn)
      have hm' := hBpos _ hm
      have hn' := hBpos _ hn
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul hpr.ne' (by positivity),
        Real.log_mul hpr.ne' (by positivity)] at hh
      linarith
    have hBN (n) (hn : n ∈ B) : n ≤ N := by
      have hl : n < p*n := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (hBpos _ hn)
      exact Nat.le_of_lt_succ (hl.trans_le (hN _ (hmem _ hn)))
    have he : B.image (fun n => p*n) = A := by
      apply Subset.antisymm
      · intro n hn
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
        exact hmem _ hm
      · intro n hn
        exact mem_image.mpr ⟨n/p, mem_image_of_mem _ hn, Nat.mul_div_cancel' (hdiv n hn)⟩
    have hinj : Set.InjOn (fun n => p*n) ↑B :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    rw [← he, sum_image hinj]
    simp only [hw, ← sum_div]
    apply (div_le_iff₀ hpr).mpr
    rw [← sum_filter_add_sum_filter_not B (fun n => p ∣ n)]
    calc
      _ ≤ C / ((p:ℝ) - 1) + C := by
        apply add_le_add
        · exact ih _ (fun n hn => hBpos n (mem_filter.mp hn).1)
            (fun m hm n hn => hBlog m (mem_filter.mp hm).1 n (mem_filter.mp hn).1)
            (fun n hn => hBQ n (mem_filter.mp hn).1)
            (fun _ hn => (mem_filter.mp hn).2) (fun n hn => hBN n (mem_filter.mp hn).1)
        · exact hfree _ (fun n hn => hBpos n (mem_filter.mp hn).1)
            (fun m hm n hn => hBlog m (mem_filter.mp hm).1 n (mem_filter.mp hn).1)
            (fun n hn => hBQ n (mem_filter.mp hn).1) (fun _ hn => (mem_filter.mp hn).2)
      _ = _ := by field_simp; ring


def lowKWeight (S : Finset ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  (r ^ (S.filter (· ∣ n)).card)^2 / (n:ℝ)

lemma lowKWeight_mul {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (hpS : p ∉ S)
    (hS : ∀ q ∈ S, Nat.Prime q) (r : ℝ) (n : ℕ) :
    lowKWeight S r (p*n) = lowKWeight S r n / p := by
  have he : S.filter (· ∣ p*n) = S.filter (· ∣ n) := by
    ext q
    simp only [mem_filter]
    refine ⟨fun ⟨hq, hd⟩ => ⟨hq, ?_⟩, fun ⟨hq, hd⟩ => ⟨hq, dvd_mul_of_dvd_right hd _⟩⟩
    rcases (hS q hq).dvd_mul.mp hd with h | h
    · have heq := (Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp h
      exact False.elim (hpS (heq ▸ hq))
    · exact h
  unfold lowKWeight
  rw [he, Nat.cast_mul, mul_comm (p:ℝ), div_div]

lemma lowKWeight_insert {p : ℕ} (S : Finset ℕ) (hpS : p ∉ S) (r : ℝ) (n : ℕ) :
    lowKWeight (insert p S) r n =
      if p ∣ n then r^2 * lowKWeight S r n else lowKWeight S r n := by
  unfold lowKWeight
  have hh : p ∉ S.filter (· ∣ n) := fun h => hpS (mem_filter.mp h).1
  rw [filter_insert]
  by_cases hd : p ∣ n
  · simp only [ite_eq_left hd, card_insert_of_notMem hh, pow_succ]
    ring
  · simp only [ite_eq_right hd]

lemma lowKFactor {p : ℕ} (hp : p.Prime) (r C : ℝ) (hC : 0 ≤ C) :
    r^2 * (C / ((p:ℝ)-1)) + C ≤ C * Real.exp (2*r^2 * (1/(p:ℝ))) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hpm : 0 < (p:ℝ)-1 := by linarith
  have h1 : 1 / ((p:ℝ)-1) ≤ 2 / (p:ℝ) := by
    rw [div_le_div_iff₀ hpm hp0]
    linarith
  calc
    _ = C * (r^2 * (1 / ((p:ℝ)-1)) + 1) := by ring
    _ ≤ C * (r^2 * (2 / (p:ℝ)) + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) le_rfl) hC
    _ = C * (2*r^2 * (1/(p:ℝ)) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hC

lemma lowKHarmonicAux (S A : Finset ℕ) (l : ℕ) {D r : ℝ} (hd : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hpos : ∀ n ∈ A, 0 < n)
    (hint : ∀ m ∈ A, ∀ n ∈ A, Real.log m - Real.log n ≤ (3 + (l:ℝ))*D)
    (hsupp : ∀ n ∈ A, ∀ p : ℕ, p.Prime → Real.log p ≤ D*r → p ∣ n → p ∈ S) :
    ∑ n ∈ A, lowKWeight S r n ≤
      (10 + (l:ℝ))/r * Real.exp (2*r^2 * ∑ p ∈ S, 1/(p:ℝ)) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have hh := lowKRough A l hd hr hr' hpos hint (fun n hn p hp hb hdv =>
      notMem_empty p (hsupp n hn p hp hb hdv))
    simpa [lowKWeight] using hh
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    let Q := fun n : ℕ => ∀ q : ℕ, q.Prime → Real.log q ≤ D*r → q ∣ n → q ∈ insert p S
    let C := (10 + (l:ℝ))/r * Real.exp (2*r^2 * ∑ q ∈ S, 1/(q:ℝ))
    have hC : 0 ≤ C := by unfold C; positivity
    have hQ (n) (hn : Q (p*n)) : Q n := fun q hq hb hdv =>
      hn q hq hb (dvd_mul_of_dvd_right hdv _)
    have hfree (B : Finset ℕ) (hbpos : ∀ n ∈ B, 0 < n)
        (hblog : ∀ m ∈ B, ∀ n ∈ B, Real.log m - Real.log n ≤ (3 + (l:ℝ))*D)
        (hbQ : ∀ n ∈ B, Q n) (hb : ∀ n ∈ B, ¬ p ∣ n) :
        ∑ n ∈ B, lowKWeight S r n ≤ C := by
      apply ih B hS' hbpos hblog
      intro n hn q hq hqlog hqn
      rcases mem_insert.mp (hbQ n hn q hq hqlog hqn) with rfl | h
      · exact False.elim (hb n hn hqn)
      · exact h
    have hdiv := lowKPeel hp Q hQ (lowKWeight S r) (lowKWeight_mul hp S hpS hS' r)
      ((3 + (l:ℝ))*D) C hC hfree (A.filter (p ∣ ·))
      (fun n hn => hpos n (mem_filter.mp hn).1)
      (fun m hm n hn => hint m (mem_filter.mp hm).1 n (mem_filter.mp hn).1)
      (fun n hn => hsupp n (mem_filter.mp hn).1) (fun _ hn => (mem_filter.mp hn).2)
    have hnon := hfree (A.filter (fun n => ¬ p ∣ n))
      (fun n hn => hpos n (mem_filter.mp hn).1)
      (fun m hm n hn => hint m (mem_filter.mp hm).1 n (mem_filter.mp hn).1)
      (fun n hn => hsupp n (mem_filter.mp hn).1) (fun _ hn => (mem_filter.mp hn).2)
    calc
      _ = r^2 * (∑ n ∈ A.filter (p ∣ ·), lowKWeight S r n) +
          ∑ n ∈ A.filter (fun n => ¬ p ∣ n), lowKWeight S r n := by
        rw [← sum_filter_add_sum_filter_not A (fun n => p ∣ n), mul_sum]
        congr 1
        · exact sum_congr rfl fun n hn => (lowKWeight_insert S hpS r n).trans
            (ite_eq_left (mem_filter.mp hn).2)
        · exact sum_congr rfl fun n hn => (lowKWeight_insert S hpS r n).trans
            (ite_eq_right (mem_filter.mp hn).2)
      _ ≤ r^2 * (C / ((p:ℝ)-1)) + C := by
        exact add_le_add (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)) hnon
      _ ≤ C * Real.exp (2*r^2 * (1/(p:ℝ))) := lowKFactor hp r C hC
      _ = _ := by
        unfold C
        rw [sum_insert hpS, add_comm (1/(p:ℝ)), mul_add, Real.exp_add, mul_assoc]

theorem lowKHarmonic (S A : Finset ℕ) (l : ℕ) {D r : ℝ} (hd : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ Real.log p ≤ D*r)
    (hpos : ∀ n ∈ A, 0 < n)
    (hint : ∀ m ∈ A, ∀ n ∈ A, Real.log m - Real.log n ≤ (3 + (l:ℝ))*D) :
    ∑ n ∈ A, (r ^ (S.filter (· ∣ n)).card)^2 / (n:ℝ) ≤
      (10 + (l:ℝ))/r * Real.exp (2*r^2 * ∑ p ∈ S, 1/(p:ℝ)) :=
  lowKHarmonicAux S A l hd hr hr' (fun p hp => ((hS p).mp hp).1) hpos hint
    (fun _ _ p hp hb _ => (hS p).mpr ⟨hp,hb⟩)

/-- The support interval supplied by the finite difference estimate. -/
theorem lowKHarmonicWindow (S A : Finset ℕ) (l : ℕ) {D r H : ℝ} (hd : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ Real.log p ≤ D*r)
    (hpos : ∀ n ∈ A, 0 < n)
    (hint : ∀ n ∈ A, H - 4*D ≤ Real.log n ∧ Real.log n ≤ H - D + (l:ℝ)*D) :
    ∑ n ∈ A, (r ^ (S.filter (· ∣ n)).card)^2 / (n:ℝ) ≤
      (10 + (l:ℝ))/r * Real.exp (2*r^2 * ∑ p ∈ S, 1/(p:ℝ)) := by
  apply lowKHarmonic S A l hd hr hr' hS hpos
  intro m hm n hn
  linarith only [(hint m hm).2, (hint n hn).1]

end V17
end
end Sourcerough

section Sourceheavy
noncomputable section
open Finset
namespace V17
namespace Heavy

def ps (S : Finset ℕ) (n : ℕ) : Finset ℕ := S.filter (· ∣ n)
def d (T : Finset ℕ) : ℕ := ∏ p ∈ T, p
def mass (K : ℕ) (S : Finset ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 K, r ^ (ps S n).card / n

variable {S T : Finset ℕ} {K m n : ℕ}

lemma d_pos (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ S) : 0 < d T :=
  Finset.prod_pos (fun p hp => (hS p (hT hp)).pos)

lemma ps_d (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ S) : ps S (d T) = T := by
  have he : (d T).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => hS p (hT hp))
  ext p
  rw [ps, mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    exact he ▸ (Nat.mem_primeFactors.mpr ⟨hS p hp, hd, (d_pos hS hT).ne'⟩ :
      p ∈ (d T).primeFactors)
  · intro hp
    exact ⟨hT hp, Finset.dvd_prod_of_mem (fun q => q) hp⟩

lemma d_dvd (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ ps S n) : d T ∣ n :=
  Finset.prod_primes_dvd n (fun p hp => (hS p (mem_filter.mp (hT hp)).1).prime)
    (fun _ hp => (mem_filter.mp (hT hp)).2)

def pairs (K : ℕ) (S : Finset ℕ) : Finset (Σ _ : ℕ, Finset ℕ) :=
  (Icc 1 K).sigma (fun n => (ps S n).powerset)

def splitPair (u : Σ _ : ℕ, Finset ℕ) : ℕ × ℕ := (d u.2, u.1 / d u.2)

lemma pair_info (hS : ∀ p ∈ S, Nat.Prime p) {u : Σ _ : ℕ, Finset ℕ}
    (hu : u ∈ pairs K S) :
    splitPair u ∈ Icc 1 K ×ˢ Icc 1 K ∧
    (splitPair u).1 * (splitPair u).2 = u.1 ∧ ps S (splitPair u).1 = u.2 := by
  obtain ⟨hn, ht⟩ := mem_sigma.mp hu
  have hT := mem_powerset.mp ht
  have hs : u.2 ⊆ S := hT.trans (filter_subset _ _)
  have hd := d_dvd hS hT
  obtain ⟨hn1, hnK⟩ := mem_Icc.mp hn
  have hd1 := d_pos hS hs
  have hdn := Nat.le_of_dvd hn1 hd
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, hdn.trans hnK⟩,
    mem_Icc.mpr ⟨Nat.div_pos hdn hd1, (Nat.div_le_self _ _).trans hnK⟩⟩,
    Nat.mul_div_cancel' hd, ps_d hS hs⟩

lemma split_inj (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn splitPair (pairs K S : Set (Σ _ : ℕ, Finset ℕ)) := by
  let back : ℕ × ℕ → (Σ _ : ℕ, Finset ℕ) := fun a => ⟨a.1 * a.2, ps S a.1⟩
  have hb (u) (hu : u ∈ pairs K S) : back (splitPair u) = u := by
    obtain ⟨_, hm, hp⟩ := pair_info hS hu
    dsimp only [back]
    rw [hm, hp]
  intro u hu v hv huv
  exact (hb u hu).symm.trans ((congrArg back huv).trans (hb v hv))

lemma mass_step (K : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {r : ℝ} (hr : 0 ≤ r) :
    mass K S (r + 1) ≤ mass K S r * ∑ n ∈ Icc 1 K, (1 : ℝ) / n := by
  calc
    mass K S (r + 1) = ∑ u ∈ pairs K S, r ^ u.2.card / u.1 := by
      unfold mass pairs
      rw [sum_sigma]
      refine sum_congr rfl fun n _ => ?_
      have he := prod_add_one (f := fun _ : ℕ => r) (ps S n)
      simp only [prod_const] at he
      rw [he, sum_div]
    _ ≤ ∑ v ∈ Icc 1 K ×ˢ Icc 1 K, r ^ (ps S v.1).card / v.1 * ((1 : ℝ) / v.2) := by
      refine sum_le_sum_of_injOn splitPair (split_inj hS) ?_ ?_ ?_
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        exact (pair_info hS hu).1
      · intro u hu
        obtain ⟨_, hm, hp⟩ := pair_info hS hu
        rw [hp, div_mul_div_comm, mul_one, ← Nat.cast_mul, hm]
      · intro v _ _
        positivity
    _ = _ := by rw [sum_product, mass, sum_mul_sum]

lemma mass_bound (K : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {r : ℕ} (hr : 1 ≤ r) :
    mass K S (r : ℝ) ≤ (1 + Real.log K) ^ r := by
  have hh : (∑ n ∈ Icc 1 K, (1 : ℝ) / n) ≤ 1 + Real.log K := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using harmonic_le_one_add_log K
  have h0 : 0 ≤ ∑ n ∈ Icc 1 K, (1 : ℝ) / n := by positivity
  induction r, hr using Nat.le_induction with
  | base => simpa only [mass, Nat.cast_one, one_pow, pow_one] using hh
  | succ r _ ih =>
    rw [Nat.cast_succ, pow_succ]
    exact (mass_step K hS (Nat.cast_nonneg r)).trans
      (mul_le_mul ih hh h0 (pow_nonneg (h0.trans hh) r))

lemma ps_mul_le (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ S) :
    (ps S (m * d T)).card ≤ (ps S m).card + T.card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨hpS, hdiv⟩ := mem_filter.mp hp
  rcases (hS p hpS).dvd_mul.mp hdiv with hm | hd
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hpS, hm⟩))
  · refine mem_union.mpr (.inr ?_)
    rw [← ps_d hS hT]
    exact mem_filter.mpr ⟨hpS, hd⟩

lemma subset_bound (S : Finset ℕ) :
    (∑ T ∈ S.powerset, (4 : ℝ) ^ T.card / d T) ≤
      Real.exp (4 * ∑ p ∈ S, (1 : ℝ) / p) := by
  calc
    _ = ∏ p ∈ S, ((4 : ℝ) / p + 1) := by
      rw [prod_add_one]
      refine sum_congr rfl fun T _ => ?_
      rw [prod_div_distrib, prod_const, d, Nat.cast_prod]
    _ ≤ ∏ p ∈ S, Real.exp (4 / p) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => Real.add_one_le_exp _)
    _ = _ := by
      rw [← Real.exp_sum, mul_sum]
      simp only [← mul_div_assoc, mul_one]

end Heavy

open Heavy in
theorem heavy_harmonic_bound (K : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ (Icc 1 K ×ˢ S.powerset).image (fun u => u.1 * ∏ p ∈ u.2, p),
        (4 : ℝ) ^ (S.filter (· ∣ n)).card / n) ≤
      (1 + Real.log K) ^ 4 * Real.exp (4 * ∑ p ∈ S, (1 : ℝ) / p) := by
  calc
    _ ≤ ∑ u ∈ Icc 1 K ×ˢ S.powerset,
        (4 : ℝ) ^ (ps S (u.1 * d u.2)).card / (↑(u.1 * d u.2) : ℝ) :=
      sum_image_le_of_nonneg (s := Icc 1 K ×ˢ S.powerset)
        (g := fun u : ℕ × Finset ℕ => u.1 * d u.2)
        (f := fun n : ℕ => (4 : ℝ) ^ (ps S n).card / n)
        (fun _ _ => by positivity)
    _ ≤ mass K S 4 * ∑ T ∈ S.powerset, (4 : ℝ) ^ T.card / d T := by
      rw [sum_product, mass, sum_mul_sum]
      refine sum_le_sum fun m _ => sum_le_sum fun T hT => ?_
      rw [div_mul_div_comm, ← pow_add, Nat.cast_mul]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (ps_mul_le hS (mem_powerset.mp hT))) (by positivity)
    _ ≤ _ := by
      have hm : mass K S 4 ≤ (1 + Real.log K) ^ 4 := by
        simpa using mass_bound K hS (r := 4) (by decide)
      exact mul_le_mul hm (subset_bound S) (by positivity) (by positivity)

end V17
end
end Sourceheavy

section Sourceeuler
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

lemma euler_tsum_le {H : ℝ} (hH : 0 < H) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - 1 / H : ℝ)) ≤ 1 + H := by
  let r : ℝ := -1 - 1 / H
  have hr : r < -1 := sub_lt_self _ (by positivity)
  have hs := Real.summable_nat_rpow.mpr hr
  have ha : AntitoneOn (fun x : ℝ => x ^ r) (Set.Ici (↑(1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx) hxy (by linarith)
  have hi : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioi (↑(1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hr (by norm_num)
  have ht := ha.tsum_comp_add_le_integral 1 hi (by
    intro x hx
    change (↑(1 : ℕ) : ℝ) < x at hx
    exact Real.rpow_nonneg (le_trans (by norm_num) hx.le) _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt hr zero_lt_one, Real.one_rpow,
      show r + 1 = -(1 / H) by unfold r; ring] at ht
  change (∑' n : ℕ, (n : ℝ) ^ r) ≤ 1 + H
  rw [← hs.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Real.zero_rpow (show r ≠ 0 by linarith), Real.one_rpow]
  apply add_le_add_right
  convert ht using 1
  field_simp

lemma euler_sum_rpow_le {H : ℝ} (hH : 0 < H) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, (p : ℝ) ^ (-1 - 1 / H : ℝ)) ≤ Real.log (1 + H) := by
  let r : ℝ := -1 - 1 / H
  have hr : r < -1 := sub_lt_self _ (by positivity)
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ r
      map_one' := by simp
      map_mul' := by
        intro m n
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] }
  have hs : Summable f := Real.summable_nat_rpow.mpr hr
  have hf (p : ℕ) (hps : p ∈ S) : 0 < 1 - f p := by
    apply sub_pos.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hp p hps).one_lt) (by linarith)
  have hprod : (∏ p ∈ S, (1 - f p)⁻¹) ≤ 1 + H := by
    have heq := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hs S
    rw [filter_true_of_mem hp] at heq
    rw [heq]
    refine le_trans (hs.tsum_subtype_le _ _ ?_) (euler_tsum_le hH)
    exact fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpos (p : ℕ) (hps : p ∈ S) := inv_pos.mpr (hf p hps)
  refine le_trans ?_ (Real.log_le_log (prod_pos hpos) hprod)
  rw [Real.log_prod (fun p hps => (hpos p hps).ne')]
  refine sum_le_sum fun p hps => ?_
  change f p ≤ Real.log (1 - f p)⁻¹
  rw [Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (hf p hps)]

lemma prime_recip_sum_le (K : ℕ) (hK : 3 ≤ K) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : ∀ p ∈ S, p ≤ K) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ 3 * Real.log (1 + h K) := by
  have hH : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (euler_sum_rpow_le hH S hp)
    (show (0 : ℝ) ≤ 3 by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun p hps => ?_
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (hp p hps).pos
  have hl : Real.log p ≤ h K := Real.log_le_log hpp (by exact_mod_cast hb p hps)
  have he : (p : ℝ) ^ (1 / h K : ℝ) ≤ 3 := by
    rw [Real.rpow_def_of_pos hpp]
    apply le_trans _ Real.exp_one_lt_three.le
    rw [Real.exp_le_exp, ← mul_div_assoc, mul_one]
    exact (div_le_one hH).mpr hl
  calc
    1 / (p : ℝ) = (p : ℝ) ^ (1 / h K : ℝ) * (p : ℝ) ^ (-1 - 1 / h K : ℝ) := by
      rw [← Real.rpow_add hpp, show 1 / h K + (-1 - 1 / h K) = -1 by ring,
        Real.rpow_neg_one, one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)


lemma euler_h_tendsto : Tendsto h atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma eventually_euler_low_exp {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, Real.exp (6 * h K ^ (-2 * γ) * Real.log (1 + h K)) ≤ 3 := by
  have ht := ((isLittleO_log_rpow_atTop (show 0 < 2 * γ by positivity)).tendsto_div_nhds_zero
    ).comp euler_h_tendsto
  filter_upwards [euler_h_tendsto.eventually (eventually_ge_atTop 2),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 12 by norm_num))] with K hK hsmall
  have h0 : 0 < h K := by linarith
  change Real.log (h K) / h K ^ (2 * γ) < 1 / 12 at hsmall
  have hl : Real.log (1 + h K) ≤ 2 * Real.log (h K) := by
    have hsq : 1 + h K ≤ (h K)^2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hsq
  refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
  rw [neg_mul, Real.rpow_neg h0.le, mul_assoc, inv_mul_eq_div]
  have hdiv := div_le_div_of_nonneg_right hl (Real.rpow_pos_of_pos h0 (2 * γ)).le
  rw [mul_div_assoc] at hdiv
  linarith

lemma eventually_euler_power (d : ℕ) {b : ℝ} (hb : (d : ℝ) < b) :
    ∀ᶠ K : ℕ in atTop, h K ^ (-b) * (1 + h K)^d ≤ 1 := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp euler_h_tendsto
  filter_upwards [euler_h_tendsto.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((2 : ℝ)^d))] with K hK hh
  have h0 : 0 < h K := by linarith
  change (2 : ℝ)^d ≤ h K ^ (b - (d : ℝ)) at hh
  rw [Real.rpow_neg h0.le, inv_mul_eq_div, div_le_one (Real.rpow_pos_of_pos h0 b)]
  calc
    (1 + h K)^d ≤ (2 * h K)^d := pow_le_pow_left₀ (by positivity) (by linarith) d
    _ = (2 : ℝ)^d * h K ^ d := mul_pow _ _ _
    _ ≤ h K ^ (b - (d : ℝ)) * h K ^ d := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add h0, sub_add_cancel]

lemma eventually_euler_high_power {γ : ℝ} {l : ℕ} (hl : 8 < γ * l) :
    ∀ᶠ K : ℕ in atTop, h K ^ (-2 * γ * l) * (1 + h K)^16 ≤ 1 := by
  simpa only [neg_mul] using
    eventually_euler_power 16 (b := 2 * γ * l) (by push_cast; linarith)

lemma prime_prod_four_le (K : ℕ) (hK : 3 ≤ K) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : ∀ p ∈ S, p ≤ K) :
    (∏ p ∈ S, (1 + 4 / (p : ℝ))) ≤ (1 + h K)^12 := by
  have h0 : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  refine le_trans (Real.prod_one_add_le_exp_sum S (f := fun p => 4 / (p : ℝ))
    (by intro i; positivity)) ?_
  have he : (1 + h K)^12 = Real.exp (12 * Real.log (1 + h K)) := by
    rw [← Real.exp_log (show 0 < (1 + h K)^12 by positivity), Real.log_pow]
    norm_num
  rw [he, Real.exp_le_exp]
  calc
    (∑ p ∈ S, 4 / (p : ℝ)) = 4 * (∑ p ∈ S, 1 / (p : ℝ)) := by
      simp only [mul_sum, ← mul_div_assoc, mul_one]
    _ ≤ 4 * (3 * Real.log (1 + h K)) :=
      mul_le_mul_of_nonneg_left (prime_recip_sum_le K hK S hp hb) (by norm_num)
    _ = _ := by ring

lemma prime_prod_low_le_exp (K : ℕ) (hK : 3 ≤ K) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : ∀ p ∈ S, p ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    (∏ p ∈ S, (1 + x / ((p : ℝ) - 1))) ≤ Real.exp (6 * x * Real.log (1 + h K)) := by
  have ht (p : ℕ) (hps : p ∈ S) : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hps).two_le
  calc
    _ ≤ ∏ p ∈ S, (1 + 2 * x / (p : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hps
        have h1 : 0 < (p : ℝ) - 1 := by linarith [ht p hps]
        positivity
      · intro p hps
        have h1 : 0 < (p : ℝ) - 1 := by linarith [ht p hps]
        have h2 : 0 < (p : ℝ) := by linarith
        apply add_le_add_right
        rw [div_le_div_iff₀ h1 h2]
        nlinarith [mul_nonneg hx (sub_nonneg.mpr (ht p hps))]
    _ ≤ Real.exp (∑ p ∈ S, 2 * x / (p : ℝ)) :=
      Real.prod_one_add_le_exp_sum S (f := fun p => 2 * x / (p : ℝ)) (by intro i; positivity)
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      calc
        _ = 2 * x * (∑ p ∈ S, 1 / (p : ℝ)) := by
          simp only [mul_sum, ← mul_div_assoc, mul_one]
        _ ≤ 2 * x * (3 * Real.log (1 + h K)) :=
          mul_le_mul_of_nonneg_left (prime_recip_sum_le K hK S hp hb) (by positivity)
        _ = _ := by ring

lemma eventually_prime_prod_low {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ≤ K) →
      (∏ p ∈ S, (1 + h K ^ (-2 * γ) / ((p : ℝ) - 1))) ≤ 3 := by
  filter_upwards [eventually_ge_atTop 3, eventually_euler_low_exp hγ] with K hK he
  intro S hp hb
  have h0 : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  exact (prime_prod_low_le_exp K hK S hp hb (x := h K ^ (-2 * γ)) (by positivity)).trans he

lemma eventually_prime_prod_high {γ : ℝ} {l : ℕ} (hl : 8 < γ * l) :
    ∀ᶠ K : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ≤ K) →
      h K ^ (-2 * γ * l) * (1 + h K)^4 * (∏ p ∈ S, (1 + 4 / (p : ℝ))) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 3, eventually_euler_high_power hl] with K hK he
  intro S hp hb
  have h0 : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  refine le_trans (mul_le_mul_of_nonneg_left (prime_prod_four_le K hK S hp hb)
    (by positivity)) ?_
  rw [mul_assoc, ← pow_add]
  exact he


lemma eventually_prime_prod_low_sq {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ≤ K) →
      (∏ p ∈ S, (1 + (h K ^ (-γ))^2 / ((p : ℝ) - 1))) ≤ 3 := by
  filter_upwards [euler_h_tendsto.eventually (eventually_ge_atTop 0),
    eventually_prime_prod_low hγ] with K hK he
  have hsq : (h K ^ (-γ))^2 = h K ^ (-2 * γ) := by
    rw [← Real.rpow_mul_natCast hK]
    push_cast
    ring_nf
  simpa only [hsq] using he

lemma eventually_prime_prod_high_sq {γ : ℝ} {l : ℕ} (hl : 8 < γ * l) :
    ∀ᶠ K : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ≤ K) →
      ((h K ^ (-γ))^l)^2 * (1 + h K)^4 * (∏ p ∈ S, (1 + 4 / (p : ℝ))) ≤ 1 := by
  filter_upwards [euler_h_tendsto.eventually (eventually_ge_atTop 0),
    eventually_prime_prod_high hl] with K hK he
  have hsq : ((h K ^ (-γ))^l)^2 = h K ^ (-2 * γ * l) := by
    rw [← pow_mul, ← Real.rpow_mul_natCast hK]
    push_cast
    ring_nf
  simpa only [hsq] using he

end V17
end
end Sourceeuler

section Sourceprod
noncomputable section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Classical NNReal
namespace V17

namespace EulerTail

def phase (p : ℕ) (a : ℝ) : ℂ := e (-(a * Real.log p)) / (Real.sqrt p : ℂ)

def Y (p : ℕ) (a x : ℝ) : ℝ :=
  -Real.log ‖1 - e (2 * Real.pi * x - a * Real.log p) / (Real.sqrt p : ℂ)‖

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp]

lemma split_phase (p : ℕ) (a x : ℝ) :
    e (2 * Real.pi * x - a * Real.log p) / (Real.sqrt p : ℂ) =
      e (2 * Real.pi * x) * phase p a := by
  unfold phase e
  rw [sub_eq_add_neg, Complex.ofReal_add, mul_add, Complex.exp_add, mul_div_assoc]

lemma radius_le {p : ℕ} (hp : 2 ≤ p) : 1 / Real.sqrt p ≤ 3 / 4 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hsq := Real.sq_sqrt (show 0 ≤ (p : ℝ) by positivity)
  have hsp : 0 < Real.sqrt p := by positivity
  rw [div_le_iff₀ hsp]
  nlinarith

lemma norm_phase (p : ℕ) (a : ℝ) : ‖phase p a‖ = 1 / Real.sqrt p := by
  rw [phase, norm_div, norm_e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

lemma log_bound {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    |Real.log ‖1 - z‖| ≤ 4 * ‖z‖ := by
  have h₁ : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  have h₂ : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
  have hn : 0 < ‖1 - z‖ := by linarith
  apply abs_le.mpr
  constructor
  · have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at he
    have hi : ‖1 - z‖⁻¹ ≤ 4 * ‖z‖ + 1 := by
      rw [inv_le_iff_one_le_mul₀ hn]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4 * ‖z‖ + 1 by positivity),
        mul_le_mul_of_nonneg_right hz (norm_nonneg z)]
    linarith
  · linarith [Real.log_le_sub_one_of_pos hn, norm_nonneg z]

lemma Y_mem {p : ℕ} (hp : 2 ≤ p) (a x : ℝ) :
    Y p a x ∈ Set.Icc (-(4 / Real.sqrt p)) (4 / Real.sqrt p) := by
  rw [Set.mem_Icc, ← abs_le, Y, abs_neg, split_phase]
  have hn : ‖e (2 * Real.pi * x) * phase p a‖ = 1 / Real.sqrt p := by
    rw [norm_mul, norm_e, one_mul, norm_phase]
  have hb := log_bound (hn.le.trans (radius_le hp))
  rwa [hn, ← mul_div_assoc, mul_one] at hb

lemma measurable_Y (p : ℕ) (a : ℝ) : Measurable (Y p a) := by
  unfold Y e
  fun_prop

lemma Y_mean {p : ℕ} (hp : 2 ≤ p) (a : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, Y p a x = 0 := by
  let g : ℂ → ℂ := fun w => 1 - w * phase p a
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 |(1 : ℝ)|) := by
    unfold g
    fun_prop
  have hne : ∀ w ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|, g w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
    have hbound : ‖w * phase p a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans_lt
        ((norm_phase p a).le.trans_lt ((radius_le hp).trans_lt (by norm_num)))
    intro hzero
    have heq : (1 : ℂ) = w * phase p a := sub_eq_zero.mp hzero
    rw [← heq, norm_one] at hbound
    exact lt_irrefl _ hbound
  have hav := hg.circleAverage_log_norm_of_ne_zero hne
  let f : ℝ → ℝ := fun θ => Real.log ‖g (circleMap 0 1 θ)‖
  have hid : ∀ x, Y p a x = -f (2 * Real.pi * x) := by
    intro x
    rw [Y, split_phase]
    simp [f, g, circleMap, e, mul_comm Complex.I]
  simp_rw [hid]
  rw [integral_neg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left f Real.two_pi_pos.ne', mul_zero, mul_one]
  change -Real.circleAverage (fun w => Real.log ‖g w‖) 0 1 = 0
  rw [hav]
  simp [g]

def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

lemma unitLaw_prob : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Icc]

lemma cube_eq (K : ℕ) :
    μ K = Measure.pi (fun _ : Fin (K + 1) => unitLaw) := by
  unfold μ
  rw [← Set.pi_univ_Icc]
  exact Measure.restrict_pi_pi (fun _ : Fin (K + 1) => (volume : Measure ℝ))
    (fun _ => Set.Icc 0 1)

lemma cube_prob (K : ℕ) : IsProbabilityMeasure (μ K) := by
  have : IsProbabilityMeasure unitLaw := unitLaw_prob
  rw [cube_eq]
  infer_instance

def param (p : ℕ) : ℝ≥0 :=
  (‖(4 / Real.sqrt p) - -(4 / Real.sqrt p)‖₊ / 2) ^ 2

lemma coe_param (p : ℕ) : (param p : ℝ) = 16 * (1 / (p : ℝ)) := by
  unfold param
  push_cast
  rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by positivity),
    ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), div_pow,
    Real.sq_sqrt (by positivity)]
  ring

lemma coord_subG {K p : ℕ} (hp : 2 ≤ p) (a : ℝ) (i : Fin (K + 1)) :
    HasSubgaussianMGF (fun x : X K => Y p a (x i)) (param p) (μ K) := by
  have : IsProbabilityMeasure unitLaw := unitLaw_prob
  rw [cube_eq]
  apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := -(4 / Real.sqrt p)) (b := 4 / Real.sqrt p)
  · exact ((measurable_Y p a).comp (measurable_pi_apply i)).aemeasurable
  · exact ae_of_all _ (fun x => Y_mem hp a (x i))
  · have hm := measurePreserving_eval (fun _ : Fin (K + 1) => unitLaw) i
    have hint := integral_map (μ := Measure.pi (fun _ : Fin (K + 1) => unitLaw))
      hm.measurable.aemeasurable
      (f := Y p a) (measurable_Y p a).aestronglyMeasurable
    rw [hm.map_eq] at hint
    exact hint.symm.trans (Y_mean hp a)

lemma sum_subG {K : ℕ} (S : Finset ℕ) (a : ℝ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ K) :
    HasSubgaussianMGF
      (fun x : X K => ∑ p ∈ S, Y p a (x (Fin.ofNat (K + 1) p)))
      (∑ p ∈ S, param p) (μ K) := by
  have : IsProbabilityMeasure unitLaw := unitLaw_prob
  have hi : iIndepFun (fun i : Fin (K + 1) => fun x : X K => x i) (μ K) := by
    rw [cube_eq]
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  let j : S → Fin (K + 1) := fun p => Fin.ofNat (K + 1) p.val
  have hj (p : S) : (j p).val = p.val :=
    (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hS p p.2).2))
  have hinj : Function.Injective j := by
    intro p q he
    exact Subtype.ext ((hj p).symm.trans ((congrArg Fin.val he).trans (hj q)))
  have hind : iIndepFun (fun p : S => fun x : X K => Y p.val a (x (j p))) (μ K) :=
    (hi.precomp hinj).comp (fun p => Y p.val a) (fun p => measurable_Y p.val a)
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hind
    (c := fun p => param p.val) (s := univ)
    (fun p _ => coord_subG (hS p p.2).1 a (j p))
  rw [Finset.sum_coe_sort] at hs
  exact hs.congr (ae_of_all _ (fun x =>
    Finset.sum_coe_sort S (fun p => Y p a (x (Fin.ofNat (K + 1) p)))))

def prod (K : ℕ) (S : Finset ℕ) (a : ℝ) (x : X K) : ℂ :=
  ∏ p ∈ S, (1 - e (2 * Real.pi * x (Fin.ofNat (K + 1) p) - a * Real.log p) /
    (Real.sqrt p : ℂ))

lemma measurable_small (K : ℕ) (S : Finset ℕ) (a b : ℝ) :
    MeasurableSet {x : X K | ‖prod K S a x‖ < b} := by
  apply measurableSet_lt _ measurable_const
  unfold prod e
  fun_prop

lemma small_subset {K : ℕ} (S : Finset ℕ) (a η : ℝ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ K) (hh : 0 < h K) :
    {x : X K | ‖prod K S a x‖ < h K ^ (-η)} ⊆
    {x : X K | η * Real.log (h K) ≤ ∑ p ∈ S, Y p a (x (Fin.ofNat (K + 1) p))} := by
  intro x hx
  let f : ℕ → ℝ := fun p =>
    ‖1 - e (2 * Real.pi * x (Fin.ofNat (K + 1) p) - a * Real.log p) / (Real.sqrt p : ℂ)‖
  have hf : ∀ p ∈ S, 0 < f p := by
    intro p hp
    unfold f
    rw [split_phase]
    refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, norm_e, one_mul, norm_phase]
    linarith [radius_le (hS p hp).1]
  simp only [Set.mem_ofPred_eq, prod, Complex.norm_prod] at hx
  have hlog := Real.log_lt_log (Finset.prod_pos hf) hx
  rw [Real.log_prod (fun p hp => (hf p hp).ne'), Real.log_rpow hh] at hlog
  change η * Real.log (h K) ≤ ∑ p ∈ S, -Real.log (f p)
  rw [Finset.sum_neg_distrib]
  linarith

lemma param_sum_le {K : ℕ} (S : Finset ℕ) (hh : 2 ≤ h K)
    (hsum : ∑ p ∈ S, 1 / (p : ℝ) ≤ 3 * Real.log (1 + h K)) :
    ((∑ p ∈ S, param p : ℝ≥0) : ℝ) ≤ 96 * Real.log (h K) := by
  have hl : Real.log (1 + h K) ≤ 2 * Real.log (h K) := by
    have hmono := Real.log_le_log (by linarith : 0 < 1 + h K)
      (show 1 + h K ≤ h K ^ 2 by nlinarith)
    rw [Real.log_pow] at hmono
    norm_num at hmono
    exact hmono
  rw [NNReal.coe_sum]
  simp_rw [coe_param]
  rw [← Finset.mul_sum]
  linarith

lemma power_bound {K : ℕ} (S : Finset ℕ) (a η : ℝ) (hη : 0 < η)
    (hh : 2 ≤ h K) (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ K)
    (hsum : ∑ p ∈ S, 1 / (p : ℝ) ≤ 3 * Real.log (1 + h K)) :
    (μ K).real {x : X K | ‖prod K S a x‖ < h K ^ (-η)} ≤ (h K ^ (η ^ 2 / 192))⁻¹ := by
  have : IsProbabilityMeasure (μ K) := cube_prob K
  have hp : 0 < h K := by linarith
  have hsg := sum_subG S a hS
  let r := η / 96
  have hr : 0 ≤ r := by unfold r; positivity
  have hb := measure_ge_le_exp_mul_mgf (η * Real.log (h K)) hr (hsg.integrable_exp_mul r)
  refine (measureReal_mono (μ := μ K) (small_subset S a η hS hp)).trans
    (hb.trans ((mul_le_mul_of_nonneg_left (hsg.mgf_le r) (Real.exp_pos _).le).trans ?_))
  rw [← Real.exp_add, Real.rpow_def_of_pos hp, ← Real.exp_neg, Real.exp_le_exp]
  have hc := mul_le_mul_of_nonneg_right (param_sum_le S hh hsum) (sq_nonneg r)
  unfold r at hc ⊢
  linarith only [hc]

lemma log_power_bound (η : ℝ) (hη : 0 < η) (A : ℕ) :
    ∀ᶠ K : ℕ in atTop, 2 ≤ h K ∧ (h K ^ (η ^ 2 / 192))⁻¹ ≤ ((Real.log (h K)) ^ A)⁻¹ := by
  have ht : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := isLittleO_log_rpow_rpow_atTop (A : ℝ) (show 0 < η ^ 2 / 192 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 2), ht.eventually (ho.bound one_pos)]
    with K hk hb
  have hl := Real.log_pos (show 1 < h K by linarith)
  have hp : 0 < h K := by linarith
  refine ⟨hk, inv_anti₀ (pow_pos hl A) ?_⟩
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hl A),
    abs_of_pos (Real.rpow_pos_of_pos hp _), one_mul] using hb

end EulerTail

theorem euler_prod_tail (η : ℝ) (hη : 0 < η) (A : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ (S : Finset ℕ) (a : ℝ),
      (∀ p ∈ S, Nat.Prime p ∧ p ≤ K) →
      (∑ p ∈ S, 1 / (p : ℝ)) ≤ 3 * Real.log (1 + h K) →
      (μ K).real {x : X K |
        ‖∏ p ∈ S, (1 - e (2 * Real.pi * x (Fin.ofNat (K + 1) p) - a * Real.log p) /
          (Real.sqrt p : ℂ))‖ < h K ^ (-η)} ≤ ((Real.log (h K)) ^ A)⁻¹ := by
  filter_upwards [EulerTail.log_power_bound η hη A] with K hK S a hS hsum
  exact (EulerTail.power_bound S a η hη hK.1
    (fun p hp => ⟨(hS p hp).1.two_le, (hS p hp).2⟩) hsum).trans hK.2

end V17
end
end Sourceprod
