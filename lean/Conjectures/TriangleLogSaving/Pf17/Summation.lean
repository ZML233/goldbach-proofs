import Conjectures.TriangleLogSaving.Pf17.Setup

-- ArcAbel
namespace PF

private theorem arc_sum_parts {a b : ℕ} (s w : ℕ → ℂ) (hab : a ≤ b) :
    (∑ x ∈ Finset.Ioc a b, s x * w x) =
      (∑ x ∈ Finset.Ioc a b, s x) * w b -
      ∑ x ∈ Finset.Ico a b, (∑ y ∈ Finset.Ioc a x, s y) * (w (x+1) - w x) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ t hat ih =>
    rw [Finset.sum_Ioc_succ_top hat, Finset.sum_Ioc_succ_top hat,
      Finset.sum_Ico_succ_top hat, ih]
    ring

/-- Abel summation with the sums up to each index taken from the given left endpoint. -/
theorem arc_abel {a b : ℕ} (s : ℕ → ℂ) (w : ℕ → ℂ) {B U V : ℝ} (hab : a ≤ b)
    (hs : ∀ t, a ≤ t → t ≤ b → ‖∑ x ∈ Finset.Ioc a t, s x‖ ≤ B)
    (hb : ‖w b‖ ≤ U) (hv : (∑ x ∈ Finset.Ico a b, ‖w (x+1) - w x‖) ≤ V) :
    ‖∑ x ∈ Finset.Ioc a b, s x * w x‖ ≤ B * (U + V) := by
  have hB := (norm_nonneg _).trans (hs b hab le_rfl)
  rw [arc_sum_parts s w hab, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hs b hab le_rfl) hb (norm_nonneg _) hB
  · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv hB))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hs x h₁ h₂.le) (norm_nonneg _)

/-- A monotone nonnegative weight has total variation at most its upper bound. -/
theorem arc_mono {a b : ℕ} (s : ℕ → ℂ) (w : ℕ → ℝ) {B U : ℝ} (hab : a ≤ b)
    (hs : ∀ t, a ≤ t → t ≤ b → ‖∑ x ∈ Finset.Ioc a t, s x‖ ≤ B)
    (hw : ∀ x ∈ Finset.Icc a b, 0 ≤ w x ∧ w x ≤ U)
    (hm : MonotoneOn w (Set.Icc a b) ∨ AntitoneOn w (Set.Icc a b)) :
    ‖∑ x ∈ Finset.Ioc a b, s x * (w x : ℂ)‖ ≤ B * (U + U) := by
  have ha := hw a (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := hw b (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩)
  have hmem (x : ℕ) (hx : x ∈ Finset.Ico a b) :
      x ∈ Set.Icc a b ∧ x+1 ∈ Set.Icc a b := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hx
    exact ⟨⟨h₁,h₂.le⟩,⟨h₁.trans (Nat.le_succ _),h₂⟩⟩
  refine arc_abel s (fun x => (w x : ℂ)) hab hs ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases hm with hm | hm
  · calc
      _ = ∑ x ∈ Finset.Ico a b, (w (x+1) - w x) :=
        Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr
          (hm (hmem x hx).1 (hmem x hx).2 (Nat.le_succ x)))
      _ = w b - w a := Finset.sum_Ico_sub w hab
      _ ≤ U := (sub_le_self _ ha.1).trans hb.2
  · calc
      _ = ∑ x ∈ Finset.Ico a b, -(w (x+1) - w x) :=
        Finset.sum_congr rfl fun x hx => abs_of_nonpos (sub_nonpos.mpr
          (hm (hmem x hx).1 (hmem x hx).2 (Nat.le_succ x)))
      _ = w a - w b := by rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub w hab, neg_sub]
      _ ≤ U := (sub_le_self _ hb.1).trans ha.2

end PF

-- ArcFiber
noncomputable section
namespace PF
open scoped Classical

theorem fiber_sum {X p b : ℕ} (hp : 0 < p) (g : ℕ → ℂ) :
    (∑ x ∈ Finset.Ioc 0 b, (fiber X p x : ℂ) * g x) =
      ∑ r ∈ Finset.Ioc (cut X - 1) (b/p), (theta r : ℂ) * g (p*r) := by
  let I := Finset.Ioc (cut X - 1) (b/p)
  have hcut := cut_pos X
  have hsub : I.image (fun r => p*r) ⊆ Finset.Ioc 0 b := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hr
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp (by omega),
      (Nat.mul_comm p r).trans_le ((Nat.le_div_iff_mul_le hp).mp hu)⟩
  calc
    _ = ∑ x ∈ I.image (fun r => p*r), (fiber X p x : ℂ) * g x := by
      symm
      apply Finset.sum_subset hsub
      intro x hx hn
      have h : ¬ (p ∣ x ∧ p * cut X ≤ x) := by
        rintro ⟨⟨r,rfl⟩,hl⟩
        have h₁ := Nat.le_of_mul_le_mul_left hl hp
        have h₂ := (Finset.mem_Ioc.mp hx).2
        exact hn (Finset.mem_image.mpr ⟨r, Finset.mem_Ioc.mpr ⟨by omega,
          (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm r p).trans_le h₂)⟩, rfl⟩)
      simp [fiber, h]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hl := (Finset.mem_Ioc.mp hr).1
      have hd : p ∣ p*r ∧ p * cut X ≤ p*r :=
        ⟨dvd_mul_right p r, Nat.mul_le_mul_left p (by omega)⟩
      rw [fiber, ite_eq_left hd, Nat.mul_div_cancel_left _ hp]

end PF
end

-- ArcSignal
noncomputable section
namespace PF
open Filter
open scoped Classical

private lemma semi_vanish {X x : ℕ}
    (hn : ∀ p r : ℕ, p.Prime → r.Prime → cut X ≤ p → cut X ≤ r → x = p*r → False) :
    semi X x = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hh,hp'⟩ := Finset.mem_filter.mp hp
  unfold fiber
  split
  next h =>
    obtain ⟨hd,hle⟩ := h
    unfold theta
    split
    next hr =>
      apply False.elim
      exact hn p (x/p) hp' hr (Finset.mem_Icc.mp hh).1
        ((Nat.le_div_iff_mul_le hp'.pos).mpr ((Nat.mul_comm _ _).le.trans hle))
        (Nat.mul_div_cancel' hd).symm
    · rfl
  · rfl

private lemma large_pair_rough {X p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (h₁ : cut X ≤ p) (h₂ : cut X ≤ r) :
    rough X (p*r) := by
  intro q _ hq hq₃ hd
  have hq' : q < cut X := Nat.lt_succ_iff.mpr
    ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hq₃)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (ne_of_lt (hq'.trans_le h₁)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  · exact (ne_of_lt (hq'.trans_le h₂)) ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)

private lemma prime_fiber {X p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h₂ : cut X ≤ r) : fiber X p (p*r) = Real.log r := by
  have h : p ∣ p*r ∧ p * cut X ≤ p*r :=
    ⟨dvd_mul_right _ _, Nat.mul_le_mul_left _ h₂⟩
  rw [fiber, ite_eq_left h, Nat.mul_div_cancel_left _ hp.pos, theta, ite_eq_left hr]

private lemma semi_mul {X p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h₁ : cut X ≤ p) (h₂ : cut X ≤ r) (hle : p*r ≤ X) :
    semi X (p*r) = if p = r then Real.log p else Real.log (p*r : ℕ) := by
  have hmem (a b : ℕ) (ha : a.Prime) (hla : cut X ≤ a) (hlb : cut X ≤ b)
      (hab : a*b ≤ X) : a ∈ outer X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hla,
      (Nat.le_div_iff_mul_le (cut_pos X)).mpr ((Nat.mul_le_mul_left _ hlb).trans hab)⟩,ha⟩
  have hsub : ({p,r} : Finset ℕ) ⊆ outer X := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact h.symm ▸ hmem p r hp h₁ h₂ hle
    · rw [Finset.mem_singleton] at h
      exact h.symm ▸ hmem r p hr h₂ h₁ ((Nat.mul_comm _ _).le.trans hle)
  have he : semi X (p*r) = ∑ q ∈ ({p,r} : Finset ℕ), fiber X q (p*r) := by
    symm
    refine Finset.sum_subset hsub ?_
    intro q hq hn
    have hq' := (Finset.mem_filter.mp hq).2
    have hd : ¬ q ∣ p*r := by
      intro hd
      apply hn
      simpa only [Finset.mem_insert, Finset.mem_singleton,
        ← Nat.prime_dvd_prime_iff_eq hq' hp, ← Nat.prime_dvd_prime_iff_eq hq' hr]
        using hq'.dvd_mul.mp hd
    simp [fiber, hd]
  rw [he]
  by_cases h : p = r
  · subst r
    simpa using prime_fiber hp hp h₁
  have hf : fiber X r (p*r) = Real.log p := by
    rw [Nat.mul_comm p r]
    exact prime_fiber hr hp h₁
  rw [ite_eq_right h, Finset.sum_insert (by simpa using h), Finset.sum_singleton,
    prime_fiber hp hr h₂, hf, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hr.ne_zero), add_comm]

private lemma prime_identity {X x : ℕ} (hp : x.Prime) (hlarge : X < x^3) :
    signal X x = num X x * den X x := by
  have hr : rough X x := by
    intro p _ hp' h₃ hd
    have he := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd
    exact hlarge.not_ge (he ▸ h₃)
  have hs : semi X x = 0 := semi_vanish (fun _ _ h₁ h₂ _ _ h =>
    Nat.not_prime_mul h₁.ne_one h₂.ne_one (h ▸ hp))
  have hl := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hp.one_lt)
  have hd : 0 < 1 + coeffB X x := by linarith [coeff_nonneg X x]
  rw [signal, ite_eq_left hr, ite_eq_left hp, num, theta, ite_eq_left hp, hs,
    sub_zero, den, discreteWeight]
  field_simp
  ring

private lemma pair_identity {X p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h₁ : cut X ≤ p) (h₂ : cut X ≤ r) (hle : p*r ≤ X) :
    |signal X (p*r) - num X (p*r) * den X (p*r)| ≤
      if IsSquare (p*r) then (1:ℝ) else 0 := by
  have hnp := Nat.not_prime_mul hp.ne_one hr.ne_one
  rw [signal, ite_eq_left (large_pair_rough hp hr h₁ h₂), ite_eq_right hnp,
    num, theta, ite_eq_right hnp, mul_zero, zero_sub, zero_sub, den,
    semi_mul hp hr h₁ h₂ hle]
  by_cases h : p = r
  · subst r
    have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    have hl₂ : Real.log ((p*p:ℕ):ℝ) = 2 * Real.log p := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
        (by exact_mod_cast hp.ne_zero), two_mul]
    have he (w : ℝ) : -w - -(Real.log p)*(w/(2*Real.log p)) = -(w/2) := by
      field_simp
      ring
    have hw := disc_bounds X (p*p)
    rw [ite_eq_left rfl, ite_eq_left (show IsSquare (p*p) from ⟨p,rfl⟩),
      hl₂, he, abs_neg, abs_of_nonneg (by linarith : 0 ≤ discreteWeight X (p*p)/2)]
    linarith
  have hl := Real.log_pos (show (1:ℝ) < (p*r:ℕ) by
    exact_mod_cast (show 1 < p*r from Nat.one_lt_mul_iff.mpr ⟨hp.pos, hr.pos, Or.inl hp.one_lt⟩))
  rw [ite_eq_right h, neg_mul, mul_div_cancel₀ _ hl.ne', sub_self, abs_zero]
  split <;> norm_num

theorem signal_error :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ x : ℕ, X/4 ≤ x → x ≤ X →
      |signal X x - num X x * den X x| ≤ if IsSquare x then (1:ℝ) else 0 := by
  filter_upwards [eventually_ge_atTop 16] with X hX x hlow hle
  have hx : 4 ≤ x := by omega
  have hlarge : X < x^3 := by
    have hsq : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
    nlinarith only [Nat.mul_le_mul_left x hsq, hx, show X ≤ 4*x+3 by omega]
  by_cases hp : x.Prime
  · rw [prime_identity hp hlarge, sub_self, abs_zero]
    split <;> norm_num
  by_cases hrough : rough X x
  · obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    have hpx := Nat.le_of_dvd (show 0 < x by omega) hpd
    have hpx' := lt_of_le_of_ne hpx (fun he => hp (he ▸ hp'))
    have hpc := rough_divisor hrough hpd hp'.one_lt
    obtain ⟨r,hpr⟩ := hpd
    have hr := (rough_quotient hrough hle hp' hpr hpx').1
    have hrc := rough_divisor hrough (show r ∣ x from ⟨p,hpr.trans (Nat.mul_comm _ _)⟩) hr.one_lt
    subst x
    exact pair_identity hp' hr hpc hrc hle
  have hzero : semi X x = 0 :=
    semi_vanish (fun _ _ h₁ h₂ h₃ h₄ h => hrough (h.symm ▸ large_pair_rough h₁ h₂ h₃ h₄))
  rw [signal, ite_eq_right hrough, num, theta, ite_eq_right hp, mul_zero,
    hzero, sub_zero, zero_mul, sub_zero, abs_zero]
  split <;> norm_num

end PF
end

-- ArcSignalGoal
noncomputable section
namespace PF
open scoped Classical
open Filter

private lemma squares_in_interval {a b X : ℕ} (hb : b ≤ X) :
    (∑ x ∈ Finset.Ioc a b, if IsSquare x then (1:ℝ) else 0) ≤ Real.sqrt X := by
  let T := (Finset.Icc 1 (Nat.sqrt X)).image fun t => t*t
  have hsub : ((Finset.Ioc a b).filter IsSquare) ⊆ T := by
    intro x hx
    obtain ⟨h,t,ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha,hb'⟩ := Finset.mem_Ioc.mp h
    have hpos : 1 ≤ t := by
      by_contra! h₀
      have ht₀ : t = 0 := by omega
      rw [ht₀, zero_mul] at ht
      omega
    exact Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr
      ⟨hpos,Nat.le_sqrt.mpr (ht.ge.trans (hb'.trans hb))⟩,ht.symm⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  rw [Finset.sum_boole]
  exact (Nat.cast_le.mpr hcard).trans Real.nat_sqrt_le_real_sqrt

private lemma signal_interval_error {X a b : ℕ} (α : ℝ) (hab : span X a b)
    (he : ∀ x : ℕ, X/4 ≤ x → x ≤ X →
      |signal X x - num X x * den X x| ≤ if IsSquare x then (1:ℝ) else 0) :
    ‖arcSum α (signal X) a b -
      ∑ x ∈ Finset.Ioc a b, ((num X x : ℂ)*phase α x) * (den X x : ℂ)‖ ≤ Real.sqrt X := by
  obtain ⟨ha,_,hb⟩ := hab
  rw [arcSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (squares_in_interval (a := a) hb))
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_Ioc.mp hx
  have hphase : ‖phase α x‖ = 1 := by simp [phase, Complex.norm_exp]
  rw [mul_right_comm (num X x:ℂ), ← sub_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact he x (by omega) (hx₂.trans hb)

private lemma den_bounds {x : ℕ} (X : ℕ) (hx : 4 ≤ x) :
    0 ≤ den X x ∧ den X x ≤ 1 := by
  have hlog : 1 ≤ Real.log x := by
    have h := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num)
      (show (2:ℝ)^2 ≤ x by exact_mod_cast hx)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  obtain ⟨h₁,h₂⟩ := disc_bounds X x
  exact ⟨div_nonneg h₁ (zero_le_one.trans hlog), div_le_one_of_le₀ (h₂.trans hlog)
    (zero_le_one.trans hlog)⟩

private lemma den_decr (X : ℕ) {x y : ℕ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    den X y ≤ den X x := by
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hdisc : discreteWeight X y ≤ discreteWeight X x := by
    apply div_le_div_of_nonneg_left zero_le_one
    · linarith [coeff_nonneg X x]
    · exact add_le_add_right (coeff_mono X hxy) _
  exact div_le_div₀ (disc_bounds X x).1 hdisc (Real.log_pos hx')
    (Real.log_le_log (zero_lt_one.trans hx') (by exact_mod_cast hxy))

private lemma signal_budget (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, Real.sqrt X + save X (D+1)*(1+1) ≤ save X D := by
  have h := (isLittleO_log_rpow_rpow_atTop (D:ℝ) (show (0:ℝ) < 1/2 by norm_num)).def
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)] with X h₁ hL
  change 4 ≤ Real.log X at hL
  have hlog : 0 < Real.log X := by linarith
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h₁
  have hs : Real.sqrt X * (Real.log X)^D ≤ (X:ℝ)/2 := by
    calc
      _ ≤ Real.sqrt X * (1/2 * Real.sqrt X) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (Real.sqrt X)^2 / 2 := by ring
      _ = (X:ℝ)/2 := by rw [Real.sq_sqrt (by positivity)]
  have hm : (save X (D+1)*(1+1))*(Real.log X)^D ≤ (X:ℝ)/2 := by
    rw [save, pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) X)]
  change _ ≤ (X:ℝ)/(Real.log X)^D
  rw [le_div_iff₀ (by positivity), add_mul]
  linarith only [hs,hm]

theorem signal_goal (hn : ArcGoal num) : ArcGoal signal := by
  intro D
  filter_upwards [hn (D+1), signal_error, signal_budget D, eventually_ge_atTop 24]
    with X hnum he hbudget hX
  intro α a b hab
  have ha : 4 ≤ a := by have := hab.1; omega
  let s := fun x => (num X x:ℂ) * phase α x
  have hs : ∀ t, a ≤ t → t ≤ b → ‖∑ x ∈ Finset.Ioc a t, s x‖ ≤ save X (D+1) :=
    fun t h₁ h₂ => hnum α a t ⟨hab.1,h₁,h₂.trans hab.2.2⟩
  have hw : ∀ x ∈ Finset.Icc a b, 0 ≤ den X x ∧ den X x ≤ 1 :=
    fun x hx => den_bounds X (ha.trans (Finset.mem_Icc.mp hx).1)
  have hm : AntitoneOn (den X) (Set.Icc a b) :=
    fun _ hx _ _ hxy => den_decr X (ha.trans hx.1) hxy
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (signal_interval_error α hab he)
    (arc_mono s (den X) hab.2.1 hs hw (Or.inr hm))).trans hbudget)

end PF
end

-- ArcDirichlet
noncomputable section
namespace PF
open Filter

private theorem dirichlet_split_bound {X K : ℕ} (hl : 0 < (Real.log X)^K)
    (hX : (Real.log X)^K ≤ (X:ℝ)) (α : ℝ) : major X K α ∨ minor X K α := by
  let L := (Real.log X)^K
  let n := ⌊(X:ℝ)/L⌋₊
  have hx : 1 ≤ (X:ℝ)/L := (one_le_div hl).mpr hX
  have hn : 0 < n := Nat.floor_pos.mpr hx
  have hlow : (n:ℝ)*L ≤ X := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have hup : (X:ℝ) ≤ ((n:ℝ)+1)*L := ((div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)).le
  obtain ⟨r,hr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hdr : (r.den:ℝ) ≤ n := by exact_mod_cast hden
  have hd : 1 ≤ r.den := r.pos
  have h1 : (1:ℝ) ≤ r.den := by exact_mod_cast hd
  have hpos : (0:ℝ) < r.den := by linarith
  rw [Rat.cast_def] at hr
  rcases le_total (r.den:ℝ) L with h | h
  · left
    refine ⟨r.den,r.num,hd,h,?_⟩
    have le : (X:ℝ) ≤ ((n:ℝ)+1) * r.den * L :=
      hup.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) hl.le)
    calc
      _ ≤ 1 / (((n:ℝ)+1) * r.den) * X := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ L := by
        rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < ((n:ℝ)+1)*r.den)]
        exact le
      _ ≤ 2 * (Real.log X)^K := by unfold L; linarith
  · right
    refine ⟨r.den, ⟨r.num, hd, r.reduced, hr.trans ?_⟩, h,
      (mul_le_mul_of_nonneg_right hdr hl.le).trans hlow⟩
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

theorem arc_split (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ α : ℝ, major X K α ∨ minor X K α := by
  have small := (isLittleO_log_rpow_rpow_atTop (K:ℝ) (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small, eventually_gt_atTop 1] with X h hX
  have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  apply dirichlet_split_bound (by positivity)
  simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg X),
    Real.norm_of_nonneg (pow_nonneg hp.le K), one_mul] using h

end PF
end

-- ArcWindow
noncomputable section
namespace PF
open Filter

theorem arc_phase_zmod {N : ℕ} [NeZero N] (k : ZMod N) (x : ℕ) :
    ZMod.stdAddChar (k * (x : ZMod N)) = phase ((k.val:ℝ)/N) x := by
  have he : k * (x : ZMod N) = (((k.val*x : ℕ) : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_coe, phase]
  push_cast
  congr 1
  ring

theorem arc_window (hs : ArcGoal signal) :
    ∀ D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, ∀ k : ZMod (4*X+1),
      ‖FT X (fun x => if x ∈ Finset.Ico a b then
        (if X ≤ 4*x ∧ x ≤ X then signal X x else 0) else 0) k‖ ≤ save X D := by
  intro D
  filter_upwards [hs D, eventually_gt_atTop 0] with X h hX a b k
  let l := min X (max (a-1) ((X-1)/4))
  let r := max l (min (b-1) X)
  have hspan : span X l r := by unfold span r l; omega
  have he (x : ℕ) : x ∈ Finset.Ioc l r ↔ x ∈ Finset.Ico a b ∧ X ≤ 4*x ∧ x ≤ X := by
    rw [Finset.mem_Ioc, Finset.mem_Ico]
    unfold r l
    omega
  have sub : Finset.Ioc l r ⊆ window X := by
    intro x hx
    have := ((he x).mp hx).2.2
    exact Finset.mem_range.mpr (by omega)
  refine le_trans (le_of_eq (congrArg norm ?_))
    (h ((k.val:ℝ)/(↑(4*X+1:ℕ))) l r hspan)
  unfold FT arcSum
  symm
  apply Finset.sum_subset_zero_on_sdiff sub
  · intro x hx
    have hn := (he x).not.mp (Finset.mem_sdiff.mp hx).2
    by_cases hmem : x ∈ Finset.Ico a b
    · have hout : ¬ (X ≤ 4*x ∧ x ≤ X) := fun h => hn ⟨hmem,h⟩
      simp [hmem, hout]
    · simp [hmem]
  · intro x hx
    obtain ⟨hmem, hin⟩ := (he x).mp hx
    simp only [ite_eq_left hmem, ite_eq_left hin, arc_phase_zmod]

end PF
end

-- ArcCut
noncomputable section
namespace PF
open Filter

theorem log_pow_lt_cut (K : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, (Real.log X)^K < (cut X:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((K*3:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  have hs : (Real.log X)^(K*3) ≤ (X:ℝ) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg X),
      Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) (K*3)), one_mul] using hX
  have hu : (X:ℝ) < (cut X:ℝ)^3 := by exact_mod_cast cut_lower X
  by_contra! hge
  exact (hs.trans_lt hu).not_ge (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hge 3)

end PF
end

-- ArcNonunit
noncomputable section
namespace PF
open scoped Classical

theorem prime_coprime_cut {X p q : ℕ} (hq : 1 ≤ q) (hqX : q < cut X)
    (hp : p.Prime) (hl : cut X ≤ p) : p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun hd => (hqX.trans_le hl).not_ge (Nat.le_of_dvd hq hd)

/-- Both the prime and the two-prime terms vanish off the units. -/
theorem num_nonunit_point {X x q : ℕ} (hq : 1 ≤ q) (hqX : q < cut X)
    (hn : ¬ x.Coprime q) : num X x = 0 := by
  rw [num, coeffB, semi, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
  by_cases hl : p * cut X ≤ x
  · have hx : ¬ x.Prime := fun hx' => hn (prime_coprime_cut hq hqX hx'
      ((Nat.le_mul_of_pos_left (cut X) hp'.pos).trans hl))
    have hf : fiber X p x = 0 := by
      unfold fiber
      split
      next hd =>
        have hpc := prime_coprime_cut hq hqX hp' (Finset.mem_Icc.mp h).1
        have hr : cut X ≤ x/p :=
          (Nat.le_div_iff_mul_le hp'.pos).mpr ((Nat.mul_comm _ _).trans_le hl)
        have hnp : ¬ (x/p).Prime := by
          intro hpr
          have hcp := hpc.mul_left (prime_coprime_cut hq hqX hpr hr)
          rw [Nat.mul_div_cancel' hd.1] at hcp
          exact hn hcp
        exact ite_eq_right hnp
      · rfl
    simp [hf, theta, hx]
  · simp [fiber, hl]

theorem num_nonunit {X t q r : ℕ} (hq : 1 ≤ q) (hqX : q < cut X)
    (hr : ¬ Nat.Coprime r q) :
    (∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then num X x else 0) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  split
  next h =>
    apply num_nonunit_point hq hqX
    intro hc
    exact hr (h.gcd_eq.symm.trans hc)
  · rfl

end PF
end

-- ArcRational
noncomputable section
namespace PF

theorem phase_add (α β : ℝ) (n : ℕ) : phase (α+β) n = phase α n * phase β n := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rat_phase_mod (a : ℤ) (q n : ℕ) (hq : 1 ≤ q) :
    phase ((a:ℝ)/q) n = phase ((a:ℝ)/q) (n % q) := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hs : (a:ℝ)/q * n = (a:ℝ)/q * (n % q:ℕ) + ((a * (n/q:ℕ):ℤ):ℝ) := by
    conv_lhs => arg 2; rw [← Nat.mod_add_div n q]
    generalize n / q = k
    push_cast
    field_simp
  unfold phase
  rw [hs, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  have he : 2 * (Real.pi:ℂ) * (((a * (n/q:ℕ):ℤ):ℝ):ℂ) * Complex.I =
      ((a * (n/q:ℕ):ℤ):ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma rat_phase_norm (α : ℝ) (n : ℕ) : ‖phase α n‖ = 1 := by
  simpa only [phase, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (α * n))

private lemma rat_fiber (f : ℕ → ℝ) (a : ℤ) (q b r : ℕ) (hq : 1 ≤ q) (hr : r < q) :
    (∑ x ∈ Finset.Ioc 0 b with x % q = r, (f x:ℂ) * phase ((a:ℝ)/q) x) =
      ((∑ x ∈ Finset.Ioc 0 b, if x ≡ r [MOD q] then f x else 0 : ℝ) : ℂ) *
        phase ((a:ℝ)/q) r := by
  rw [Finset.sum_filter, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  have hm : x ≡ r [MOD q] ↔ x % q = r := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
  simp only [hm]
  rw [rat_phase_mod a q x hq]
  by_cases h : x % q = r <;> simp [h]

theorem arc_rational (f : ℕ → ℝ) (a : ℤ) (q b : ℕ) (B : ℝ) (hq : 1 ≤ q)
    (h : ∀ r : ℕ, |∑ x ∈ Finset.Ioc 0 b, if x ≡ r [MOD q] then f x else 0| ≤ B) :
    ‖arcSum ((a:ℝ)/q) f 0 b‖ ≤ (q:ℝ)*B := by
  have hmem : ∀ x ∈ Finset.Ioc 0 b, x % q ∈ Finset.range q :=
    fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hq)
  unfold arcSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x % q) hmem]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ Finset.range q, B := by
      refine Finset.sum_le_sum ?_
      intro r hr
      rw [rat_fiber f a q b r hq (Finset.mem_range.mp hr), norm_mul,
        rat_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact h r
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end PF
end
