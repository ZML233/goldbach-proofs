import Conjectures.TriangleLogSaving.Fb13.FBArc

-- The two-prime calculation, count of squares and asymptotic estimate
-- are adapted from our PF17 Summation module.
noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log)

private lemma semi_vanish {X x : ℕ}
    (hn : ∀ p r : ℕ, p.Prime → r.Prime → PF.cut X ≤ p → PF.cut X ≤ r → x = p*r → False) :
    PF.semi X x = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hh,hp'⟩ := Finset.mem_filter.mp hp
  unfold PF.fiber
  split
  next h =>
    obtain ⟨hd,hle⟩ := h
    unfold PF.theta
    split
    next hr =>
      apply False.elim
      exact hn p (x/p) hp' hr (Finset.mem_Icc.mp hh).1
        ((Nat.le_div_iff_mul_le hp'.pos).mpr ((Nat.mul_comm _ _).le.trans hle))
        (Nat.mul_div_cancel' hd).symm
    · rfl
  · rfl

private lemma large_pair_rough {X p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (h₁ : PF.cut X ≤ p) (h₂ : PF.cut X ≤ r) :
    PF.rough X (p*r) := by
  intro q _ hq hq₃ hd
  have hq' : q < PF.cut X := Nat.lt_succ_iff.mpr
    ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hq₃)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (ne_of_lt (hq'.trans_le h₁)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  · exact (ne_of_lt (hq'.trans_le h₂)) ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)

private lemma prime_fiber {X p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h₂ : PF.cut X ≤ r) : PF.fiber X p (p*r) = Real.log r := by
  have h : p ∣ p*r ∧ p * PF.cut X ≤ p*r :=
    ⟨dvd_mul_right _ _, Nat.mul_le_mul_left _ h₂⟩
  rw [PF.fiber, ite_eq_left h, Nat.mul_div_cancel_left _ hp.pos, PF.theta, ite_eq_left hr]

private lemma semi_mul {X p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h₁ : PF.cut X ≤ p) (h₂ : PF.cut X ≤ r) (hle : p*r ≤ X) :
    PF.semi X (p*r) = if p = r then Real.log p else Real.log (p*r : ℕ) := by
  have hmem (a b : ℕ) (ha : a.Prime) (hla : PF.cut X ≤ a) (hlb : PF.cut X ≤ b)
      (hab : a*b ≤ X) : a ∈ PF.outer X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hla,
      (Nat.le_div_iff_mul_le (PF.cut_pos X)).mpr ((Nat.mul_le_mul_left _ hlb).trans hab)⟩,ha⟩
  have hsub : ({p,r} : Finset ℕ) ⊆ PF.outer X := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact h.symm ▸ hmem p r hp h₁ h₂ hle
    · rw [Finset.mem_singleton] at h
      exact h.symm ▸ hmem r p hr h₂ h₁ ((Nat.mul_comm _ _).le.trans hle)
  have he : PF.semi X (p*r) = ∑ q ∈ ({p,r} : Finset ℕ), PF.fiber X q (p*r) := by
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
    simp [PF.fiber, hd]
  rw [he]
  by_cases h : p = r
  · subst r
    simpa using prime_fiber hp hp h₁
  have hf : PF.fiber X r (p*r) = Real.log p := by
    rw [Nat.mul_comm p r]
    exact prime_fiber hr hp h₁
  rw [ite_eq_right h, Finset.sum_insert (by simpa using h), Finset.sum_singleton,
    prime_fiber hp hr h₂, hf, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hr.ne_zero), add_comm]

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

private lemma signal_budget (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, Real.sqrt X + PF.save X (D+1)*(1+1) ≤ PF.save X D := by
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
  have hm : (PF.save X (D+1)*(1+1))*(Real.log X)^D ≤ (X:ℝ)/2 := by
    rw [PF.save, pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) X)]
  change _ ≤ (X:ℝ)/(Real.log X)^D
  rw [le_div_iff₀ (by positivity), add_mul]
  linarith only [hs,hm]

private lemma coeff_eq {Y x : ℕ} (hx : x ≤ Y) :
    coeff (PF.cut Y) x = PF.coeffB Y x := by
  unfold coeff PF.coeffB
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [PF.outer, mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le (PF.cut_pos Y)]
  have hdiv : x / PF.cut Y ≤ Y / PF.cut Y := Nat.div_le_div_right hx
  grind

private lemma minfac_rough {Y x : ℕ} (hx : 1 < x) :
    PF.cut Y ≤ x.minFac ↔ PF.rough Y x := by
  constructor
  · intro h p _ hp hp₃ hd
    have hcut : p < PF.cut Y := Nat.lt_succ_iff.mpr
      ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hp₃)
    exact hcut.not_ge (h.trans (Nat.minFac_le_of_dvd hp.two_le hd))
  · intro h
    exact PF.rough_divisor h (Nat.minFac_dvd x) (Nat.minFac_prime hx.ne').one_lt

private lemma pair_error {Y p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h₁ : PF.cut Y ≤ p) (h₂ : PF.cut Y ≤ r) (hle : p*r ≤ Y) :
    |-rem (PF.cut Y) (p*r) - PF.num Y (p*r) * (1 / log (p*r : ℕ))| ≤
      if IsSquare (p*r) then (1:ℝ) else 0 := by
  have hnp := Nat.not_prime_mul hp.ne_one hr.ne_one
  have hxy := Nat.one_lt_mul_iff.mpr ⟨hp.pos, hr.pos, Or.inl hp.one_lt⟩
  have hh := (minfac_rough hxy).mpr (large_pair_rough hp hr h₁ h₂)
  rw [rem, roughInd, ite_eq_left hh, primeInd, ite_eq_right hnp, mul_zero,
    sub_zero, PF.num, PF.theta, ite_eq_right hnp, mul_zero, zero_sub,
    semi_mul hp hr h₁ h₂ hle]
  by_cases h : p = r
  · subst r
    have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    have hl₂ : log ((p*p:ℕ):ℝ) = 2 * log p := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
        (by exact_mod_cast hp.ne_zero), two_mul]
    rw [ite_eq_left rfl, ite_eq_left (show IsSquare (p*p) from ⟨p,rfl⟩),
      hl₂, show -log p * (1 / (2 * log p)) = -(1/2:ℝ) by field_simp]
    norm_num
  have hl := Real.log_pos (show (1:ℝ) < (p*r:ℕ) by exact_mod_cast hxy)
  rw [ite_eq_right h, neg_mul, mul_div_cancel₀ _ hl.ne', sub_self, abs_zero]
  split <;> norm_num

private lemma point_error {Y x : ℕ} (hx : 1 < x) (hc : PF.cut Y ≤ x) (hle : x ≤ Y) :
    |-rem (PF.cut Y) x - PF.num Y x * (1 / log x)| ≤
      if IsSquare x then (1:ℝ) else 0 := by
  by_cases hp : x.Prime
  · have hs : PF.semi Y x = 0 := semi_vanish (fun _ _ h₁ h₂ _ _ h =>
      Nat.not_prime_mul h₁.ne_one h₂.ne_one (h ▸ hp))
    have hl := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
    rw [rem, roughInd, hp.minFac_eq, ite_eq_left hc, primeInd, ite_eq_left hp,
      coeff_eq hle, PF.num, PF.theta, ite_eq_left hp, hs, sub_zero, mul_assoc,
      mul_div_cancel₀ _ hl.ne', mul_one, mul_one, show -(1 - (1 + PF.coeffB Y x)) =
      PF.coeffB Y x by ring, sub_self, abs_zero]
    split <;> norm_num
  by_cases hrough : PF.rough Y x
  · obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd hx.ne'
    have hpx := Nat.le_of_dvd (show 0 < x by omega) hpd
    have hpx' := lt_of_le_of_ne hpx (fun he => hp (he ▸ hp'))
    have hpc := PF.rough_divisor hrough hpd hp'.one_lt
    obtain ⟨r,hpr⟩ := hpd
    have hr := (PF.rough_quotient hrough hle hp' hpr hpx').1
    have hrc := PF.rough_divisor hrough (show r ∣ x from ⟨p,hpr.trans (Nat.mul_comm _ _)⟩) hr.one_lt
    subst x
    exact pair_error hp' hr hpc hrc hle
  have hzero : PF.semi Y x = 0 :=
    semi_vanish (fun _ _ h₁ h₂ h₃ h₄ h => hrough (h.symm ▸ large_pair_rough h₁ h₂ h₃ h₄))
  rw [rem, roughInd, ite_eq_right (mt (minfac_rough hx).mp hrough), primeInd,
    ite_eq_right hp, mul_zero, sub_zero, neg_zero, PF.num, PF.theta, ite_eq_right hp,
    mul_zero, hzero, sub_zero, zero_mul, sub_zero, abs_zero]
  split <;> norm_num

private lemma interval_error {X C a b : ℕ} (hX : 24 ≤ X) (hu : usable X C) (α : ℝ)
    (hab : PF.span X a b) :
    ‖-PF.arcSum α (rem C) a b -
      ∑ x ∈ Ioc a b, ((PF.num (source C) x : ℂ) * PF.phase α x) * ((1 / log x : ℝ) : ℂ)‖
      ≤ Real.sqrt X := by
  obtain ⟨ha,_,hb⟩ := hab
  have hp := (PF.cut_pos X).trans_le hu.1
  have hC : 4*C ≤ X := by
    by_cases h : 2 ≤ C
    · nlinarith only [hu.2,h]
    · omega
  rw [PF.arcSum, ← sum_neg_distrib, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (squares_in_interval (a := a) hb))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have hphase : ‖PF.phase α x‖ = 1 := by simp [PF.phase, Complex.norm_exp]
  rw [← neg_mul, mul_right_comm (PF.num (source C) x:ℂ), ← sub_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, norm_mul, hphase, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have he := point_error (Y := source C) (x := x) (by omega)
    (by rw [source_cut hp]; omega) (hx₂.trans (hb.trans (source_ge hu)))
  rwa [source_cut hp] at he

private lemma log_bound (x : ℕ) (hx : 4 ≤ x) : 1 ≤ log x := by
  have h := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num)
    (show (2:ℝ)^2 ≤ x by exact_mod_cast hx)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_gt_d9]

theorem gen_smooth (ha : MA) (hi : MI) : SmoothRough := by
  intro D
  let K := PF.minorK (D+1+5)
  filter_upwards [ha K (D+1), hi (D+1), PF.arc_split K, signal_budget D,
    eventually_ge_atTop 24] with X hmajor hminor hsplit hbudget hX C hu α a b hab
  have h₀ : 4 ≤ a := by have := hab.1; omega
  let s := fun x => (PF.num (source C) x:ℂ) * PF.phase α x
  let w := fun x : ℕ => 1 / log x
  have hs : ∀ t, a ≤ t → t ≤ b → ‖∑ x ∈ Ioc a t, s x‖ ≤ PF.save X (D+1) := by
    intro t h₁ h₂
    have ht : PF.span X a t := ⟨hab.1,h₁,h₂.trans hab.2.2⟩
    rcases hsplit α with h | h
    · exact hmajor C hu α h a t ht
    · exact hminor C hu α h a t ht
  have hw : ∀ x ∈ Icc a b, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x hx
    have h := log_bound x (h₀.trans (mem_Icc.mp hx).1)
    have hl := zero_le_one.trans h
    exact ⟨div_nonneg zero_le_one hl, div_le_one_of_le₀ h hl⟩
  have hm : AntitoneOn w (Set.Icc a b) := by
    intro x hx y _ hxy
    have hx₀ := h₀.trans hx.1
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (log_bound x hx₀))
      (Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxy))
  rw [← norm_neg]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (interval_error hX hu α hab)
    (PF.arc_mono s w hab.2.1 hs hw (Or.inr hm))).trans hbudget)

end FB
end
