import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open PF Finset Filter
open scoped Classical ComplexConjugate

-- Periodicity and variation estimates adapted from our PF17 Summation and MajorArcs.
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

private lemma unit_phase {q : ℕ} (hq : 1 ≤ q) (c r : ℕ) :
    phase ((c:ℝ)/q) r = conj (phase (-(((c*r) % q:ℕ):ℝ)/q) 1) := by
  have hs : phase ((c:ℝ)/q) r = phase ((1:ℝ)/q) (c*r) := by
    unfold phase
    push_cast
    ring_nf
  have hm := rat_phase_mod 1 q (c*r) hq
  rw [Int.cast_one] at hm
  rw [hs, hm]
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1
  push_cast
  ring

private lemma mean_of_units (hr : RamMean) {c q : ℕ} (hq : 1 ≤ q)
    (hc : c.Coprime q) :
    (∑ r ∈ units q, phase ((c:ℝ)/q) r) = mu q := by
  let g (r : ℕ) := c*r % q
  have hmap : Set.MapsTo g (units q) (units q) := by
    intro r hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    exact (Nat.mod_modEq (c*r) q).gcd_eq.trans (hc.mul_left (mem_filter.mp hr).2)
  have hinj : Set.InjOn g (units q) := by
    intro r hr s hs h
    have he : r ≡ s [MOD q] := Nat.ModEq.cancel_left_of_coprime hc.symm h
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
      (mem_range.mp (mem_filter.mp hs).1)
  have hconj := congrArg (conj : ℂ → ℂ) (hr q hq)
  rw [clockSum, map_sum, show conj (mu q) = mu q by unfold mu; rw [map_intCast]] at hconj
  refine Eq.trans ?_ hconj
  refine sum_nbij g (fun _ h => hmap h) hinj
    (Finset.surjOn_of_injOn_of_card_le g hmap hinj le_rfl) ?_
  intro r _
  simpa only [g, neg_div] using unit_phase hq c r

private lemma rational_fiber (c q a b r : ℕ) (hq : 1 ≤ q) (hr : r < q) (hab : a ≤ b) :
    (∑ x ∈ Ioc a b with x % q = r, (PF.theta x:ℂ) * phase ((c:ℝ)/q) x) =
      ((θap b q r - θap a q r : ℝ) : ℂ) * phase ((c:ℝ)/q) r := by
  have hi : θap b q r - θap a q r =
      ∑ x ∈ Ioc a b, if x ≡ r [MOD q] then PF.theta x else 0 := by
    unfold θap
    rw [sub_eq_iff_eq_add, add_comm]
    exact (sum_Ioc_consecutive _ (Nat.zero_le a) hab).symm
  rw [hi, sum_filter, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl ?_
  intro x _
  have hm : x ≡ r [MOD q] ↔ x % q = r := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
  simp only [hm]
  have hu := rat_phase_mod c q x hq
  rw [Int.cast_natCast] at hu
  rw [hu]
  by_cases h : x % q = r <;> simp [h]

private lemma rational_interval {a b q : ℕ} (c : ℕ) (hq : 1 ≤ q)
    (hqa : q ≤ a) (hab : a ≤ b) :
    (∑ x ∈ Ioc a b, (PF.theta x:ℂ) * phase ((c:ℝ)/q) x) =
      (∑ r ∈ units q, (θap b q r:ℂ) * phase ((c:ℝ)/q) r) -
      (∑ r ∈ units q, (θap a q r:ℂ) * phase ((c:ℝ)/q) r) := by
  have hmap : ∀ x ∈ Ioc a b, x % q ∈ range q :=
    fun x _ => mem_range.mpr (Nat.mod_lt x hq)
  rw [← sum_fiberwise_of_maps_to (g := fun x => x % q) hmap, ← sum_sub_distrib]
  symm
  refine Eq.trans ?_ (sum_subset (s₁ := units q) (filter_subset _ _) ?_)
  · refine sum_congr rfl fun r hr => ?_
    rw [rational_fiber c q a b r hq (mem_range.mp (mem_filter.mp hr).1) hab,
      Complex.ofReal_sub, sub_mul]
  · intro r hr hn
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨hi, he⟩ := mem_filter.mp hx
    have hnp : ¬ x.Prime := by
      intro hpr
      have hcop : x.Coprime q := hpr.coprime_iff_not_dvd.mpr
        (fun hd => (hqa.trans_lt (mem_Ioc.mp hi).1).not_ge (Nat.le_of_dvd hq hd))
      apply hn
      refine mem_filter.mpr ⟨hr, ?_⟩
      rw [← he]
      exact (Nat.mod_modEq x q).gcd_eq.trans hcop
    simp [PF.theta, hnp]

private theorem pm_phase_norm (δ : ℝ) (x : ℕ) : ‖phase δ x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem pm_phase_step (δ : ℝ) (x : ℕ) :
    ‖phase δ (x+1) - phase δ x‖ ≤ 8 * |δ| := by
  have h : phase δ (x+1) = phase δ x * Complex.exp (Complex.I * ↑(2*Real.pi*δ)) := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, pm_phase_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem pm_variation {a b X K : ℕ} (hb : b ≤ X) {δ : ℝ}
    (hδ : |δ| * X ≤ 2*(Real.log X)^K) :
    (∑ x ∈ Finset.Ico a b, ‖phase δ (x+1) - phase δ x‖) ≤ 16*(Real.log X)^K := by
  calc
    _ ≤ ∑ _x ∈ Finset.Ico a b, 8 * |δ| :=
      Finset.sum_le_sum fun x _ => pm_phase_step δ x
    _ ≤ (X:ℝ) * (8 * |δ|) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hb))
        (by positivity)
    _ ≤ _ := by linarith only [hδ]

private theorem pm_budget {X K D : ℕ} (hL : 34 ≤ Real.log X) :
    ((Real.log X)^K * save X (D+K+K+1) + (Real.log X)^K * save X (D+K+K+1)) *
      (1 + 16*(Real.log X)^K) ≤ save X D := by
  have hl : 0 < Real.log X := by linarith
  have h₁ := one_le_pow₀ (by linarith : 1 ≤ Real.log X) (n := K)
  have hs : 0 ≤ save X (D+K+K+1) := by unfold save; positivity
  calc
    _ ≤ ((Real.log X)^K * save X (D+K+K+1) + (Real.log X)^K * save X (D+K+K+1)) *
        (17*(Real.log X)^K) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)
    _ = 34 * ((Real.log X)^K * (Real.log X)^K * save X (D+K+K+1)) := by ring
    _ ≤ Real.log X * ((Real.log X)^K * (Real.log X)^K * save X (D+K+K+1)) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      simp only [save, pow_add, pow_one]
      field_simp

private lemma endpoint_estimate (hr : RamMean) (K D : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ c q t : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K →
      Nat.Coprime c q → cut X - 1 ≤ t → t ≤ X →
      ‖(∑ r ∈ units q, (θap t q r:ℂ) * phase ((c:ℝ)/q) r) - t * wt q‖ ≤
        (Real.log X)^K * save X D := by
  filter_upwards [arc_sw K D] with X hsw c q t hq hqK hc ht htX
  have hmain : (t:ℂ) * wt q =
      (((t:ℝ) / q.totient:ℝ) : ℂ) * ∑ r ∈ units q, phase ((c:ℝ)/q) r := by
    rw [mean_of_units hr hq hc, wt, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    ring
  have hcard : ((units q).card:ℝ) ≤ (Real.log X)^K := by
    refine le_trans (b := (q:ℝ)) ?_ hqK
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range q).le)
  rw [hmain, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ units q, save X D := by
      refine sum_le_sum fun r hru => ?_
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, pm_phase_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact (hsw t q r ht htX hq hqK (mem_filter.mp hru).2).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr htX) (by positivity))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by unfold save; positivity)

private lemma rational_estimate (hr : RamMean) (K D : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ c q a t : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K →
      Nat.Coprime c q → cut X ≤ a → a ≤ t → t ≤ X →
      ‖∑ x ∈ Ioc a t, ((PF.theta x:ℂ) * phase ((c:ℝ)/q) x - wt q)‖ ≤
        (Real.log X)^K * save X D + (Real.log X)^K * save X D := by
  filter_upwards [endpoint_estimate hr K D, log_pow_lt_cut K] with X he hcut
  intro c q a t hq hqK hc ha hat ht
  have hqa : q ≤ a := (show q < cut X by exact_mod_cast hqK.trans_lt hcut).le.trans ha
  have h₁ := he c q t hq hqK hc (by omega) ht
  have h₂ := he c q a hq hqK hc (by omega) (hat.trans ht)
  rw [sum_sub_distrib, rational_interval c hq hqa hat, sum_const, Nat.card_Ioc,
    nsmul_eq_mul, Nat.cast_sub hat, sub_mul, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private lemma late_start {X : ℕ} (hX : 100 ≤ X) : cut X ≤ X/4-1 := by
  unfold cut
  let y := X/4-1
  have hy : 20 ≤ y := by unfold y; omega
  have ht : X ≤ 4*y+7 := by unfold y; omega
  have hpow : X < y^3 := by
    have hm := Nat.mul_le_mul_right y hy
    have hn := Nat.mul_le_mul_right (y*y) hy
    nlinarith only [hy, ht, hm, hn]
  have : Nat.nthRoot 3 X < y :=
    lt_of_not_ge fun h => hpow.not_ge ((Nat.le_nthRoot_iff (by decide)).mp h)
  exact this

theorem prime_major (hr : RamMean) : MajorTheta := by
  intro K D
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 34), eventually_ge_atTop 100,
    rational_estimate hr K (D+K+K+1)] with X hL hX he p hp β hβ a b hab
  obtain ⟨hq, hc⟩ := mem_sigma.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
  have hqK : (p.1:ℝ) ≤ (Real.log X)^K :=
    (Nat.cast_le.mpr hq₂).trans (Nat.floor_le (by positivity))
  have hsum : arcSum (freq p + β) PF.theta a b -
      wt p.1 * (∑ j ∈ Ioc a b, phase β j) =
      ∑ x ∈ Ioc a b, ((PF.theta x:ℂ) * phase (freq p) x - wt p.1) * phase β x := by
    rw [arcSum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [sub_mul, phase_add, mul_assoc]
  rw [hsum]
  refine le_trans ?_ (pm_budget (K := K) hL)
  refine arc_abel (fun x => (PF.theta x:ℂ) * phase (freq p) x - wt p.1)
    (phase β) hab.2.1 ?_ (pm_phase_norm _ _).le (pm_variation hab.2.2 hβ)
  intro t hat htb
  exact he p.2 p.1 a t hq₁ hqK (mem_filter.mp hc).2
    ((late_start hX).trans hab.1) hat (htb.trans hab.2.2)

end FB
end
