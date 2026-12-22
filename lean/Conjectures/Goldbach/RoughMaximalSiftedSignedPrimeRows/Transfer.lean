import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Shared

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Mask (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
open Finset
open scoped Classical
noncomputable section
namespace QSgn
open QCov
namespace SignedMask

private def valid (N : ℕ) (η C : ℝ) (b e : ℕ → ℝ) :=
  let M := m N η
  (∀ d ∈ M.divisors, 0 ≤ TS.row M.divisors b d - TS.H M d ∧
    TS.row M.divisors b d - TS.H M d ≤ TS.row M.divisors e d) ∧
  TS.W M ≤ TS.avg M b ∧ TS.avg M b ≤ (1 + C * δ η)*TS.W M ∧
  TS.avg M e ≤ C * δ η * TS.W M ∧
  ∀ i ∈ M.divisors, |b i| ≤ C * A N ∧ |e i| ≤ C * A N ∧
    (b i ≠ 0 ∨ e i ≠ 0 → (i:ℝ) ≤ X N η)

-- Transfer zcxiaobao's Masked sieve to the divisor sums of TS.
variable {N : ℕ} {η : ℝ}

private def liftMask (w : Finset ℕ → ℝ) (d : ℕ) := w d.primeFactors

private lemma maskEval (N : ℕ) (η : ℝ) (w : Finset ℕ → ℝ) (x : ℕ → ℝ) :
    Masked.evaluate (Masked.P N η) w x =
      ∑ d ∈ (m N η).divisors, liftMask w d * ∏ p ∈ d.primeFactors, x p := by
  symm
  refine sum_bij' (fun d _ => d.primeFactors) (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    rw [mem_powerset, ← pm]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (ms N η).ne_zero
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs),
      (ms N η).ne_zero⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree ((ms N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s hs
    exact Nat.primeFactors_prod fun p hp => (primeP (mem_powerset.mp hs hp)).1

private lemma maskAvg (N : ℕ) (η : ℝ) (w : Finset ℕ → ℝ) :
    Masked.evaluate (Masked.P N η) w (fun p => 1 / ((p:ℝ)-1)) =
      TS.avg (m N η) (liftMask w) := by
  rw [maskEval, TS.avg]
  refine sum_congr rfl fun d hd => ?_
  have hs := (ms N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_mem_divisors hd), one_mul, Nat.cast_prod, div_eq_mul_inv]
  simp only [one_div, ← prod_inv_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp), Nat.cast_one]

private def maskHit (r p : ℕ) : ℝ := if p ∣ r then 1 else 0

private lemma maskRow (w : Finset ℕ → ℝ) {r : ℕ} (hr : r ∈ (m N η).divisors) :
    Masked.evaluate (Masked.P N η) w (maskHit r) =
      TS.row (m N η).divisors (liftMask w) r := by
  rw [maskEval, TS.row]
  refine sum_congr rfl fun d hd => ?_
  have hs := (ms N η).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hi : (∀ p ∈ d.primeFactors, p ∣ r) ↔ d ∣ r := by
    refine ⟨fun h => ?_, fun h p hp => (Nat.dvd_of_mem_primeFactors hp).trans h⟩
    have hsub : d.primeFactors ⊆ r.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp,
        (Nat.pos_of_mem_divisors hr).ne'⟩
    have hdiv := (Nat.prod_primeFactors_dvd_iff (Nat.pos_of_mem_divisors hr).ne').mpr hsub
    rwa [Nat.prod_primeFactors_of_squarefree hs] at hdiv
  simp only [maskHit, prod_boole, hi, mul_ite, mul_one, mul_zero]

private lemma maskAvoid (N r : ℕ) (η : ℝ) :
    ∏ p ∈ Masked.P N η, (1 - maskHit r p) = TS.H (m N η) r := by
  have hi : (∀ p ∈ Masked.P N η, ¬ p ∣ r) ↔ r.Coprime (m N η) := by
    rw [m, Nat.coprime_prod_right_iff]
    exact forall_congr' fun p => forall_congr' fun hp =>
      ((primeP hp).1).coprime_iff_not_dvd.symm.trans Nat.coprime_comm
  have he (p : ℕ) : 1 - maskHit r p = if ¬ p ∣ r then 1 else 0 := by
    by_cases h : p ∣ r <;> simp [maskHit, h]
  simp only [he, prod_boole, hi, TS.H]

private lemma maskBlocks (h : B N η) : ((Masked.J N η).card:ℝ) ≤ 2 * A N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h.1
  have hn0 : (0:ℝ) < N := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hsub : Masked.J N η ⊆ range (⌊2 * Real.log N⌋₊ + 1) := by
    intro j hj
    obtain ⟨p,hp⟩ := (mem_filter.mp hj).2
    obtain ⟨hp',_,hpU⟩ := mem_filter.mp hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp').2.2.1.le
    have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (hp2.trans_lt hpU)
    rw [Real.log_rpow hn0, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hh
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hj2 : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast j.lt_two_pow_self.le
    have hη : η ≤ 1 := by linarith [h.2.2.2]
    have hb := mul_le_mul hl2 hj2 (Nat.cast_nonneg _) (by linarith)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by
      linarith [mul_le_mul_of_nonneg_right hη hl])))
  have hc := card_le_card hsub
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add, Nat.cast_one]
  unfold A L
  linarith [Nat.floor_le (show 0 ≤ 2 * Real.log N by positivity)]

private def maskVal (N : ℕ) (η : ℝ) (x : ℕ → ℝ) :=
  ∏ p ∈ Masked.P N η, (1 - x p)

private lemma maskBounds (c C : ℝ) (hC : c ≤ C)
    (w u : Finset ℕ → ℝ)
    (hrow : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1) →
      0 ≤ Masked.evaluate (Masked.P N η) w x - maskVal N η x ∧
      Masked.evaluate (Masked.P N η) w x - maskVal N η x ≤ Masked.evaluate (Masked.P N η) u x)
    (herr : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1 / ((p:ℝ)-1)) →
      Masked.evaluate (Masked.P N η) u x ≤ c * δ η * maskVal N η x)
    (x : ℕ → ℝ) (hx : ∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1 / ((p:ℝ)-1)) :
    maskVal N η x ≤ Masked.evaluate (Masked.P N η) w x ∧
    Masked.evaluate (Masked.P N η) w x ≤ (1 + C * δ η) * maskVal N η x ∧
    Masked.evaluate (Masked.P N η) u x ≤ C * δ η * maskVal N η x := by
  have h1 (p : ℕ) (hp : p ∈ Masked.P N η) : 0 ≤ x p ∧ x p ≤ 1 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast ((primeP hp).1).two_le
    exact ⟨(hx p hp).1, (hx p hp).2.trans (div_le_one_of_le₀ (by linarith) (by linarith))⟩
  have hv : 0 ≤ maskVal N η x := prod_nonneg fun p hp => sub_nonneg.mpr (h1 p hp).2
  have he := (herr x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hv)
  obtain ⟨ha,hb⟩ := hrow x h1
  exact ⟨sub_nonneg.mp ha, by linarith, he⟩

private lemma maskBridge (h : B N η) (c C : ℝ) (hC : c ≤ C) (h2 : 2 ≤ C)
    (w u : Finset ℕ → ℝ)
    (hs : ∀ s ∈ (Masked.P N η).powerset, |w s| ≤ 1 ∧ |u s| ≤ ((Masked.J N η).card:ℝ) ∧
      ((w s ≠ 0 ∨ u s ≠ 0) → (∏ p ∈ s, (p:ℝ)) ≤ X N η))
    (hrow : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1) →
      0 ≤ Masked.evaluate (Masked.P N η) w x - maskVal N η x ∧
      Masked.evaluate (Masked.P N η) w x - maskVal N η x ≤ Masked.evaluate (Masked.P N η) u x)
    (herr : ∀ x : ℕ → ℝ, (∀ p ∈ Masked.P N η, 0 ≤ x p ∧ x p ≤ 1 / ((p:ℝ)-1)) →
      Masked.evaluate (Masked.P N η) u x ≤ c * δ η * maskVal N η x) :
    ∃ b e : ℕ → ℝ, valid N η C b e := by
  have bounds := maskBounds c C hC w u hrow herr
  have ha := bounds (fun p => 1 / ((p:ℝ)-1)) (by
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast ((primeP hp).1).two_le
    exact ⟨div_nonneg zero_le_one (by linarith),le_rfl⟩)
  have he : maskVal N η (fun p => 1 / ((p:ℝ)-1)) = TS.W (m N η) := by
    rw [TS.W, pm]
    rfl
  rw [maskAvg, maskAvg, he] at ha
  refine ⟨liftMask w, liftMask u, ?_, ha.1, ha.2.1, ha.2.2, ?_⟩
  · intro r hr
    have ht := hrow (maskHit r) (by
      intro p _
      unfold maskHit
      split <;> norm_num)
    rw [maskRow w hr, maskRow u hr, maskVal, maskAvoid] at ht
    exact ht
  intro i hi
  have hdiv := Nat.dvd_of_mem_divisors hi
  have hsub := Nat.primeFactors_mono hdiv (mp N η).ne'
  rw [pm] at hsub
  obtain ⟨hw,hu,hsize⟩ := hs _ (mem_powerset.mpr hsub)
  have hc := mul_le_mul_of_nonneg_right h2 (ap h).le
  refine ⟨hw.trans (by linarith [a1 h]),hu.trans ((maskBlocks h).trans hc),?_⟩
  intro hn
  have heq := congrArg (fun q : ℕ => (q:ℝ))
    (Nat.prod_primeFactors_of_squarefree ((ms N η).squarefree_of_dvd hdiv))
  simp only [Nat.cast_prod] at heq
  exact heq.symm.le.trans (hsize hn)

private theorem maskExists : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (η : ℝ), B N η →
    ∃ b e : ℕ → ℝ, valid N η C b e := by
  obtain ⟨c, _, hc⟩ := Conjectures.Goldbach.RoughMaskedRelativeBrunSieve
  refine ⟨max c 2, le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _), ?_⟩
  intro N η h
  obtain ⟨_, hs, hr, he⟩ := hc N η h.1 h.2.2.1 h.2.2.2
  exact maskBridge h c _ (le_max_left _ _) (le_max_right _ _) _ _ hs hr he

variable {U d i l r : ℕ} {ξ C : ℝ} {b u e : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

private lemma eligible (h : B N η) (hu : Rng N U η) (hd : d ∈ D N η U)
    (hi : i ∈ (m N η).divisors) (hx : (i:ℝ) ≤ X N η) :
    d*i ∈ mods N (σ η) := by
  obtain ⟨hd0,hdU,ho,_⟩ := dmem hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 (Nat.pos_of_mem_divisors hi),Nat.le_floor ?_⟩,
    ho.1.mul_left ((mc N η).of_dvd_left (Nat.dvd_of_mem_divisors hi))⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul ((Nat.cast_le.mpr hdU).trans hu.2) hx (by positivity) (by positivity)).trans ?_
  unfold X σ
  rw [← Real.rpow_add (nr h)]
  exact le_of_eq (by congr 1; ring)

private def payment (N : ℕ) (η : ℝ) (e : ℕ → ℝ) (d : ℕ) :=
  ∑ q ∈ mods N (σ η), if d ∣ q then e q else 0

private lemma pay_sum (U : ℕ) (he : controlled N η ξ w e) :
    ∑ d ∈ D N η U, payment N η e d ≤ (N:ℝ) / L N ^ 8 := by
  refine le_trans ?_ he.2.1
  unfold payment
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hsub : (D N η U).filter (fun d => d ∣ q) ⊆ q.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq0.ne'⟩
  have hp : (1:ℝ) ≤ q.divisors.card := by
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq0.ne'⟩⟩)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hsub)).trans (le_self_pow₀ hp (by decide))) (he.1 q)

private lemma pay_support (hd : 0 < d) (h0 : ∀ q, 0 ≤ e q) :
    ∑ i ∈ (m N η).divisors, (if d*i ∈ mods N (σ η) then e (d*i) else 0) ≤
      payment N η e d := by
  let T := (m N η).divisors.filter fun i => d*i ∈ mods N (σ η)
  have hsub : T.image (fun i => d*i) ⊆ (mods N (σ η)).filter (fun q => d ∣ q) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2,dvd_mul_right d i⟩
  unfold payment
  rw [← sum_filter,← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=e) hsub (fun q _ _ => h0 q))
  rw [sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hd heq)]

private def approxRow (N : ℕ) (η : ℝ) (l r d : ℕ) (ξ : ℝ)
    (w : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :=
  ∑ n ∈ Ico l r, if d ∣ N-n then TS.row (m N η).divisors b (N-n) * Z N ξ w n else 0

private lemma expand_row (hd : d ∈ D N η U) (b : ℕ → ℝ) :
    approxRow N η l r d ξ w b =
    ∑ i ∈ (m N η).divisors, b i * Zap N l r (d*i) ξ w := by
  unfold approxRow Zap
  simp only [mul_sum]
  rw [sum_comm (s := (m N η).divisors)]
  refine sum_congr rfl fun n _ => ?_
  by_cases ht : d ∣ N-n
  · simp only [ht,ite_true,TS.row,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hc := (cop_m (dmem hd).1 (dmem hd).2.2.1).of_dvd_right (Nat.dvd_of_mem_divisors hi)
    have hu : d*i ∣ N-n ↔ i ∣ N-n := ⟨fun t => (dvd_mul_left i d).trans t,
      fun t => hc.mul_dvd_of_dvd_of_dvd ht t⟩
    simp [hu,ite_mul,mul_ite]
  simp only [ht,ite_false]
  symm
  refine sum_eq_zero fun i _ => ?_
  have hh : ¬ d*i ∣ N-n := fun a => ht ((dvd_mul_right d i).trans a)
  simp [hh]

set_option maxHeartbeats 800000 in
private lemma progression (h : B N η) (hu : Rng N U η) (hd : d ∈ D N η U)
    (hC : 1 ≤ C) (h0 : ∀ q, 0 ≤ e q)
    (hb : ∀ i ∈ (m N η).divisors, |b i| ≤ C * A N ∧ (b i ≠ 0 → (i:ℝ) ≤ X N η))
    (he : ∀ q ∈ mods N (σ η), |Zap N l r q ξ w - Zsum N l r ξ w / q.totient| ≤ e q) :
    |approxRow N η l r d ξ w b - TS.avg (m N η) b / d.totient * Zsum N l r ξ w| ≤
      C * A N * payment N η e d := by
  have hca : 0 ≤ C * A N := mul_nonneg (by linarith) (ap h).le
  rw [expand_row hd,TS.avg,sum_div,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (pay_support (N:=N) (η:=η) (dmem hd).1 h0) hca))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  by_cases hz : b i = 0
  · simp only [hz, zero_mul,zero_div,sub_zero,abs_zero]
    exact mul_nonneg hca (by split; exact h0 _; exact le_rfl)
  have hq := eligible h hu hd hi ((hb i hi).2 hz)
  have hc := (cop_m (dmem hd).1 (dmem hd).2.2.1).of_dvd_right (Nat.dvd_of_mem_divisors hi)
  rw [ite_eq_left hq,show b i * Zap N l r (d*i) ξ w -
      b i / i.totient / d.totient * Zsum N l r ξ w =
      b i * (Zap N l r (d*i) ξ w - Zsum N l r ξ w / (d*i).totient) by
        rw [Nat.totient_mul hc,Nat.cast_mul]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring,abs_mul]
  exact mul_le_mul (hb i hi).1 (he _ hq) (abs_nonneg _) hca

private lemma absolute_row (hbu : valid N η C b u) :
    |smooth N η l r d ξ w - approxRow N η l r d ξ w b| ≤
      approxRow N η l r d ξ (pos w) u := by
  unfold smooth approxRow
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  obtain ⟨_,h1,h2⟩ := TS.point (mp N η) b u hbu.1 (N-n)
  split
  · rw [abs_sub_comm,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
    exact mul_le_mul h2 (z_abs N n ξ w) (abs_nonneg _) ((sub_nonneg.mpr h1).trans h2)
  simp

private lemma zsum_bounds (N : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) (hl : 1 ≤ l) (hr : r ≤ N) :
    |Zsum N l r ξ w| ≤ Zsum N l r ξ (pos w) ∧
    Zsum N l r ξ (pos w) ≤ pref N N ξ (pos w) := by
  exact ⟨(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => z_abs N n ξ w),
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hl hr)
      (fun n _ _ => (abs_nonneg _).trans (z_abs N n ξ w))⟩

private lemma assemble {s a t x y P B b u c E : ℝ}
    (hx : |x| ≤ y) (hy : y ≤ P) (hs : |s - a| ≤ t)
    (ha : |a - b*x| ≤ E) (ht : |t - u*y| ≤ E)
    (hb : B ≤ b) (hb' : b ≤ (1+c)*B) (hu : u ≤ c*B) :
    |s - B*x| ≤ 2*c*B*P + 2*E := by
  have hp := (abs_nonneg _).trans hx
  have h0 : 0 ≤ c*B := by linarith
  have h1 : t ≤ c*B*P + E := by
    have h := (mul_le_mul_of_nonneg_right hu hp).trans (mul_le_mul_of_nonneg_left hy h0)
    linarith [(abs_le.mp ht).2]
  have h2 : |b*x - B*x| ≤ c*B*P := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb)]
    exact mul_le_mul (by linarith) (hx.trans hy) (abs_nonneg _) h0
  refine (abs_sub_le _ a _).trans ((add_le_add hs
    ((abs_sub_le _ (b*x) _).trans (add_le_add ha h2))).trans ?_)
  linarith

set_option maxHeartbeats 800000 in
private lemma local_bound (h : B N η) (hu : Rng N U η) (hd : d ∈ D N η U)
    (hC : 1 ≤ C) (hbu : valid N η C b u) (he : controlled N η ξ w e)
    (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ N) :
    |smooth N η l r d ξ w - base N η d * Zsum N l r ξ w| ≤
      2*C * δ η * base N η d * pref N N ξ (pos w) + 2*C * A N * payment N η e d := by
  have hz := zsum_bounds N ξ w hl hr
  have hs := absolute_row (l:=l) (r:=r) (d:=d) (ξ:=ξ) (w:=w) hbu
  obtain ⟨_,hb,hb',hu',hh⟩ := hbu
  have ha := progression (l:=l) (r:=r) (w:=w) (ξ:=ξ) (b:=b) h hu hd hC he.1
    (fun i hi => ⟨(hh i hi).1,fun hn => (hh i hi).2.2 (Or.inl hn)⟩)
    (fun q hq => (he.2.2 q hq l r hl hlr hr).1)
  have ht := progression (l:=l) (r:=r) (w:=pos w) (ξ:=ξ) (b:=u) h hu hd hC he.1
    (fun i hi => ⟨(hh i hi).2.1,fun hn => (hh i hi).2.2 (Or.inr hn)⟩)
    (fun q hq => (he.2.2 q hq l r hl hlr hr).2)
  have hd0 : (0:ℝ) ≤ d.totient := by positivity
  unfold base
  refine (assemble (c:=C * δ η) hz.1 hz.2 hs ha ht
    (div_le_div_of_nonneg_right hb hd0) ?_ ?_).trans (le_of_eq (by ring))
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb' hd0
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hu' hd0

end SignedMask
open SignedMask
open QCov
theorem transfer : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N U : ℕ) (η ξ : ℝ) (w : ℕ → ℕ → ℝ)
    (l r : ℕ → ℕ) (e : ℕ → ℝ), B N η → Rng N U η → rows N ξ w →
    bounds N U η l r → controlled N η ξ w e →
    (∑ d ∈ D N η U, |smooth N η (l d) (r d) d ξ w -
      base N η d * Zsum N (l d) (r d) ξ w|) ≤
       C * δ η * (∑ d ∈ D N η U, base N η d) * pref N N ξ (pos w) +
       C * A N * ((N:ℝ)/L N^8) := by
  obtain ⟨C,hC,hmask⟩ := maskExists
  refine ⟨2*C,by linarith,?_⟩
  intro N U η ξ w l r e h hu _ hb he
  obtain ⟨b,u,hbu⟩ := hmask N η h
  refine (sum_le_sum fun d hd => local_bound h hu hd hC hbu he
    (hb d hd).1 (hb d hd).2.1 (hb d hd).2.2).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pay_sum U he)
    (mul_nonneg (by linarith) (ap h).le))

end QSgn
