import Conjectures.TriangleLogSaving.Fb13.FBArc

/- The bilinear and dyadic arguments adapt our PF17 MinorArcs proof.
   The upper bound for products stays at X while the cutoff varies. -/
noncomputable section
namespace FB
open scoped Classical
open Filter PF LixiangAnalyticNumberTheory.ExponentialSums

private theorem bilin_cut (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^K ≤ ((cut X - 1 : ℕ) : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((K*3:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with X hX hx
  rw [Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    Real.norm_of_nonneg (Nat.cast_nonneg X)] at hX
  have hcut : (X:ℝ) < (cut X:ℝ)^3 := by exact_mod_cast cut_lower X
  have hlt : 2*(Real.log X)^K < (cut X:ℝ) := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3
    rw [mul_pow, ← pow_mul] at hh
    linarith only [hh, hX, hcut]
  have hc : 2 ≤ cut X := by
    have := cut_lower X
    by_contra! h'
    have he := Nat.pow_le_pow_left (show cut X ≤ 1 by omega) 3
    omega
  have hc' : (2:ℝ) ≤ cut X := by exact_mod_cast hc
  rw [Nat.cast_sub (cut_pos X), Nat.cast_one]
  linarith

private theorem bilin_scalar {X L M N q : ℝ} {D K : ℕ} (hK : (D+5)*2+4 ≤ K)
    (hX : 0 ≤ X) (hl : 91 ≤ L) (hm : 0 ≤ M) (hn : 0 ≤ N) (hq : 0 < q)
    (hmn : N*M ≤ X) (hmx : M*L^K ≤ X) (hnx : N*L^K ≤ X)
    (hlq : L^K ≤ q) (hqx : q*L^K ≤ X)
    (hlog : Real.log (2*q) ≤ 2*L) :
    M * L^2 * (N*M + 18*N*((N+q)*Real.log (2*q) + N*M/q)) ≤
      (X/L^(D+5))^2 := by
  have hl1 : 1 ≤ L := by linarith
  have hl0 := zero_lt_one.trans_le hl1
  let Y := L^K
  have hy : 0 < Y := pow_pos hl0 K
  have hdiv : N*M/q * Y ≤ X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    exact mul_le_mul hmn hlq hy.le hX
  have hterm : (N+q)*Real.log (2*q)*Y ≤ (X+X)*(2*L) := by
    calc
      _ = (N*Y + q*Y) * Real.log (2*q) := by ring
      _ ≤ (N*Y + q*Y) * (2*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hnx hqx) (by positivity)
  have htot : (M + 18*((N+q)*Real.log (2*q) + N*M/q))*Y ≤ 91*X*L := by
    change M*Y ≤ X at hmx
    linarith only [hmx, hterm, hdiv, mul_le_mul_of_nonneg_left hl1 hX]
  apply le_of_mul_le_mul_right _ hy
  calc
    _ = N*M * L^2 * ((M + 18*((N+q)*Real.log (2*q) + N*M/q))*Y) := by ring
    _ ≤ N*M * L^2 * (91*X*L) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ X * L^2 * (L*X*L) := by gcongr
    _ = (X/L^(D+5))^2 * L^((D+5)*2+4) := by
      rw [pow_add L ((D+5)*2) 4, pow_mul, div_pow, ← mul_assoc _ _ (L^4),
        div_mul_cancel₀ _ (by positivity)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_right₀ hl1 hK

/-- Apply the upstream Type II estimate from the VaughanIdentity module.
The squared norms of the prime indicators cost at most M. The prime-log
weight in the inner sum costs at most log X. -/
private theorem bilin_square {X M M' N b q : ℕ} {α : ℝ} (ha : appr α q)
    (hm : 1 ≤ M) (hu : M' ≤ 2*M) (hb : b ≤ X) :
    ‖∑ p ∈ Finset.Ioc M M', (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc N (b/p), (PF.theta r : ℂ) * phase α (p*r)‖^2 ≤
    (M:ℝ) * (Real.log X)^2 * (((b/M:ℕ):ℝ)*M + 18*((b/M:ℕ):ℝ) *
      ((((b/M:ℕ):ℝ)+q)*Real.log (2*q) + ((b/M:ℕ):ℝ)*M/q)) := by
  obtain ⟨a,hq,hc,he⟩ := ha
  let A (p : ℕ) := if p.Prime then (1:ℂ) else 0
  have hA : (∑ p ∈ Finset.Ioc M M', ‖A p‖^2) ≤ (M:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ Finset.Ioc M M', (1:ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        unfold A
        split <;> simp
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        exact_mod_cast (show M'-M ≤ M by omega)
  have hB (r : ℕ) (hr : r ∈ Finset.Ioc N (⌊(b:ℝ)⌋₊ / M)) :
      ‖(PF.theta r : ℂ)‖ ≤ Real.log X := by
    rw [Nat.floor_natCast] at hr
    have hrX := (Finset.mem_Ioc.mp hr).2.trans ((Nat.div_le_self b M).trans hb)
    rw [Complex.norm_real, Real.norm_eq_abs, PF.theta]
    split
    · rename_i hp
      rw [abs_of_nonneg (Real.log_natCast_nonneg r)]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hrX)
    · rw [abs_zero]
      exact Real.log_natCast_nonneg X
  have ht := typeII_bilinear_exp_sum_bound hq hc he A (fun r => (PF.theta r : ℂ))
    (N := N) hm hu (x := (b:ℝ)) (Nat.cast_nonneg M) (Real.log_natCast_nonneg X) hA hB
  rw [Nat.floor_natCast] at ht
  exact ht

private theorem bilin_minor {D K X : ℕ} (hK : (D+5)*2+4 ≤ K)
    (hc : (Real.log X)^K ≤ ((cut X - 1 : ℕ) : ℝ))
    (hl : 91 ≤ Real.log X) (hx : 2 ≤ X)
    (α : ℝ) (ha : minor X K α) (M M' N b : ℕ) (hm : cut X - 1 ≤ M) (hm' : M ≤ X / cut X)
    (hu : M' ≤ 2*M) (hb : b ≤ X) :
    ‖∑ p ∈ Finset.Ioc M M', (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc N (b/p), (PF.theta r : ℂ) * phase α (p*r)‖ ≤
      save X (D+5) := by
  obtain ⟨q,ha,hq,hq'⟩ := ha
  have hL : 1 ≤ (Real.log X)^K := one_le_pow₀ (by linarith)
  have hM : (Real.log X)^K ≤ (M:ℝ) := hc.trans (Nat.cast_le.mpr hm)
  have hm1 : 1 ≤ M := by exact_mod_cast hL.trans hM
  have hmx : (M:ℝ)*(Real.log X)^K ≤ X := by
    have hc' : (Real.log X)^K ≤ (cut X:ℝ) :=
      hc.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
    apply le_trans (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg M))
    exact_mod_cast (Nat.le_div_iff_mul_le (cut_pos X)).mp hm'
  have hmn : ((b/M:ℕ):ℝ)*M ≤ X := by exact_mod_cast (Nat.div_mul_le_self b M).trans hb
  have hnx : ((b/M:ℕ):ℝ)*(Real.log X)^K ≤ X :=
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)).trans hmn
  have hq0 := zero_lt_one.trans_le (hL.trans hq)
  have hqx : (q:ℝ) ≤ X :=
    (le_mul_of_one_le_right hq0.le hL).trans hq'
  have hlog : Real.log (2*(q:ℝ)) ≤ 2*Real.log X := by
    rw [Real.log_mul (by norm_num) hq0.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ X by exact_mod_cast hx),
      Real.log_le_log hq0 hqx]
  apply le_of_sq_le_sq _ (show 0 ≤ save X (D+5) from
    div_nonneg (Nat.cast_nonneg X) (pow_nonneg (Real.log_natCast_nonneg X) _))
  exact (bilin_square ha hm1 hu hb).trans
    (bilin_scalar hK (Nat.cast_nonneg X) hl (Nat.cast_nonneg M) (Nat.cast_nonneg _)
      hq0 hmn hmx hnx hq hq' hlog)

private lemma semi_expand (α : ℝ) (X b : ℕ) :
    arcSum α (semi X) 0 b = ∑ p ∈ Finset.Ioc (cut X - 1) (X / cut X),
      (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc (cut X - 1) (b/p), (PF.theta r : ℂ) * phase α (p*r) := by
  have hcut := cut_pos X
  have hi : Finset.Icc (cut X) (X / cut X) = Finset.Ioc (cut X - 1) (X / cut X) := by
    ext p
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simp only [arcSum, semi, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm, outer, hi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, ite_eq_left hp, one_mul]
    exact fiber_sum hp.pos (phase α)
  · simp [hp]

/-- The terms above X/C vanish because p times any admissible inner factor
exceeds the endpoint b. -/
private lemma semi_truncate (α : ℝ) {X C b : ℕ} (hu : usable X C) (hb : b ≤ X) :
    arcSum α (semi (source C)) 0 b = ∑ p ∈ Finset.Ioc (C - 1) (X / C),
      (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc (C - 1) (b/p), (PF.theta r : ℂ) * phase α (p*r) := by
  have hc := (cut_pos X).trans_le hu.1
  rw [semi_expand, source_cut hc]
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc le_rfl (Nat.div_le_div_right (source_ge hu)))
  intro p hp hn
  have hpu : ¬ p * C ≤ X := fun h => hn
    (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1, (Nat.le_div_iff_mul_le hc).mpr h⟩)
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hp).1
  have hsmall : b / p < C := by
    apply lt_of_not_ge
    intro h
    exact hpu ((Nat.mul_comm p C).trans_le (((Nat.le_div_iff_mul_le hp0).mp h).trans hb))
  rw [Finset.Ioc_eq_empty_of_le (show b / p ≤ C - 1 by omega), Finset.sum_empty, mul_zero]

private lemma semi_dyadic {M U : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (f : ℕ → ℂ)
    (h : ∀ m r : ℕ, M ≤ m → m ≤ U → r ≤ 2*m → ‖∑ p ∈ Finset.Ioc m r, f p‖ ≤ δ)
    (j : ℕ) (hu : U ≤ 2^j * M) :
    ‖∑ p ∈ Finset.Ioc M U, f p‖ ≤ (j:ℝ)*δ := by
  induction j generalizing U with
  | zero =>
    have hU : U ≤ M := by simpa using hu
    simp [Finset.Ioc_eq_empty_of_le hU]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    by_cases hU : U ≤ 2^j * M
    · exact (ih h hU).trans (le_add_of_nonneg_right hδ)
    have hM : M ≤ 2^j * M := by
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hN : 2^j * M ≤ U := le_of_not_ge hU
    have ht : U ≤ 2 * (2^j * M) := by simpa only [pow_succ', mul_assoc] using hu
    rw [← Finset.sum_Ioc_consecutive f hM hN]
    exact (norm_add_le _ _).trans (add_le_add
      (ih (fun m r h₁ h₂ => h m r h₁ (h₂.trans hN)) le_rfl) (h _ _ hM hN ht))

private lemma semi_log {X : ℕ} (hx : 0 < X) (hl : 4 ≤ Real.log X) :
    ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ (Real.log X)^5 := by
  have hh : (2:ℝ)^(Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hlog
  have hc : ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ 3*Real.log X := by
    rw [Nat.cast_add, Nat.cast_one]
    have hhalf : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (Nat.log 2 X)), hl, hlog]
  have h₁ : 1 ≤ Real.log X := by linarith only [hl]
  have hr : (3:ℝ) ≤ (Real.log X)^4 :=
    (show (3:ℝ) ≤ Real.log X by linarith only [hl]).trans (le_self_pow₀ h₁ (by decide))
  rw [pow_succ]
  exact hc.trans (mul_le_mul_of_nonneg_right hr (by linarith only [hl]))

private lemma semi_all {X C D : ℕ} (hc : cut X ≤ C) (hx : 0 < X) (hl : 4 ≤ Real.log X)
    (f : ℕ → ℂ)
    (h : ∀ m r : ℕ, C - 1 ≤ m → m ≤ X / C → r ≤ 2*m →
      ‖∑ p ∈ Finset.Ioc m r, f p‖ ≤ save X (D+5)) :
    ‖∑ p ∈ Finset.Ioc (C - 1) (X / C), f p‖ ≤ save X D := by
  have hlog : 0 < Real.log X := by linarith only [hl]
  have hδ : 0 ≤ save X (D+5) := by unfold save; positivity
  have hm : 0 < C - 1 := by
    have h₁ : 1 ≤ Nat.nthRoot 3 X :=
      (Nat.le_nthRoot_iff (by decide)).mpr (by simpa)
    unfold cut at hc
    omega
  have hu : X / C ≤ 2^(Nat.log 2 X + 1) * (C - 1) :=
    (Nat.div_le_self _ _).trans (((Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le).trans
      (Nat.le_mul_of_pos_right _ hm))
  refine (semi_dyadic hδ f h (Nat.log 2 X + 1) hu).trans ?_
  refine (mul_le_mul_of_nonneg_right (semi_log hx hl) hδ).trans_eq ?_
  rw [save, save, pow_add]
  field_simp

private theorem semi_uniform (D : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ C : ℕ, usable X C → ∀ α : ℝ, minor X (minorK D) α →
    ∀ b : ℕ, b ≤ X → ‖arcSum α (semi (source C)) 0 b‖ ≤ save X D := by
  filter_upwards [bilin_cut (minorK D),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 91),
    eventually_ge_atTop 2] with X hc hl hx C hu α hα b hb
  rw [semi_truncate α hu hb]
  apply semi_all hu.1 (by omega) ((show (4:ℝ) ≤ 91 by norm_num).trans hl)
  intro m r h₁ h₂ h₃
  have hm := (Nat.sub_le_sub_right hu.1 1).trans h₁
  have hm' : m ≤ X / cut X :=
    (Nat.le_div_iff_mul_le (cut_pos X)).mpr
      ((Nat.mul_le_mul_left m hu.1).trans
        ((Nat.le_div_iff_mul_le ((cut_pos X).trans_le hu.1)).mp h₂))
  exact bilin_minor (D := D) (K := minorK D) (by unfold minorK; omega) hc hl hx
    α hα m r (C-1) b hm hm' h₃ hb

/-- Increasing the cutoff decreases the coefficient on the active range. -/
private theorem coeff_truncate {X C x : ℕ} (hu : usable X C) (hx : x ≤ X) :
    coeffB (source C) x ≤ coeffB X x := by
  have hc := (cut_pos X).trans_le hu.1
  unfold coeffB
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
  intro p hp
  obtain ⟨hp,hpx⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
  rw [source_cut hc] at hpx hp
  have hpc := (Nat.mul_le_mul_left p hu.1).trans hpx
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hu.1.trans (Finset.mem_Icc.mp hp).1,
      (Nat.le_div_iff_mul_le (cut_pos X)).mpr (hpc.trans hx)⟩, hprime⟩, hpc⟩

private theorem arc_short {α : ℝ} {f : ℕ → ℝ} {a b : ℕ} {B : ℝ}
    (hab : a ≤ b) (ha : ‖arcSum α f 0 a‖ ≤ B) (hb : ‖arcSum α f 0 b‖ ≤ B) :
    ‖arcSum α f a b‖ ≤ 2 * B := by
  have heq : arcSum α f a b = arcSum α f 0 b - arcSum α f 0 a := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab
  rw [heq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hb ha)

private theorem arc_minor_cost {X : ℕ} (hL : 6 ≤ Real.log X) (D : ℕ) :
    2 * save X (D+5) * ((Real.log X)^2 + (Real.log X)^2) + 2 * save X (D+5) ≤
      save X D := by
  have hpos : 0 < Real.log X := by linarith
  have hs : 0 ≤ save X (D+5) := by unfold save; positivity
  have hl : 1 ≤ Real.log X := by linarith
  have h₂ : 1 ≤ (Real.log X)^2 := one_le_pow₀ hl
  have h₃ : 6 ≤ (Real.log X)^3 := hL.trans (le_self_pow₀ hl (by decide))
  calc
    _ ≤ 6 * ((Real.log X)^2 * save X (D+5)) := by
      linarith only [mul_le_mul_of_nonneg_right h₂ hs]
    _ ≤ (Real.log X)^3 * ((Real.log X)^2 * save X (D+5)) :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by rw [save, save, pow_add]; field_simp

private theorem arc_minor_at {X C D : ℕ} (hu : usable X C) {α : ℝ}
    (hL : 6 ≤ Real.log X) (hw : ∀ x : ℕ, coeffB X x ≤ (Real.log X)^2)
    (ht : ∀ b : ℕ, X/4-1 ≤ b → b ≤ X → ‖arcSum α PF.theta 0 b‖ ≤ save X (D+5))
    (hs : ∀ b : ℕ, b ≤ X → ‖arcSum α (semi (source C)) 0 b‖ ≤ save X (D+5))
    (a b : ℕ) (hab : span X a b) : ‖arcSum α (num (source C)) a b‖ ≤ save X D := by
  obtain ⟨ha,hab,hb⟩ := hab
  let s := fun x => (PF.theta x : ℂ) * phase α x
  have hp : ∀ t, a ≤ t → t ≤ b → ‖∑ x ∈ Finset.Ioc a t, s x‖ ≤ 2 * save X (D+5) :=
    fun t hat htb => arc_short hat (ht a ha (hab.trans hb)) (ht t (ha.trans hat) (htb.trans hb))
  have hmain := arc_mono s (coeffB (source C)) hab hp
    (fun x hx => ⟨coeff_nonneg (source C) x,
      (coeff_truncate hu ((Finset.mem_Icc.mp hx).2.trans hb)).trans (hw x)⟩)
    (Or.inl ((coeff_mono (source C)).monotoneOn _))
  have hsemi := arc_short hab (hs a (hab.trans hb)) (hs b hb)
  have heq : arcSum α (num (source C)) a b =
      (∑ x ∈ Finset.Ioc a b, s x * (coeffB (source C) x : ℂ)) - arcSum α (semi (source C)) a b := by
    rw [arcSum, arcSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold s num
    push_cast
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hmain hsemi).trans (arc_minor_cost hL D))

theorem gen_minor : MI := by
  intro D
  filter_upwards [minor_theta (D+5), semi_uniform (D+5), coeff_bound,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 6)] with X h₁ h₂ h₃ h₄ C hu α hα
  exact arc_minor_at hu h₄ h₃ (h₁ α hα) (h₂ C hu α hα)

end FB
end
