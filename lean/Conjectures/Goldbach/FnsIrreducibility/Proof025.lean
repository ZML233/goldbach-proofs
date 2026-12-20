import Conjectures.Goldbach.FnsIrreducibility.Proof019
import Conjectures.Goldbach.FnsIrreducibility.Proof021
import Conjectures.Goldbach.FnsIrreducibility.Proof024

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Global23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee sum_fee)

open Real

private lemma budgetCap {r : ℕ} (hr : r ≤ 16) :
    max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4) ≤ 2.621 := by
  have b : log ((Shape.hex.n:ℝ)*r/2) ≤ log 24 := by
    by_cases hz : r = 0
    · simpa [hz] using (log_nonneg (show (1:ℝ) ≤ 24 by norm_num))
    norm_num only [Shape.n, Nat.cast_ofNat]
    have h : (r:ℝ) ≤ 16 := by exact_mod_cast hr
    apply log_le_log (by positivity)
    linarith only [h]
  have l : log 24 = log 3 + 3 * log 2 := by
    rw [show (24:ℝ) = 3*2^3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have d : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  refine max_le (by norm_num) ?_
  unfold budget
  rw [l] at b
  rw [show (4:ℝ)-1 = 3 by norm_num,d]
  linarith only [b,log_two_lt_d9,log_three_gt_d9]

private lemma rough_close {H E : ℝ} {r : ℕ} (hr : r ≤ 16)
    (h : H/10 - log 2 - (11/8)*log 3 - E ≤
      cost H + Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4)) :
    H ≤ 497 * log 2 + 60 * E := by
  have d : Shape.hex.delta = log 3 / 2 := by
    norm_num [Shape.delta,Shape.e,Real.log_sqrt]
  have sum := h.trans (add_le_add_right (budgetCap hr) _)
  rw [d,cost] at sum
  linarith only [sum, log_two_gt_d9, log_three_lt_d9]

variable {K : ℝ} {e : ℕ}

private lemma tight_close {H E : ℝ} {r : ℕ} (hr : r ≤ 16)
    (h : H/10 - log 2 - (11/8)*log 3 - log 3/48 - E ≤
      balanceCost K H + Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4)) :
    H ≤ 471.2 * log 2 + 5/2*(log K - log 3) + 60*E := by
  have d : Shape.hex.delta = log 3 / 2 := by
    norm_num [Shape.delta,Shape.e,Real.log_sqrt]
  have sum := h.trans (add_le_add_right (budgetCap hr) _)
  rw [d,balanceCost] at sum
  linarith only [sum, log_two_gt_d9, log_three_lt_d9]

variable {x y z : ℤ}

lemma M_pos23 (h : Frame23 x y z) : 1 ≤ (y.natAbs:ℝ)^3 := by
  have hy : 1 ≤ (y.natAbs:ℝ) := by exact_mod_cast h.hy
  exact one_le_pow₀ hy

lemma map_arch23 (h : Frame23 x y z) (hz : 16384*z.natAbs ≤ y.natAbs^3)
    (r : Cover y z) (i : Fin 4 × Bool)
    (σ : Qbar →+* ℂ) :
    log (‖σ (r.aa i)‖ ^ ((2:ℝ)/Shape.hex.n) + ‖σ (r.bb i)‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      cost (log ((y.natAbs:ℝ)^3)) := by
  have hi : (r.aa i)^2 = (r.a i.1)^2 := by
    unfold Cover.aa
    split <;> simp
  have h6 : (r.aa i)^6 = (r.a i.1)^6 := by
    rw [show 6 = 2*3 by decide, pow_mul, pow_mul, hi]
  have C : (σ (r.aa i))^6 * (σ (r.bb i))^2 = (z:ℂ) := by
    rw [← map_pow, ← map_pow, ← map_mul, h6, Cover.bb, r.scale, map_intCast]
  have A : ((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3 = -64*(y:ℂ)^3 := by
    have e := congrArg σ (r.scaled23 h i.1)
    rw [← map_pow, hi]
    simpa only [Cover.bb, map_mul, map_pow, map_sub, map_intCast, map_ofNat, map_neg] using e

  have hc : 16384*‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ ≤ (y.natAbs:ℝ)^3 := by
    rw [C, toReal]
    exact_mod_cast hz
  have ha : ‖((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3‖ ≤ 64*(y.natAbs:ℝ)^3 := by
    rw [A, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, toReal]
  refine arch (M_pos23 h) hc ha ?_
  have ident (a b : ℂ) : (a^4 + 18*a^2*b^2 - 27*b^4)^2 =
      (a^2-b^2)*(a^2-9*b^2)^3 + 64*(a^6*b^2) := by ring
  rw [ident]
  apply (norm_add_le _ _).trans
  rw [norm_mul (64:ℂ), Complex.norm_ofNat]
  linarith only [ha,hc,M_pos23 h]

private theorem tight_cap (band : Band e K) (h : Frame23 x y z) (hz : 2^e*z.natAbs ≤ y.natAbs^3)
    (big : 150 ≤ log ((y.natAbs:ℝ)^3)) :
    9 + (log 2 / 2 + log z.natAbs / 72) ≤ balanceCost K (log ((y.natAbs:ℝ)^3)) := by
  have hm : (z.natAbs:ℝ) ≤ (y.natAbs:ℝ)^3 := by
    exact_mod_cast (show z.natAbs ≤ y.natAbs^3 by
      exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^e)).trans hz)
  have hp : (0:ℝ) < z.natAbs := by exact_mod_cast h.hz
  have hK : 3 ≤ K := by rcases band with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  rw [balanceCost]
  linarith only [log_le_log hp hm, big, log_two_lt_d9, log_le_log (by norm_num) hK, log_three_gt_d9]

private lemma in_envelope (h : Frame23 x y z) (r : Cover y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i, r.aa i / r.bb i ∈ R := by
  obtain ⟨R,card,stable,avoid,mem⟩ := r.envelope23 h w
  refine ⟨R,card,stable,avoid,fun i => ?_⟩
  apply mem i.1
  unfold Cover.aa Cover.bb
  split <;> simp [neg_div]

private lemma scale_ne (r : Cover y z) (i : Fin 4 × Bool) (hne : r.aa i / r.bb i ≠ 0)
    (u : Qbar) (hu : u^24 = r.bb i / r.aa i) : u ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide),← inv_div] at hu
  exact (inv_ne_zero hne) hu.symm

private theorem tight_arch (band : Band e K) (h : Frame23 x y z)
    (hz : 2^e*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^57*z.natAbs)
    (r : Cover y z) (u : Fin 4 × Bool → Qbar)
    (he : ∀ i, u i ^ 24 = r.bb i / r.aa i)
    (i : Fin 4 × Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (u i * r.aa i)‖ ^ ((2:ℝ)/Shape.hex.n) +
      ‖σ (u i * r.bb i)‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      balanceCost K (log ((y.natAbs:ℝ)^3)) := by
  have hi : (r.aa i)^2 = (r.a i.1)^2 := by
    unfold Cover.aa
    split <;> simp
  have h6 : (r.aa i)^6 = (r.a i.1)^6 := by
    rw [show 6 = 2*3 by decide, pow_mul, pow_mul, hi]
  have C : (σ (r.aa i))^6 * (σ (r.bb i))^2 = (z:ℂ) := by
    rw [← map_pow, ← map_pow, ← map_mul, h6, Cover.bb, r.scale, map_intCast]
  have A : ((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3 = -64*(y:ℂ)^3 := by
    have e := congrArg σ (r.scaled23 h i.1)
    rw [← map_pow, hi]
    simpa only [Cover.bb, map_mul, map_pow, map_sub, map_intCast, map_ofNat, map_neg] using e

  have hc : 2^e*‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ ≤ (y.natAbs:ℝ)^3 := by
    rw [C, toReal]
    exact_mod_cast hz
  have ha : ‖((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3‖ ≤ 64*(y.natAbs:ℝ)^3 := by
    rw [A, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, toReal]
  have hd : (y.natAbs:ℝ)^3 ≤ 2^57*‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ := by
    rw [C, toReal]
    exact_mod_cast hu
  have hne : (σ (r.aa i))^6 * (σ (r.bb i))^2 ≠ 0 := by
    rw [C]
    exact_mod_cast Int.natAbs_pos.mp h.hz
  obtain ⟨ane,bne⟩ := mul_ne_zero_iff.mp hne
  rw [map_mul,map_mul]
  refine archBand band (fun ht => ane (by simp [ht]))
    (fun ht => bne (by simp [ht])) ?_ hc hd ha
  rw [←map_pow,he,map_div₀]

theorem rough_log_full (hg : Global Shape.Local) (h : Frame23 x y z)
    {B : ℕ} {δ : ℝ} (hδ : PaysDeficit z.natAbs B δ)
    (hz : 16384*z.natAbs ≤ y.natAbs^3) :
    log ((y.natAbs:ℝ)^3) ≤ 497 * log 2 + 60*(δ*log B) := by
  by_cases big : 110 ≤ log ((y.natAbs:ℝ)^3)
  · obtain ⟨r⟩ := cover_exists23 h
    obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
    obtain ⟨R,card,stable,avoid,inside⟩ := in_envelope h r w
    have cap : 9 + primeSum fee ≤ cost (log ((y.natAbs:ℝ)^3)) := by
      rw [sum_fee.eq, cost]
      linarith only [big]
    have hi := hg Shape.hex w R r.aa r.bb 4 (cost (log ((y.natAbs:ℝ)^3)))
      (reducedGain y B δ) fee hw stable avoid inside (by norm_num) (sum_reduced y B δ).fin sum_fee.fin
      (map_arch23 h hz r) (r.atCheap23 h hδ) cap
    rw [(sum_reduced y B δ).eq] at hi
    apply rough_close card
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi]
  · have hc : 0 ≤ log (B:ℝ) := by
      rcases Nat.eq_zero_or_pos B with hB|hB
      · simp [hB]
      exact log_nonneg (by exact_mod_cast hB)
    linarith only [big, log_two_gt_d9, mul_nonneg hδ.1 hc]

theorem rough_log23 (hg : Global Shape.Local) (h : Frame23 x y z)
    (hf : Full 18 z.natAbs) (hz : 16384*z.natAbs ≤ y.natAbs^3) :
    log ((y.natAbs:ℝ)^3) ≤ 497 * log 2 := by
  simpa using rough_log_full hg h
    (pays_deficit hf (by norm_num : (0:ℝ) ≤ 0) (by norm_num)) hz

theorem tight_band (band : Band e K) (hg : Global Shape.Local) (h : Frame23 x y z)
    {B : ℕ} {δ : ℝ} (hδ : PaysDeficit z.natAbs B δ)
    (hz : 2^e*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^57*z.natAbs) :
    log ((y.natAbs:ℝ)^3) ≤ 471.2 * log 2 + 5/2*(log K - log 3) + 60*(δ*log B) := by
  by_cases big : 150 ≤ log ((y.natAbs:ℝ)^3)
  · obtain ⟨r⟩ := cover_exists23 h
    obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
    obtain ⟨R,card,stable,avoid,inside⟩ := in_envelope h r w
    choose u he using (fun i => IsAlgClosed.exists_pow_nat_eq (r.bb i / r.aa i)
      (by decide : 0 < 24))
    have member (i : Fin 4 × Bool) : (u i * r.aa i) / (u i * r.bb i) ∈ R := by
      have hne := scale_ne r i (avoid _ (inside i)).1 _ (he i)
      rw [mul_div_mul_left _ _ hne]
      exact inside i
    have cap : 9 + primeSum (tightFee z) ≤ balanceCost K (log ((y.natAbs:ℝ)^3)) := by
      rw [(sum_tightFee z).eq]
      exact tight_cap band h hz big
    have hi := hg Shape.hex w R (fun i => u i * r.aa i) (fun i => u i * r.bb i)
      4 (balanceCost K (log ((y.natAbs:ℝ)^3))) (bandGain y B δ) (tightFee z) hw stable avoid member
      (by norm_num) (sum_band y B δ).fin (sum_tightFee z).fin
      (tight_arch band h hz hu r u he) (r.atTight23 h hδ u he) cap
    rw [(sum_band y B δ).eq] at hi
    apply tight_close card
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi]
  · have hc : 0 ≤ log (B:ℝ) := by
      rcases Nat.eq_zero_or_pos B with hB|hB
      · simp [hB]
      exact log_nonneg (by exact_mod_cast hB)
    have hK : 3 ≤ K := by rcases band with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
    linarith only [big, log_two_gt_d9, log_le_log (by norm_num) hK, mul_nonneg hδ.1 hc]

theorem tight_log23 (hg : Global Shape.Local) (h : Frame23 x y z) (hf : Full 18 z.natAbs)
    (hz : 2^27*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^57*z.natAbs) :
    log ((y.natAbs:ℝ)^3) ≤ 471.2 * log 2 := by
  simpa using tight_band (K := 3) (e := 27) (.inl ⟨rfl,rfl⟩) hg h
    (pays_deficit hf le_rfl (by norm_num)) hz hu

theorem tight_log19 (hg : Global Shape.Local) (h : Frame23 x y z)
    {B : ℕ} {δ : ℝ} (hδ : PaysDeficit z.natAbs B δ)
    (hz : 2^24*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^57*z.natAbs) :
    log ((y.natAbs:ℝ)^3) ≤ 473.7 * log 2 + 60*(δ*log B) := by
  have ht := tight_band (K := 6) (e := 24) (.inr ⟨rfl,rfl⟩) hg h hδ hz hu
  rw [show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)] at ht
  linarith only [ht]

end CubeprimeHeight
end
end

/- Bounds23 -/
section
namespace CubeprimeHeight

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

private theorem cheap_log_upper {A J C B : ℕ} (h : PrimitiveSum A J C) (hb : 0 < B)
    (hc : 1000 * (A+C) ≤ 1001 * B) :
    logHt A J C ≤ log B + 1/1000 := by
  let M := max A (max J C)
  have hm : (0:ℝ) < M := by
    exact_mod_cast h.a_pos.trans_le (le_max_left A (max J C))
  have hM : 1000 * M ≤ 1001 * B := by
    have := h.b_le
    dsimp only [M]
    omega
  have hr : (M:ℝ) ≤ 1001/1000 * B := by
    have ht : 1000*(M:ℝ) ≤ 1001*(B:ℝ) := by exact_mod_cast hM
    linarith only [ht]
  have hh := log_le_log hm hr
  rw [log_mul (by norm_num) (by positivity)] at hh
  change log (M:ℝ) ≤ _
  linarith only [hh, log_le_sub_one_of_pos (show (0:ℝ) < 1001/1000 by norm_num)]

private theorem cheap_of_log {B n : ℕ} (hb : 0 < B)
    (h : log B ≤ n * log 2) : B ≤ 2^n := by
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hv : (B:ℝ) ≤ 2^n := by
    apply (log_le_log_iff hB (by positivity)).mp
    rwa [log_pow]
  exact_mod_cast hv

theorem cheap_bound23 {x y A : ℕ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 23 A) :
    y ≤ 2^166 ∧ A ≤ 2^444 := by
  have hx : 0 < x := Nat.pos_of_ne_zero (fun e => by
    have := h.b_pos
    simp [e] at this)
  have hy : 0 < y := Nat.pos_of_ne_zero (fun e => by
    have := h.c_pos
    simp [e] at this)
  have hs := degree_logarithmic23 hg h fa (Full.pow hx 2) (Full.pow hy 3)
  have finish {e k : ℕ} (he : e ≤ k*3) (hu : y^3 ≤ 2^e) : y ≤ 2^k := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul]
    exact hu.trans (Nat.pow_le_pow_right (by decide) he)
  rcases le_total (y^3) (2^27*A) with hsmall | hlarge
  · have ht := cheap_log_upper (B := 2^27*A) h (Nat.mul_pos (by decide) h.a_pos) (by
      rw [show (2:ℕ)^27 = 134217728 by decide] at hsmall ⊢
      omega)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity)
      (by exact_mod_cast h.a_pos.ne'), log_pow, Nat.cast_ofNat] at ht
    have ha : A ≤ 2^444 := by
      apply cheap_of_log h.a_pos
      rw [Nat.cast_ofNat]
      rcases le_total 10 (logHt A (x^2) (y^3) / 3) with he | he
      · rw [max_eq_left he] at hs
        linarith only [hs, ht, log_two_gt_d9]
      · rw [max_eq_right he] at hs
        linarith only [hs, log_two_gt_d9]
    have hu := hsmall.trans (Nat.mul_le_mul_left _ ha)
    rw [← pow_add] at hu
    exact ⟨finish (by decide) hu, ha⟩
  · obtain ⟨b, c, hb, hc, hf⟩ := normalize23 h (fa.mono (by decide))
    have hlo : 2^27*c.natAbs ≤ b.natAbs^3 := by rwa [hc, hb]
    have full : Full 18 c.natAbs := by rw [hc]; exact fa.mono (by decide)
    have hr := rough_log23 hg hf full ((Nat.mul_le_mul_right _ (by decide : 16384 ≤ 2^27)).trans hlo)
    rw [hb, ← Nat.cast_pow] at hr
    have hu : y^3 ≤ 2^497 := cheap_of_log h.c_pos (by rwa [Nat.cast_ofNat])
    refine ⟨finish (by decide) hu, ?_⟩
    by_contra! ha
    have hup : b.natAbs^3 ≤ 2^57*c.natAbs := by
      rw [hb,hc]
      refine hu.trans (le_trans ?_ (Nat.mul_le_mul_left _ ha.le))
      decide +kernel
    have hl := tight_log23 hg hf full hlo hup
    rw [hb, ← Nat.cast_pow] at hl
    have ht := cheap_log_upper (B := y^3) h h.c_pos (by
      rw [show (2:ℕ)^27 = 134217728 by decide] at hlarge
      omega)
    apply ha.not_ge
    apply cheap_of_log h.a_pos
    rw [Nat.cast_ofNat]
    rcases le_total 10 (logHt A (x^2) (y^3) / 3) with he | he
    · rw [max_eq_left he] at hs
      linarith only [hs, ht, hl, log_two_gt_d9]
    · rw [max_eq_right he] at hs
      linarith only [hs, log_two_gt_d9]

private theorem pair_bound {x y A u v : ℕ} {g δ : ℝ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 17 A)
    (hδ : PaysDeficit A A δ)
    (hs : g * log A ≤ max (logHt A (x^2) (y^3) / 3) 10 + 2.37)
    (spec : (g = 0.35874 ∧ δ = 0 ∧ u = 450 ∧ v = 166) ∨
            (g = 0.35638 ∧ δ = 1/408 ∧ u = 525 ∧ v = 192)) :
    y ≤ 2^v ∧ A ≤ 2^u := by
  have finish (ha : log A ≤ u * log 2) (hy : log (y^3:ℕ) ≤ (v*3:ℕ)*log 2) :
      y ≤ 2^v ∧ A ≤ 2^u := by
    refine ⟨?_,cheap_of_log h.a_pos ha⟩
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul]
    exact cheap_of_log h.c_pos hy
  have logA : (0:ℝ) < A := Nat.cast_pos.mpr h.a_pos
  rcases le_total (y^3) (2^24*A) with hsmall | hlarge
  · have hp : 0 < 2^24*A := Nat.mul_pos (by decide) h.a_pos
    have ht := cheap_log_upper h hp (by
      rw [show (2:ℕ)^24 = 16777216 by decide] at hsmall ⊢
      omega)
    have hy := log_le_log (Nat.cast_pos.mpr h.c_pos)
      (show ((y^3:ℕ):ℝ) ≤ ((2^24*A:ℕ):ℝ) by exact_mod_cast hsmall)
    rw [Nat.cast_mul, Nat.cast_pow (2:ℕ), Nat.cast_ofNat, log_mul (by positivity) logA.ne',
      log_pow, Nat.cast_ofNat] at ht hy
    have ha : log A ≤ u * log 2 := by
      rcases le_total 10 (logHt A (x^2) (y^3) / 3) with he | he
      · rw [max_eq_left he] at hs
        rcases spec with ⟨rfl,_,rfl,_⟩|⟨rfl,_,rfl,_⟩ <;>
          norm_num only [Nat.cast_ofNat] <;> linarith only [hs,ht,log_two_gt_d9]
      · rw [max_eq_right he] at hs
        rcases spec with ⟨rfl,_,rfl,_⟩|⟨rfl,_,rfl,_⟩ <;>
          norm_num only [Nat.cast_ofNat] <;> linarith only [hs,log_two_gt_d9]
    apply finish ha
    rcases spec with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;>
      norm_num only [Nat.cast_ofNat,Nat.cast_mul] at ha ⊢ <;>
      linarith only [ha,hy,log_two_gt_d9]
  · obtain ⟨b,c,hb,hc,hf⟩ := normalize23 h (fa.mono (by decide))
    have hlo : 2^24*c.natAbs ≤ b.natAbs^3 := by rwa [hc,hb]
    have pays : PaysDeficit c.natAbs A δ := by rwa [hc]
    have hr := rough_log_full hg hf pays
      ((Nat.mul_le_mul_right _ (by decide : 16384 ≤ 2^24)).trans hlo)
    rw [hb, ← Nat.cast_pow] at hr
    have ha : log A ≤ u * log 2 := by
      by_contra! hl
      have hup : b.natAbs^3 ≤ 2^57*c.natAbs := by
        rw [hb,hc]
        have hp : 0 < 2^57*A := Nat.mul_pos (by decide) h.a_pos
        have hy : ((y^3:ℕ):ℝ) ≤ ((2^57*A:ℕ):ℝ) := by
          apply (log_le_log_iff (Nat.cast_pos.mpr h.c_pos) (Nat.cast_pos.mpr hp)).mp
          rw [Nat.cast_mul, Nat.cast_pow (2:ℕ), Nat.cast_ofNat,
            log_mul (by positivity) logA.ne',log_pow,Nat.cast_ofNat]
          rcases spec with ⟨_,rfl,rfl,_⟩|⟨_,rfl,rfl,_⟩ <;>
            norm_num only [Nat.cast_ofNat] at hl <;> linarith only [hr,hl,log_two_gt_d9]
        exact_mod_cast hy
      have hl' := tight_log19 hg hf pays hlo hup
      rw [hb, ← Nat.cast_pow] at hl'
      have ht := cheap_log_upper h h.c_pos (by
        rw [show (2:ℕ)^24 = 16777216 by decide] at hlarge
        omega)
      rcases le_total 10 (logHt A (x^2) (y^3) / 3) with he | he
      · rw [max_eq_left he] at hs
        rcases spec with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩ <;>
          norm_num only [Nat.cast_ofNat] at hl <;> linarith only [hs,hl',hl,ht,log_two_gt_d9]
      · rw [max_eq_right he] at hs
        rcases spec with ⟨rfl,_,rfl,_⟩|⟨rfl,_,rfl,_⟩ <;>
          norm_num only [Nat.cast_ofNat] at hl <;> linarith only [hs,hl,log_two_gt_d9]
    apply finish ha
    rcases spec with ⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩ <;>
      norm_num only [Nat.cast_ofNat,Nat.cast_mul] at ha ⊢ <;>
      linarith only [ha,hr,log_two_gt_d9]

theorem bound19 {x y A : ℕ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 19 A)
    (hx : 0 < x) (hy : 0 < y) : y ≤ 2^166 ∧ A ≤ 2^450 :=
  pair_bound hg h (fa.mono (by decide)) (pays_deficit fa le_rfl (by norm_num))
    (degree_logarithmic19 hg h fa (Full.pow hx 2) (Full.pow hy 3)) (.inl ⟨rfl,rfl,rfl,rfl⟩)

theorem bound17 {x y A : ℕ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 17 A)
    (hx : 0 < x) (hy : 0 < y) : y ≤ 2^192 ∧ A ≤ 2^525 :=
  pair_bound hg h fa (pays_deficit fa (by norm_num : (0:ℝ) ≤ 1/408) (by norm_num))
    (degree_logarithmic17 hg h fa (Full.pow hx 2) (Full.pow hy 3)) (.inr ⟨rfl,rfl,rfl,rfl⟩)

end CubeprimeHeight
end
