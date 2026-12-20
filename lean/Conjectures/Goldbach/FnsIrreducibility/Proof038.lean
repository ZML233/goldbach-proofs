import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Goldbach.FnsIrreducibility.Proof019
import Conjectures.Goldbach.FnsIrreducibility.Proof025
import Conjectures.Goldbach.FnsIrreducibility.Proof037

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Global17 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary17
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

theorem rough (hg : Global Shape.Local) (h : Frame23 x y z)
    (full : Full 17 z.natAbs) {U : ℝ} (s : TwoCredit z.natAbs U)
    (hz : 16384*z.natAbs ≤ y.natAbs^3) :
    log ((y.natAbs:ℝ)^3) ≤ 497 * log 2 + 60*((1/408)*log z.natAbs - U*log 2) := by
  by_cases big : 110 ≤ log ((y.natAbs:ℝ)^3)
  · obtain ⟨r⟩ := cover_exists23 h
    obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
    obtain ⟨R,card,stable,avoid,inside⟩ := in_envelope h r w
    have cap : 9 + primeSum fee ≤ cost (log ((y.natAbs:ℝ)^3)) := by
      rw [sum_fee.eq, cost]
      linarith only [big]
    have hi := hg Shape.hex w R r.aa r.bb 4 (cost (log ((y.natAbs:ℝ)^3)))
      (fun p => reducedGain y z.natAbs (1/408) p + twoCredit U p) fee hw stable avoid inside (by norm_num) ((sum_reduced y z.natAbs (1/408)).add (sum_twoCredit U)).fin sum_fee.fin
      (map_arch23 h hz r) (r.atRough17 h full s) cap
    rw [((sum_reduced y z.natAbs (1/408)).add (sum_twoCredit U)).eq] at hi
    apply rough_close (E := (1/408)*log z.natAbs - U*log 2) card
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi]
  · have hc : 0 ≤ log (z.natAbs:ℝ) := by
      exact log_nonneg (by exact_mod_cast h.hz)
    linarith only [big, log_two_gt_d9, hc, mul_le_mul_of_nonneg_right s.cap (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem tight_band (band : Band e K) (hg : Global Shape.Local) (h : Frame23 x y z)
    (full : Full 17 z.natAbs) {U : ℝ} (s : TwoCredit z.natAbs U)
    (hz : 2^e*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^57*z.natAbs) :
    log ((y.natAbs:ℝ)^3) ≤ 471.2 * log 2 + 5/2*(log K - log 3) + 60*((1/408)*log z.natAbs - U*log 2) := by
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
      4 (balanceCost K (log ((y.natAbs:ℝ)^3))) (fun p => bandGain y z.natAbs (1/408) p + twoCredit U p) (tightFee z) hw stable avoid member
      (by norm_num) ((sum_band y z.natAbs (1/408)).add (sum_twoCredit U)).fin (sum_tightFee z).fin
      (tight_arch band h hz hu r u he) (r.atTight17 h full s u he) cap
    rw [((sum_band y z.natAbs (1/408)).add (sum_twoCredit U)).eq] at hi
    apply tight_close (E := (1/408)*log z.natAbs - U*log 2) card
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi]
  · have hc : 0 ≤ log (z.natAbs:ℝ) := by
      exact log_nonneg (by exact_mod_cast h.hz)
    have hK : 3 ≤ K := by rcases band with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
    linarith only [big, log_two_gt_d9, log_le_log (by norm_num) hK, hc, mul_le_mul_of_nonneg_right s.cap (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem tight (hg : Global Shape.Local) (h : Frame23 x y z)
    (full : Full 17 z.natAbs) {U : ℝ} (s : TwoCredit z.natAbs U)
    (hz : 2^24*z.natAbs ≤ y.natAbs^3) (hu : y.natAbs^3 ≤ 2^57*z.natAbs) :
    log ((y.natAbs:ℝ)^3) ≤ 473.7 * log 2 + 60*((1/408)*log z.natAbs - U*log 2) := by
  have ht := tight_band (K := 6) (e := 24) (.inr ⟨rfl,rfl⟩) hg h full s hz hu
  rw [show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)] at ht
  linarith only [ht]

end CubeprimeHeight.Binary17
end
end

/- Bounds17 -/
section
namespace CubeprimeHeight.Binary17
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

private theorem orient {x y z : ℤ} {n : ℕ} (he : x ^ 2 = y ^ 3 + z ^ n) :
    x.natAbs^2 + y.natAbs^3 = z.natAbs^n ∨ x.natAbs^2 + z.natAbs^n = y.natAbs^3 ∨
    y.natAbs^3 + z.natAbs^n = x.natAbs^2 := by
  have h {a b c : ℤ} (e : a = b + c) :
      a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs := by omega
  simpa only [Int.natAbs_pow] using h he

private theorem nonzero {x z : ℤ} (hxz : IsCoprime x z) (hz : 2 ≤ |z|) :
    0 < x.natAbs := by
  by_contra! hx
  have h : x = 0 := by omega
  rw [h, isCoprime_zero_left, Int.isUnit_iff] at hxz
  rcases hxz with rfl | rfl <;> norm_num at hz

private theorem data_of_eq {x y z : ℤ} {n : ℕ}
    (hn : 0 < n) (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^n) :
    0 < x.natAbs ∧ 0 < y.natAbs ∧ PrimitiveSum (z.natAbs^n) (x.natAbs^2) (y.natAbs^3) := by
  have hxz : IsCoprime x z := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self x (by decide : 2 ≠ 0))
    obtain ⟨w,hw⟩ := dvd_pow_self z (by omega : n ≠ 0)
    rw [he,hw,mul_comm z w]
    exact hyz.pow_left.add_mul_right_left _
  have hxy : IsCoprime x y := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self x (by decide : 2 ≠ 0))
    rw [he, add_comm, pow_succ y 2]
    exact hyz.symm.pow_left.add_mul_right_left _
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hs := CubeprimeHeight.primitive (nonzero hxz hz) (nonzero hyz hz) hz'
    (Int.isCoprime_iff_nat_coprime.mp hxy)
    (Int.isCoprime_iff_nat_coprime.mp hxz)
    (Int.isCoprime_iff_nat_coprime.mp hyz) (orient he)
  exact ⟨nonzero hxz hz, nonzero hyz hz, hs⟩

private theorem combine {x y A n m : ℕ} {U : ℝ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 17 A)
    (hx : 0 < x) (hy : 0 < y) (save : TwoCredit A U)
    (spec : (U = 5/12 ∧ n = 24 ∧ m = 500) ∨ (U = 9/8 ∧ n = 14 ∧ m = 480)) :
    A ≤ 2^m := by
  have hs := degree_logarithmic17 hg h fa (Full.pow hx 2) (Full.pow hy 3)
  have a0 : (0:ℝ) < A := Nat.cast_pos.mpr h.a_pos
  apply cheap_of_log h.a_pos
  by_contra! hl
  rcases le_total 10 (logHt A (x^2) (y^3) / 3) with he | he
  case inr =>
    rw [max_eq_right he] at hs
    rcases spec with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num only [Nat.cast_ofNat] at hl <;>
      linarith only [hs,hl,log_two_gt_d9]
  rw [max_eq_left he] at hs
  have hn : 16384 ≤ 2^n := by
    rcases spec with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> decide
  have hbig := Nat.mul_le_mul_right A hn
  rcases le_total (y^3) (2^n*A) with hsmall | hlarge
  · have hp : 0 < 2^n*A := Nat.mul_pos (by positivity) h.a_pos
    have ht := cheap_log_upper h hp (by omega)
    rw [Nat.cast_mul, Nat.cast_pow (2:ℕ), Nat.cast_ofNat, log_mul (by positivity) a0.ne',
      log_pow] at ht
    rcases spec with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
      norm_num only [Nat.cast_ofNat] at ht hl <;> linarith only [hs,hl,ht,log_two_gt_d9]
  have ht := cheap_log_upper h h.c_pos (by omega)
  obtain ⟨b,c,hb,hc,hf⟩ := normalize23 h (fa.mono (by decide))
  have f : Full 17 c.natAbs := by rwa [hc]
  have sav : TwoCredit c.natAbs U := by rwa [hc]
  have lo : 2^n*c.natAbs ≤ b.natAbs^3 := by rwa [hc,hb]
  have hr := rough hg hf f sav ((Nat.mul_le_mul_right _ hn).trans lo)
  rw [hb,hc,← Nat.cast_pow] at hr
  rcases spec with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · norm_num only [Nat.cast_ofNat] at hl
    have hup : b.natAbs^3 ≤ 2^57*c.natAbs := by
      rw [hb,hc]
      have hp : 0 < 2^57*A := Nat.mul_pos (by decide) h.a_pos
      have hy' : ((y^3:ℕ):ℝ) ≤ ((2^57*A:ℕ):ℝ) := by
        apply (log_le_log_iff (Nat.cast_pos.mpr h.c_pos) (Nat.cast_pos.mpr hp)).mp
        rw [Nat.cast_mul, Nat.cast_pow (2:ℕ), Nat.cast_ofNat,
          log_mul (by positivity) a0.ne',log_pow,Nat.cast_ofNat]
        linarith only [hr,hl,log_two_gt_d9]
      exact_mod_cast hy'
    have hfine := tight hg hf f sav lo hup
    rw [hb,hc,← Nat.cast_pow] at hfine
    linarith only [hs,ht,hl,hfine,log_two_gt_d9]
  · norm_num only [Nat.cast_ofNat] at hl
    linarith only [hs,ht,hl,hr,log_two_gt_d9]

variable {x y z : ℤ} (hz : 2 ≤ |z|) (cop : IsCoprime y z) (he : x^2 = y^3 + z^17)
include hz cop he

theorem even_bound (h2 : 2 ∣ z.natAbs) : z.natAbs^17 ≤ 2^500 := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hv : 17 ≤ ((z.natAbs^17).factorization 2 : ℝ) := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hz'.ne').mp
      (show 2^1 ∣ z.natAbs by simpa using h2)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left 17 h
  obtain ⟨hx,hy,hs⟩ := data_of_eq (by decide : 0 < 17) hz cop he
  exact combine (global_of_spectral @Spectral.inequality localBridge) hs (Full.pow hz' _)
    hx hy (U := 5/12) (n := 24) ⟨hv,by norm_num,by linarith only [hv]⟩ (.inl ⟨rfl,rfl,rfl⟩)

theorem four_bound (h4 : 4 ∣ z.natAbs) : z.natAbs^17 ≤ 2^480 := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hv : 34 ≤ ((z.natAbs^17).factorization 2 : ℝ) := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hz'.ne').mp
      (show 2^2 ∣ z.natAbs from h4)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left 17 h
  obtain ⟨hx,hy,hs⟩ := data_of_eq (by decide : 0 < 17) hz cop he
  exact combine (global_of_spectral @Spectral.inequality localBridge) hs (Full.pow hz' _)
    hx hy (U := 9/8) (n := 14) ⟨by linarith only [hv],by norm_num,by linarith only [hv]⟩
      (.inr ⟨rfl,rfl,rfl⟩)

end CubeprimeHeight.Binary17
end
