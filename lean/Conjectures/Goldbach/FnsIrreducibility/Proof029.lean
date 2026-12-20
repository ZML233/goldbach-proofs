import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Goldbach.FnsIrreducibility.Proof025
import Conjectures.Goldbach.FnsIrreducibility.Proof027
import Conjectures.Goldbach.FnsIrreducibility.Proof028

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Global13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary13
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

variable {x y z : ℤ}

private lemma in_envelope (h : Frame23 x y z) (r : Cover y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i, r.aa i / r.bb i ∈ R := by
  obtain ⟨R,card,stable,avoid,mem⟩ := r.envelope23 h w
  refine ⟨R,card,stable,avoid,fun i => ?_⟩
  apply mem i.1
  unfold Cover.aa Cover.bb
  split <;> simp [neg_div]

theorem rough (hg : Global Shape.Local) (h : Frame23 x y z)
    {B : ℕ} (hb : 0 < B) {U : ℝ} (s : Credit13 z.natAbs B U)
    (hz : 16384*z.natAbs ≤ y.natAbs^3) :
    log ((y.natAbs:ℝ)^3) ≤ 497 * log 2 + 60*((5/24)*log B - (U+5/24)*log 2) := by
  by_cases big : 110 ≤ log ((y.natAbs:ℝ)^3)
  · obtain ⟨r⟩ := cover_exists23 h
    obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
    obtain ⟨R,card,stable,avoid,inside⟩ := in_envelope h r w
    have cap : 9 + primeSum fee ≤ cost (log ((y.natAbs:ℝ)^3)) := by
      rw [sum_fee.eq, cost]
      linarith only [big]
    have hi := hg Shape.hex w R r.aa r.bb 4 (cost (log ((y.natAbs:ℝ)^3)))
      (fun p => reducedGain y B (5/24) p + bonus13 (U+5/24) p) fee hw stable avoid inside (by norm_num) ((sum_reduced y B (5/24)).add (sum_bonus13 (U+5/24))).fin sum_fee.fin
      (map_arch23 h hz r) (r.atRough13 h s) cap
    rw [((sum_reduced y B (5/24)).add (sum_bonus13 (U+5/24))).eq] at hi
    apply rough_close (E := (5/24)*log B - (U+5/24)*log 2) card
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi]
  · have hc : 0 ≤ log (B:ℝ) := by
      exact log_nonneg (by exact_mod_cast hb)
    linarith only [big, log_two_gt_d9, hc, mul_le_mul_of_nonneg_right s.cap (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end CubeprimeHeight.Binary13
end
end

/- Bounds13 -/
section
namespace CubeprimeHeight.Binary13
open CubeprimeHeight.Thirteen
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

theorem input13 {x y z : ℤ} {n : ℕ}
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

theorem combine {x y A B : ℕ} {U g : ℝ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 13 A)
    (hs : g * log A ≤ max (logHt A (x^2) (y^3) / 3) 10 + 2.37)
    (hb : 0 < B) (save : Credit13 A B U) :
    (3*g-1)*log A ≤ 24.27*log 2 ∨
    3*g*log A ≤ (507.27-60*(U+5/24))*log 2 + 12.5*log B := by
  have a0 : (0:ℝ) < A := Nat.cast_pos.mpr h.a_pos
  rcases le_total 10 (logHt A (x^2) (y^3) / 3) with he | he
  case inr =>
    rw [max_eq_right he] at hs
    have h1 : 0 ≤ log B := log_nonneg (by exact_mod_cast hb)
    have h2 := mul_le_mul_of_nonneg_right save.cap (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact Or.inr (by linarith only [hs,log_two_gt_d9,h1,h2])
  rw [max_eq_left he] at hs
  rcases le_total (y^3) (2^14*A) with hsmall | hlarge
  · have hp : 0 < 2^14*A := Nat.mul_pos (by positivity) h.a_pos
    have ht := cheap_log_upper h hp (by omega)
    rw [Nat.cast_mul, Nat.cast_pow (2:ℕ), Nat.cast_ofNat, log_mul (by positivity) a0.ne',
      log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact Or.inl (by linarith only [hs,ht,log_two_gt_d9])
  have ht := cheap_log_upper h h.c_pos (by omega)
  obtain ⟨b,c,hy',hc,hf⟩ := normalize23 h (fa.mono (by decide))
  have sav : Credit13 c.natAbs B U := by rwa [hc]
  have lo : 16384*c.natAbs ≤ b.natAbs^3 := by rw [hc,hy']; exact hlarge
  have hr := rough hg hf hb sav lo
  rw [hy',← Nat.cast_pow] at hr
  exact Or.inr (by linarith only [hs,ht,hr,log_two_gt_d9])

variable {x y z : ℤ} (hz : 2 ≤ |z|) (cop : IsCoprime y z) (he : x^2 = y^3 + z^13)
include hz cop he

theorem height_aux {B v : ℕ} {U : ℝ}
    (hv : 1 ≤ v) (hd : 2^v ∣ z.natAbs) (hb : 0 < B) (h2 : 2 ∣ B)
    (supp : ∀ q : ℕ, q.Prime → z.natAbs.factorization q = 1 → q ∣ B)
    (cap : U + 5/24 ≤ 3/2) (slope : 24*U + 5 ≤ 13*(v:ℝ)-6) :
    z.natAbs ≤ 2^43 ∨
    13.56966*log z.natAbs ≤ (507.27-60*(U+5/24))*log 2 + 12.5*log B := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hval : 13*(v:ℝ) ≤ ((z.natAbs^13).factorization 2 : ℝ) := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hz'.ne').mp hd
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left 13 h
  have cred : Credit13 (z.natAbs^13) B U := by
    refine ⟨by linarith [show (1:ℝ) ≤ v by exact_mod_cast hv],cap,by linarith,?_,by norm_num,?_⟩
    · exact_mod_cast Nat.Prime.factorization_pos_of_dvd Nat.prime_two hb.ne' h2
    intro p C hn
    have hc : C = 13 * (z.natAbs.factorization p.val:ℝ) := by
      dsimp [C]
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      push_cast
      rfl
    unfold deficit
    refine max_le ?_ (by positivity)
    rcases lt_trichotomy (z.natAbs.factorization p.val) 1 with h|h|h
    · have ho : z.natAbs.factorization p.val = 0 := by omega
      exact (hn (by rw [hc,ho]; norm_num)).elim
    · have hB : (1:ℝ) ≤ B.factorization p.val := by
        exact_mod_cast p.property.factorization_pos_of_dvd hb.ne' (supp p.val p.property h)
      rw [hc,h]
      push_cast
      linarith
    · have hlo : (2:ℝ) ≤ z.natAbs.factorization p.val := by
        exact_mod_cast (by omega : 2 ≤ z.natAbs.factorization p.val)
      have hB : (0:ℝ) ≤ B.factorization p.val := by positivity
      linarith
  obtain ⟨hx,hy,hs⟩ := input13 (by decide : 0 < 13) hz cop he
  have ht := combine (global_of_spectral @Spectral.inequality localBridge) hs (Full.pow hz' _)
    (degree13 (global_of_spectral @Spectral.inequality localBridge) hs (Full.pow hz' _)
      (Full.pow hx 2) (Full.pow hy 3)) hb cred
  rw [Nat.cast_pow, log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  rcases ht with h|h
  · exact Or.inl (cheap_of_log hz' (by norm_num only [Nat.cast_ofNat]; linarith [log_two_gt_d9]))
  exact Or.inr (by linarith only [h])

end CubeprimeHeight.Binary13
end
