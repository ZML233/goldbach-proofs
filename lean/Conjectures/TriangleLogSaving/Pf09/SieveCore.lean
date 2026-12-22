import Mathlib

/-!
Self-contained pure-Mathlib Selberg upper-bound sieve (up to dimension 5),
Euler-product moment bounds (`W`, `W50`), and prime-gap population estimates
for `Conjectures.TriangleLogSaving.Pf09`.
-/

namespace Pf09
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius Classical Topology
open Finset Filter ArithmeticFunction

/-! ### Part 1: Finite Selberg Upper-Bound Sieve Core -/

theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)

def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

theorem abs_upperInverse_le (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    |upperInverse P y d| ≤ ∑ e ∈ P.divisors, |y e| := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b))]
  calc
    _ ≤ ∑ e ∈ (P / d).divisors, |(μ ((P / d) / e) : ℝ) * y (P / e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (P / d).divisors, |y (P / e)| := by
      apply Finset.sum_le_sum
      intro e he
      have hmu : |(μ ((P / d) / e) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (P / d) / e)
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hmu (abs_nonneg (y (P / e)))
    _ ≤ ∑ e ∈ P.divisors, |y (P / e)| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd hd), hP⟩
      · intro e he hnot
        exact abs_nonneg _
    _ = _ := Nat.sum_div_divisors P (fun e => |y e|)

theorem sum_abs_optimalDiagonal (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalDiagonal s z d|) = 1 := by
  have hG := normalizer_pos s hz
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hg := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
      have hmu : |(μ d : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs
      · rw [abs_div, abs_mul, hmu, abs_of_pos hg, abs_of_pos hG, one_mul]
      · simp
    _ = 1 := div_self hG.ne'

theorem abs_optimalWeight_le (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) :
    |optimalWeight s z d| ≤ (s.nu d)⁻¹ := by
  rw [optimalWeight, ite_eq_left hd, abs_div, abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := abs_upperInverse_le s.prodPrimes d s.prodPrimes_ne_zero hd
    (optimalDiagonal s z)
  rw [sum_abs_optimalDiagonal s hz] at h
  simpa only [one_div] using div_le_div_of_nonneg_right h
    (s.nu_pos_of_dvd_prodPrimes hd).le

theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| :=
      sum_lambdaSquared_mul s.prodPrimes BoundingSieve.prodPrimes_ne_zero _ _
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

theorem abs_card_range_zmod_mem_sub {d : ℕ} [NeZero d]
    (N : ℕ) (S : Finset (ZMod d)) :
    |(((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
      (N : ℝ) * S.card / d| ≤ (S.card : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N (NeZero.pos d)
  have hq : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
    exact_mod_cast (show N = (N / d) * d + N % d by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod N d).symm)
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (S.filter (fun r => r.val < N % d)).card := Nat.cast_nonneg _
  have hts : ((S.filter (fun r => r.val < N % d)).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le S (fun r => r.val < N % d)
  have hfrac0 : (0 : ℝ) ≤ (N % d : ℕ) / d := by positivity
  have hfrac1 : ((N % d : ℕ) : ℝ) / d ≤ 1 := (div_le_one hd).2 hr.le
  have hmain : (N : ℝ) * S.card / d =
      (N / d : ℕ) * (S.card : ℝ) + ((N % d : ℕ) : ℝ) / d * S.card := by
    rw [hq]
    field_simp
  rw [card_range_zmod_mem, Nat.cast_add, Nat.cast_mul, hmain]
  rw [abs_le]
  constructor <;> nlinarith

def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)

lemma sum_fiberWeight_indicator (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩; exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩; exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩

def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt

lemma imageSieve_multSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) :=
  sum_fiberWeight_indicator A f (fun y => d ∣ y)

lemma imageSieve_siftedSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) :=
  sum_fiberWeight_indicator A f (fun y => P.Coprime y)

/-! ### Part 2: Elementary Harmonic & Euler-Product Lemmas -/

theorem prime_log_mass (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ Real.log m := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem weighted_harmonic (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log y := by
  let T := Finset.Ioc 0 y
  have hcnt (p : ℕ) : ((T.filter (p ∣ ·)).card : ℝ) = (y / p : ℕ) := by
    exact_mod_cast Nat.Ioc_filter_dvd_card_eq_div y p
  have hsum : (∑ p ∈ y.primesLE, ((y / p : ℕ) : ℝ) * Real.log p) ≤ (y : ℝ) * Real.log y := by
    calc
      _ = ∑ p ∈ y.primesLE, ∑ k ∈ T, if p ∣ k then Real.log p else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
      _ = ∑ k ∈ T, ∑ p ∈ y.primesLE, if p ∣ k then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ _k ∈ T, Real.log y := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hkpos, hky⟩ := Finset.mem_Ioc.mp hk
        rw [← Finset.sum_filter]
        have heq : (y.primesLE.filter (· ∣ k)) = k.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hkpos.ne'⟩,
            fun h => ⟨⟨(Nat.le_of_dvd hkpos h.2.1).trans hky, h.1⟩, h.2.1⟩⟩
        rw [heq]
        exact (prime_log_mass _ hkpos).trans
          (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hky))
      _ = _ := by simp [T]
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  apply le_of_mul_le_mul_left (a := (y : ℝ)) _ hyR
  calc
    _ = ∑ p ∈ y.primesLE, (y : ℝ) * (Real.log p / p) := Finset.mul_sum ..
    _ ≤ ∑ p ∈ y.primesLE, 2 * (((y / p : ℕ) : ℝ) * Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpy, hprime⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hd : 1 ≤ y / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hdiv : y ≤ 2 * ((y / p) * p) := by
        have he := Nat.div_add_mod y p
        have hr := Nat.mod_lt y hprime.pos
        have hpq := Nat.mul_le_mul_right p hd
        rw [Nat.mul_comm p] at he
        omega
      have hr : (y : ℝ) ≤ 2 * (((y / p : ℕ) : ℝ) * p) := by exact_mod_cast hdiv
      rw [← mul_div_assoc, div_le_iff₀ hp0]
      calc
        _ ≤ (2 * (((y / p : ℕ) : ℝ) * p)) * Real.log p :=
          mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

theorem powerset_moment (s : Finset ℕ) (g l : ℕ → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ t ∈ s.powerset, (∏ i ∈ t, g i) * (∑ i ∈ t, l i)) =
      (∏ i ∈ s, (1 + g i)) * (∑ i ∈ s, g i / (1 + g i) * l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : 1 + g a ≠ 0 := by have := hg a (Finset.mem_insert_self ..); linarith
    have hi := ih (fun p hp => hg p (mem_insert_of_mem hp))
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hexp : (∑ t ∈ s.powerset, (∏ i ∈ insert a t, g i) * (∑ i ∈ insert a t, l i)) =
        g a * l a * (∏ i ∈ s, (1 + g i)) +
        g a * (∑ t ∈ s.powerset, (∏ i ∈ t, g i) * (∑ i ∈ t, l i)) := by
      rw [Finset.prod_one_add s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      ring
    rw [hexp, hi]
    field_simp
    ring

theorem harmonic_product (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h1 : ∀ p : ℕ, p.Prime →
      ∑ j ∈ Finset.range (y + 1), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hlt
    rw [geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div (1 - (p : ℝ)⁻¹)]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _)) hpos.le
  have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ k ∈ (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ s), (k : ℝ)⁻¹) ≤
        ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.prod_empty]
      have hsub : (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ ∅) ⊆ {1} := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [Finset.mem_singleton]
        by_contra hk1
        obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
        have hmem := hk.2 (Nat.mem_primeFactors.mpr ⟨hq, hqk, by omega⟩)
        simp at hmem
      calc
        ∑ k ∈ (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ ∅), (k : ℝ)⁻¹
            ≤ ∑ k ∈ ({1} : Finset ℕ), (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 := by simp
    | @insert p s hps ih =>
      intro hpr
      have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps]
      let A := (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ s)
      let B := (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ insert p s)
      let f : ℕ × ℕ → ℕ := fun jm => p ^ jm.1 * jm.2
      have hcov : B ⊆ (Finset.range (y + 1) ×ˢ A).image f := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        set j := k.factorization p
        set m := k / p ^ j
        have hdvd : p ^ j ∣ k := Nat.ordProj_dvd k p
        have hkm : p ^ j * m = k := Nat.mul_div_cancel' hdvd
        have hpos_m : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · rw [hm0, mul_zero] at hkm; omega
          · exact hmpos
        have hmy : m ≤ y := (Nat.div_le_self k (p ^ j)).trans hk.1.2
        have hjy : j < y + 1 := by
          have hpow : p ^ j ≤ k := Nat.le_of_dvd (by omega) hdvd
          have hlt : j < p ^ j := Nat.lt_pow_self hp.one_lt
          omega
        have hm_sub : m.primeFactors ⊆ s := by
          intro q hq
          have hq_mem := Nat.mem_primeFactors.mp hq
          have hq_k : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hq_mem.1, hq_mem.2.1.trans (Nat.div_dvd_of_dvd hdvd), by omega⟩
          have hq_ins := hk.2 hq_k
          rcases Finset.mem_insert.mp hq_ins with hqp | hqs
          · exfalso
            rw [hqp] at hq_mem
            have hpdvd : p ^ (j + 1) ∣ k := by
              rw [pow_succ, ← hkm]
              exact Nat.mul_dvd_mul_left (p ^ j) hq_mem.2.1
            have hle := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mp hpdvd
            omega
          · exact hqs
        exact Finset.mem_image.mpr ⟨(j, m),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjy,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_m, hmy⟩, hm_sub⟩⟩, hkm⟩
      have hle1 : (∑ k ∈ B, (k : ℝ)⁻¹) ≤
          ∑ jm ∈ Finset.range (y + 1) ×ˢ A, ((f jm : ℕ) : ℝ)⁻¹ := by
        calc
          ∑ k ∈ B, (k : ℝ)⁻¹ ≤ ∑ k ∈ (Finset.range (y + 1) ×ˢ A).image f, (k : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
          _ ≤ ∑ jm ∈ Finset.range (y + 1) ×ˢ A, ((f jm : ℕ) : ℝ)⁻¹ :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      have hprod : (∑ jm ∈ Finset.range (y + 1) ×ˢ A, ((f jm : ℕ) : ℝ)⁻¹) =
          (∑ j ∈ Finset.range (y + 1), ((p : ℝ)⁻¹) ^ j) * (∑ m ∈ A, (m : ℝ)⁻¹) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [f, Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
      calc
        ∑ k ∈ B, (k : ℝ)⁻¹ ≤ (∑ j ∈ Finset.range (y + 1), ((p : ℝ)⁻¹) ^ j) *
            (∑ m ∈ A, (m : ℝ)⁻¹) := hle1.trans_eq hprod
        _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * ∏ q ∈ s, (1 - (q : ℝ)⁻¹)⁻¹ :=
          mul_le_mul (h1 p hp) (ih hs)
            (Finset.sum_nonneg (fun _ _ => by positivity))
            (inv_nonneg.mpr (sub_nonneg.mpr
              (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))))
  have heq : (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ y.primesLE) = Finset.Icc 1 y := by
    refine Finset.filter_true_of_mem fun k hk => fun p hp => ?_
    obtain ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hk1 (Nat.dvd_of_mem_primeFactors hp)).trans hky,
        Nat.prime_of_mem_primeFactors hp⟩
  calc
    Real.log ((y : ℝ) + 1) ≤ (harmonic y : ℝ) := by simpa using log_add_one_le_harmonic y
    _ = ∑ k ∈ Finset.Icc 1 y, (k : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ = ∑ k ∈ (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ y.primesLE), (k : ℝ)⁻¹ := by
      rw [heq]
    _ ≤ ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ :=
      hind y.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)

/-! ### Part 3: Polynomial Sieve up to Dimension 5 -/

def poly (A : Finset ℕ) (n : ℕ) := (∏ a ∈ A, ((n : ℤ) - a)).natAbs
def roots (A : Finset ℕ) (d : ℕ) := {x : ZMod d // ∏ a ∈ A, (x - a) = 0}
def dens (A : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (Nat.card (roots A d) : ℝ) / d, by simp⟩

lemma dens_val (A : Finset ℕ) (d : ℕ) : dens A d = (Nat.card (roots A d) : ℝ) / d := rfl

lemma dens_mul (A : Finset ℕ) : (dens A).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · have h : Nat.card (roots A 1) = 1 := by
      unfold roots
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [show ∀ x : ZMod 1, (∏ a ∈ A, (x - a)) = 0 from fun x => Subsingleton.elim _ _]
    simp [dens_val, h]
  intro m n h
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (m * n)) : (∏ a ∈ A, (x - a)) = 0 ↔
      (∏ a ∈ A, ((e x).1 - a)) = 0 ∧ (∏ a ∈ A, ((e x).2 - a)) = 0 := by
    rw [← e.injective.eq_iff, map_prod, e.map_zero, Prod.ext_iff]
    simp [Prod.fst_prod, Prod.snd_prod]
  have E : roots A (m * n) ≃ roots A m × roots A n :=
    (Equiv.subtypeEquiv e.toEquiv he).trans Equiv.subtypeProdEquivProd
  simp only [dens_val, Nat.card_congr E, Nat.card_prod, Nat.cast_mul, mul_div_mul_comm]

lemma roots_card (A : Finset ℕ) (d : ℕ) [NeZero d] :
    Nat.card (roots A d) = (univ.filter (fun x : ZMod d => (∏ a ∈ A, (x - a)) = 0)).card := by
  unfold roots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma dens_prime {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hi : Set.InjOn (fun a : ℕ => (a : ZMod p)) A) : dens A p = (A.card : ℝ) / p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : univ.filter (fun x : ZMod p => (∏ a ∈ A, (x - a)) = 0) =
      A.image (fun a : ℕ => (a : ZMod p)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, prod_eq_zero_iff, sub_eq_zero, mem_image]
    simp [eq_comm]
  rw [dens_val, roots_card, he, card_image_of_injOn hi]

lemma poly_rem (A : Finset ℕ) {d : ℕ} (hd : d ≠ 0) (U : ℕ) :
    |(((range U).filter (fun n => d ∣ poly A n)).card : ℝ) - dens A d * U| ≤ d := by
  let _ : NeZero d := ⟨hd⟩
  let Z := univ.filter (fun x : ZMod d => (∏ a ∈ A, (x - a)) = 0)
  have he : (range U).filter (fun n => d ∣ poly A n) =
      (range U).filter (fun n : ℕ => (n : ZMod d) ∈ Z) := by
    apply filter_congr
    intro n _
    unfold poly Z
    rw [mem_filter, and_iff_right (mem_univ _)]
    change (d : ℤ).natAbs ∣ _ ↔ _
    rw [Int.natAbs_dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rw [he, dens_val, roots_card, div_mul_eq_mul_div, mul_comm _ (U : ℝ)]
  refine (abs_card_range_zmod_mem_sub U Z).trans ?_
  exact_mod_cast (card_filter_le univ (fun x : ZMod d => (∏ a ∈ A, (x - a)) = 0)).trans
    (le_of_eq (by simp [ZMod.card] : (univ : Finset (ZMod d)).card = d))

lemma sieve_error (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ (d : ℝ))
    (hi : ∀ d ∈ s.prodPrimes.divisors, (s.nu d)⁻¹ ≤ (d : ℝ)) :
    s.siftedSum ≤ s.totalMass / normalizer s z + (z : ℝ) ^ 6 := by
  have he (a : ℕ) (ha : a ∈ s.prodPrimes.divisors) (b : ℕ)
      (hb : b ∈ s.prodPrimes.divisors) : |s.rem (a.lcm b)| ≤ (a : ℝ) * b := by
    have hl := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hr _ (Nat.mem_divisors.mpr ⟨hl, s.prodPrimes_ne_zero⟩)).trans ?_
    exact_mod_cast Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
  refine (siftedSum_le s hz).trans (add_le_add le_rfl
    ((errSum_lambdaSquared_le_sq s _ (fun d => (d : ℝ)) he).trans ?_))
  let S := s.prodPrimes.divisors.filter (· ≤ z)
  let f := fun d => |optimalWeight s z d| * (d : ℝ)
  have hS : S ⊆ Icc 1 z := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  have hsum : ∑ d ∈ s.prodPrimes.divisors, f d ≤ (z : ℝ) ^ 3 := by
    calc
      _ = ∑ d ∈ S, f d := by
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd h
        have hzd : z < d := lt_of_not_ge fun l => h (mem_filter.mpr ⟨hd, l⟩)
        simp [f, optimalWeight_eq_zero_of_lt s hzd]
      _ ≤ ∑ _ ∈ S, (z : ℝ) * z := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hp, hz'⟩ := mem_filter.mp hd
        have hd' : (d : ℝ) ≤ z := by exact_mod_cast hz'
        exact mul_le_mul ((abs_optimalWeight_le s hz (Nat.dvd_of_mem_divisors hp)).trans
          ((hi d hp).trans hd')) hd' (by positivity) (by positivity)
      _ ≤ _ := by
        have hc : (S.card : ℝ) ≤ z := by exact_mod_cast (show S.card ≤ z by
          simpa using card_le_card hS)
        rw [sum_const, nsmul_eq_mul, show (z : ℝ) ^ 3 = z * ((z : ℝ) * z) by ring]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [show (z : ℝ) ^ 6 = ((z : ℝ) ^ 3) ^ 2 by ring]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum _

def fac (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹
def V (h : ℕ) : ℝ := ∏ p ∈ h.primeFactors, fac p

lemma fac_bd {p : ℕ} (hp : Nat.Prime p) : 1 ≤ fac p ∧ fac p ≤ 2 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h
  have he : 1 / 2 ≤ (1 - (p : ℝ)⁻¹) := by linarith
  have hl : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  rw [fac, one_le_inv₀ hl, inv_le_iff_one_le_mul₀ hl]
  exact ⟨sub_le_self _ (by positivity), by linarith⟩

lemma prod_large {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) :
    1 ≤ ∏ p ∈ S, fac p := by
  rw [← prod_const_one (s := S)]
  exact prod_le_prod₀ (fun _ _ => zero_le_one) (fun p h => (fac_bd (hp p h)).1)

lemma Vge (n : ℕ) : 1 ≤ V n := prod_large (fun _ h => Nat.prime_of_mem_primeFactors h)
lemma Vpos (n : ℕ) : 0 < V n := zero_lt_one.trans_le (Vge n)

lemma V_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : V (a * b) ≤ V a * V b := by
  have hi : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, fac p :=
    prod_large (fun _ h => Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)
  refine (le_mul_of_one_le_right (Vpos (a * b)).le hi).trans_eq ?_
  rw [V, Nat.primeFactors_mul ha.ne' hb.ne', prod_union_inter]
  rfl

lemma V_prime_le {p : ℕ} (hp : p.Prime) : V p ≤ 2 := by
  simpa [V, hp.primeFactors] using (fac_bd hp).2

lemma V_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 0 < f i) :
    V (∏ i ∈ s, f i) ≤ ∏ i ∈ s, V (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [V]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha0 : 0 < f a := hf a (mem_insert_self a s)
    have hs0 : 0 < ∏ i ∈ s, f i := Finset.prod_pos (fun i hi => hf i (mem_insert_of_mem hi))
    exact (V_mul ha0 hs0).trans (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hf i (mem_insert_of_mem hi))) (Vpos _).le)

def active5 (y D : ℕ) : Finset ℕ := y.primesLE \ (30 * D).primeFactors

lemma active5_sub {y D p : ℕ} (hD : 0 < D) (h : p ∈ active5 y D) :
    p.Prime ∧ p ≤ y ∧ 5 < p ∧ ¬ p ∣ D := by
  obtain ⟨hy, hd⟩ := mem_sdiff.mp h
  obtain ⟨hy, hp⟩ := Nat.mem_primesLE.mp hy
  have hn : ¬ p ∣ 30 * D := fun hdv => hd (Nat.mem_primeFactors.mpr ⟨hp, hdv, by positivity⟩)
  refine ⟨hp, hy, ?_, fun h => hn (dvd_mul_of_dvd_right h _)⟩
  by_contra! hle
  have h2 := hp.two_le
  interval_cases p
  · exact hn (dvd_mul_of_dvd_left (by decide) _)
  · exact hn (dvd_mul_of_dvd_left (by decide) _)
  · exact absurd hp (by decide)
  · exact hn (dvd_mul_of_dvd_left (by decide) _)

lemma sieve_hold5 {S : Finset ℕ} (w : ℕ → ℝ) {y : ℕ} (hy : 2 ≤ y)
    (hp : ∀ p ∈ S, Nat.Prime p) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hm : (∑ p ∈ S, w p / (1 + w p) * Real.log p) ≤ 10 * Real.log y) :
    (∏ p ∈ S, (1 + w p)) ≤
      2 * ∑ t ∈ S.powerset, if (∏ p ∈ t, p) ≤ y ^ 20 then (∏ p ∈ t, w p) else 0 := by
  let L := Real.log y
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < y from hy))
  have hm' := powerset_moment S w (fun p => Real.log p) hw
  have hd := mul_le_mul_of_nonneg_left hm
    (prod_nonneg (fun p h => add_nonneg zero_le_one (hw p h)))
  have hpoint (t : Finset ℕ) (ht : t ∈ S.powerset) :
      (∏ p ∈ t, w p) * (20 * L) ≤
      (if (∏ p ∈ t, p) ≤ y ^ 20 then (∏ p ∈ t, w p) else 0) * (20 * L) +
      (∏ p ∈ t, w p) * (∑ p ∈ t, Real.log p) := by
    have hv p h := hp p (mem_powerset.mp ht h)
    have ht0 := prod_nonneg (s := t) (fun p h => hw p (mem_powerset.mp ht h))
    split
    · exact le_add_of_nonneg_right (mul_nonneg ht0 (sum_nonneg (fun p h =>
        Real.log_nonneg (by exact_mod_cast (hv p h).one_lt.le))))
    · rename_i ht'
      rw [zero_mul, zero_add]
      apply mul_le_mul_of_nonneg_left _ ht0
      rw [← Real.log_prod (fun p h => by exact_mod_cast (hv p h).ne_zero), ← Nat.cast_prod]
      have he := Real.log_le_log (by positivity : (0 : ℝ) < ((y ^ 20 : ℕ) : ℝ))
        (Nat.cast_le (α := ℝ) |>.mpr (le_of_not_ge ht'))
      simpa [Real.log_pow, L] using he
  have h := sum_le_sum hpoint
  rw [← sum_mul, sum_add_distrib, ← sum_mul, hm', ← prod_one_add] at h
  apply le_of_mul_le_mul_right _ hL
  change (∏ p ∈ S, (1 + w p)) * (10 * L) ≥ _ at hd
  linarith only [h, hd]

lemma sieve_norm5 (s : BoundingSieve) {y : ℕ} (hy : 2 ≤ y)
    (hs : s.prodPrimes.primeFactors ⊆ y.primesLE)
    (hν : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 5 / (p : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) ≤ 2 * normalizer s (y ^ 20) := by
  let S := s.prodPrimes.primeFactors
  let w := fun p => s.nu p * (1 - s.nu p)⁻¹
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hn (p) (h : p ∈ S) := Nat.dvd_of_mem_primeFactors h
  have hl (p) (h : p ∈ S) := sub_pos.mpr (s.nu_lt_one_of_prime p (hp p h) (hn p h))
  have hw (p) (h : p ∈ S) : 0 ≤ w p := mul_nonneg
    (s.nu_pos_of_prime p (hp p h) (hn p h)).le (inv_nonneg.mpr (hl p h).le)
  have he (p) (h : p ∈ S) : 1 + w p = (1 - s.nu p)⁻¹ := by
    have hnz := (hl p h).ne'
    unfold w
    field_simp
    ring
  have hm : (∑ p ∈ S, w p / (1 + w p) * Real.log p) ≤ 10 * Real.log y := by
    calc
      _ ≤ ∑ p ∈ S, 5 * (Real.log p / p) := by
        apply sum_le_sum
        intro p h
        rw [he p h, show w p / (1 - s.nu p)⁻¹ = s.nu p from
          mul_div_cancel_right₀ _ (inv_ne_zero (hl p h).ne')]
        have hlp := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast (hp p h).one_lt.le)
        refine (mul_le_mul_of_nonneg_right (hν p h) hlp).trans_eq ?_
        ring
      _ ≤ ∑ p ∈ y.primesLE, 5 * (Real.log p / p) := by
        apply sum_le_sum_of_subset_of_nonneg hs
        intro p h _
        have ht := Real.log_nonneg (show 1 ≤ (p : ℝ) by
          exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt.le)
        positivity
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [weighted_harmonic y (by omega)]
  rw [← prod_congr (s₁ := S) rfl he]
  refine (sieve_hold5 w hy hp hw hm).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  have hfac (t) (h : t ∈ S.powerset) : (D t).primeFactors = t :=
    Nat.primeFactors_prod (fun p ht => hp p (mem_powerset.mp h ht))
  have hsub : S.powerset.image D ⊆ s.prodPrimes.divisors := by
    intro d hd
    obtain ⟨t, h, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp h)).trans
      (Nat.prod_primeFactors_dvd _), s.prodPrimes_ne_zero⟩
  unfold normalizer
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image (fun t ht u hu h => (hfac t ht).symm.trans
      ((congrArg Nat.primeFactors h).trans (hfac u hu)))]
    apply le_of_eq
    refine sum_congr rfl ?_
    intro t ht
    have hd := Nat.dvd_of_mem_divisors (hsub (mem_image_of_mem D ht))
    rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hd, hfac t ht]
    simp only [w, prod_mul_distrib, D]
  · intro d hd _
    split
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl

lemma active5_mass {y D : ℕ} (hD : 0 < D) {k : ℕ} (hk : k ≤ 5) :
    (Real.log ((y : ℝ) + 1)) ^ k ≤
      (∏ p ∈ active5 y D, (1 - (k : ℝ) / p)⁻¹) * (V 30 * V D) ^ 5 := by
  have hv : Real.log ((y : ℝ) + 1) ≤ (∏ p ∈ active5 y D, fac p) * (V 30 * V D) := by
    have hsp : y.primesLE ⊆ active5 y D ∪ (30 * D).primeFactors := by
      intro p h
      by_cases hm : p ∈ (30 * D).primeFactors
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hm⟩)
    have hdis : Disjoint (active5 y D) (30 * D).primeFactors := sdiff_disjoint
    have hpr : ∀ p ∈ active5 y D ∪ (30 * D).primeFactors, Nat.Prime p := by
      intro p h
      rcases mem_union.mp h with h | h
      · exact (active5_sub hD h).1
      · exact Nat.prime_of_mem_primeFactors h
    refine (harmonic_product y).trans ?_
    change (∏ p ∈ y.primesLE, fac p) ≤ _
    refine (le_mul_of_one_le_right (zero_le_one.trans (prod_large
      (fun p h => Nat.prime_of_mem_primesLE h))) (prod_large (S :=
      (active5 y D ∪ (30 * D).primeFactors) \ y.primesLE)
      (fun p h => hpr p (mem_sdiff.mp h).1))).trans ?_
    rw [mul_comm, prod_sdiff hsp, prod_union hdis]
    exact mul_le_mul_of_nonneg_left (V_mul (by norm_num) hD)
      (zero_le_one.trans (prod_large (fun p h => (active5_sub hD h).1)))
  have hl := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by simp)
  refine (pow_le_pow_left₀ hl hv k).trans ?_
  rw [mul_pow, ← prod_pow]
  have hh := one_le_mul_of_one_le_of_one_le (Vge 30) (Vge D)
  refine mul_le_mul ?_ (pow_le_pow_right₀ hh hk) (by positivity) ?_
  · apply prod_le_prod₀
    · intro p h
      exact pow_nonneg (zero_le_one.trans (fac_bd (active5_sub hD h).1).1) _
    intro p h
    have hpp := (active5_sub hD h).2.2.1
    have hp : (k : ℝ) < p := by exact_mod_cast hk.trans_lt hpp
    have ha : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < p by omega))
    rw [fac, inv_pow]
    apply inv_anti₀ (by exact sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg k).trans_lt hp)).mpr hp))
    simpa only [mul_neg, ← sub_eq_add_neg, ← div_eq_mul_inv] using
      one_add_mul_le_pow (by linarith : -2 ≤ -(p : ℝ)⁻¹) k
  · refine prod_nonneg (fun p h => inv_nonneg.mpr (sub_nonneg.mpr ?_))
    have hp : (k : ℝ) < p := by exact_mod_cast hk.trans_lt (active5_sub hD h).2.2.1
    exact ((div_lt_one ((Nat.cast_nonneg k).trans_lt hp)).mpr hp).le

def cluster (X : ℕ) (A : Finset ℕ) := (Ioc X (2 * X)).filter
  (fun q => ∀ a ∈ A, X < q - a ∧ (q - a).Prime)

lemma sift5 {X y D : ℕ} {A : Finset ℕ}
    (hD : 0 < D) (hy : 2 ≤ y) (hyX : y ≤ X) (hk : 0 < A.card) (hk' : A.card ≤ 5)
    (hin : ∀ p : ℕ, p.Prime → ¬ p ∣ D → Set.InjOn (fun a : ℕ => (a : ZMod p)) A) :
    ((cluster X A).card : ℝ) * (Real.log ((y : ℝ) + 1)) ^ A.card ≤
      2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 5 +
        (y : ℝ) ^ 120 * (Real.log ((y : ℝ) + 1)) ^ A.card := by
  let S := active5 y D
  let P := ∏ p ∈ S, p
  have hpf : P.primeFactors = S := Nat.primeFactors_prod (fun p h => (active5_sub hD h).1)
  have hsq : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rw [hpf] at h
    exact h
  have hmem (p) (hp : Nat.Prime p) (hd : p ∣ P) : p ∈ S :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
  have hν (p) (h : p ∈ S) : dens A p = (A.card : ℝ) / p :=
    dens_prime (active5_sub hD h).1 A (hin p (active5_sub hD h).1 (active5_sub hD h).2.2.2)
  have hpos (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : 0 < dens A p := by
    rw [hν p (hmem p hp hd)]
    exact div_pos (by exact_mod_cast hk) (by exact_mod_cast hp.pos)
  have hlt (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : dens A p < 1 := by
    rw [hν p (hmem p hp hd)]
    exact (div_lt_one (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
      (by exact_mod_cast hk'.trans_lt (active5_sub hD (hmem p hp hd)).2.2.1)
  let U := 2 * X + 1
  let s := imageSieve (range U) (poly A) P hsq (dens A) (dens_mul A) hpos hlt
  have hS : s.prodPrimes.primeFactors = S := hpf
  have hh : ((cluster X A).card : ℝ) ≤ s.siftedSum := by
    unfold s
    rw [imageSieve_siftedSum]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q h
    obtain ⟨hq, hq'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hq).2), ?_⟩
    by_contra hm
    obtain ⟨p, hp, hpd, hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hpy := (active5_sub hD (hmem p hp hpd)).2.1
    rw [poly, Int.natAbs_prod] at hm
    obtain ⟨a, ha, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hm
    have hqa := hq' a ha
    rw [← Int.natCast_sub (show a ≤ q by omega), Int.natAbs_natCast] at hd
    exact (not_le_of_gt hqa.1) (((Nat.prime_dvd_prime_iff_eq hp hqa.2).mp hd).symm.le.trans
      (hpy.trans hyX))
  have hz : 1 ≤ y ^ 20 := Nat.one_le_pow _ y (by omega)
  have herr : s.siftedSum ≤ (U : ℝ) / normalizer s (y ^ 20) + (y : ℝ) ^ 120 := by
    have hb : s.totalMass = (U : ℝ) := by
      change ((range U).card : ℝ) = _
      rw [card_range]
    rw [← hb, show (y : ℝ) ^ 120 = ((y ^ 20 : ℕ) : ℝ) ^ 6 by rw [Nat.cast_pow, ← pow_mul]]
    apply sieve_error s hz
    · intro d hd
      rw [BoundingSieve.rem, hb]
      unfold s
      rw [imageSieve_multSum]
      exact poly_rem A (Nat.pos_of_mem_divisors hd).ne' U
    · intro d hd
      have hn := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
      change 0 < dens A d at hn
      change (dens A d)⁻¹ ≤ _
      rw [dens_val] at hn ⊢
      have hc : 1 ≤ Nat.card (roots A d) := by
        by_contra! h
        simp [show Nat.card (roots A d) = 0 by omega] at hn
      rw [inv_div]
      exact div_le_self (by positivity) (by exact_mod_cast hc)
  have hret : (Real.log ((y : ℝ) + 1)) ^ A.card ≤ 2 * normalizer s (y ^ 20) * (V 30 * V D) ^ 5 := by
    refine (active5_mass hD hk').trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (mul_nonneg (Vpos _).le (Vpos _).le) _))
    have hm : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 5 / (p : ℝ) := by
      intro p hp
      change dens A p ≤ _
      rw [hν p (hS ▸ hp)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk') (by positivity)
    refine le_trans ?_ (sieve_norm5 s hy (by rw [hS]; exact sdiff_subset) hm)
    rw [hS]
    exact le_of_eq (prod_congr rfl (fun p h => by change _ = (1 - dens A p)⁻¹; rw [hν p h]))
  have hn := normalizer_pos s hz
  refine (mul_le_mul_of_nonneg_right (hh.trans herr)
    (pow_nonneg (Real.log_nonneg (by simp)) _)).trans ?_
  rw [add_mul]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hret (by positivity : 0 ≤ (U : ℝ) / normalizer s (y ^ 20))).trans_eq ?_
  dsimp only [U]
  field_simp

def K5 : ℝ := 6 * 240 ^ 5 * (V 30) ^ 5 + 1
lemma K5pos : 0 < K5 := by have := Vpos 30; unfold K5; positivity

def Sift5OK (X : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (D : ℕ), 0 < D → 0 < A.card → A.card ≤ 5 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ D → Set.InjOn (fun a : ℕ => (a : ZMod p)) A) →
    ((cluster X A).card : ℝ) * (Real.log X) ^ A.card ≤ K5 * X * (V D) ^ 5

lemma log_grows : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma sieve_scale5 : ∀ᶠ X in atTop, Sift5OK X := by
  have ha := ((Real.tendsto_exp_div_pow_atTop 10).comp log_grows).eventually_ge_atTop 1
  filter_upwards [ha, log_grows.eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (240 * Real.log 2), eventually_gt_atTop 1] with X h10 hL hc hX
  let L := Real.log X
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  change 1 ≤ Real.exp (Real.log X) / L ^ 10 at h10
  rw [Real.exp_log (by positivity), le_div_iff₀ (by positivity), one_mul] at h10
  let y := ⌊Real.exp (L / 240)⌋₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor
    push_cast
    exact (Real.log_le_iff_le_exp (by norm_num)).mp (by unfold L; linarith only [hc])
  have hx : y ≤ X := by
    apply Nat.floor_le_of_le
    exact le_trans (Real.exp_le_exp.mpr (show L / 240 ≤ L by linarith))
      (Real.exp_log (by positivity : 0 < (X : ℝ))).le
  have hy' : (y : ℝ) ^ 240 ≤ X := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (Real.exp_pos _).le) _).trans ?_
    rw [← Real.exp_nat_mul, show (240 : ℕ) * (L / 240) = L by norm_num; ring]
    exact (Real.exp_log (by positivity : 0 < (X : ℝ))).le
  let u := Real.log ((y : ℝ) + 1)
  have ht : L / 240 ≤ u := by
    rw [← Real.exp_le_exp]
    unfold u
    rw [Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hu : 0 < u := (by positivity : 0 < L / 240).trans_le ht
  have hr : L / u ≤ 240 := (div_le_iff₀ hu).mpr (by linarith)
  intro A D hD hk hk' hin
  have hrk := (pow_le_pow_left₀ (by positivity) hr A.card).trans
    (pow_le_pow_right₀ (by norm_num) hk')
  have he : (y : ℝ) ^ 120 * L ^ A.card ≤ X := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk') (by positivity : 0 ≤ (y : ℝ) ^ 120)).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul, sq (X : ℝ)]
    exact mul_le_mul hy' h10 (by positivity) (by positivity)
  have he' : 1 ≤ (V D) ^ 5 := one_le_pow₀ (Vge D)
  have hux : ((2 * X + 1 : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
  have hm := mul_le_mul_of_nonneg_right (sift5 hD hy hx hk hk' hin)
    (pow_nonneg (div_nonneg hL0.le hu.le) A.card)
  change ((cluster X A).card : ℝ) * u ^ A.card * (L / u) ^ A.card ≤
    (2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 5 + (y : ℝ) ^ 120 * u ^ A.card) * (L / u) ^ A.card at hm
  rw [add_mul, mul_assoc _ (u ^ _), mul_assoc _ (u ^ _), ← mul_pow, mul_div_cancel₀ _ hu.ne'] at hm
  refine hm.trans ?_
  have hprod := pow_nonneg (mul_nonneg (Vpos 30).le (Vpos D).le) 5
  calc
    _ ≤ 2 * (3 * X) * (V 30 * V D) ^ 5 * 240 ^ 5 + (X : ℝ) * (V D) ^ 5 := by
      apply add_le_add _ (he.trans (le_mul_of_one_le_right (by positivity) he'))
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hux (by norm_num)) hprod) hrk (by positivity)
        (mul_nonneg (by positivity) hprod)
    _ = _ := by unfold K5; ring

lemma injOn_zmod_of_diff {A : Finset ℕ} {D p : ℕ}
    (hdiv : ∀ a ∈ A, ∀ b ∈ A, a < b → (b - a) ∣ D) (hn : ¬ p ∣ D) :
    Set.InjOn (fun x : ℕ => (x : ZMod p)) (A : Set ℕ) := by
  intro a ha b hb heq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    apply hn
    refine dvd_trans ?_ (hdiv a ha b hb hlt)
    rw [← ZMod.natCast_eq_zero_iff (b - a) p, Nat.cast_sub hlt.le, sub_eq_zero]
    exact heq.symm
  · rfl
  · exfalso
    apply hn
    refine dvd_trans ?_ (hdiv b hb a ha hgt)
    rw [← ZMod.natCast_eq_zero_iff (a - b) p, Nat.cast_sub hgt.le, sub_eq_zero]
    exact heq

def diffProd (A : Finset ℕ) : ℕ :=
  ∏ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 < ab.2), (ab.2 - ab.1)

lemma diffProd_pos (A : Finset ℕ) : 0 < diffProd A := by
  unfold diffProd
  refine Finset.prod_pos (fun ab hab => ?_)
  have hlt := (mem_filter.mp hab).2
  omega

lemma sub_dvd_diffProd {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hlt : a < b) :
    (b - a) ∣ diffProd A := by
  unfold diffProd
  exact Finset.dvd_prod_of_mem (f := fun ab : ℕ × ℕ => ab.2 - ab.1) (a := (a, b))
    (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hlt⟩)

lemma cluster_bound5 {X : ℕ} (hs : Sift5OK X) {A : Finset ℕ}
    (hk : 0 < A.card) (hk' : A.card ≤ 5) :
    ((cluster X A).card : ℝ) * (Real.log X) ^ A.card ≤ K5 * X * (V (diffProd A)) ^ 5 :=
  hs A (diffProd A) (diffProd_pos A) hk hk'
    (fun _ _ hn => injOn_zmod_of_diff (fun _ ha _ hb hlt => sub_dvd_diffProd ha hb hlt) hn)

/-! ### Part 4: 50th-Moment Euler Weight & Prime Population -/

def W50 (h : ℕ) : ℝ := (V h) ^ 50
def extra50 (p : ℕ) : ℝ := fac p ^ 50 - 1
def Z2 : ℝ := ∑' p : ℕ, 1 / (p : ℝ) ^ 2
def M50 : ℝ := Real.exp ((100 * 2 ^ 50 : ℝ) * Z2)

lemma W50_pos (n : ℕ) : 0 < W50 n := pow_pos (Vpos n) _
lemma M50_pos : 0 < M50 := Real.exp_pos _
lemma Z2_nonneg : 0 ≤ Z2 := tsum_nonneg fun _ => by positivity

lemma extra50_ge {p : ℕ} (hp : p.Prime) : 0 ≤ extra50 p :=
  sub_nonneg.mpr (one_le_pow₀ (fac_bd hp).1)

lemma extra50_le {p : ℕ} (hp : p.Prime) :
    extra50 p / p ≤ (100 * 2 ^ 50 : ℝ) * (1 / (p : ℝ) ^ 2) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have h1 : fac p - 1 ≤ 2 / (p : ℝ) := by
    have h : 0 < (p : ℝ) - 1 := by linarith
    rw [fac, show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p by field_simp]
    field_simp
    linarith
  have h2 (k : ℕ) : fac p ^ k - 1 ≤ (k : ℝ) * 2 ^ k * (2 / p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 := (fac_bd hp).1
      have hs := mul_le_mul ih (fac_bd hp).2 (by linarith) (by positivity)
      have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k))
        (by positivity : (0 : ℝ) ≤ 2 / p)
      rw [pow_succ, Nat.cast_succ, pow_succ]
      linarith only [hs, ht, h1, show (0 : ℝ) ≤ 2 / p by positivity]
  refine (div_le_div_of_nonneg_right (h2 50) hp0.le).trans_eq ?_
  push_cast
  ring

lemma prime_M50 (H : ℕ) : (∏ p ∈ H.primesLE, (1 + extra50 p / p)) ≤ M50 := by
  have hp := fun p (h : p ∈ H.primesLE) => Nat.prime_of_mem_primesLE h
  calc
    _ ≤ ∏ p ∈ H.primesLE, Real.exp ((100 * 2 ^ 50 : ℝ) * (1 / (p : ℝ) ^ 2)) := by
      refine prod_le_prod₀ (fun p h => add_nonneg zero_le_one
        (div_nonneg (extra50_ge (hp p h)) (Nat.cast_nonneg _))) ?_
      intro p h
      linarith only [extra50_le (hp p h), Real.add_one_le_exp ((100 * 2 ^ 50 : ℝ) * (1 / (p : ℝ) ^ 2))]
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, M50, Z2, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow.mpr Nat.one_lt_two).sum_le_tsum _
          (fun _ _ => by positivity)) (by positivity)

lemma W50_mean (H : ℕ) : ∑ h ∈ Ioc 0 H, W50 h ≤ (H : ℝ) * M50 := by
  let S := H.primesLE.powerset
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  let F := fun t : Finset ℕ => ∏ p ∈ t, extra50 p
  have hn t (ht : t ∈ S) : 0 ≤ F t := prod_nonneg fun p h =>
    extra50_ge (Nat.prime_of_mem_primesLE (mem_powerset.mp ht h))
  have hd h (hh : h ∈ Ioc 0 H) :
      W50 h ≤ ∑ t ∈ S, if D t ∣ h then F t else 0 := by
    have hs : h.primeFactors.powerset ⊆ S := powerset_mono.mpr (fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Ioc.mp hh).1
        (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ioc.mp hh).2, Nat.prime_of_mem_primeFactors hp⟩)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun t ht _ => ite_nonneg (hn t ht) le_rfl))
    have he : W50 h = ∏ p ∈ h.primeFactors, (1 + extra50 p) := by
      simp [W50, V, extra50, prod_pow]
    rw [he, prod_one_add]
    refine le_of_eq (sum_congr rfl (fun t ht => ?_))
    exact (ite_eq_left ((prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd _))).symm
  refine (sum_le_sum hd).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_M50 H) (Nat.cast_nonneg H))
  rw [prod_one_add, mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, prod_div_distrib, ← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (hn t ht)).trans_eq
    (by unfold D F; ring)

def multSet (H d : ℕ) : Finset ℕ := (Ioc 0 H).filter (fun h => d ∣ h)

lemma multSet_card (H d : ℕ) : (multSet H d).card = H / d :=
  Nat.Ioc_filter_dvd_card_eq_div _ _

lemma Jd50_mean (H : ℕ) {d : ℕ} (hd : 0 < d) :
    ∑ h ∈ multSet H d, W50 h ≤ (V d) ^ 50 * ((H : ℝ) / d * M50) := by
  have he : multSet H d = (Ioc 0 (H / d)).image (fun h => d * h) := by
    ext h
    constructor
    · intro hh
      obtain ⟨hhI, hdv⟩ := mem_filter.mp hh
      obtain ⟨hh0, hhH⟩ := mem_Ioc.mp hhI
      rcases hdv with ⟨u, rfl⟩
      exact mem_image.mpr ⟨u, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hh0,
        (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩, rfl⟩
    · intro hh
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hh
      obtain ⟨hu, hh⟩ := mem_Ioc.mp hu
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hu,
        (mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le hd).mp hh)⟩, dvd_mul_right _ _⟩
  rw [he, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  calc
    _ ≤ ∑ u ∈ Ioc 0 (H / d), (V d) ^ 50 * W50 u := by
      apply sum_le_sum
      intro u hu
      unfold W50
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Vpos _).le (V_mul hd (mem_Ioc.mp hu).1) _
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((W50_mean _).trans
        (mul_le_mul_of_nonneg_right Nat.cast_div_le M50_pos.le)) (by positivity)

lemma prod_pow_le_sum_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    (∏ i ∈ s, f i) ^ k ≤ ∑ i ∈ s, (f i) ^ (k * s.card) := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image f hs
  have h1 : ∏ i ∈ s, f i ≤ (f m) ^ s.card := by
    calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, f m := Finset.prod_le_prod₀ hf (fun i hi => hmax i hi)
      _ = (f m) ^ s.card := by rw [prod_const]
  have h2 : (∏ i ∈ s, f i) ^ k ≤ (f m) ^ (k * s.card) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (prod_nonneg hf) h1 k
  exact h2.trans (single_le_sum (fun i hi => pow_nonneg (hf i hi) _) hm)

def Pset (X : ℕ) : Finset ℕ := (Ioc X (2 * X)).filter Nat.Prime
def nP (X : ℕ) : ℝ := (Pset X).card
def hit (X h : ℕ) : Finset ℕ := cluster X {0, h}

lemma hit_mem (X h q : ℕ) :
    q ∈ hit X h ↔ q ∈ Pset X ∧ X + h < q ∧ Nat.Prime (q - h) := by
  simp only [hit, cluster, Pset, mem_filter, mem_Ioc, forall_mem_insert, mem_singleton, forall_eq,
    Nat.sub_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨_, hpq⟩, hqh, hpqh⟩
    exact ⟨⟨⟨h1, h2⟩, hpq⟩, by omega, hpqh⟩
  · rintro ⟨⟨⟨h1, h2⟩, hpq⟩, hqh, hpqh⟩
    exact ⟨⟨h1, h2⟩, ⟨h1, hpq⟩, by omega, hpqh⟩

lemma pnt : Tendsto (fun N : ℕ => (N.primeCounting : ℝ) * Real.log N / N) atTop (𝓝 1) := by
  have hp := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0)
    (by simp)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at hp
  apply hp.congr
  intro N
  have hh : (Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) = N.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.modEq_one, and_true, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  simp only [Function.comp_apply, Nat.floor_natCast, hh, Nat.primesLE_card_eq_primeCounting]

lemma pop : ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ 2 * nP X * Real.log X := by
  have hh : ∀ᶠ X : ℕ in atTop, 9 / 10 ≤ ((X.primeCounting : ℝ) * Real.log X) / X ∧
      ((X.primeCounting : ℝ) * Real.log X) / X ≤ 11 / 10 :=
    (pnt.eventually (Icc_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1) (by norm_num : (1 : ℝ) < 11 / 10)))
  have hd : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X (by decide)) tendsto_id
  filter_upwards [hh, hd.eventually hh, log_grows.eventually_ge_atTop (9 * Real.log 2),
    eventually_gt_atTop 1] with X hx hy hl hx0
  have hX : 0 < (X : ℝ) := by positivity
  have hcard : Pset X ∪ X.primesLE = (2 * X).primesLE := by
    ext p
    simp only [Pset, mem_union, mem_filter, mem_Ioc, Nat.mem_primesLE]
    grind
  have hdis : Disjoint (Pset X) X.primesLE := by
    apply disjoint_left.mpr
    exact fun p hp h => ((mem_Ioc.mp (mem_filter.mp hp).1).1).not_ge (Nat.mem_primesLE.mp h).1
  have hn := card_union_of_disjoint hdis
  rw [hcard, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hn
  have hn' : (((2 * X).primeCounting : ℕ) : ℝ) = nP X + X.primeCounting := by
    unfold nP
    exact_mod_cast hn
  have hc := (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * X : ℕ) : ℝ))).mp hy.1
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hX.ne'] at hc
  have ht := mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) ((2 * X).primeCounting))
  rw [hn'] at hc ht
  linarith only [hc, ht, (div_le_iff₀ hX).mp hx.2, hX]

structure Good5 (X H : ℕ) (t : ℝ) : Prop where
  s5 : Sift5OK X
  nl : (X : ℝ) ≤ 2 * nP X * Real.log X
  npos : 0 < nP X
  lp : 0 < Real.log X
  hle : (H : ℝ) ≤ t * Real.log X
  h2 : 2 ≤ H
  tp : 0 < t

lemma good5 {t : ℝ} (ht : 0 < t) : ∀ᶠ X in atTop, Good5 X ⌊t * Real.log X⌋₊ t := by
  filter_upwards [sieve_scale5, pop, log_grows.eventually_gt_atTop 0,
    (log_grows.const_mul_atTop ht).eventually_ge_atTop 2, eventually_gt_atTop 1]
    with X hs hp hl hh hx
  have hn : 0 < nP X := by
    by_contra! h
    have ha := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0 : ℝ) ≤ 2) h) hl.le
    exact not_le_of_gt (by positivity : 0 < (X : ℝ)) (hp.trans ha)
  exact ⟨hs, hp, hn, hl, Nat.floor_le (by positivity), Nat.le_floor (by simpa using hh), ht⟩

end
end Pf09
