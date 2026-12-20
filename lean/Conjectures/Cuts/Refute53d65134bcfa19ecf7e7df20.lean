import Mathlib
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime

-- Statement OeisA113609.conjecture by The Formal Conjectures Authors, Apache-2.0.
-- Verified modules by socool1345, Oai14Beal, and zhilizeng6648, LebesgueNagellOddPrime.
-- A bound via the cyclic sixth degree estimate in Oai14Beal.
-- Mathematical motivation from D. Goel, Hexagon 2612.02411.
-- The square case uses LebesgueNagellOddPrime and a descent for the opposite sign.
namespace TwoStepPowers

def Near (u v : ℕ) : Prop := u + 2 = v ∨ v + 2 = u

end TwoStepPowers

namespace TwoStepPowers

private lemma logFromPow {u n : ℕ} (h : 2 ^ n ≤ u) :
    (n : ℝ) * Real.log 2 ≤ Real.log u := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private lemma logArchBound {x : ℝ} (hx : 0 < x) (hl : 78 * Real.log 2 ≤ Real.log x) :
    max 9 (Real.log (x ^ (2 / 6 : ℝ) + (2 : ℝ) ^ (2 / 6 : ℝ))) ≤
      (2 / 6 : ℝ) * Real.log x + 0.01 := by
  have hroot : (2 : ℝ) ^ (8 : ℕ) ≤ x ^ (2 / 6 : ℝ) := by
    rw [Real.le_rpow_iff_log_le (by norm_num) hx, Real.log_pow]
    norm_num
    linarith only [hl, Real.log_two_gt_d9]
  norm_num at hroot
  have htwo : (2 : ℝ) ^ (2 / 6 : ℝ) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hsum : x ^ (2 / 6 : ℝ) + (2 : ℝ) ^ (2 / 6 : ℝ) ≤
      x ^ (2 / 6 : ℝ) * 1.01 := by
    linarith only [hroot, htwo]
  refine max_le (by linarith only [hl, Real.log_two_gt_d9]) ?_
  have hlog := Real.log_le_log (by positivity) hsum
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow hx] at hlog
  linarith only [hlog, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.01 by norm_num)]

theorem heightReal (u v : ℕ) (c : ℝ) (hu : 1000000 ≤ u) (hv : 1000000 ≤ v)
    (h : Near u v) (hc : c = 1 / 30 ∨ c = 0)
    (he : 0.40026 * Real.log v - (c * Real.log u + (5 / 6) * Real.log 2) ≤
      max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (2 : ℝ) ^ (2 / 6 : ℝ))) + 3.002) :
    u < 2 ^ 155 ∧ (c = 0 → u < 2 ^ 78) := by
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv' : (1000000 : ℝ) ≤ v := by exact_mod_cast hv
  have huv : (u : ℝ) ≤ v + 2 := by
    have hs : u ≤ v + 2 := by unfold Near at h; omega
    exact_mod_cast hs
  have hnear : (u : ℝ) ≤ v * 1.01 := by linarith only [huv, hv']
  have hlog := Real.log_le_log hu' hnear
  rw [Real.log_mul (by positivity) (by norm_num)] at hlog
  have hbudget (h78 : 2 ^ 78 ≤ u) :
      0.40026 * Real.log u - c * Real.log u - (2 / 6) * Real.log u ≤ 3.595 := by
    have hl := logFromPow h78
    norm_num at hl
    linarith only [he, logArchBound hu' hl, hlog, Real.log_two_lt_d9,
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.01 by norm_num)]
  constructor
  · by_contra! h155
    have hl := logFromPow h155
    norm_num at hl
    have hb := hbudget (le_trans (by norm_num) h155)
    rcases hc with rfl | rfl <;> linarith only [hb, hl, Real.log_two_gt_d9]
  · intro hc0
    by_contra! h78
    have hl := logFromPow h78
    norm_num at hl
    have hb := hbudget h78
    rw [hc0] at hb
    linarith only [hb, hl, Real.log_two_gt_d9]

end TwoStepPowers

namespace TwoStepPowers
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private theorem htPowOrder (A p l : ℕ) :
    ((A ^ p).factorization l : ℝ) = 0 ∨
    (p : ℝ) ≤ ((A ^ p).factorization l : ℝ) := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
  by_cases h : A.factorization l = 0
  · left
    rw [h, Nat.mul_zero, Nat.cast_zero]
  · right
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero h))

private theorem htPay (l : Nat.Primes) (z : ℤ) (n : ℕ)
    (hz : z.natAbs = n) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r)
    (h : (n.factorization l.val : ℝ) = 0 ∨ 1 ≤ r + (n.factorization l.val : ℝ) / 6) :
    Fiber.six.Pays (z : PadicAlgCl l.val) (n.factorization l.val : ℝ) r := by
  have he := DegreeSix.int_exact l hz hn
  refine ⟨by positivity, he, ?_⟩
  rw [Fiber.d_six]
  rcases h with h | h
  · exact ((JBound.intCast (p := l.val) z).exact he.val).mono (by linarith only [hr, h])
  · exact he.mono (by linarith only [h])

private theorem htInput (l : Nat.Primes) (u v : ℕ) (c : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ho : Odd u) (hd : ((u : ℤ) - v).natAbs = 2)
    (hc : 0 ≤ c)
    (hx : (u.factorization l.val : ℝ) = 0 ∨
      1 ≤ c * (u.factorization l.val : ℝ) + (u.factorization l.val : ℝ) / 6)
    (ht : (v.factorization l.val : ℝ) = 0 ∨ 3 ≤ (v.factorization l.val : ℝ)) :
    Fiber.six.Input 3 0.40026 ((u : ℤ) : PadicAlgCl l.val)
      (((u : ℤ) - v : ℤ) : PadicAlgCl l.val)
      (0.40026 * (v.factorization l.val : ℝ) -
        (c * (u.factorization l.val : ℝ) + (5 / 6) * ((2 : ℕ).factorization l.val : ℝ))) := by
  let x := (u.factorization l.val : ℝ)
  let y := ((2 : ℕ).factorization l.val : ℝ)
  let r := c * x + (5 / 6) * y
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hr : 0 ≤ r := by unfold r; positivity
  have hu' := htPay l (u : ℤ) u (by simp) hu r hr (by
    apply Or.imp_right _ hx
    intro he
    change 1 ≤ c * x + x / 6 at he
    change 1 ≤ (c * x + (5 / 6) * y) + x / 6
    linarith only [he, hy0])
  have hd' := htPay l ((u : ℤ) - v) 2 hd (by decide) r hr (by
    by_cases hy : (2 : ℕ).factorization l.val = 0
    · exact Or.inl (by rw [hy, Nat.cast_zero])
    · right
      have h1 : 1 ≤ y := by
        unfold y
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
      change 1 ≤ (c * x + (5 / 6) * y) + y / 6
      linarith only [mul_nonneg hc hx0, h1])
  have hcop : min x y = 0 := by
    by_cases hl : l.val ∣ 2
    · have e : 2 = l.val := (Nat.prime_two.dvd_iff_eq l.property.ne_one).mp hl
      have hz : x = 0 := by
        unfold x
        rw [← e, Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat, Nat.cast_zero]
      rw [hz, min_eq_left hy0]
    · have hz : y = 0 := by
        unfold y
        rw [Nat.factorization_eq_zero_of_not_dvd hl, Nat.cast_zero]
      rw [hz, min_eq_right hx0]
  refine Fiber.Input.mk (t := (v.factorization l.val : ℝ)) hu' hd' hcop ?_ ht hr le_rfl
  rw [← Int.cast_sub, sub_sub_cancel]
  exact DegreeSix.int_exact l (X := (v : ℤ)) (by simp) hv

private theorem htBound (hg : Global Shape.Local) (u v : ℕ) (c : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ho : Odd u) (h : Near u v)
    (hc : 0 ≤ c)
    (hx : ∀ l : ℕ, (u.factorization l : ℝ) = 0 ∨
      1 ≤ c * (u.factorization l : ℝ) + (u.factorization l : ℝ) / 6)
    (ht : ∀ l : ℕ, (v.factorization l : ℝ) = 0 ∨ 3 ≤ (v.factorization l : ℝ)) :
    0.40026 * Real.log v - (c * Real.log u + (5 / 6) * Real.log 2) ≤
      max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (2 : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  have hd : ((u : ℤ) - v).natAbs = 2 := by unfold Near at h; omega
  let X : Unit → Qbar := fun _ => ((u : ℤ) : Qbar)
  let Y : Unit → Qbar := fun _ => (((u : ℤ) - v : ℤ) : Qbar)
  have hf : Fiber.six.Family X Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold X
      exact Int.cast_ne_zero.mpr (by omega)
    · intro i
      unfold Y
      exact Int.cast_ne_zero.mpr (by omega)
    · intro i he
      have he' : (u : ℤ) = (u : ℤ) - v := Int.cast_injective (α := Qbar) he
      omega
    · intro he
      cases he
    · intro σ i
      exact ⟨(), by simp only [X, Y, map_div₀, map_intCast]⟩
  let H := max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (2 : ℝ) ^ (2 / 6 : ℝ)))
  have ha (σ : Qbar →+* ℂ) (i : Unit) : Fiber.six.arch (σ (X i)) (σ (Y i)) ≤ H := by
    have e : ‖(((u : ℤ) - v : ℤ) : ℂ)‖ = 2 := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, hd]
      norm_num
    simp only [Fiber.arch, Fiber.d_six, X, Y, map_intCast, e, Int.cast_natCast,
      map_natCast, Complex.norm_natCast]
    exact le_max_right _ _
  let g := fun l : Nat.Primes => 0.40026 * (v.factorization l.val : ℝ) -
    (c * (u.factorization l.val : ℝ) + (5 / 6) * ((2 : ℕ).factorization l.val : ℝ))
  have hs : HasPrimeSum g (0.40026 * Real.log v - (c * Real.log u + (5 / 6) * Real.log 2)) := by
    have h2 : HasPrimeSum (fun l : Nat.Primes => ((2 : ℕ).factorization l.val : ℝ))
        (Real.log 2) := by
      simpa only [Nat.cast_ofNat] using HasPrimeSum.factorization 2
    exact ((HasPrimeSum.factorization v).const_mul 0.40026).sub
      (((HasPrimeSum.factorization u).const_mul c).add (h2.const_mul (5 / 6)))
  refine le_trans (Fiber.bound hg Fiber.valid_six hf hs (show 9 ≤ H from le_max_left _ _) ha ?_) ?_
  · intro l σ
    refine ⟨fun _ => g l, ?_, ?_⟩
    · intro i
      simp only [X, Y, map_intCast]
      exact htInput l u v c hu hv ho hd hc (hx l.val) (ht l.val)
    · simp
  · rw [Fintype.card_unit]
    exact add_le_add le_rfl Fiber.expense_six

private theorem htUse (hg : Global Shape.Local) (A B p q : ℕ)
    (ha : 3 ≤ A) (hb : 3 ≤ B) (hp : 5 ≤ p) (hq : 3 ≤ q)
    (ho : Odd A) (h : Near (A ^ p) (B ^ q)) (c : ℝ)
    (hc : c = 1 / 30 ∨ c = 0 ∧ 7 ≤ p) :
    0.40026 * Real.log (B ^ q : ℕ) - (c * Real.log (A ^ p : ℕ) + (5 / 6) * Real.log 2) ≤
      max 9 (Real.log (((A ^ p : ℕ) : ℝ) ^ (2 / 6 : ℝ) + (2 : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  refine htBound hg (A ^ p) (B ^ q) c (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) ho.pow h ?_ ?_ ?_
  · rcases hc with rfl | ⟨rfl, _⟩ <;> norm_num
  · intro l
    rcases htPowOrder A p l with he | he
    · exact Or.inl he
    right
    rcases hc with rfl | ⟨rfl, h7⟩
    · have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
      linarith only [hp', he]
    · have hp' : (7 : ℝ) ≤ p := by exact_mod_cast h7
      linarith only [hp', he]
  · intro l
    exact (htPowOrder B q l).imp_right (le_trans (show (3 : ℝ) ≤ q by exact_mod_cast hq))

theorem height (A B p q : ℕ) (ha : 3 ≤ A) (hb : 3 ≤ B) (hp : 5 ≤ p) (hq : 3 ≤ q)
    (ho : Odd A) (hu : 1000000 ≤ A ^ p) (hv : 1000000 ≤ B ^ q)
    (h : Near (A ^ p) (B ^ q)) :
    A ^ p < 2 ^ 155 ∧ (7 ≤ p → A ^ p < 2 ^ 78) := by
  have hg := OAI.NumberTheory.Beal.Cyclic.global_of_spectral
    OAI.NumberTheory.Beal.Spectral.inequality OAI.NumberTheory.Beal.Cyclic.localBridge
  have he := htUse hg A B p q ha hb hp hq ho h
  refine ⟨(heightReal _ _ _ hu hv h (Or.inl rfl) (he _ (Or.inl rfl))).1, ?_⟩
  intro h7
  exact (heightReal _ _ 0 hu hv h (Or.inr rfl) (he 0 (Or.inr ⟨rfl, h7⟩))).2 rfl
end TwoStepPowers

namespace TwoStepPowers

private def pellGood (x y : ℕ) : Prop :=
  3 ∣ y → ∃ u v : ℕ, u ^ 2 + 2 = 3 * v ^ 2 ∧
    2 * x = u * (u ^ 2 + 9 * v ^ 2) ∧ 2 * y = 3 * v * (u ^ 2 + v ^ 2)

private lemma pellThree (x y : ℕ) (h : pellGood x y) :
    pellGood (26 * x + 45 * y) (15 * x + 26 * y) := by
  intro hd
  obtain ⟨u, v, hu, hx, hy⟩ := h (by omega)
  refine ⟨2 * u + 3 * v, u + 2 * v, ?_, ?_, ?_⟩
  · linarith only [hu]
  · linarith only [hx, hy]
  · linarith only [hx, hy]

private lemma pellBack (x y : ℕ) (h : x ^ 2 + 2 = 3 * y ^ 2) (hy : 1 < y) :
    ∃ a b : ℕ, b < y ∧ a ^ 2 + 2 = 3 * b ^ 2 ∧ x = 2 * a + 3 * b ∧ y = a + 2 * b := by
  have hl : 4 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
  have lo : y < x := by
    by_contra! he
    linarith only [h, hl, Nat.pow_le_pow_left he 2]
  have mid : 3 * y ≤ 2 * x := by
    by_contra! he
    linarith only [h, hl, Nat.pow_le_pow_left he.le 2]
  have hi : x ≤ 2 * y := by
    by_contra! he
    linarith only [h, hl, Nat.pow_le_pow_left he.le 2]
  let a := 2 * x - 3 * y
  let b := 2 * y - x
  have ex : x = 2 * a + 3 * b := by omega
  have ey : y = a + 2 * b := by omega
  refine ⟨a, b, by omega, ?_, ex, ey⟩
  rw [ex, ey] at h
  linarith only [h]

private lemma pellChain (x y : ℕ) (h : x ^ 2 + 2 = 3 * y ^ 2) :
    pellGood x y ∧ pellGood (2 * x + 3 * y) (x + 2 * y) ∧
      pellGood (7 * x + 12 * y) (4 * x + 7 * y) := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    by_cases hy : 1 < y
    · obtain ⟨a, b, hb, hab, ex, ey⟩ := pellBack x y h hy
      obtain ⟨h0, h1, h2⟩ := ih b hb a hab
      rw [ex, ey]
      refine ⟨h1, ?_, ?_⟩
      · convert h2 using 1 <;> omega
      · convert pellThree a b h0 using 1 <;> omega
    · have ey : y = 1 := by
        by_contra hn
        have : y = 0 := by omega
        rw [this] at h
        norm_num at h
      subst y
      have ex : x = 1 := Nat.pow_left_injective (n := 2) (by decide)
        (show x ^ 2 = 1 ^ 2 by linarith only [h])
      subst x
      exact ⟨fun hn => by omega, fun _ => ⟨1, 1, by decide, by decide, by decide⟩,
        fun hn => by omega⟩

private lemma pellDiv (u v : ℕ) (h : u ^ 2 + 2 = 3 * v ^ 2) :
    ¬ 3 ∣ u ^ 2 + v ^ 2 := by
  have hv : v ^ 2 % 3 ≤ 1 := by
    rw [sq, Nat.mul_mod]
    have he : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases he with he | he | he <;> norm_num [he]
  omega

theorem pell (x t : ℕ) (hx : 1000000 ≤ x ^ 2) (ht : Odd t) :
    x ^ 2 + 2 ≠ 3 ^ t := by
  intro he
  obtain ⟨k, rfl⟩ := ht
  rw [pow_succ (3 : ℕ), Nat.mul_comm 2 k, pow_mul, mul_comm _ 3] at he
  have hd : 3 ∣ 3 ^ k := by
    cases k with
    | zero => rw [pow_zero] at he; linarith only [he, hx]
    | succ k => rw [pow_succ]; exact dvd_mul_left _ _
  obtain ⟨u, v, hu, h1, h2⟩ := (pellChain x (3 ^ k) he).1 hd
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr (pellDiv u v hu)).symm.pow_right k
  have hd' : u ^ 2 + v ^ 2 ∣ 2 * 3 ^ k := ⟨3 * v, by rw [h2, mul_comm]⟩
  have hl : u ^ 2 + v ^ 2 ≤ 2 := Nat.le_of_dvd (by decide) (hc.dvd_of_dvd_mul_right hd')
  have eu : u = 1 := Nat.pow_left_injective (n := 2) (by decide)
    (show u ^ 2 = 1 by omega)
  have ev : v = 1 := Nat.pow_left_injective (n := 2) (by decide)
    (show v ^ 2 = 1 by omega)
  rw [eu, ev] at h1
  have ex : x = 5 := by omega
  rw [ex] at hx
  norm_num at hx

end TwoStepPowers

namespace TwoStepPowers

private def smEach (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => f i && b) n

private lemma smEach_true {n : ℕ} {f : ℕ → Bool} (h : smEach n f = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (f n && smEach n f) = true at h
    obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact hn
    exact ih hm i hlt

private def smBit (m mask n : ℕ) : Bool := ((mask >>> (n % m)) % 2 == 1)

private def smFilter (L : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  L.all fun c => smBit c.1 c.2 n

private def smGood (L : List (ℕ × ℕ)) (e : ℕ) : Bool :=
  L.all fun c => decide (0 < c.1) && smEach c.1 (fun i => smBit c.1 c.2 (i ^ e))

private lemma smFilter_pow {L : List (ℕ × ℕ)} {e : ℕ} (h : smGood L e = true) (b : ℕ) :
    smFilter L (b ^ e) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c hc)
  have hx := smEach_true ht (b % c.1) (Nat.mod_lt _ (of_decide_eq_true hp))
  unfold smBit
  rw [Nat.pow_mod]
  exact hx

private def smThree : List (ℕ × ℕ) :=
  [(9, 259),
   (7, 67),
   (13, 4387),
   (19, 268675),
   (31, 1753317655),
   (37, 71613566275),
   (43, 7185620863255),
   (61, 1455791217086302987),
   (73, 6041388139249378920331)]

private def smFive : List (ℕ × ℕ) :=
  [(25, 17039491),
   (11, 1027),
   (31, 1174405219),
   (41, 1378818736651),
   (61, 1154470721324345347),
   (71, 1180594192085416935427),
   (131, 1361145207472481878536924095327897387011)]

-- A conjunction of residue tests for the finite set of higher powers.
private def smHigh (n : ℕ) : Bool :=
  smBit 2009 0x10210cc0ca3338c8ae526c0a1c80130b32050e1221819804870a90c21da3038908614e8481c08478874a44e410b889808072005c40ca1438540600e9281d20878176051f9403811d40870811c1ce000ba04974060081d0a9ba13a850e8441c19942070000e08d8613a45a61660001c2e03a872204ed021909800474800c04c2153990a602604a1c2043a074250ea029c01800074235c05c881b88006086480bc21038032000e24c3d0b922870a30c18c00578509742f0029e62930132001e0001c09854070810c20ca303898a61265891c40130030283e10018018100f4a10c20c0b038002640e8087c2003a872841f1003d099020f8025c04d8203 n &&
  smBit 2017 0x167561a8426088a1f95f530b04921019af9e020951985a33b358c3d6251050323e8c4c4e88c2ab624c6102b7b1400c4c39821612148c64d3b466a18883ead6c0a02cb84d33944cf86b109ca4452210f443023894d80894cc01041b6a0c89100b85004500e40b5a94010c91016300635cad04d441048268d96c48190a2a13cb25d100604af07d1904930bac06d2cd1a0b520a24b400c1634098023a1207002274c55e600608cc84c266bc410408bc00d38cc4e2835c54cb87306c30d00405b17dcc0211d0fb3d58c0210121061040f05a25b70214c938052c874490f5b17320b281af8c4b2f29bb6eea0c45e69560211583912be05e74461944bc12407 n &&
  smBit 2019 0x68eba514c061acf0c027de01805b2e869200b42952820100b05342604d89840183190ad514bb58203bc5c0130a07a32802856213f019254c28d0da96002e82d2812c4002e1551286788c1ca243ed910848384845b4434222421032f940a2040784081744c800829829f896c80e2a653487c49320c18186280ad82c1013146c3a800721a50506130932d4923349ea5145ad10a931c2cd20613d0e836014127c0439e4a0c064142263fa732381212a12dee0b1f3c001064b8064892dda1c304862261b71b6d322410275c05305140806000a813a0e4001844898838c943807091728e43a619018ea3ca14a9a00984750cf0003622636ea004a320e5b377 n &&
  smBit 2001 0x11061a2a9098c4dd448c20e204260f2d390839118a01c248482e72420752071202a4d1c01c2ea50ce546252700210079498809cd0c5b4a824219508b3c239a18861c628505e1242125102103380bd901ca6e400a204210d51230e280d0a416e0a423a16c21c761b70039210829e04a491e06e248700fb3a39d12931e81c521b54469775c218338e18943c10e431e544b0872137263d914851ee08440e12c200f2021c93ae10921e10847ce70e630555b50139e11c4dc80cc72f004a00569650079878e21c54a460f177e1051523243809982d4008650a206a007912140ba1998c5517d400a3a7a0250c212b3d119941c648550e536a5073cb3203 n &&
  smBit 2034 0x2028080008220280a0a0a828880a220288a0a2aa28080200800088a02820a80802020a80a0a8088a8a02828088022028a88a020080008200088a0a020080002222282a080a0282a082a8280a8202020088a222208a88020280a0a020288a8a22028080a220280a0a2a828a88a22020280a22828088a020280802220280a08228200a8822228080002008080a202000a0a022080a0a0aa008a0a2a028880a02808a88802a202a080a820a808000088a0a22028aa0a008280a0a02820800a220280a0a0a208880a222280a0a00800a88a02828880a008200a0a0aa080a080a0200a0a0a200880a2a828800a2a220a08822a280a88220282a8020028080202a2 n &&
  smBit 1975 0x3b9e77cce362fa379d7f79defe95e50ed4f3bfad3a87740dafd196f3f58a797ae5917f3952fc252f3cc653a72f2adbf0b86df0dcf3ece14bfed69df9625e3d9ded5f5e11bfaf524d9395eaf24cf2f94f3bfcf6a57752debd3dec2f58b4abad69cff33d01ab02d5fd651bf8d39d3b1ac6bbb9e62ed635ab2762dfc095ecdade737c6318fab6a1fb7adeefb5247e96f337e77bdff78969d95ec67dc369bed099ff629e9d388f4f9a35bfae49d9a09567cbd636c5ef19f67424ff09dc78adc45fcef5aeab62d3d1bde7faca9779af59f2b71dfc735a593549674af7baed525db28de9fad2f2f5af59be7295b96b42bbad472eda72af295a43 n &&
  smBit 1970 0x2822aa222aa00882220a0882802aa2a0220a20a8aa28aa82820888a8a0a0a28a0a2a02a220820a8a22888aa0882a2080082800a2a888880aa88aa282a888020a08aa28228228882aaaa08a8a2808a880002aaa2008800a82a880a2a088a28a8222220a0882880a0aa820a8a8a2aa2222a2028a8a00802200022a0a2288a2220208a88022220a2822228aa8aa8aaa8222208a200a8a082082a82a0800088a220880aa882a80822888a0aa8222a8aa2aa20a88208a88a020a288282288088822208aa80aa280aa22aa282088a0888202288a0aa22000a2088808a8aa2080aaa80a2a8828a020082820222a828aa2020aa0882022a08822a n &&
  smBit 1979 0x2677fffaeeaca86e7adb15fa46fff8b7eb5b2e3fdebdf2f7f7ef3bcba8b77e7bbfffb0b3b5fea3bcdd8bef5be5975eb7e7aeefda7ffef6d7fe3f97ffdf733fbdd9ab6fe42bfecfb5bd1bbcb77feecfdfa5e785bdff7f79b7bffe76becbede997fd633f9beefedb7d7bf9ceeefffbbbf3e597e4ffaf8f1b9e9dd6afff7cabedeffb7ee5ebbd9f7dfba2fe9fe9bedf67f7feda69af75bf9fb96ff5fbefb93fcdf7f67ddfdffff9bde274fdf693bcabffa767ef5fbfb8dab6f7edfbdc648bf47b95e9fffdff70d8ffa7fbf16fcf5f8afe6ffbab7d6bafee1defbf95efbfe6bac15bff7e6a5dbbbe7fff2f7fdddfedf66e3fbeaeafeaa77bbd9 n
private def smAny (n : ℕ) : Bool :=
  smFilter smThree n || smFilter smFive n || smHigh n

private def smSafe (n : ℕ) : Bool :=
  smHigh n && !(smAny (n + 2) || smAny (n - 2))

private def smLimit : ℕ → ℕ
  | 7 => 1130
  | 8 => 430
  | 9 => 202
  | 10 => 110
  | 11 => 67
  | 12 => 44
  | 13 => 31
  | 14 => 23
  | 15 => 17
  | 16 => 14
  | 17 => 11
  | 18 => 9
  | 19 => 8
  | 20 => 6
  | 21 => 6
  | 22 => 5
  | 23 => 4
  | 24 => 4
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | _ => 1

-- The first omitted odd base in each row already exceeds the size bound.
private def smRow (p : ℕ) : Bool :=
  decide (2 ^ 78 + 2 ≤ (2 * smLimit p + 3) ^ p) &&
  smEach (smLimit p) (fun i => smSafe ((2 * i + 3) ^ p))

private lemma smCert : smEach 43 (fun i => smRow (i + 7)) = true := by
  decide +kernel

private lemma smSafe_pow {a p : ℕ} (ha : 3 ≤ a) (hp : 7 ≤ p) (ho : Odd a)
    (h : a ^ p < 2 ^ 78 + 2) : smSafe (a ^ p) = true := by
  have hp' : p < 50 := by
    by_contra! he
    have h1 : (3 : ℕ) ^ 50 ≤ a ^ p :=
      (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) he)
    exact h.not_ge (le_trans (by decide : 2 ^ 78 + 2 ≤ (3 : ℕ) ^ 50) h1)
  have hr : smRow p = true := by
    simpa only [Nat.sub_add_cancel hp] using smEach_true smCert (p - 7) (by omega)
  obtain ⟨hL, hc⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨k, hk⟩ := ho
  have hv : a = 2 * (k - 1) + 3 := by omega
  have hl : k - 1 < smLimit p := by
    by_contra! he
    have hw : 2 * smLimit p + 3 ≤ a := by omega
    exact h.not_ge ((of_decide_eq_true hL).trans (Nat.pow_le_pow_left hw _))
  rw [hv]
  exact smEach_true hc _ hl

private lemma smAny_pow {b q : ℕ} (hb : 3 ≤ b) (hq : 3 ≤ q) (ho : Odd b)
    (hq' : Odd q) (h : b ^ q < 2 ^ 78 + 2) : smAny (b ^ q) = true := by
  unfold smAny
  by_cases h7 : 7 ≤ q
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mp (smSafe_pow hb h7 ho h)).1)
  obtain ⟨k, hk⟩ := hq'
  rcases (show q = 3 ∨ q = 5 by omega) with rfl | rfl
  · have h3 : smGood smThree 3 = true := by decide +kernel
    rw [smFilter_pow h3]
    rfl
  · have h5 : smGood smFive 5 = true := by decide +kernel
    rw [smFilter_pow h5, Bool.or_true]
    rfl

theorem small (A B p q : ℕ) (ha : 3 ≤ A) (hb : 3 ≤ B) (hp : 7 ≤ p) (hq : 3 ≤ q)
    (ho : Odd A) (ho' : Odd B) (hq' : Odd q) (hu : 1000000 ≤ A ^ p)
    (hv : 1000000 ≤ B ^ q) (hbnd : A ^ p < 2 ^ 78) :
    ¬ Near (A ^ p) (B ^ q) := by
  intro h
  have hA := smSafe_pow ha hp ho (by omega : A ^ p < 2 ^ 78 + 2)
  have hB := smAny_pow hb hq ho' hq' (by unfold Near at h; omega : B ^ q < 2 ^ 78 + 2)
  have hn := (Bool.and_eq_true_iff.mp hA).2
  rcases h with he | he
  · rw [he, hB] at hn
    contradiction
  · have he' : A ^ p - 2 = B ^ q := by omega
    rw [he', hB, Bool.or_true] at hn
    contradiction

end TwoStepPowers

namespace TwoStepPowers
namespace CrtWheel

-- A period of p bits is expanded by doubling the covered interval.
private def copies (v p : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => let a := copies v p k
             a ||| (a <<< (p <<< k))

private lemma copies_bit {v p k i : ℕ} (hi : i < p <<< k)
    (hv : v.testBit (i % p) = true) : (copies v p k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    rw [Nat.shiftLeft_zero] at hi
    rw [Nat.mod_eq_of_lt hi] at hv
    exact hv
  | succ k ih =>
    rw [Nat.shiftLeft_succ] at hi
    rw [copies, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i < p <<< k
    · exact Or.inl (ih h hv)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hn : p <<< k ≤ i := by omega
      refine ⟨hn, ih (by omega) ?_⟩
      have he : (i - (p <<< k)) % p = i % p := by
        calc
          _ = (i - (p <<< k) + (p <<< k)) % p := by
            rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_left]
          _ = i % p := by rw [Nat.sub_add_cancel hn]
      rw [he]
      exact hv

private def window (n : ℕ) : ℕ := (1 <<< n) - 1

private lemma window_bit {i n : ℕ} (hi : i < n) : (window n).testBit i = true := by
  rw [window, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

private def intersect {α : Type} (f : α → ℕ) (v : ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun x w => f x &&& w) v

private lemma intersect_bit {α : Type} {f : α → ℕ} {v i : ℕ} {xs : List α}
    (hv : v.testBit i = true) (hx : ∀ x ∈ xs, (f x).testBit i = true) :
    (intersect f v xs).testBit i = true := by
  induction xs with
  | nil => exact hv
  | cons x xs ih =>
    change (f x &&& intersect f v xs).testBit i = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hx x List.mem_cons_self, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))⟩

private structure Cell where
  p : ℕ
  u : ℕ
  k : ℕ
  cubes : ℕ
  mask : ℕ

private def valid (l r : ℕ) (s : Cell) : Bool :=
  decide (1 < s.p) && (List.range s.p).all fun j =>
    s.cubes.testBit ((j ^ 3 + r) % s.p) &&
      (!s.cubes.testBit ((j ^ 5 + l) % s.p) || s.mask.testBit (j * s.u % s.p))

private lemma cast_mod (x m p a : ℕ) : ((x % p) ^ m + a) % p = (x ^ m + a) % p := by
  rw [← Nat.mod_add_mod ((x % p) ^ m), ← Nat.pow_mod, Nat.mod_add_mod]

private lemma valid_bit {A B l r : ℕ} {s : Cell} (he : A ^ 5 + l = B ^ 3 + r)
    (hv : valid l r s = true) : s.mask.testBit (A * s.u % s.p) = true := by
  rw [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  have hh (x : ℕ) := Bool.and_eq_true_iff.mp
    (hv.2 (x % s.p) (List.mem_range.mpr (Nat.mod_lt _ (by have := hv.1; omega))))
  have hb := (hh B).1
  have ha := (hh A).2
  rw [cast_mod] at hb
  rw [cast_mod, he, hb, Nat.mod_mul_mod] at ha
  exact ha

private def smallOK (l r : ℕ) (s : Cell) : Bool :=
  valid l r s && decide (s.u = 1 ∧ s.p ∣ 31122 ∧ 31122 ≤ s.p <<< s.k)

private def wide (s : Cell) : ℕ := copies s.mask s.p s.k

private def wheel (xs : List Cell) : ℕ :=
  intersect wide (copies 2 2 14 &&& window 31122) xs

private lemma wheel_bit {A B l r : ℕ} {xs : List Cell} (he : A ^ 5 + l = B ^ 3 + r)
    (ho : Odd A) (hs : xs.all (smallOK l r) = true) :
    (wheel xs).testBit (A % 31122) = true := by
  have hi : A % 31122 < 31122 := Nat.mod_lt _ (by decide)
  apply intersect_bit
  · rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨copies_bit (by omega) ?_, window_bit hi⟩
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 31122 by decide)]
    obtain ⟨j, hj⟩ := ho
    rw [show A % 2 = 1 by omega]
    decide
  · intro s hm
    have h := List.all_eq_true.mp hs s hm
    rw [smallOK, Bool.and_eq_true, decide_eq_true_eq] at h
    apply copies_bit (hi.trans_le h.2.2.2)
    have hv := valid_bit he h.1
    rw [Nat.mod_mod_of_dvd _ h.2.2.1]
    rw [h.2.1, Nat.mul_one] at hv
    exact hv

private def positions (rs : List ℕ) : ℕ := rs.foldr (fun j w => (1 <<< j) ||| w) 0

private lemma positions_mem {rs : List ℕ} {i : ℕ} (h : (positions rs).testBit i = true) :
    i ∈ rs := by
  induction rs with
  | nil => simp only [positions, List.foldr_nil, Nat.zero_testBit, Bool.false_eq_true] at h
  | cons j rs ih =>
    change ((1 <<< j) ||| positions rs).testBit i = true at h
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

-- The index in a later mask is multiplied by the inverse of the stride.
private def largeOK (l r : ℕ) (s : Cell) : Bool :=
  valid l r s && decide (31122 * s.u % s.p = 1 ∧ 69003 + s.p ≤ s.p <<< s.k)

private def shifted (a : ℕ) (s : Cell) : ℕ := wide s >>> (a * s.u % s.p)

private lemma shifted_bit {a t B l r : ℕ} {s : Cell}
    (he : (a + 31122 * t) ^ 5 + l = B ^ 3 + r) (ht : t < 69003)
    (hv : largeOK l r s = true) : (shifted a s).testBit t = true := by
  rw [largeOK, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp hv.1).1
  have hu : 31122 * s.u ≡ 1 [MOD s.p] :=
    hv.2.1.trans (Nat.mod_eq_of_lt hp).symm
  have hsum : (a + 31122 * t) * s.u % s.p = (a * s.u % s.p + t) % s.p := by
    rw [Nat.add_mul, Nat.mul_right_comm 31122, Nat.mod_add_mod]
    have h := (hu.mul_right t).add_left (a * s.u)
    rw [Nat.one_mul] at h
    exact h
  rw [shifted, Nat.testBit_shiftRight]
  apply copies_bit
  · have hlt := Nat.mod_lt (a * s.u) (show 0 < s.p by omega)
    have := hv.2.2
    omega
  · rw [← hsum]
    exact valid_bit he hv.1

private def start (v : ℕ) : ℕ := if v < 16 then v + 31122 else v

private def emptyRow (ys : List Cell) (v : ℕ) : Bool :=
  intersect (shifted (start v)) (window 69003) ys == 0

private def certificate (l r : ℕ) (xs ys : List Cell) (rs : List ℕ) : Bool :=
  (xs.all (smallOK l r) && (wheel xs == positions rs)) &&
    (ys.all (largeOK l r) && rs.all (emptyRow ys))

private lemma sound {A B l r : ℕ} {xs ys : List Cell} {rs : List ℕ}
    (hc : certificate l r xs ys rs = true)
    (ho : Odd A) (hlo : 16 ≤ A) (hhi : A < 2 ^ 31) (he : A ^ 5 + l = B ^ 3 + r) :
    False := by
  simp only [certificate, Bool.and_eq_true, beq_iff_eq] at hc
  have hbit := wheel_bit he ho hc.1.1
  rw [hc.1.2] at hbit
  have hz := List.all_eq_true.mp hc.2.2 _ (positions_mem hbit)
  rw [emptyRow, beq_iff_eq] at hz
  obtain ⟨t, ht, ha⟩ : ∃ t < 69003, A = start (A % 31122) + 31122 * t := by
    unfold start
    split
    · exact ⟨A / 31122 - 1, by omega, by omega⟩
    · exact ⟨A / 31122, by omega, by omega⟩
  have he' : (start (A % 31122) + 31122 * t) ^ 5 + l = B ^ 3 + r := by
    rw [← ha, he]
  have hne : (intersect (shifted (start (A % 31122))) (window 69003) ys).testBit t = true :=
    intersect_bit (window_bit ht) (fun s hs => shifted_bit he' ht (List.all_eq_true.mp hc.2.1 s hs))
  rw [hz, Nat.zero_testBit] at hne
  contradiction

private def smallMinus : List Cell :=
  [⟨9, 1, 12, 14, 34⟩,
   ⟨7, 1, 13, 14, 50⟩,
   ⟨13, 1, 12, 1166, 2642⟩,
   ⟨19, 1, 11, 26126, 58406⟩]

private def largeMinus : List Cell :=
  [⟨31, 15, 12, 570819679, 1827974689⟩,
   ⟨37, 15, 11, 11576358158, 17896370240⟩,
   ⟨43, 30, 11, 2354204386399, 289141493859⟩,
   ⟨61, 56, 11, 1211478849917824046, 965292656952583778⟩,
   ⟨67, 2, 11, 95746725990744919214, 37119337075463913702⟩,
   ⟨73, 70, 10, 5276086625518934826542, 1939225320601191276686⟩,
   ⟨79, 59, 10, 12646990750588822311950, 4910919924406966059718⟩,
   ⟨97, 84, 10, 2635012724280178469430641678, 3889419192174330907924121636⟩,
   ⟨103, 58, 10, 5355345896549223887484185844782, 674996511181966215795320578346⟩,
   ⟨109, 44, 10, 172465184409746435316056138187871, 167416002314667394164015231402557⟩,
   ⟨139, 129, 9, 57337932435026075636863230166615690646798, 87901880061928682641034984215157681426816⟩,
   ⟨151, 85, 9, 1494183594994081843649972706862876610705493038, 185029223559727056729081432507071360839714840⟩,
   ⟨163, 74, 9, 2381046972699015141071070735395230918660462249358, 9888584766982317584521971695118977338535966937920⟩,
   ⟨181, 18, 9, 718384271729660132666810433179299809624106912916178830, 2414028327425443852262527652708682198263951469926682816⟩,
   ⟨199, 74, 9, 115378655983201151448711903740906230912934463413089388225678, 407708915843098912828526390774381096525812381244115137024⟩]

private def rowsMinus : List ℕ :=
  [1, 271, 347, 599, 851, 869, 1103, 1135, 1153, 1369, 1639, 1769, 1891, 2143, 2237, 2255, 2377,
   2741, 2903, 3007, 3137, 3155, 3259, 3511, 3529, 3547, 3623, 3763, 4429, 4793, 4897, 4915, 5045,
   5297, 5401, 5531, 5549, 5653, 5815, 6017, 6283, 6413, 6665, 6683, 6823, 6899, 6917, 7187, 7291,
   7453, 7705, 7957, 8051, 8069, 8191, 8209, 8285, 8555, 8677, 8807, 9059, 9293, 9325, 9343, 9559,
   9577, 9847, 9923, 10099, 10175, 10427, 10445, 10463, 10679, 10729, 11215, 11345, 11467, 11719,
   11737, 11813, 11831, 11953, 11971, 12317, 12569, 12731, 12835, 13087, 13105, 13123, 13199,
   13339, 13609, 13739, 14005, 14207, 14369, 14473, 14491, 14621, 14873, 14977, 15107, 15125,
   15229, 15481, 15593, 16241, 16259, 16399, 16475, 16493, 16763, 16867, 16885, 17015, 17281,
   17533, 17645, 17767, 17785, 18131, 18253, 18383, 18635, 18653, 18869, 18887, 18919, 19153,
   19423, 19675, 19751, 19927, 20003, 20021, 20039, 20161, 20255, 20525, 20791, 20921, 21043,
   21295, 21313, 21389, 21407, 21529, 21547, 21893, 22145, 22397, 22663, 22681, 22699, 22915,
   23185, 23315, 23437, 23783, 23801, 24067, 24197, 24449, 24553, 24683, 24701, 24805, 25057,
   25075, 25169, 25309, 25835, 25975, 26069, 26339, 26443, 26461, 26591, 26843, 26947, 27077,
   27109, 27343, 27361, 27707, 27829, 27959, 28211, 28229, 28445, 28463, 28999, 29251, 29503,
   29579, 29597, 29615, 29737, 29755, 29831, 30101, 30223, 30353, 30619, 30871, 30889, 30983,
   31105]


private theorem validMinus :
    certificate 0 2 smallMinus largeMinus rowsMinus = true := by
  decide +kernel

private def smallPlus : List Cell :=
  [⟨9, 1, 12, 259, 272⟩,
   ⟨7, 1, 13, 67, 76⟩,
   ⟨13, 1, 12, 4387, 4756⟩,
   ⟨19, 1, 11, 268675, 410224⟩]

private def largePlus : List Cell :=
  [⟨31, 15, 12, 1753317655, 74788663⟩,
   ⟨37, 15, 11, 71613566275, 2211140872⟩,
   ⟨43, 30, 11, 7185620863255, 4812699905057⟩,
   ⟨61, 56, 11, 1455791217086302987, 1268172181834410412⟩,
   ⟨67, 2, 11, 97723657792524436267, 118758806368643468292⟩,
   ⟨73, 70, 10, 6041388139249378920331, 8339802586311690293848⟩,
   ⟨79, 59, 10, 305393202591304499254531, 468716099496950468726912⟩,
   ⟨97, 84, 10, 79886915695334382210901610755, 44653039667265941931855324352⟩,
   ⟨103, 58, 10, 6409438875050223577857859282699, 6696658321719728871195211243792⟩,
   ⟨109, 44, 10, 529894126590076699003748065411351, 305505596409800396576544924508293⟩,
   ⟨139, 129, 9, 362783626835797505495711405551784571192643, 8337602730312426104732182438489383805960⟩,
   ⟨151, 85, 9, 1800793591454480341970779146165214289059119883, 536611910633077663794129897261195021507375632⟩,
   ⟨163, 74, 9, 6441268292498365458082507014713939808288845734243, 254106728728782429932204810829508469673648030262⟩,
   ⟨181, 18, 9, 1712091608798303891525049635445134136024765850412646883, 72596132912693590534702546221065568802590046831053606⟩,
   ⟨199, 74, 9, 430579175060547856747668499020517208358784364298970555881763, 1863838797216326327950570383413806804837548831305242052608⟩]

private def rowsPlus : List ℕ :=
  [17, 139, 233, 251, 503, 769, 899, 1021, 1291, 1367, 1385, 1507, 1525, 1543, 1619, 1871, 2123,
   2659, 2677, 2893, 2911, 3163, 3293, 3415, 3761, 3779, 4013, 4045, 4175, 4279, 4531, 4661, 4679,
   4783, 5053, 5147, 5287, 5813, 5953, 6047, 6065, 6317, 6421, 6439, 6569, 6673, 6925, 7055, 7321,
   7339, 7685, 7807, 7937, 8207, 8423, 8441, 8459, 8725, 8977, 9229, 9575, 9593, 9715, 9733, 9809,
   9827, 10079, 10201, 10331, 10597, 10867, 10961, 11083, 11101, 11119, 11195, 11371, 11447, 11699,
   11969, 12203, 12235, 12253, 12469, 12487, 12739, 12869, 12991, 13337, 13355, 13477, 13589,
   13841, 14107, 14237, 14255, 14359, 14629, 14647, 14723, 14863, 14881, 15529, 15641, 15893,
   15997, 16015, 16145, 16249, 16501, 16631, 16649, 16753, 16915, 17117, 17383, 17513, 17783,
   17923, 17999, 18017, 18035, 18287, 18391, 18553, 18805, 19151, 19169, 19291, 19309, 19385,
   19403, 19655, 19777, 19907, 20393, 20443, 20659, 20677, 20695, 20947, 21023, 21199, 21275,
   21545, 21563, 21779, 21797, 21829, 22063, 22315, 22445, 22567, 22837, 22913, 22931, 23053,
   23071, 23165, 23417, 23669, 23831, 23935, 24205, 24223, 24299, 24439, 24457, 24709, 24839,
   25105, 25307, 25469, 25573, 25591, 25721, 25825, 26077, 26207, 26225, 26329, 26693, 27359,
   27499, 27575, 27593, 27611, 27863, 27967, 27985, 28115, 28219, 28381, 28745, 28867, 28885,
   28979, 29231, 29353, 29483, 29753, 29969, 29987, 30019, 30253, 30271, 30523, 30775, 30851,
   31121]


private theorem validPlus :
    certificate 2 0 smallPlus largePlus rowsPlus = true := by
  decide +kernel

end CrtWheel

theorem crt (A B : ℕ) (ho : Odd A) (hlo : 16 ≤ A) (hhi : A < 2 ^ 31) :
    ¬ Near (A ^ 5) (B ^ 3) := by
  rintro (h | h)
  · exact CrtWheel.sound (B := B) CrtWheel.validPlus ho hlo hhi (by simpa only [Nat.add_zero] using h)
  · exact CrtWheel.sound (B := B) CrtWheel.validMinus ho hlo hhi (by simpa only [Nat.add_zero] using h.symm)

end TwoStepPowers

namespace TwoStepPowers

private theorem upperGeneral
    (hl : ∀ p : ℕ, p.Prime → Odd p → ∀ x y : ℤ,
      x ^ 2 - 2 = y ^ p ↔ ((x = 1 ∨ x = -1) ∧ y = -1))
    (x y k : ℕ) (hy : 3 ≤ y) (hk : 3 ≤ k) (ho : Odd k) :
    y ^ k + 2 ≠ x ^ 2 := by
  intro he
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hodd : Odd p := by
    apply hp.odd_of_ne_two
    intro hp2
    rw [hp2] at hpk
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpk)
  obtain ⟨d,rfl⟩ := hpk
  rw [mul_comm p d, pow_mul] at he
  have hw : (x : ℤ) ^ 2 - 2 = (↑(y ^ d : ℕ) : ℤ) ^ p := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast he.symm
  have hneg := ((hl p hp hodd x (↑(y ^ d : ℕ) : ℤ)).mp hw).2
  have hpos : 0 < y ^ d := pow_pos (lt_of_lt_of_le (by decide : 0 < 3) hy) d
  omega

theorem upper (x y k : ℕ) (hy : 3 ≤ y) (hk : 3 ≤ k) (ho : Odd k) :
    y ^ k + 2 ≠ x ^ 2 := by
  exact upperGeneral Conjectures.MathEncyclopedia.LebesgueNagellOddPrime x y k hy hk ho

end TwoStepPowers

namespace TwoStepPowers

private theorem splitOddBases (a b i j : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (he : a ^ i + 2 = b ^ j) :
    Odd a ∧ Odd b := by
  have h : ¬ 2 ∣ a ^ i := by
    intro h2
    have h2' : 2 ∣ b ^ j := by
      rw [← he]
      exact dvd_add h2 (dvd_refl 2)
    have ea := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two ha h2
    have eb := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hb h2'
    have h4 : 4 ∣ a ^ i := by
      rw [← ea]
      exact pow_dvd_pow 2 hi
    have h4' : 4 ∣ b ^ j := by
      rw [← eb]
      exact pow_dvd_pow 2 hj
    omega
  constructor
  · rcases ha.eq_two_or_odd' with rfl | ho
    · exact False.elim (h (dvd_pow_self 2 (by omega)))
    · exact ho
  · rcases hb.eq_two_or_odd' with rfl | ho
    · have hd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
      exact False.elim (h (by omega))
    · exact ho

private theorem splitSameExponent (x y n : ℕ) (hx : 3 ≤ x) (hn : 2 ≤ n) :
    x ^ n + 2 ≠ y ^ n := by
  intro h
  have hxy : x + 1 ≤ y := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show y ≤ x by omega) n
    omega
  have hxl : 3 ≤ x ^ (n - 1) :=
    hx.trans (le_self_pow₀ (by omega) (by omega))
  have hle : x ^ n + x ^ (n - 1) ≤ y ^ n := by
    calc
      _ = (x + 1) * x ^ (n - 1) := by
        rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ ≤ y * y ^ (n - 1) :=
        Nat.mul_le_mul hxy (Nat.pow_le_pow_left (by omega) _)
      _ = y ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

private theorem splitSquare (a i : ℕ) (hi : Even i) :
    ∃ x : ℕ, a ^ i = x ^ 2 := by
  obtain ⟨d, rfl⟩ := hi
  exact ⟨a ^ d, by rw [pow_add, pow_two]⟩

private theorem splitOddHigh (a b i j : ℕ) (ha : 3 ≤ a)
    (hi : 2 ≤ i) (hu : 1000000 ≤ a ^ i) (he : a ^ i + 2 = b ^ j) :
    Odd j := by
  by_contra ho
  obtain ⟨y, hy⟩ := splitSquare b j (Nat.not_odd_iff_even.mp ho)
  rw [hy] at he
  rcases Nat.even_or_odd i with hi' | hi'
  · obtain ⟨x, hx⟩ := splitSquare a i hi'
    rw [hx] at he hu
    have h3 : 3 ≤ x := by
      by_contra! h
      have := Nat.pow_le_pow_left (show x ≤ 2 by omega) 2
      omega
    exact splitSameExponent x y 2 h3 le_rfl he
  · have := Nat.odd_iff.mp hi'
    exact upper y a i ha (by omega) hi' he

private theorem splitLowExponent (a b i j : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b)
    (ho : Odd j) (hu : 1000000 ≤ a ^ i) (he : a ^ i + 2 = b ^ j) :
    Odd i ∨ 7 ≤ i := by
  rcases Nat.even_or_odd i with hi | hi
  · right
    by_cases h3 : a = 3
    · rw [h3] at hu
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < (3 : ℕ) by decide) (show i ≤ 6 by omega)
      omega
    obtain ⟨x, hx⟩ := splitSquare a i hi
    have hx3 : ¬ 3 ∣ x := by
      intro hd
      have hd' : 3 ∣ a ^ i := by
        rw [hx]
        exact dvd_pow hd (by decide : 2 ≠ 0)
      exact h3 (Nat.prime_eq_prime_of_dvd_pow Nat.prime_three ha hd').symm
    have hmod : x ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h <;> rw [h]
    rw [hx] at hu he
    have hd : 3 ∣ b ^ j := by omega
    have eb := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three hb hd
    rw [← eb] at he
    exact False.elim (pell x j hu ho he)
  · exact Or.inl hi

theorem casesPow (a b i j : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hu : 1000000 ≤ a ^ i) (he : a ^ i + 2 = b ^ j) :
    ∃ A B p q : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ Odd A ∧ Odd B ∧ Odd q ∧
      1000000 ≤ A ^ p ∧ 1000000 ≤ B ^ q ∧ Near (A ^ p) (B ^ q) ∧
      ((p = 5 ∧ q = 3) ∨ (7 ≤ p ∧ 3 ≤ q)) := by
  obtain ⟨oa, ob⟩ := splitOddBases a b i j ha hb hi hj he
  have ha3 := ha.odd_iff.mp oa
  have hb3 := hb.odd_iff.mp ob
  have hv : 1000000 ≤ b ^ j := by omega
  have oj := splitOddHigh a b i j ha3 hi hu he
  have hjm := Nat.odd_iff.mp oj
  have hj3 : 3 ≤ j := by omega
  by_cases hi7 : 7 ≤ i
  · exact ⟨a, b, i, j, ha3, hb3, oa, ob, oj, hu, hv, Or.inl he, Or.inr ⟨hi7, hj3⟩⟩
  have oi := (splitLowExponent a b i j ha hb oj hu he).resolve_right hi7
  have him := Nat.odd_iff.mp oi
  have hne : i ≠ j := by
    rintro rfl
    exact splitSameExponent a b i ha3 hi he
  by_cases hji : j < i
  · exact ⟨a, b, i, j, ha3, hb3, oa, ob, oj, hu, hv, Or.inl he, Or.inl (by omega)⟩
  · exact ⟨b, a, j, i, hb3, ha3, ob, oa, oi, hv, hu, Or.inr he, by omega⟩

end TwoStepPowers

namespace TwoStepPowers

theorem extractPower (n : ℕ) (hn : 1000000 ≤ n) (h : n = 1 ∨ IsPrimePow n) (hx : ¬ n.Prime) :
    ∃ a i : ℕ, Nat.Prime a ∧ 2 ≤ i ∧ a ^ i = n := by
  rcases h with e | hp
  · omega
  obtain ⟨a, i, ha, hi, he⟩ := (isPrimePow_nat_iff n).mp hp
  refine ⟨a, i, ha, ?_, he⟩
  by_contra! hi'
  have h1 : i = 1 := by omega
  rw [h1, pow_one] at he
  exact hx (he ▸ ha)

theorem exclude (n : ℕ) (hn : 1000000 ≤ n) (h : n = 1 ∨ IsPrimePow n)
    (h' : n + 2 = 1 ∨ IsPrimePow (n + 2)) (hx : ¬ n.Prime) (hx' : ¬ (n + 2).Prime) :
    False := by
  obtain ⟨a, i, ha, hi, ea⟩ := extractPower n hn h hx
  obtain ⟨b, j, hb, hj, eb⟩ := extractPower (n + 2) (by omega) h' hx'
  obtain ⟨A,B,p,q,hA,hB,ho,ho',hq',hu,hv,ne,cs⟩ :=
    casesPow a b i j ha hb hi hj (by omega) (by omega)
  rcases cs with ⟨rfl,rfl⟩ | ⟨hp,hq⟩
  · have bound := (height A B 5 3 hA hB le_rfl le_rfl ho hu hv ne).1
    have lo : 16 ≤ A := by
      by_contra! hlt
      have := Nat.pow_le_pow_left (show A ≤ 15 by omega) 5
      omega
    have hi' : A < 2 ^ 31 := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 5
      omega
    exact crt A B ho lo hi' ne
  · have bound := (height A B p q hA hB (by omega) hq ho hu hv ne).2 hp
    exact small A B p q hA hB hp hq ho ho' hq' hu hv bound ne

end TwoStepPowers

theorem Conjectures.Cuts.Refute53d65134bcfa19ecf7e7df20 : ¬ (by
  classical
  exact
    let IsOeisPrimePower (n : ℕ) : Prop := n = 1 ∨ IsPrimePow n
    ∃ q ≥ 1000000,
        IsOeisPrimePower q ∧ IsOeisPrimePower (q + 2) ∧
        ¬ q.Prime ∧ ¬ (q + 2).Prime) := by
  intro h
  obtain ⟨n,hn,hp,hq,ha,hb⟩ := h
  exact TwoStepPowers.exclude n hn hp hq ha hb
